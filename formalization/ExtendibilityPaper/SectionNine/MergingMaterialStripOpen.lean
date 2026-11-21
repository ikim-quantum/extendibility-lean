import ExtendibilityPaper.SectionNine.MergingRelativeNormalSide
import ExtendibilityPaper.SectionNine.MergingMaterialCollarEmbedding
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse

/-! The inward normal strip is open in the actual immersed quotient. At
zero depth the signed inverse is tested against the native sublevel. -/
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry ImmersedHalfSpaceAtlas
variable {d : ℕ} [NeZero d] {W : Type*} [TopologicalSpace W] [T2Space W]
    {phys : W → Ambient d} {r ε : ℝ}

private theorem Material.inverse_depth_at_boundary (M : Material phys r ε) (A : AtlasData phys)
    (edge : A.boundarySet=M.bd) (p : A.Boundary) (k : W→A.Boundary × ℝ)
    (ck : ContinuousAt k p.val) (base : k p.val=(p,0)) (g : Ambient d→ℝ)
    (sg : ContDiff ℝ ∞ g) (reg : ∀ z,fderiv ℝ g z≠0)
    (germ : ∀ᶠ z in 𝓝 (phys p.val),z∈(M.sheet p.val).model ↔ g z≤0)
    (ray : ∀ᶠ w in 𝓝 p.val,phys (k w).1.val-(k w).2 • M.ν (k w).1.val=phys w) :
    ∀ᶠ w in 𝓝 p.val, 0≤(k w).2 := by
  obtain ⟨δ,pos,side⟩ := local_positive_normal_ray sg reg (phys p.val)
  have root : Tendsto (fun w => (k w).1) (𝓝 p.val) (𝓝 p) := by simpa only [base] using (ck.fst : ContinuousAt (fun w => (k w).1) p.val).tendsto
  have depth : Tendsto (fun w => (k w).2) (𝓝 p.val) (𝓝 0) := by simpa only [base] using (ck.snd : ContinuousAt (fun w => (k w).2) p.val).tendsto
  have upper : ∀ᶠ w in 𝓝 p.val,g (phys w)≤0 := by
    filter_upwards [(M.sheet p.val).isOpen_dom.mem_nhds (M.sheet p.val).mem_dom,
      (A.continuous_physical.tendsto p.val).eventually germ] with w hw he
    exact he.mp ((M.sheet p.val).image_eq ▸ mem_image_of_mem phys hw : phys w∈ball (phys p.val) r ∩ _).2
  have coords := root.eventually (M.normal_germ A edge p g sg reg germ)
  have close := ((A.continuous_physical.comp continuous_subtype_val).continuousAt (x:=p)).tendsto.comp root
  filter_upwards [upper,coords,ray,close.eventually (ball_mem_nhds (phys p.val) pos),
    depth.eventually (Ioi_mem_nhds (show -δ < 0 by linarith))] with w bound coord eq near ht
  by_contra! neg
  have lt := side (phys (k w).1.val) near (-(k w).2) ⟨by linarith,by linarith⟩
  rw [coord.1,←coord.2,neg_smul,←sub_eq_add_neg,eq] at lt
  exact lt.not_ge bound

/-- The signed physical inverse of the normal tube lands in nonnegative
depth near the native boundary and lifts to the same sheet near any foot. -/
theorem Material.strip_range_nhds (M : Material phys r ε) (A : AtlasData phys)
    [CompactSpace W] (edge : A.boundarySet=M.bd) (hr : ε≤r) {a κ : ℝ} (ha : 0<a) (fit : a<ε)
    (level : ∀ p∈M.bd, ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧ (∀ x,fderiv ℝ g x≠0) ∧
      ∀ᶠ z in 𝓝 (phys p), z∈(M.sheet p).model ↔ g z≤0) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ n : A.immersedRegion.UnitNormal, (∀ p : A.Boundary,n.map p=M.ν p.val) → A.immersedRegion.CurvatureBound n κ →
    ∀ (p : A.Boundary) (t : ℝ), t∈Ico 0 a → t<κ →
      range (fun z : A.Boundary × Icc (0:ℝ) a => M.col z.1.val z.2.val) ∈ 𝓝 (M.col p.val t) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro n hn shape p t ht hκt
  have bd (q : A.Boundary) : q.val∈M.bd := edge ▸ q.property
  have kt (q : A.Boundary) (u : ℝ) (hu : u∈Icc 0 a) := M.col_spec hr (bd q) (t:=u) ⟨hu.1,hu.2.trans_lt fit⟩
  let z₀ := M.col p.val t
  have position : phys z₀=phys p.val-t • n.map p := (hn p).symm ▸ (kt p t ⟨ht.1,ht.2.le⟩).2
  obtain ⟨j,sj,bj,rj⟩ := WorkingCollar.exists_signedNormalTube_smooth_inverse shape (ht.1.trans_lt hκt) p t
    (by rwa [abs_of_nonneg ht.1])
  change ContMDiffAt (𝓡 d) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ j (phys p.val-t • n.map p) at sj
  change j (phys p.val-t • n.map p)=(p,t) at bj
  change ∀ᶠ z in 𝓝 (phys p.val-t • n.map p),phys (j z).1.val-(j z).2 • n.map (j z).1=z at rj
  rw [←position] at sj bj rj
  let k := j ∘ phys
  have ck : ContinuousAt k z₀ := sj.continuousAt.comp A.continuous_physical.continuousAt
  have base : k z₀=(p,t) := bj
  have ray : ∀ᶠ w in 𝓝 z₀,phys (k w).1.val-(k w).2 • M.ν (k w).1.val=phys w := by
    filter_upwards [(A.continuous_physical.tendsto z₀).eventually rj] with w hw
    simpa only [k,comp_apply,hn] using hw
  have time : Tendsto (fun w => (k w).2) (𝓝 z₀) (𝓝 t) := by simpa only [base] using ck.snd.tendsto
  have nonneg : ∀ᶠ w in 𝓝 z₀,0≤(k w).2 := by
    rcases ht.1.eq_or_lt with eq|pos
    · subst t
      have at0 : z₀=p.val := M.col_zero _
      rw [at0] at ck base ray ⊢
      obtain ⟨g,sg,reg,germ⟩ := level _ (bd p)
      exact M.inverse_depth_at_boundary A edge p k ck base g sg reg germ ray
    · exact (time.eventually (Ioi_mem_nhds pos)).mono fun _ hw => le_of_lt hw
  have times := nonneg.and (time.eventually (Iio_mem_nhds ht.2))
  let F (z : A.Boundary × Icc (0:ℝ) a) := M.col z.1.val z.2.val
  have sn : Continuous (fun q : A.Boundary => M.ν q.val) := (funext hn : (fun q => n.map q)=_) ▸ n.map.contMDiff.continuous
  have cf : Continuous F := M.continuous_collar_strip A.continuous_physical hr Subtype.val continuous_subtype_val bd sn fit
  let J (w : W) := F ((k w).1,projIcc 0 a ha.le (k w).2)
  have cj : ContinuousAt J z₀ := cf.continuousAt.comp (ck.fst.prodMk (continuous_projIcc.continuousAt.comp ck.snd))
  have atBase : J z₀=z₀ := by simp only [J,base,projIcc_of_mem ha.le (show t∈Icc 0 a from ⟨ht.1,ht.2.le⟩),F,z₀]
  let V := (M.sheet z₀).dom
  have op := (M.sheet z₀).isOpen_dom.mem_nhds (M.sheet z₀).mem_dom
  have jV : ∀ᶠ w in 𝓝 z₀, J w∈V := cj.preimage_mem_nhds (atBase.symm ▸ op)
  filter_upwards [op,jV,times,ray] with w hw hj hu he
  have inI : (k w).2∈Icc 0 a := ⟨hu.1,le_of_lt hu.2⟩
  have iden : J w=w := by
    apply (M.sheet z₀).injOn hj hw
    change phys (F ((k w).1,projIcc 0 a ha.le (k w).2))=phys w
    rw [projIcc_of_mem ha.le inI]
    exact (kt (k w).1 (k w).2 inI).2.trans he
  exact ⟨((k w).1,projIcc 0 a ha.le (k w).2),iden⟩

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.strip_range_nhds
