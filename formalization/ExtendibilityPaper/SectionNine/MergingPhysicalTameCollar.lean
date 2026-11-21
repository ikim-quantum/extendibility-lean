import ExtendibilityPaper.SectionNine.MergingMaterialStripOpen
import ExtendibilityPaper.Geometry.RawFamilyNormalStripOpen
import ExtendibilityPaper.Geometry.RawFamilyNormalCollarAssembly
import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth

/-! The actual chart for the inward normal collar of the physical material.
Its inverse is smooth by the local inverse for the signed normal tube. -/
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry ImmersedHalfSpaceAtlas Geometry.ImmersedRegion ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d] {W : Type*} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {phys : W → Ambient d} {r ε : ℝ}

omit [T2Space W] in
/-- If the compact material has any point, it has a boundary point. -/
private theorem Material.has_boundary (M : Material phys r ε) (hp : Continuous phys) (hr : 0<r) (p : W) :
    M.bd.Nonempty := by
  by_contra none
  have ck := isCompact_range hp
  have op : IsOpen (range phys) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨q,rfl⟩
    have hit := (M.sheet q).image_eq ▸ mem_image_of_mem phys (M.sheet q).mem_dom
    have intS : phys q∈interior (M.sheet q).model := by
      by_contra no
      exact none ⟨q,subset_closure hit.2,no⟩
    have n := inter_mem (ball_mem_nhds (phys q) hr) (mem_interior_iff_mem_nhds.mp intS)
    exact mem_of_superset n ((M.sheet q).image_eq ▸ image_subset_range phys (M.sheet q).dom))
  exact ck.ne_univ ((isClopen_iff.mp ⟨ck.isClosed,op⟩).resolve_left (show (range phys).Nonempty from ⟨phys p,mem_range_self p⟩).ne_empty)

/-- Full tameness of an immersed material with its quantitative Euclidean
shape bound and sheet collision radius. -/
theorem Material.tame_at (M : Material phys r ε) (A : AtlasData phys) (edge : A.boundarySet=M.bd)
    {τ κ : ℝ} (hτ : 0<τ) (fit : τ<ε) (hκ : τ≤κ) (step : 2*ε≤r)
    (level : ∀ p∈M.bd,∃ g : Ambient d→ℝ, ContDiff ℝ ∞ g ∧ (∀ x,fderiv ℝ g x≠0) ∧
      g (phys p)=0 ∧ ∀ᶠ z in 𝓝 (phys p),z∈(M.sheet p).model ↔ g z≤0) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∀ n : A.immersedRegion.UnitNormal, (∀ p : A.Boundary,n.map p=M.ν p.val) →
      A.immersedRegion.CurvatureBound n κ → A.immersedRegion.IsTame τ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro n hn shape
  obtain ⟨a,hτa,haε⟩ := exists_between fit
  have ha := hτ.trans hτa
  have hr : ε≤r := by linarith
  have bd (p : A.Boundary) : p.val∈M.bd := edge ▸ p.property
  have sn : Continuous (fun q : A.Boundary => M.ν q.val) := (funext hn : (fun q => n.map q)=_) ▸ n.map.contMDiff.continuous
  let L (p : A.Boundary × ℝ) := M.col p.1.val p.2
  let F (z : A.Boundary × Icc (0:ℝ) a) := L (z.1,z.2.val)
  have cf : Continuous F := M.continuous_collar_strip A.continuous_physical hr Subtype.val continuous_subtype_val bd sn haε
  have ef : IsEmbedding F := (cf.isClosedEmbedding (by
    rintro ⟨p,t⟩ ⟨q,u⟩ he
    obtain ⟨pq,tu⟩ := M.collar_injective A.continuous_physical step (bd p) (bd q)
      (t:=t.val) (t':=u.val) ⟨t.property.1,t.property.2.trans_lt haε⟩ ⟨u.property.1,u.property.2.trans_lt haε⟩ he
    exact Prod.ext (Subtype.ext pq) (Subtype.ext tu))).isEmbedding
  have l (p) (hp : p∈M.bd) : ∃ g : Ambient d→ℝ, ContDiff ℝ ∞ g ∧ (∀ x,fderiv ℝ g x≠0) ∧ ∀ᶠ z in 𝓝 (phys p),z∈(M.sheet p).model ↔ g z≤0 := (level p hp).imp (fun g hg => ⟨hg.1,hg.2.1,hg.2.2.2⟩)
  have openE : IsOpenEmbedding (({z : A.Boundary × Icc (0:ℝ) a | (z.2:ℝ)<τ}).domRestrict F) := by
    apply isOpenEmbedding_restrict_of_image_interior ef (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    rintro _ ⟨z,hz,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (M.strip_range_nhds A edge hr ha haε l n hn shape z.1 z.2
      ⟨z.2.property.1,hz.trans hτa⟩ (hz.trans_le hκ))
  have hopen : IsOpenEmbedding ((normalLiftSource τ).domRestrict (normalLiftForward L)) :=
    openE.comp (normalLiftSourceClosedEquiv (N:=A.Boundary) hτa.le).isOpenEmbedding
  let fallback (p : W) : A.Boundary × EuclideanHalfSpace 1 :=
    (⟨(M.has_boundary A.continuous_physical (by linarith) p).choose,by rw [edge]; exact (M.has_boundary A.continuous_physical (by linarith) p).choose_spec⟩,0)
  let e := openPartialHomeomorphOfOpenEmbeddingOn (normalLiftForward L) (normalLiftSource τ) (normalLiftSource_isOpen τ) hopen fallback
  have hphys (p : A.Boundary) (t : ℝ) (ht : t∈Ico 0 τ) :
      phys (L (p,t))=phys p.val-t • n.map p := by
    rw [hn]
    exact (M.col_spec hr (bd p) ⟨ht.1,ht.2.trans fit⟩).2
  have smoothL : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 τ) := by
    let ext (z : A.Boundary × ℝ) := F (z.1,projIcc 0 a ha.le z.2)
    have cExt : Continuous ext := cf.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
    have cont : ContinuousOn L (univ ×ˢ Ico 0 τ) := cExt.continuousOn.congr (by
      intro z hz
      simp only [ext,projIcc_of_mem ha.le (show z.2∈Icc 0 a from ⟨hz.2.1,hz.2.2.le.trans hτa.le⟩),F])
    have sp : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡 d) ∞ (phys ∘ L) (univ ×ˢ Ico 0 τ) :=
      ((A.contMDiff_boundary_physical.comp contMDiff_fst).sub
        (contMDiff_snd.smul (n.map.contMDiff.comp contMDiff_fst))).contMDiffOn.congr (fun z hz => hphys z.1 z.2 hz.2)
    exact fun z hz => A.contMDiffWithinAt_of_physical (cont z hz) (sp z hz)
  refine ⟨hτ,n,shape.mono hκ,⟨⟨e,rfl,normalLiftForward_contMDiffOn smoothL,?_,fun p => M.col_zero _,?_⟩⟩⟩
  · let J (z : W) := ((e.symm z).1,collarParameter (e.symm z))
    have cJ : ContinuousOn J e.target := (contMDiff_normalLiftParameters (d:=d) (N:=A.Boundary)).continuous.comp_continuousOn e.continuousOn_symm
    have absJ (z : W) (hz : z∈e.target) : |(J z).2|<κ := by
      rw [abs_of_nonneg (collarParameter_nonneg (e.symm z))]
      exact (show collarParameter (e.symm z)<τ from e.map_target hz).trans_le hκ
    have ray (z : W) (hz : z∈e.target) : A.immersedRegion.boundaryMap (J z).1-(J z).2 • n.map (J z).1=A.immersedRegion.map z := by
      have h := hphys (e.symm z).1 (collarParameter (e.symm z)) ⟨collarParameter_nonneg _,e.map_target hz⟩
      change phys (e (e.symm z))=_ at h
      rw [e.right_inv hz] at h
      exact h.symm
    have sm := WorkingCollar.contMDiffOn_signedNormalTube_lift shape (hτ.trans_le hκ) cJ absJ A.immersedRegion.map.contMDiff.contMDiffOn ray
    have s₁ : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞ (fun z => (J z).1) e.target := fun z hz => (sm z hz).fst
    have s₂ : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞ (fun z => (J z).2) e.target := fun z hz => (sm z hz).snd
    apply (s₁.prodMk (WorkingCollar.InwardSmooth.contMDiffOn_inwardHalf.comp s₂ (fun z _ => collarParameter_nonneg (e.symm z)))).congr
    intro z _
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    ext i
    obtain rfl : i=(0:Fin 1) := Subsingleton.elim _ _
    exact (max_eq_right (collarParameter_nonneg (e.symm z))).symm
  · intro p hp
    exact hphys _ _ ⟨collarParameter_nonneg p,hp⟩

/-- Tameness at the stated physical scale on the same native quotient
that carries the tube, annulus and rounded rim occurrences. -/
def HasTamePhysicalAtlas {T S K Wn D : Set (Ambient d)} {r : ℝ}
    (Q : Overlap T S K Wn D r) (τ : ℝ) : Prop :=
  ∃ A : AtlasData Q.phys, A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model} ∧
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    A.immersedRegion.IsTame τ

theorem tame_atlas_of_sheets {T S K Wn D : Set (Ambient d)} {r ε κ : ℝ} (Q : Overlap T S K Wn D r)
    (A : AtlasData Q.phys) (edge : A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model})
    (M : Material Q.phys r ε) (sheet : M.sheet=Q.sheet) (step : 2*ε ≤ r) (hκ : 0<κ) (fit : κ<ε)
    (level : ∀ p, Q.phys p∈frontier (Q.sheet p).model → ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (Q.phys p)=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal g) (Q.phys p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(Q.sheet p).model ↔ g z≤0) :
    HasTamePhysicalAtlas Q κ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  have bd : A.boundarySet=M.bd := by simpa only [Material.bd,sheet] using edge
  have localLevel (p) (hp : p∈M.bd) : ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (Q.phys p)=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal g) (Q.phys p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(M.sheet p).model ↔ g z≤0 := by
    rw [sheet]
    apply level
    simpa only [Material.bd,sheet,mem_ofPred_eq] using hp
  have lev (p) (hp : p∈M.bd) : ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (Q.phys p)=0 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(M.sheet p).model ↔ g z≤0 :=
    (localLevel p hp).imp (fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)
  obtain ⟨n,hn⟩ := M.smooth_unit_normal A bd lev
  refine ⟨A,edge,M.tame_at A bd hκ fit le_rfl step lev n hn (M.curvature_of_sheet_bounds A bd hκ.le ?_ n hn)⟩
  intro p hp
  exact (localLevel p hp).imp (fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩)

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.tame_at
