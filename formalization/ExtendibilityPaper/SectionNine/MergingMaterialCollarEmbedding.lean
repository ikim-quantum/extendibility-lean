import ExtendibilityPaper.SectionNine.MergingSmoothMaterialNormal
import Mathlib.Geometry.Manifold.Instances.Icc

/-! Joint continuity and embedding of the inward collar of the immersed
material, including at depth zero. -/
noncomputable section
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry ImmersedHalfSpaceAtlas

variable {d : ℕ} [NeZero d] {W : Type*} [TopologicalSpace W] [T2Space W]
    {phys : W → Ambient d} {r ε : ℝ}

omit [NeZero d] in
private theorem Material.segment_on_sheet (M : Material phys r ε) (hp : Continuous phys) (hr : ε ≤ r)
    {p q : W} (hq : q∈M.bd) (ons : q∈(M.sheet p).dom) {t ρ : ℝ}
    (ht : t∈Ico 0 ε) (small : dist (phys q) (phys p)+t ≤ ρ) (fit : ρ < r) :
    M.col q t ∈ (M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) ρ := by
  let K := (M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) ρ
  have hc : IsCompact K := (M.sheet p).isCompact_core ρ fit
  have ht' (u : ℝ) (hu : u∈Icc 0 t) : t-u∈Ico 0 ε := ⟨sub_nonneg.mpr hu.2,by linarith [ht.2,hu.1]⟩
  have bound (v : ℝ) (hv : v∈Ico 0 ε) (hvt : v≤t) : phys (M.col q v)∈closedBall (phys p) ρ := by
    have href : dist (phys (M.col q v)) (phys q)=v := by
      rw [(M.col_spec hr hq hv).2,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,M.norm_ν hq,mul_one,Real.norm_of_nonneg hv.1]
    change dist _ _ ≤ ρ
    linarith [dist_triangle (phys (M.col q v)) (phys q) (phys p)]
  have path : ContinuousOn (fun u => M.col q (t-u)) (Icc 0 t) :=
    (M.continuousOn_col hp hr hq).comp (continuous_const.sub continuous_id).continuousOn (fun u hu => ht' u hu)
  have h0 := mem_of_path_end (γ:=fun u => M.col q (t-u)) (M.sheet p).isOpen_dom hc.isClosed ht.1 path
    (fun u hu hh => ⟨hh,bound (t-u) (ht' u hu) (sub_le_self _ hu.1)⟩) inter_subset_left
    (by simpa only [sub_self,M.col_zero] using ons)
  exact ⟨by simpa only [sub_zero] using h0,bound t ht le_rfl⟩

omit [NeZero d] in
/-- The lifted normal offset is jointly continuous in its material foot and
its depth, on every closed strip below the injectivity radius. -/
theorem Material.continuous_collar_strip (M : Material phys r ε) (hp : Continuous phys) (hr : ε ≤ r)
    {Y : Type*} [TopologicalSpace Y] (k : Y → W) (sk : Continuous k) (bd : ∀ y,k y∈M.bd)
    (sn : Continuous (fun y => M.ν (k y))) {a : ℝ} (ha : a < ε) :
    Continuous (fun z : Y × Icc (0:ℝ) a => M.col (k z.1) z.2.val) := by
  let col (z : Y × Icc (0:ℝ) a) := M.col (k z.1) z.2.val
  have sp : Continuous (phys ∘ col) := by
    have eq : phys ∘ col=fun z : Y × Icc (0:ℝ) a => phys (k z.1)-z.2.val • M.ν (k z.1) :=
      funext fun z => (M.col_spec hr (bd z.1) ⟨z.2.property.1,z.2.property.2.trans_lt ha⟩).2
    rw [eq]
    exact ((hp.comp sk).comp continuous_fst).sub
      ((continuous_subtype_val.comp continuous_snd).smul (sn.comp continuous_fst))
  rw [continuous_iff_continuousAt]
  intro z
  let p := k z.1
  let ρ := (r+a)/2
  have fit : ρ < r := by dsimp [ρ]; linarith
  let K := (M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) ρ
  have ck : IsCompact K := (M.sheet p).isCompact_core _ fit
  have onK : ∀ᶠ w in 𝓝 z, col w∈K := by
    have nearby : ∀ᶠ w : Y × Icc (0:ℝ) a in 𝓝 z, phys (k w.1)∈ball (phys p) (ρ-a) :=
      ((hp.comp sk).comp continuous_fst).continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ (by dsimp [ρ]; linarith))
    have same := (sk.comp continuous_fst).continuousAt (x:=z) |>.preimage_mem_nhds
      ((M.sheet p).isOpen_dom.mem_nhds (M.sheet p).mem_dom)
    filter_upwards [nearby,same] with w hw hk
    exact M.segment_on_sheet hp hr (bd w.1) hk ⟨w.2.property.1,w.2.property.2.trans_lt ha⟩
      (by have h := mem_ball.mp hw; linarith [w.2.property.2]) fit
  have center := onK.self_of_nhds
  apply continuousAt_def.mpr
  intro V hv
  obtain ⟨U,sub,op,inU⟩ := _root_.mem_nhds_iff.mp hv
  have closed := ((ck.diff op).image hp).isClosed
  have outside : phys (col z) ∉ phys '' (K \ U) := by
    rintro ⟨w,hw,eq⟩
    exact hw.2 ((M.sheet p).injOn hw.1.1 center.1 eq ▸ inU)
  have avoid := sp.continuousAt (x:=z) |>.preimage_mem_nhds (closed.isOpen_compl.mem_nhds outside)
  filter_upwards [onK,avoid] with w hw hw'
  apply sub
  by_contra hn
  exact hw' (mem_image_of_mem phys ⟨hw,hn⟩)

/-- The entire closed normal strip is embedded in the material, including
its zero section. The displayed coordinate is the physical normal ray. -/
theorem Material.closed_collar_embedding (M : Material phys r ε) (A : AtlasData phys)
    [CompactSpace W] (boundary : A.boundarySet=M.bd) (step : 2*ε ≤ r)
    (level : ∀ p∈M.bd, ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (phys p)=0 ∧ ∀ᶠ z in 𝓝 (phys p), z∈(M.sheet p).model ↔ g z≤0)
    {a : ℝ} (ha : 0≤a) (small : a<ε) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ n : A.immersedRegion.UnitNormal, (∀ p : A.Boundary,n.map p=M.ν p.val) ∧
      IsClosedEmbedding (fun z : A.Boundary × Icc (0:ℝ) a => M.col z.1.val z.2.val) ∧
      ∀ z : A.Boundary × Icc (0:ℝ) a, phys (M.col z.1.val z.2.val)=phys z.1.val-z.2.val • n.map z.1 := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.compactSpace_boundary
  obtain ⟨n,matchN⟩ := M.smooth_unit_normal A boundary level
  have sn : Continuous (fun q : A.Boundary => M.ν q.val) := (funext matchN : (fun q => n.map q)=_) ▸ n.map.contMDiff.continuous
  have hr : ε ≤ r := by linarith
  have bd (p : A.Boundary) : p.val∈M.bd := boundary ▸ p.property
  have st (t : Icc (0:ℝ) a) : t.val∈Ico 0 ε := ⟨t.property.1,t.property.2.trans_lt small⟩
  refine ⟨n,matchN,(M.continuous_collar_strip A.continuous_physical hr Subtype.val continuous_subtype_val bd sn small).isClosedEmbedding ?_,?_⟩
  · rintro ⟨p,t⟩ ⟨q,u⟩ eq
    obtain ⟨pq,tu⟩ := M.collar_injective A.continuous_physical step (bd p) (bd q) (st t) (st u) eq
    exact Prod.ext (Subtype.ext pq) (Subtype.ext tu)
  · intro z
    rw [matchN]
    exact (M.col_spec hr (bd _) (st _)).2

/-- A smooth injective closed strip at its physical depth, with both the
zero section and its normal-ray formula on the original source. -/
def HasSmoothNormalStrips {T S K Wn D : Set (Ambient d)} {r : ℝ}
    (Q : Overlap T S K Wn D r) (ε κ : ℝ) : Prop :=
  ∃ A : AtlasData Q.phys, A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model} ∧
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ n : A.immersedRegion.UnitNormal, A.immersedRegion.CurvatureBound n κ ∧ ∀ a, 0<a → a<ε → ∃ C : A.Boundary × unitInterval → Q.Bridge,
      IsClosedEmbedding C ∧ ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞ C ∧
      (∀ p, C (p,0)=p.val) ∧ ∀ z, Q.phys (C z)=Q.phys z.1.val-(a*z.2.val) • n.map z.1

theorem smooth_strips_of_sheets {T S K Wn D : Set (Ambient d)} {r ε : ℝ} (Q : Overlap T S K Wn D r)
    (A : AtlasData Q.phys) (edge : A.boundarySet={p | Q.phys p∈frontier (Q.sheet p).model})
    (M : Material Q.phys r ε) (sheet : M.sheet=Q.sheet) (step : 2*ε ≤ r) {κ : ℝ} (hκ : 0≤κ)
    (level : ∀ p, Q.phys p∈frontier (Q.sheet p).model → ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x, fderiv ℝ g x≠0) ∧ g (Q.phys p)=0 ∧ κ*‖fderiv ℝ (SmoothLevel.normal g) (Q.phys p)‖ ≤ 1 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(Q.sheet p).model ↔ g z≤0) :
    HasSmoothNormalStrips Q ε κ := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.compactSpace_boundary
  have bd : A.boundarySet=M.bd := by simpa only [Material.bd,sheet] using edge
  refine ⟨A,edge,?_⟩
  have lev : ∀ p∈M.bd, ∃ g : Ambient d → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, fderiv ℝ g x≠0) ∧ g (Q.phys p)=0 ∧
      ∀ᶠ z in 𝓝 (Q.phys p), z∈(M.sheet p).model ↔ g z≤0 := by
    intro p hp
    have fr : Q.phys p∈frontier (Q.sheet p).model := by simpa only [Material.bd,sheet,mem_ofPred_eq] using hp
    obtain ⟨g,sg,reg,z,_,germ⟩ := level p fr
    exact ⟨g,sg,reg,z,by simpa only [sheet] using germ⟩
  obtain ⟨n,matchN⟩ := M.smooth_unit_normal A bd lev
  refine ⟨n,M.curvature_of_sheet_bounds A bd hκ ?_ n matchN,?_⟩
  · intro p hp
    have fr : Q.phys p∈frontier (Q.sheet p).model := by simpa only [Material.bd,sheet,mem_ofPred_eq] using hp
    obtain ⟨g,sg,reg,_,bound,germ⟩ := level p fr
    exact ⟨g,sg,reg,bound,by simpa only [sheet] using germ⟩
  intro a ha fit
  obtain ⟨n₁,match₁,emb,ray⟩ := M.closed_collar_embedding A bd step lev ha.le fit
  let scale (t : unitInterval) : Icc (0:ℝ) a :=
    ⟨a*t.val,mul_nonneg ha.le t.property.1,by simpa using mul_le_mul_of_nonneg_left t.property.2 ha.le⟩
  have sc : Continuous scale := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let k (z : A.Boundary × unitInterval) := (z.1,scale z.2)
  have sk : Continuous k := continuous_fst.prodMk (sc.comp continuous_snd)
  have ik : Injective k := by
    rintro ⟨p,t⟩ ⟨q,u⟩ h
    refine Prod.ext (show p=q from congrArg (fun z : A.Boundary × Icc (0:ℝ) a => z.1) h) (Subtype.ext ?_)
    exact mul_left_cancel₀ ha.ne' (congrArg (fun z : A.Boundary × Icc (0:ℝ) a => z.2.val) h)
  let C (z : A.Boundary × unitInterval) := M.col z.1.val (a*z.2.val)
  have ec : IsClosedEmbedding C := emb.comp (sk.isClosedEmbedding ik)
  have formula z : Q.phys (C z)=Q.phys z.1.val-(a*z.2.val) • n.map z.1 := by
    simpa only [match₁,matchN,k,scale] using ray (k z)
  refine ⟨C,ec,A.contMDiff_of_physical ec.continuous ?_,fun p => by simp [C,M.col_zero],formula⟩
  have htime : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ (fun z : A.Boundary × unitInterval => a*z.2.val) :=
    contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact ((A.contMDiff_boundary_physical.comp contMDiff_fst).sub
    (htime.smul (n.map.contMDiff.comp contMDiff_fst))).congr formula

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.smooth_strips_of_sheets
