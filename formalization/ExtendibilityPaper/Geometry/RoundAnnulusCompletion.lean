import ExtendibilityPaper.Geometry.RoundAnnulusTame
import ExtendibilityPaper.Geometry.TameParameterCollar

/-! The actual working completion of the round annulus is the enlarged closed
shell. Both attached boundary components retain their original source labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
open WorkingCollar
variable (d : ℕ) [NeZero d]

abbrev completedPhysicalMap (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L)
    (a : ℝ) : Completion (boundary d) a → Ambient d :=
  extendedMap (immersion d center L w hw hwL) (normal d center L w hw hwL) a

theorem completedPhysicalMap_eq_point (center : Ambient d) (L w κ : ℝ)
    (hw : 0 < w) (hwL : w < L) (hκ : 0 < κ) (hκw : κ ≤ w/2) (hκL : κ ≤ L-w)
    (a : ℝ) : completedPhysicalMap d center L w hw hwL a =
      (point d center L w κ hw hwL hκ hκw hκL).completedMap a := rfl

theorem continuous_completedPhysicalMap (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) :
    Continuous (completedPhysicalMap d center L w hw hwL a) :=
  continuous_extendedMap _ _ _

theorem completedPhysicalMap_original (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (x : Source d) :
    completedPhysicalMap d center L w hw hwL a (original (boundary d) a x) =
      physicalMap d center L w x := extendedMap_original _ _ _ _

theorem completedPhysicalMap_outer_inl (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (n : RoundBall.Boundary d) (t : Icc (-a) 0) :
    completedPhysicalMap d center L w hw hwL a (outer (boundary d) a (Sum.inl n,t)) =
      center + (L-t.val) • (n : Ambient d) := by
  trans (immersion d center L w hw hwL).boundaryMap (Sum.inl n) -
    t.val • (normal d center L w hw hwL).map (Sum.inl n)
  · exact extendedMap_outer _ _ _ _
  rw [congrFun (immersion_boundaryMap d center L w hw hwL) (Sum.inl n)]
  change center+L•(n : Ambient d)-t.val•(n : Ambient d) = _
  rw [sub_smul]
  abel

theorem completedPhysicalMap_outer_inr (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (n : RoundBall.Boundary d) (t : Icc (-a) 0) :
    completedPhysicalMap d center L w hw hwL a (outer (boundary d) a (Sum.inr n,t)) =
      center + (L-w+t.val) • (n : Ambient d) := by
  trans (immersion d center L w hw hwL).boundaryMap (Sum.inr n) -
    t.val • (normal d center L w hw hwL).map (Sum.inr n)
  · exact extendedMap_outer _ _ _ _
  rw [congrFun (immersion_boundaryMap d center L w hw hwL) (Sum.inr n)]
  change center+(L-w)•(n : Ambient d)-t.val•(-(n : Ambient d)) = _
  rw [smul_neg,sub_neg_eq_add,add_smul]
  abel

/-- A single radial formula on the original source and both attached strips. -/
def completionRadius (L w a : ℝ) (z : Completion (boundary d) a) : ℝ :=
  L-w*z.val.1.2.val+(2*z.val.1.2.val-1)*z.val.2

@[simp] theorem completionRadius_original (L w a : ℝ) (x : Source d) :
    completionRadius d L w a (original (boundary d) a x) = radius d L w x := by
  simp [completionRadius,original,radius]

@[simp] theorem completionRadius_outer_inl (L w a : ℝ)
    (n : RoundBall.Boundary d) (t : Icc (-a) 0) :
    completionRadius d L w a (outer (boundary d) a (Sum.inl n,t)) = L-t.val := by
  simp [completionRadius,outer,boundary,boundaryInclusion,outerInclusion]
  ring

@[simp] theorem completionRadius_outer_inr (L w a : ℝ)
    (n : RoundBall.Boundary d) (t : Icc (-a) 0) :
    completionRadius d L w a (outer (boundary d) a (Sum.inr n,t)) = L-w+t.val := by
  simp [completionRadius,outer,boundary,boundaryInclusion,innerInclusion]
  ring

theorem completedPhysicalMap_formula (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (z : Completion (boundary d) a) :
    completedPhysicalMap d center L w hw hwL a z =
      center + completionRadius d L w a z • (z.val.1.1 : Ambient d) := by
  obtain ⟨x,rfl⟩ := cover_surjective (boundary d) a z
  rcases x with x | ⟨n,t⟩
  · rw [cover,Sum.elim_inl,completedPhysicalMap_original,completionRadius_original]
    rfl
  · simp only [cover,Sum.elim_inr]
    cases n with
    | inl n =>
      rw [completedPhysicalMap_outer_inl,completionRadius_outer_inl]
      rfl
    | inr n =>
      rw [completedPhysicalMap_outer_inr,completionRadius_outer_inr]
      rfl

theorem completionRadius_bounds (L w a : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (z : Completion (boundary d) a) :
    L-w-a ≤ completionRadius d L w a z ∧ completionRadius d L w a z ≤ L+a := by
  obtain ⟨x,rfl⟩ := cover_surjective (boundary d) a z
  rcases x with x | ⟨n,t⟩
  · simp only [cover,Sum.elim_inl]
    simp only [completionRadius_original]
    have h := radius_bounds d L w hw x
    constructor <;> linarith
  · simp only [cover,Sum.elim_inr]
    cases n with
    | inl n =>
      simp only [completionRadius_outer_inl]
      obtain ⟨ht0,ht1⟩ := t.property
      constructor <;> linarith
    | inr n =>
      simp only [completionRadius_outer_inr]
      obtain ⟨ht0,ht1⟩ := t.property
      constructor <;> linarith

theorem completionRadius_pos (L w a : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a) (haL : a < L-w)
    (z : Completion (boundary d) a) : 0 < completionRadius d L w a z := by
  have h := (completionRadius_bounds d L w a hw ha z).1
  linarith

theorem completedPhysicalMap_dist (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (z : Completion (boundary d) a) :
    dist (completedPhysicalMap d center L w hw hwL a z) center = completionRadius d L w a z := by
  rw [dist_eq_norm,completedPhysicalMap_formula,add_sub_cancel_left,norm_smul,
    Real.norm_eq_abs,abs_of_pos (completionRadius_pos d L w a hw.le ha haL z),
    mem_sphere_zero_iff_norm.mp z.val.1.1.property,mul_one]


/-- The original interval coordinate is determined by the physical radius. -/
theorem completion_interval_recovery (L w a : ℝ) (hw : 0 ≤ w)
    (z : Completion (boundary d) a) :
    w*z.val.1.2.val = min w (max 0 (L-completionRadius d L w a z)) := by
  obtain ⟨x,rfl⟩ := cover_surjective (boundary d) a z
  rcases x with x | ⟨n,t⟩
  · simp only [cover,Sum.elim_inl,completionRadius_original]
    change w*x.2.val = min w (max 0 (L-radius d L w x))
    have hx0 : 0 ≤ w*x.2.val := mul_nonneg hw x.2.property.1
    have hx1 : w*x.2.val ≤ w := by nlinarith [x.2.property.2]
    rw [radius,sub_sub_cancel,max_eq_right hx0,min_eq_right hx1]
  · simp only [cover,Sum.elim_inr]
    cases n with
    | inl n =>
      rw [completionRadius_outer_inl,sub_sub_cancel,max_eq_left t.property.2,min_eq_right hw]
      change w*0 = 0
      ring
    | inr n =>
      rw [completionRadius_outer_inr]
      have ht := t.property.2
      rw [max_eq_right (show 0 ≤ L-(L-w+t.val) by linarith),
        min_eq_left (show w ≤ L-(L-w+t.val) by linarith)]
      change w*1 = w
      ring

/-- The attached signed depth is determined by the physical radius, also at both seams. -/
theorem completion_height_recovery (L w a : ℝ) (hw : 0 ≤ w)
    (z : Completion (boundary d) a) :
    z.val.2 = min 0 (min (L-completionRadius d L w a z)
      (completionRadius d L w a z-(L-w))) := by
  obtain ⟨x,rfl⟩ := cover_surjective (boundary d) a z
  rcases x with x | ⟨n,t⟩
  · simp only [cover,Sum.elim_inl,completionRadius_original]
    change 0 = min 0 (min (L-radius d L w x) (radius d L w x-(L-w)))
    have hx := radius_bounds d L w hw x
    exact (min_eq_left (le_min (by linarith) (by linarith))).symm
  · simp only [cover,Sum.elim_inr]
    cases n with
    | inl n =>
      rw [completionRadius_outer_inl,sub_sub_cancel]
      have ht := t.property.2
      rw [min_eq_left (show t.val ≤ L-t.val-(L-w) by linarith),min_eq_right ht]
      rfl
    | inr n =>
      rw [completionRadius_outer_inr,add_sub_cancel_left]
      have ht := t.property.2
      rw [min_eq_right (show t.val ≤ L-(L-w+t.val) by linarith),min_eq_right ht]
      rfl

theorem completedPhysicalMap_injective (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) :
    Function.Injective (completedPhysicalMap d center L w hw hwL a) := by
  intro z v h
  have hr : completionRadius d L w a z = completionRadius d L w a v := by
    rw [← completedPhysicalMap_dist d center L w hw hwL a ha haL z,
      ← completedPhysicalMap_dist d center L w hw hwL a ha haL v,h]
  have ht : z.val.2 = v.val.2 := by
    rw [completion_height_recovery d L w a hw.le z,
      completion_height_recovery d L w a hw.le v,hr]
  have hs : z.val.1.2.val = v.val.1.2.val := by
    apply mul_left_cancel₀ hw.ne'
    rw [completion_interval_recovery d L w a hw.le z,
      completion_interval_recovery d L w a hw.le v,hr]
  rw [completedPhysicalMap_formula,completedPhysicalMap_formula,hr] at h
  have hn : (z.val.1.1 : Ambient d) = (v.val.1.1 : Ambient d) :=
    smul_right_injective (Ambient d) (completionRadius_pos d L w a hw.le ha haL v).ne'
      (add_left_cancel h)
  exact Subtype.ext (Prod.ext (Prod.ext (Subtype.ext hn) (Subtype.ext hs)) ht)


theorem isEmbedding_completedPhysicalMap (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) :
    Topology.IsEmbedding (completedPhysicalMap d center L w hw hwL a) :=
  ((continuous_completedPhysicalMap d center L w hw hwL a).isClosedEmbedding
    (completedPhysicalMap_injective d center L w hw hwL a ha haL)).isEmbedding

/-- The literal radial bounds of the enlarged annulus. -/
theorem completedPhysicalMap_mem_shell (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (z : Completion (boundary d) a) :
    completedPhysicalMap d center L w hw hwL a z ∈ shell d center (L+a) (w+2*a) := by
  have h := completionRadius_bounds d L w a hw.le ha z
  change (L+a)-(w+2*a) ≤ dist _ center ∧ dist _ center ≤ L+a
  rw [completedPhysicalMap_dist d center L w hw hwL a ha haL]
  constructor <;> linarith

theorem completedPhysicalMap_range (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) :
    range (completedPhysicalMap d center L w hw hwL a) = shell d center (L+a) (w+2*a) := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,rfl⟩
    exact completedPhysicalMap_mem_shell d center L w hw hwL a ha haL z
  · intro y hy
    have hybounds : L-w-a ≤ ‖y-center‖ ∧ ‖y-center‖ ≤ L+a := by
      change (L+a)-(w+2*a) ≤ dist y center ∧ dist y center ≤ L+a at hy
      rw [dist_eq_norm] at hy
      constructor <;> linarith [hy.1,hy.2]
    have hynorm : 0 < ‖y-center‖ := by linarith [hybounds.1]
    let n : RoundBall.Boundary d := ⟨‖y-center‖⁻¹ • (y-center),by
      rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
        inv_mul_cancel₀ hynorm.ne']⟩
    have hn : center + ‖y-center‖ • (n : Ambient d) = y := by
      change center + ‖y-center‖ • (‖y-center‖⁻¹ • (y-center)) = y
      rw [smul_smul,mul_inv_cancel₀ hynorm.ne',one_smul]
      abel
    by_cases hlo : L-w ≤ ‖y-center‖
    · by_cases hhi : ‖y-center‖ ≤ L
      · have hyshell : y ∈ shell d center L w := by
          change L-w ≤ dist y center ∧ dist y center ≤ L
          simpa only [dist_eq_norm] using And.intro hlo hhi
        obtain ⟨x,hx⟩ := (physicalMap_range d center L w hw hwL).symm ▸ hyshell
        exact ⟨original (boundary d) a x,
          (completedPhysicalMap_original d center L w hw hwL a x).trans hx⟩
      · let t : Icc (-a) 0 := ⟨L-‖y-center‖,by constructor <;> linarith [hybounds.2]⟩
        refine ⟨outer (boundary d) a (Sum.inl n,t),?_⟩
        rw [completedPhysicalMap_outer_inl]
        change center+(L-(L-‖y-center‖))•(n : Ambient d) = y
        simpa only [sub_sub_cancel] using hn
    · let t : Icc (-a) 0 := ⟨‖y-center‖-(L-w),by constructor <;> linarith [hybounds.1]⟩
      refine ⟨outer (boundary d) a (Sum.inr n,t),?_⟩
      rw [completedPhysicalMap_outer_inr]
      change center+(L-w+(‖y-center‖-(L-w)))•(n : Ambient d) = y
      simpa only [add_sub_cancel] using hn

/-- The actual completed physical map with its exact shell codomain. -/
def completedToShell (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L)
    (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) (z : Completion (boundary d) a) :
    shell d center (L+a) (w+2*a) :=
  ⟨completedPhysicalMap d center L w hw hwL a z,
    completedPhysicalMap_mem_shell d center L w hw hwL a ha haL z⟩

theorem completedToShell_bijective (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) :
    Function.Bijective (completedToShell d center L w hw hwL a ha haL) := by
  constructor
  · intro z v h
    exact completedPhysicalMap_injective d center L w hw hwL a ha haL (congrArg Subtype.val h)
  · intro y
    have hy : y.val ∈ range (completedPhysicalMap d center L w hw hwL a) := by
      rw [completedPhysicalMap_range d center L w hw hwL a ha haL]
      exact y.property
    obtain ⟨z,hz⟩ := hy
    exact ⟨z,Subtype.ext hz⟩

/-- This identifies the genuine source completion, including its two seams,
with the physical shell of inner radius L−w−a and outer radius L+a. -/
def completedHomeomorph (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L)
    (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) :
    Completion (boundary d) a ≃ₜ shell d center (L+a) (w+2*a) :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (completedToShell d center L w hw hwL a ha haL)
      (completedToShell_bijective d center L w hw hwL a ha haL))
    ((continuous_completedPhysicalMap d center L w hw hwL a).subtype_mk _)

@[simp] theorem completedHomeomorph_apply_val (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (z : Completion (boundary d) a) :
    (completedHomeomorph d center L w hw hwL a ha haL z).val =
      completedPhysicalMap d center L w hw hwL a z := rfl

@[simp] theorem completedHomeomorph_symm_rightInverse (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (y : shell d center (L+a) (w+2*a)) :
    completedPhysicalMap d center L w hw hwL a
      ((completedHomeomorph d center L w hw hwL a ha haL).symm y) = y.val :=
  congrArg Subtype.val ((completedHomeomorph d center L w hw hwL a ha haL).apply_symm_apply y)

/-- Restrict the actual inverse to any set contained in the enlarged shell. -/
def completedSection (center : Ambient d) (L w : ℝ) (hw : 0 < w) (hwL : w < L)
    (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w) (U : Set (Ambient d))
    (hU : U ⊆ shell d center (L+a) (w+2*a)) : U → Completion (boundary d) a :=
  fun y => (completedHomeomorph d center L w hw hwL a ha haL).symm ⟨y.val,hU y.property⟩

theorem continuous_completedSection (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (U : Set (Ambient d)) (hU : U ⊆ shell d center (L+a) (w+2*a)) :
    Continuous (completedSection d center L w hw hwL a ha haL U hU) :=
  (completedHomeomorph d center L w hw hwL a ha haL).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem completedSection_rightInverse (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (U : Set (Ambient d)) (hU : U ⊆ shell d center (L+a) (w+2*a)) (y : U) :
    completedPhysicalMap d center L w hw hwL a
      (completedSection d center L w hw hwL a ha haL U hU y) = y.val :=
  completedHomeomorph_symm_rightInverse d center L w hw hwL a ha haL _

theorem completedSection_range (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (U : Set (Ambient d)) (hU : U ⊆ shell d center (L+a) (w+2*a)) :
    range (completedSection d center L w hw hwL a ha haL U hU) =
      completedPhysicalMap d center L w hw hwL a ⁻¹' U := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    change completedPhysicalMap d center L w hw hwL a
      (completedSection d center L w hw hwL a ha haL U hU y) ∈ U
    rw [completedSection_rightInverse]
    exact y.property
  · intro hz
    refine ⟨⟨completedPhysicalMap d center L w hw hwL a z,hz⟩,?_⟩
    apply completedPhysicalMap_injective d center L w hw hwL a ha haL
    exact completedSection_rightInverse d center L w hw hwL a ha haL U hU _

theorem completedSection_isOpen_range (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (U : Set (Ambient d)) (hU : U ⊆ shell d center (L+a) (w+2*a)) (hopen : IsOpen U) :
    IsOpen (range (completedSection d center L w hw hwL a ha haL U hU)) := by
  rw [completedSection_range]
  exact hopen.preimage (continuous_completedPhysicalMap d center L w hw hwL a)

/-- Continuous sections on literal reference balls, retaining both endpoints
of the closed working source and without quotienting physical occurrences. -/
theorem exists_referenceBall_section (center : Ambient d) (L w : ℝ)
    (hw : 0 < w) (hwL : w < L) (a : ℝ) (ha : 0 ≤ a) (haL : a < L-w)
    (q : Ambient d) (ρ : ℝ) (hball : Metric.ball q ρ ⊆ shell d center (L+a) (w+2*a)) :
    ∃ σ : Metric.ball q ρ → Completion (boundary d) a,
      Continuous σ ∧
      (∀ y,completedPhysicalMap d center L w hw hwL a (σ y) = y.val) ∧
      range σ = completedPhysicalMap d center L w hw hwL a ⁻¹' Metric.ball q ρ ∧
      IsOpen (range σ) :=
  ⟨completedSection d center L w hw hwL a ha haL _ hball,
    continuous_completedSection d center L w hw hwL a ha haL _ hball,
    completedSection_rightInverse d center L w hw hwL a ha haL _ hball,
    completedSection_range d center L w hw hwL a ha haL _ hball,
    completedSection_isOpen_range d center L w hw hwL a ha haL _ hball Metric.isOpen_ball⟩

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_outer_inl,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_outer_inr,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_injective,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isEmbedding_completedPhysicalMap,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedPhysicalMap_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedHomeomorph,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedHomeomorph_symm_rightInverse,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.continuous_completedSection,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedSection_rightInverse,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedSection_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.completedSection_isOpen_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_referenceBall_section] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
