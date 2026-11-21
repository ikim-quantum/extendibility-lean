import ExtendibilityPaper.Geometry.SelectedWitness
import ExtendibilityPaper.Geometry.ImmersedSimilarity

/-! # Exact positive scaling of the actual completed source

Only the signed collar coordinate is scaled. The original source label,
including every distinct occurrence of an immersed physical point, is fixed.
The construction uses no injectivity assumption on the physical immersion.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Exact scaling of the closed signed-depth interval. -/
def scaleDepthHomeomorph (s : ℝ) (hs : 0<s) (a : ℝ) :
    Icc (-a) 0 ≃ₜ Icc (-(s*a)) 0 where
  toFun t := ⟨s*t.val,by constructor <;> nlinarith [t.property.1,t.property.2]⟩
  invFun t := ⟨t.val/s,by
    constructor
    · apply (le_div_iff₀ hs).mpr
      nlinarith [t.property.1]
    · exact div_nonpos_of_nonpos_of_nonneg t.property.2 hs.le⟩
  left_inv t := by apply Subtype.ext; dsimp; field_simp [hs.ne']
  right_inv t := by apply Subtype.ext; dsimp; field_simp [hs.ne']
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.div_const s).subtype_mk _

@[simp] theorem scaleDepthHomeomorph_val (s : ℝ) (hs : 0<s) (a : ℝ)
    (t : Icc (-a) 0) : (scaleDepthHomeomorph s hs a t).val=s*t.val := rfl

@[simp] theorem scaleDepthHomeomorph_symm_val (s : ℝ) (hs : 0<s) (a : ℝ)
    (t : Icc (-(s*a)) 0) : ((scaleDepthHomeomorph s hs a).symm t).val=t.val/s := rfl

private theorem scale_completion_mem (b : SmoothBoundary d M N) (s : ℝ) (hs : 0<s)
    (a : ℝ) (z : Completion b a) :
    s*z.val.2=0 ∨ z.val.1∈range b.inclusion ∧ s*z.val.2∈Icc (-(s*a)) 0 := by
  rcases z.property with h | ⟨hx,ht⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨hx,(scaleDepthHomeomorph s hs a ⟨z.val.2,ht⟩).property⟩

private theorem unscale_completion_mem (b : SmoothBoundary d M N) (s : ℝ) (hs : 0<s)
    (a : ℝ) (z : Completion b (s*a)) :
    z.val.2/s=0 ∨ z.val.1∈range b.inclusion ∧ z.val.2/s∈Icc (-a) 0 := by
  rcases z.property with h | ⟨hx,ht⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨hx,((scaleDepthHomeomorph s hs a).symm ⟨z.val.2,ht⟩).property⟩

/-- The actual completion homeomorphism, with source labels unchanged. -/
def scaleHomeomorph (b : SmoothBoundary d M N) (s : ℝ) (hs : 0<s) (a : ℝ) :
    Completion b a ≃ₜ Completion b (s*a) where
  toFun z := ⟨(z.val.1,s*z.val.2),scale_completion_mem b s hs a z⟩
  invFun z := ⟨(z.val.1,z.val.2/s),unscale_completion_mem b s hs a z⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [hs.ne']
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp
      field_simp [hs.ne']
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).div_const s)).subtype_mk _

@[simp] theorem scaleHomeomorph_val (b : SmoothBoundary d M N) (s : ℝ) (hs : 0<s) (a : ℝ)
    (z : Completion b a) : (scaleHomeomorph b s hs a z).val=(z.val.1,s*z.val.2) := rfl

@[simp] theorem scaleHomeomorph_symm_val (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) (z : Completion b (s*a)) :
    ((scaleHomeomorph b s hs a).symm z).val=(z.val.1,z.val.2/s) := rfl

@[simp] theorem scaleHomeomorph_original (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) (x : M) :
    scaleHomeomorph b s hs a (original b a x)=original b (s*a) x := by
  apply Subtype.ext
  exact Prod.ext rfl (mul_zero s)

@[simp] theorem scaleHomeomorph_outer (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) (p : N × Icc (-a) 0) :
    scaleHomeomorph b s hs a (outer b a p)=
      outer b (s*a) (p.1,scaleDepthHomeomorph s hs a p.2) := rfl

theorem scaleHomeomorph_image_visibleRegion (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) :
    scaleHomeomorph b s hs a '' visibleRegion b a=visibleRegion b (s*a) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(scaleHomeomorph_original b s hs a x).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨original b a x,⟨x,rfl⟩,scaleHomeomorph_original b s hs a x⟩

theorem scaleHomeomorph_mem_witnessRegion_iff (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a w : ℝ) (z : Completion b a) :
    scaleHomeomorph b s hs a z ∈ witnessRegion b (s*a) (s*w) ↔ z∈witnessRegion b a w := by
  change -(s*w)<s*z.val.2 ↔ -w<z.val.2
  rw [← mul_neg,mul_lt_mul_iff_right₀ hs]

theorem scaleHomeomorph_image_witnessRegion (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a w : ℝ) :
    scaleHomeomorph b s hs a '' witnessRegion b a w=witnessRegion b (s*a) (s*w) := by
  ext z
  obtain ⟨z,rfl⟩ := (scaleHomeomorph b s hs a).surjective z
  constructor
  · rintro ⟨x,hx,he⟩
    have he' := (scaleHomeomorph b s hs a).injective he
    subst x
    exact (scaleHomeomorph_mem_witnessRegion_iff b s hs a w z).mpr hx
  · intro hz
    exact ⟨z,(scaleHomeomorph_mem_witnessRegion_iff b s hs a w z).mp hz,rfl⟩

theorem scaleHomeomorph_mem_selectedWitnessRegion_iff (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) (K : Set N) (w : ℝ) (z : Completion b a) :
    scaleHomeomorph b s hs a z ∈ selectedWitnessRegion b (s*a) K (s*w) ↔
      z∈selectedWitnessRegion b a K w := by
  obtain ⟨z,rfl⟩ := cover_surjective b a z
  cases z with
  | inl x =>
    change scaleHomeomorph b s hs a (original b a x)∈_ ↔ original b a x∈_
    simp only [scaleHomeomorph_original,original_mem_selectedWitnessRegion]
  | inr p =>
    change scaleHomeomorph b s hs a (outer b a p)∈_ ↔ outer b a p∈_
    rw [scaleHomeomorph_outer,outer_mem_selectedWitnessRegion_iff,
      outer_mem_selectedWitnessRegion_iff]
    simp only [scaleDepthHomeomorph_val,mul_eq_zero,hs.ne',false_or,← mul_neg,
      mul_lt_mul_iff_right₀ hs]

theorem scaleHomeomorph_image_selectedWitnessRegion (b : SmoothBoundary d M N)
    (s : ℝ) (hs : 0<s) (a : ℝ) (K : Set N) (w : ℝ) :
    scaleHomeomorph b s hs a '' selectedWitnessRegion b a K w=
      selectedWitnessRegion b (s*a) K (s*w) := by
  ext z
  obtain ⟨z,rfl⟩ := (scaleHomeomorph b s hs a).surjective z
  constructor
  · rintro ⟨x,hx,he⟩
    have he' := (scaleHomeomorph b s hs a).injective he
    subst x
    exact (scaleHomeomorph_mem_selectedWitnessRegion_iff b s hs a K w z).mpr hx
  · intro hz
    exact ⟨z,(scaleHomeomorph_mem_selectedWitnessRegion_iff b s hs a K w z).mp hz,rfl⟩

/-- Exact covariance of the completed physical map, including its seam.
The actual source labels and their multiplicities are unchanged. -/
theorem extendedMap_similarity (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (c : Ambient d) (s : ℝ) (hs : 0<s) (L : Ambient d ≃ₗᵢ[ℝ] Ambient d)
    (a : ℝ) (z : Completion f.boundary a) :
    extendedMap (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (s*a)
      (scaleHomeomorph f.boundary s hs a z) = c+s • L (extendedMap f normal a z) := by
  obtain ⟨z,rfl⟩ := cover_surjective f.boundary a z
  cases z with
  | inl x =>
    change extendedMap (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (s*a)
      (scaleHomeomorph f.boundary s hs a (original f.boundary a x)) = _
    rw [scaleHomeomorph_original]
    change extendedMap (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (s*a)
      (original (f.similarity c s hs L).boundary (s*a) x) =
      c+s • L (extendedMap f normal a (original f.boundary a x))
    rw [extendedMap_original,extendedMap_original]
    rfl
  | inr p =>
    change extendedMap (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (s*a)
      (scaleHomeomorph f.boundary s hs a (outer f.boundary a p)) = _
    rw [scaleHomeomorph_outer]
    change extendedMap (f.similarity c s hs L) (f.similarityNormal c s hs L normal) (s*a)
      (outer (f.similarity c s hs L).boundary (s*a) (p.1,scaleDepthHomeomorph s hs a p.2)) =
      c+s • L (extendedMap f normal a (outer f.boundary a p))
    rw [extendedMap_outer,extendedMap_outer]
    simp only [ImmersedRegion.similarity_boundaryMap,ImmersedRegion.similarityNormal_map,
      scaleDepthHomeomorph_val,map_sub,map_smul,smul_sub,smul_smul]
    abel

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleDepthHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_symm_val,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_original,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_outer,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_visibleRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_witnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.scaleHomeomorph_image_selectedWitnessRegion,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_similarity] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
