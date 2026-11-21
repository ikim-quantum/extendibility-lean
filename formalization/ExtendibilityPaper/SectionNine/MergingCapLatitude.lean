import ExtendibilityPaper.SectionNine.MergingSmoothedCaps
import ExtendibilityPaper.Geometry.SmoothDiskPatchShrinkIsotopy

/-! Stereographic coordinates and smooth ambient transport for the two
literal latitude caps used by the merging configuration. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open Geometry RoundBall Set Metric Real CompactFiberShrinkIsotopy
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

def capAxis (i : Fin d) (u : Bool) : Ambient d :=
  if u then EuclideanSpace.single i 1 else -EuclideanSpace.single i 1

omit [NeZero d] in
@[simp] theorem capAxis_norm (i : Fin d) (u : Bool) : ‖capAxis i u‖=1 := by
  cases u <;> simp [capAxis]

def capRadius : ℝ := √(1/3)
theorem capRadius_pos : 0<capRadius := sqrt_pos.mpr (by norm_num)
theorem capRadius_sq : capRadius^2=1/3 := sq_sqrt (by norm_num)
theorem capRadius_le_one : capRadius≤1 := by nlinarith [capRadius_sq,capRadius_pos]

omit [NeZero d] in
theorem cap_by_axis (i : Fin d) (u : Bool) :
    cap i u={x : Boundary d | (1:ℝ)/2≤⟪capAxis i u,x.val⟫_ℝ} := by
  ext n
  cases u <;> simp [cap,capAxis,EuclideanSpace.inner_single_left]
  constructor <;> intro h <;> linarith

omit [NeZero d] in
private theorem stereo_criterion (n : Ambient d) (hn : ‖n‖=1) (v : normalHyperplane n) :
    (1:ℝ)/2≤⟪n,inverseStereo n v⟫_ℝ ↔ ‖v‖≤capRadius := by
  rw [inverseStereo_inner n hn,le_div_iff₀ (by positivity)]
  constructor
  · intro h
    apply (sq_le_sq₀ (norm_nonneg _) capRadius_pos.le).mp
    rw [capRadius_sq]; linarith
  · intro h
    have hh := (sq_le_sq₀ (norm_nonneg _) capRadius_pos.le).mpr h
    rw [capRadius_sq] at hh
    linarith

/-- The cap is a closed disk of stereographic radius 1/√3. Its
parametrization is smooth, including at the rim, with injective derivative. -/
theorem cap_stereographic (i : Fin d) (u : Bool) :
    F.stereographicBoundaryParam (capAxis i u) (capAxis_norm i u) '' closedBall 0 capRadius=capImage F i u := by
  rw [capImage,cap_by_axis]
  let n := capAxis i u
  have hn : ‖n‖=1 := capAxis_norm i u
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨inverseStereoSphere n hn v,(stereo_criterion n hn v).mpr (mem_closedBall_zero_iff.mp hv),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    change (1:ℝ)/2≤⟪n,x.val⟫_ℝ at hx
    let v := hemisphereStereo n hn x.val
    have he : inverseStereo n v=x.val := inverseStereo_hemisphereStereo n hn
      (mem_sphere_zero_iff_norm.mp x.property) (by linarith)
    refine ⟨v,mem_closedBall_zero_iff.mpr ((stereo_criterion n hn v).mp (by rw [he]; exact hx)),?_⟩
    exact congrArg F.boundaryMap (Subtype.ext he)

/-- Shrink a whole original hemisphere to the exact cap by an ambient
diffeomorphism, smoothly from the identity in the original physical space. -/
theorem cap_ambient_isotopy (i : Fin d) (u : Bool) {s : ℝ} (ht : F.IsTameBoundary s) :
    ∃ A : ℝ→Ambient d ≃ₘ[ℝ] Ambient d,
      ContDiff ℝ ∞ (fun z : ℝ×Ambient d => A z.1 z.2) ∧ (∀ z,A 0 z=z) ∧
      A 1 '' (F.boundaryMap '' {x : Boundary d | 0≤⟪capAxis i u,x.val⟫_ℝ})=capImage F i u := by
  obtain ⟨hs,N,hc,hTube⟩ := ht
  let n := capAxis i u
  have hn := capAxis_norm i u
  refine ⟨F.patchShrinkIsotopy N n hn hs hc hTube capRadius_pos capRadius_le_one,
    F.contDiff_patchShrinkIsotopy N n hn hs hc hTube capRadius_pos capRadius_le_one,
    F.patchShrinkIsotopy_zero N n hn hs hc hTube capRadius_pos capRadius_le_one,?_⟩
  rw [F.patchShrinkIsotopy_image_patch N n hn hs hc hTube capRadius_pos capRadius_le_one,factor_one]
  exact cap_stereographic F i u

end ExtendibilityPaper.SectionNine.StandardMerging
