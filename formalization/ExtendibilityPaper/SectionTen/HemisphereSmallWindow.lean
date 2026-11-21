import ExtendibilityPaper.Geometry.SmoothDiskCompatibleRoundification
import ExtendibilityPaper.Geometry.NearestPointNeighborhoodScaling
import ExtendibilityPaper.Geometry.SmoothDiskCompatibleAmbientHomeomorph
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Open neighborhoods of a smooth replacement hemisphere are topological
balls at every positive radius below the reach, including the rim. -/
noncomputable section
namespace ExtendibilityPaper.SectionTen
open Geometry Set Metric
open scoped Topology Manifold

private def restrict_neighborhood {E : Type*} [TopologicalSpace E]
    {s t A B : Set E} (hs : A ⊆ s) (ht : B ⊆ t) (e : s ≃ₜ t)
    (h : ∀ x : s, (e x).val ∈ B ↔ x.val ∈ A) : A ≃ₜ B where
  toFun x := ⟨(e ⟨x.val,hs x.property⟩).val,(h _).mpr x.property⟩
  invFun y := ⟨(e.symm ⟨y.val,ht y.property⟩).val,(h _).mp (by simpa using y.property)⟩
  left_inv x := by apply Subtype.ext; exact congrArg (fun u : s => u.val) (e.symm_apply_apply ⟨x.val,hs x.property⟩)
  right_inv y := by apply Subtype.ext; exact congrArg (fun u : t => u.val) (e.apply_symm_apply ⟨y.val,ht y.property⟩)
  continuous_toFun := ((continuous_subtype_val.comp e.continuous).comp
    (continuous_subtype_val.subtype_mk fun x => hs x.property)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
    (continuous_subtype_val.subtype_mk fun x => ht x.property)).subtype_mk _

theorem open_upper_neighborhood_ball {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
    (i : Fin d) {R : ℝ} (ht : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    Nonempty (thickening a (F.upperPatch i) ≃ₜ ball (0 : Ambient d) 1) := by
  obtain ⟨b,hb,hbR,hround⟩ := F.exists_regularCompatibleUpperHole_roundifiable i ht hΓ
  obtain ⟨_,_,Hround⟩ := hround b hb le_rfl
  obtain ⟨r,hr,_,H,_,_,_,_,ho,_⟩ := Hround 1 zero_lt_one
  let S := F.upperPatch i
  have hrch := F.upperPatch_hasReach i ht hΓ
  have hbr : b<R := by linarith [ht.1]
  let e := NearestPoint.neighborhoodScalingHomeomorph (F.isCompact_upperPatch i)
    (F.upperPatch_nonempty i) R hrch ha hb haR hbr
  let h₁ : thickening a S ≃ₜ thickening b S := restrict_neighborhood
    (thickening_subset_cthickening _ _) (thickening_subset_cthickening _ _) e
    (NearestPoint.neighborhoodScalingHomeomorph_mem_thickening_iff _ _ _ hrch ha hb haR hbr)
  let e₂ := F.regularCompatibleUpperAmbientHomeomorph i ht hΓ hb hbR
  let e₃ := (H 1).toHomeomorph
  have h₂ := F.regularCompatibleUpperAmbientHomeomorph_image_thickening i ht hΓ hb hbR
  let e₀ := e₂.trans e₃
  let c := F.stereographicBoundaryParam (EuclideanSpace.single i 1) (by simp) 0
  have hem : e₀ '' thickening b S = ball c r := by
    change ((H 1) ∘ e₂) '' thickening b (F.upperPatch i) = _
    rw [image_comp]
    exact (congrArg (fun T => (H 1) '' T) h₂).trans ho
  let target := (e₀.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hem)
  exact ⟨h₁.trans (target.trans (OpenPartialHomeomorph.unitBallBall c r hr).toHomeomorphSourceTarget.symm)⟩

end ExtendibilityPaper.SectionTen
