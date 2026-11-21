import ExtendibilityPaper.SectionEleven.RoundPath

/-! Physical endpoint images and interfacial buffers for the moving hole. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionEleven
open Geometry TameParameterSpace TameRelative RoundAnnulus WorkingCollar
variable {d : ℕ} [NeZero d] {R L s r : ℝ}

theorem shellPoint_embedding (c : Ambient d) (hR : 0 < R) (hs : R ≤ s) (hL : s+2*R ≤ L)
    {a : ℝ} (ha : 0 ≤ a) (haR : a < R) :
    IsEmbedding ((shellPoint c hR hs hL).completedMap a) :=
  isEmbedding_completedPhysicalMap d c L (L-s) (by linarith) (by linarith) a ha (by linarith)

theorem shellPoint_witness (c : Ambient d) (hR : 0 < R) (hs : R ≤ s) (hL : s+2*R ≤ L)
    (hr : 0 < r) (hw : 8*r < R) :
    (shellPoint c hR hs hL).completedMap (8*r) ''
      selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r) =
      {z | s-2*r < dist z c ∧ dist z c ≤ L} := by
  rw [show (shellPoint c hR hs hL).completedMap (8*r) =
    completedPhysicalMap d c L (L-s) (by linarith) (by linarith) (8*r) from rfl]
  simpa only [sub_sub_cancel] using completedPhysicalMap_image_selectedWitnessRegion d c L
    (L-s) (8*r) (2*r) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

theorem shellPoint_visible (c : Ambient d) (hR : 0 < R) (hs : R ≤ s) (hL : s+2*R ≤ L)
    (a : ℝ) : (shellPoint c hR hs hL).completedMap a '' visibleRegion (boundary d) a =
      {z | s ≤ dist z c ∧ dist z c ≤ L} := by
  rw [show (shellPoint c hR hs hL).completedMap (a) =
    completedPhysicalMap d c L (L-s) (by linarith) (by linarith) (a) from rfl]
  simpa only [shell, sub_sub_cancel] using
    completedPhysicalMap_image_visibleRegion d c L (L-s) a (by linarith) (by linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (c₀ c₁ : E) (e : E ≃ₘ[ℝ] E)

/-- Points inside the host remain inside, even when the motion translates
only part of the annulus. -/
theorem preserves_outer_ball (he : ∀ z, L ≤ dist z c₀ → e z = z) (z : E) :
    dist (e z) c₀ ≤ L ↔ dist z c₀ ≤ L := by
  constructor
  · intro hz
    by_contra! h
    rw [he z h.le] at hz
    exact (not_lt.mpr hz) h
  · intro hz
    by_contra! h
    have hfixed := e.injective (he (e z) h.le)
    rw [hfixed] at h
    linarith

/-- Any point mapping outside the translated hole came from outside the
original hole. Only the forward formula on the closed original hole is needed. -/
theorem preimage_outside_hole {core t : ℝ} (ht : t ≤ core)
    (he : ∀ z ∈ closedBall c₀ core, e z = z+(c₁-c₀))
    {z : E} (hz : t < dist z c₁) : t < dist (e.symm z) c₀ := by
  by_contra! h
  have heq := he (e.symm z) (closedBall_subset_closedBall ht h)
  rw [e.apply_symm_apply] at heq
  have hd : dist z c₁ = dist (e.symm z) c₀ := by
    conv_lhs => rw [heq,dist_eq_norm]
    rw [dist_eq_norm]
    congr 1
    abel
  linarith

end ExtendibilityPaper.SectionEleven
