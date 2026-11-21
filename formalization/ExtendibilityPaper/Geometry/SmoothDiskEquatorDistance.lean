import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# The exact equator distance near the common hemisphere tube

The proved intersection identity for every radius gives a pointwise identity:
inside the common reach tube, equator distance is the maximum of the two
hemisphere distances. This is an identity of the raw functions, with no
smooth-max replacement and no assumption that their separate smoothings agree.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
  {R : ℝ} (htame : F.IsTameBoundary R)

include htame in
theorem infDist_equator_eq_max {z : Ambient d}
    (hz : z ∈ thickening R (F.lowerPatch i) ∩ thickening R (F.upperPatch i)) :
    infDist z (F.equator i) = max (infDist z (F.lowerPatch i)) (infDist z (F.upperPatch i)) := by
  have hzΓ : z ∈ thickening R (F.equator i) := by
    rw [← F.thickening_lowerPatch_inter_upperPatch i htame le_rfl]
    exact hz
  obtain ⟨q,hq,_⟩ := mem_thickening_iff.mp hzΓ
  have hΓne : (F.equator i).Nonempty := ⟨q,hq⟩
  have hLne := hΓne.mono (F.equator_subset_lowerPatch i)
  have hUne := hΓne.mono (F.equator_subset_upperPatch i)
  have hΓR := (mem_thickening_iff_infDist_lt hΓne).mp hzΓ
  apply le_antisymm
  · apply le_of_forall_gt
    intro b hb
    by_cases hbR : b ≤ R
    · have hzb : z ∈ thickening b (F.lowerPatch i) ∩ thickening b (F.upperPatch i) :=
        ⟨(mem_thickening_iff_infDist_lt hLne).mpr ((le_max_left _ _).trans_lt hb),
          (mem_thickening_iff_infDist_lt hUne).mpr ((le_max_right _ _).trans_lt hb)⟩
      rw [F.thickening_lowerPatch_inter_upperPatch i htame hbR] at hzb
      exact (mem_thickening_iff_infDist_lt hΓne).mp hzb
    · exact hΓR.trans_le (le_of_not_ge hbR)
  · exact max_le
      (infDist_le_infDist_of_subset (F.equator_subset_lowerPatch i) hΓne)
      (infDist_le_infDist_of_subset (F.equator_subset_upperPatch i) hΓne)

include htame in
/-- The same identity holds throughout the literal equator tube, including
points on the equator itself. In dimension one this domain is empty. -/
theorem infDist_equator_eq_max_of_mem {z : Ambient d}
    (hz : z ∈ thickening R (F.equator i)) :
    infDist z (F.equator i) = max (infDist z (F.lowerPatch i)) (infDist z (F.upperPatch i)) := by
  apply F.infDist_equator_eq_max i htame
  rw [F.thickening_lowerPatch_inter_upperPatch i htame le_rfl]
  exact hz

include htame in
/-- The equality is local in the ambient topology, not only pointwise on
one chosen level. It can therefore be used before local differentiation or
localized convolution. -/
theorem eventually_infDist_equator_eq_max {z : Ambient d}
    (hz : z ∈ thickening R (F.equator i)) :
    ∀ᶠ y in nhds z,
      infDist y (F.equator i) = max (infDist y (F.lowerPatch i)) (infDist y (F.upperPatch i)) := by
  filter_upwards [isOpen_thickening.mem_nhds hz] with y hy
  exact F.infDist_equator_eq_max_of_mem i htame hy

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.infDist_equator_eq_max,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.infDist_equator_eq_max_of_mem,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.eventually_infDist_equator_eq_max] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
