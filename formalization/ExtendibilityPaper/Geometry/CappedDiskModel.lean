import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# A compact source for capped normal neighborhoods of a closed disk

At an interior disk point only the transverse normal coordinate is allowed.
At the rim a nonnegative outward conormal coordinate is added. The two
normal coordinates occupy the actual Euclidean round disk of the prescribed
radius; this is not a rectangular product model.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.CappedDisk

variable {H : Type*} [NormedAddCommGroup H]

/-- Coordinates are (disk point, hypersurface normal, outward rim conormal). -/
def model (H : Type*) [NormedAddCommGroup H] (a : ℝ) : Set (H × ℝ × ℝ) :=
  {p | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2.2 ∧ p.2.2*(1-‖p.1‖)=0 ∧ p.2.1^2+p.2.2^2 ≤ a^2}

abbrev Source (H : Type*) [NormedAddCommGroup H] (a : ℝ) := ↥(model H a)

theorem rim_or_zero {a : ℝ} {p : H × ℝ × ℝ} (hp : p ∈ model H a) :
    ‖p.1‖ = 1 ∨ p.2.2 = 0 := by
  rcases mul_eq_zero.mp hp.2.2.1 with hs | hv
  · exact Or.inr hs
  · exact Or.inl (by linarith)

theorem conormal_zero_of_interior {a : ℝ} {p : H × ℝ × ℝ}
    (hp : p ∈ model H a) (hv : ‖p.1‖ < 1) : p.2.2 = 0 :=
  (rim_or_zero hp).resolve_left (ne_of_lt hv)

theorem abs_normal_le {a : ℝ} (ha : 0 ≤ a) {p : H × ℝ × ℝ} (hp : p ∈ model H a) :
    |p.2.1| ≤ a := by
  have hsq : p.2.1^2 ≤ a^2 := by nlinarith [hp.2.2.2,sq_nonneg p.2.2]
  exact (sq_le_sq₀ (abs_nonneg p.2.1) ha).mp (by simpa only [sq_abs] using hsq)

theorem conormal_le {a : ℝ} (ha : 0 ≤ a) {p : H × ℝ × ℝ} (hp : p ∈ model H a) :
    p.2.2 ≤ a := by
  have hsq : p.2.2^2 ≤ a^2 := by nlinarith [hp.2.2.2,sq_nonneg p.2.1]
  exact (sq_le_sq₀ hp.2.1 ha).mp hsq

theorem isClosed_model (a : ℝ) : IsClosed (model H a) := by
  have h1 : IsClosed {p : H × ℝ × ℝ | ‖p.1‖ ≤ 1} :=
    isClosed_le continuous_fst.norm continuous_const
  have h2 : IsClosed {p : H × ℝ × ℝ | 0 ≤ p.2.2} :=
    isClosed_le continuous_const (continuous_snd.comp continuous_snd)
  have h3 : IsClosed {p : H × ℝ × ℝ | p.2.2*(1-‖p.1‖)=0} :=
    isClosed_eq ((continuous_snd.comp continuous_snd).mul
      (continuous_const.sub continuous_fst.norm)) continuous_const
  have h4 : IsClosed {p : H × ℝ × ℝ | p.2.1^2+p.2.2^2 ≤ a^2} :=
    isClosed_le (((continuous_fst.comp continuous_snd).pow 2).add
      ((continuous_snd.comp continuous_snd).pow 2)) continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

theorem model_subset_box {a : ℝ} (ha : 0 ≤ a) :
    model H a ⊆ closedBall (0 : H) 1 ×ˢ (Icc (-a) a ×ˢ Icc 0 a) := by
  intro p hp
  refine ⟨?_,abs_le.mp (abs_normal_le ha hp),hp.2.1,conormal_le ha hp⟩
  simpa only [mem_closedBall,dist_zero_right] using hp.1

variable [ProperSpace H]

theorem isCompact_model {a : ℝ} (ha : 0 ≤ a) : IsCompact (model H a) :=
  ((isCompact_closedBall (0 : H) 1).prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
    (isClosed_model a) (model_subset_box ha)

instance compactSpace_source (a : ℝ) : CompactSpace (Source H a) := by
  apply isCompact_iff_compactSpace.mp
  have he : model H a = model H |a| := by
    ext p
    simp only [model,mem_ofPred_eq,sq_abs]
  rw [he]
  exact isCompact_model (abs_nonneg a)

end ExtendibilityPaper.Geometry.CappedDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CappedDisk.model,
      ``ExtendibilityPaper.Geometry.CappedDisk.rim_or_zero,
      ``ExtendibilityPaper.Geometry.CappedDisk.conormal_zero_of_interior,
      ``ExtendibilityPaper.Geometry.CappedDisk.abs_normal_le,
      ``ExtendibilityPaper.Geometry.CappedDisk.conormal_le,
      ``ExtendibilityPaper.Geometry.CappedDisk.isClosed_model,
      ``ExtendibilityPaper.Geometry.CappedDisk.model_subset_box,
      ``ExtendibilityPaper.Geometry.CappedDisk.isCompact_model,
      ``ExtendibilityPaper.Geometry.CappedDisk.compactSpace_source] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
