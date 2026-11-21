import ExtendibilityPaper.Geometry.CappedDiskModel

/-!
# Continuous physical maps from the capped-disk source

The outward rim conormal is only required to be continuous away from the
center of the parameter disk. Complementary slackness makes its coefficient
identically zero near that center, so the actual physical map is continuous
on the entire compact source.
-/

noncomputable section
open Set Metric Topology Filter

namespace ExtendibilityPaper.Geometry.CappedDisk

variable {H E : Type*} [NormedAddCommGroup H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def physicalMap (ψ N ν : H → E) {a : ℝ} (p : Source H a) : E :=
  ψ p.val.1 + p.val.2.1 • N p.val.1 + p.val.2.2 • ν p.val.1

theorem continuous_conormalTerm (ν : H → E)
    (hν : ∀ v : H, v ≠ 0 → ContinuousAt ν v) (a : ℝ) :
    Continuous (fun p : Source H a => p.val.2.2 • ν p.val.1) := by
  have hv : Continuous (fun p : Source H a => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hs : Continuous (fun p : Source H a => p.val.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p.val.1 = 0
  · apply (continuousAt_const : ContinuousAt (fun _ : Source H a => (0 : E)) p).congr_of_eventuallyEq
    have hh : ‖p.val.1‖ < 1 := by simp [hp]
    filter_upwards [isOpen_lt hv.norm continuous_const |>.mem_nhds hh] with q hq
    rw [conormal_zero_of_interior q.property hq,zero_smul]
  · have hcomp : ContinuousAt (fun q : Source H a => ν q.val.1) p :=
      (hν p.val.1 hp).comp (f := fun q : Source H a => q.val.1) hv.continuousAt
    exact hs.continuousAt.smul hcomp

theorem continuous_physicalMap (ψ N ν : H → E) (hψ : Continuous ψ) (hN : Continuous N)
    (hν : ∀ v : H, v ≠ 0 → ContinuousAt ν v) (a : ℝ) :
    Continuous (physicalMap ψ N ν : Source H a → E) := by
  have hv : Continuous (fun p : Source H a => p.val.1) := continuous_fst.comp continuous_subtype_val
  have ht : Continuous (fun p : Source H a => p.val.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  exact ((hψ.comp hv).add (ht.smul (hN.comp hv))).add (continuous_conormalTerm ν hν a)

end ExtendibilityPaper.Geometry.CappedDisk

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CappedDisk.physicalMap,
      ``ExtendibilityPaper.Geometry.CappedDisk.continuous_conormalTerm,
      ``ExtendibilityPaper.Geometry.CappedDisk.continuous_physicalMap] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
