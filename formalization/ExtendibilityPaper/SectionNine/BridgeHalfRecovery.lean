import ExtendibilityPaper.SectionEight.ShellGluedContext
import ExtendibilityPaper.SectionEight.GluedExtensionShellTransport
import ExtendibilityPaper.Quantum.TameSelectedTrivialAncilla

/-! A consistent state on either full parent determines its two-sided
seam marginal by the same recovery on the bridge-facing half. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open Set Topology ImmersedConstraints SectionEight
namespace BridgeAttachment
variable {E P : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [CompactSpace P] {s : Source H P} {U : Set E} {R r : ℝ}

theorem remove_trivial_ancilla (data : BallDataOn H U R) (hr : r ≤ R)
    {T I O : Set P} (hi : I ⊆ T) (ho : O ⊆ T) (Φ : QChannel (s.RegionBasis I) (s.RegionBasis O))
    (rec : Realizes ((constraints s data T r hr).witnessStatesWithAncilla PUnit.{1})
      ((s.restriction hi).ancilla PUnit.{1}) ((s.restriction ho).ancilla PUnit.{1}) (Φ.ancilla PUnit.{1}))
    (ρ : s.RegionState T) (hρ : IsConsistentOn s data T r hr ρ) :
    Φ.mapState ((s.restriction hi).mapState ρ) = (s.restriction ho).mapState ρ := by
  let θ := (QChannel.addTrivialAncilla _).mapState ρ
  have hθ : θ ∈ (constraints s data T r hr).witnessStatesWithAncilla PUnit.{1} := by
    change IsConsistentOn s data T r hr ((QChannel.traceLeft PUnit.{1} _).mapState θ)
    simpa only [θ,QChannel.traceLeft_addTrivialAncilla_state] using hρ
  have hh := congrArg (QChannel.traceLeft PUnit.{1} _).mapState (rec θ hθ)
  simpa only [θ,QChannel.ancilla_addTrivialAncilla_state,QChannel.traceLeft_addTrivialAncilla_state] using hh

/-- Two full witnesses share the collar circuit. Restricting their full
hosts before or after the circuit gives the same double-collar readout. -/
theorem agree_from_half (data : BallDataOn H U R) (hr : r ≤ R)
    {F G T I O L M : Set P} (hi : I ⊆ T) (ho : O ⊆ T) (tf : T ⊆ F) (tg : T ⊆ G)
    (hL : L ⊆ F) (hM : M ⊆ G) (hm : L ∩ M ⊆ O)
    (Φ : QChannel (s.RegionBasis I) (s.RegionBasis O))
    (rec : Realizes ((constraints s data T r hr).witnessStatesWithAncilla PUnit.{1})
      ((s.restriction hi).ancilla PUnit.{1}) ((s.restriction ho).ancilla PUnit.{1}) (Φ.ancilla PUnit.{1}))
    (ρ : s.RegionState F) (σ : s.RegionState G)
    (hρ : IsConsistentOn s data F r hr ρ) (hσ : IsConsistentOn s data G r hr σ)
    (half : (s.restriction (hi.trans tf)).mapState ρ = (s.restriction (hi.trans tg)).mapState σ) :
    s.SeamAgree L M ((s.restriction hL).mapState ρ) ((s.restriction hM).mapState σ) := by
  have ha := remove_trivial_ancilla data hr hi ho Φ rec _ (hρ.restrict s data tf)
  have hb := remove_trivial_ancilla data hr hi ho Φ rec _ (hσ.restrict s data tg)
  simp only [s.restriction_trans] at ha hb
  have he := (ha.symm.trans (congrArg Φ.mapState half)).trans hb
  have h := congrArg (s.restriction hm).mapState he
  unfold Source.SeamAgree
  simpa only [s.restriction_trans] using h

end BridgeAttachment
end ExtendibilityPaper.SectionNine
