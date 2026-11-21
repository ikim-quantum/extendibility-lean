import ExtendibilityPaper.Quantum.TameTransportAtlasAncilla
import ExtendibilityPaper.Quantum.TameAnchoredProtectedReadout
import ExtendibilityPaper.Transport.AtlasPullback

/-!
# Protected collar readouts along continuous buffered tame families

The physical atlas and its macro channels are already fixed. Stationarity
on one open source neighborhood gives canonical collar readouts in the
chosen base member's occurrence basis. Actual anchored comparison laws
prove local preservation on the pullback atlas; no readout-preservation
certificate is assumed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameProtectedAtlas

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
open TameStateFamily TameNearbyBidirectional TameQuantumChart Transport
open ProtectedInnerCollarReadout

universe u v w uX uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {X : Type uX} [TopologicalSpace X]

/-- Each family member reads the same closed collar parameters into the
base member's original occurrence basis. No topology on the subset `K`
or compactness of the family is required. -/
def familyReadout (H : AmbientSpinSystem.{0,u} (Ambient d))
    (F : X → BufferedPoint b R (8*r) U) (x₀ : X) (K : Set N)
    {width : ℝ} (hwidth : width < R) {O : Set M} (hO : IsOpen O)
    (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).val.f.map (F x₀).val.f.map O) (x : X) :
    QChannel (OriginalBasis (H := H) (F x).val) (CollarBasis H (F x₀).val K width) :=
  readout H (F x₀).val (F x).val K hwidth
    (physicalAgreement_of_stationary (F x).val (F x₀).val K hwidth hO hKO (hfixed x))

/-- The original atlas pulled back along the family locally preserves the
entire protected joint readout, using its existing physical comparisons. -/
theorem locallyPreservesReadout (data : BallDataOn H U R)
    (hr : 0 < r) {micro : ℝ} (hmicro : 0 < micro)
    (hsmall : micro ≤ MainScales.microscopic d*r)
    (hmain : r ≤ MainScales.macroscopic d*R)
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    (F : X → BufferedPoint b R (8*r) U) (hF : Continuous F)
    (x₀ : X) (K : Set N) {width : ℝ} (hw0 : 0 ≤ width) (hwidth : width < R)
    {O : Set M} (hO : IsOpen O) (hKO : b.inclusion '' K ⊆ O)
    (hfixed : ∀ x, EqOn (F x).val.f.map (F x₀).val.f.map O)
    (A : Type uA) [Fintype A] [DecidableEq A] :
    ((atlasWithAncilla (H := H) (b := b) data hr hmicro hsmall hmain hdata A).pullback F hF).LocallyPreservesReadout
        (fun x ρ => ((familyReadout H F x₀ K hwidth hO hKO hfixed x).ancilla A).mapState ρ.val) := by
  intro x
  let C := chosenChart.{u,v,w,uA} (H := H) (b := b) data hr hmicro hsmall hmain hdata (F x)
  obtain ⟨V,hV,hxV,hVa,hpres⟩ := C.exists_open_protected_readout hmicro hsmall hmain hdata
  let W : Set X := (fun y => (F y).val) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_subtype_val.comp hF)
  have hWdomain : W ⊆
      ((atlasWithAncilla (H := H) (b := b) data hr hmicro hsmall hmain hdata A).pullback F hF).domain
        (F x) := fun _ hy => hVa hy
  refine ⟨F x,W,hW,hxV,hWdomain,?_⟩
  intro y z hy hz ρ
  change ((familyReadout H F x₀ K hwidth hO hKO hfixed z).ancilla A).mapState
    (((C.channel (hVa hy) (hVa hz)).ancilla A).mapState ρ.val) = _
  exact hpres (F x₀).val K O hO hKO (hfixed x) width hw0 hwidth
    (F y) (F z) hy hz (hfixed y) (hfixed z) A ρ.val ρ.property

end ExtendibilityPaper.TameProtectedAtlas

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameProtectedAtlas.familyReadout,
      ``ExtendibilityPaper.TameProtectedAtlas.locallyPreservesReadout] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
