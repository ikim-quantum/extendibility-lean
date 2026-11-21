import ExtendibilityPaper.Geometry.RoundAnnulusSelectedRegions
import ExtendibilityPaper.Geometry.TameSelectedPhysicalReconstruction
import ExtendibilityPaper.Geometry.BoundedStripIteration
import ExtendibilityPaper.MainAnnulusScales

/-! # Actual reconstruction across the full terminal round annulus

The five-reference-radius strip circuits are constructed on round annuli
of widths between R and 2R. Their complete physical reference balls remain
in the strict inner witness of the terminal annulus. Finite clipped-width
iteration starts at the full closed R-collar and ends at thickness 2R.
All gates are original standard configurations at the original scales.
-/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus
open WorkingCollar TameGrowth
variable (d : ℕ) [NeZero d]

/-- One actual inward-growing strip, with full reference-ball admission. -/
theorem exists_physical_strip_circuit (center : Ambient d) (L w R : ℝ)
    (hR : 0 < R) (hRw : R ≤ w) (hw : w ≤ 2*R) (hL : 4*R ≤ L)
    {r micro : ℝ} (hr : 0 < r) (hmicro : 0 < micro)
    (hscale : 2048*r ≤ R)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (Ambient d), C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (shell d center L (w-5*r)) (shell d center L w) ∧
      ∀ K ∈ C, ∀ j, HostedStandardGate micro r
        {x | L-w-2*r < dist x center ∧ dist x center ≤ L} (K.gate j) := by
  have hw0 : 0 < w := hR.trans_le hRw
  have hwL : w < L := by linarith
  have hκw : R/4 ≤ w/2 := by linarith
  have hκL : R/4 ≤ L-w := by linarith
  have haκ : 8*r < R/4 := by linarith
  have haL : 8*r < L-w := haκ.trans_le hκL
  let p := point d center L w (R/4) hw0 hwL (by positivity) hκw hκL
  let u := collar d center L w (R/4) hw0 hwL hκw
  obtain ⟨C,hlen,hrun,hgate⟩ := p.curvature.exists_selected_physical_reconstruction
    u hr (by linarith) hmicro hmicroMax (fixedOuter d) (fixedOuter_clopen d)
    (completedPhysicalMap_injective d center L w hw0 hwL (8*r) (by linarith) haL)
  have hin := completedPhysicalMap_image_selectedCut_neg d center L w (R/4) (8*r) (5*r)
    hw0 hwL hκw (by linarith) (by positivity) (by linarith) haκ
  have hout := completedPhysicalMap_image_visibleRegion d center L w (8*r) hw0 hwL
  have hhost := completedPhysicalMap_image_selectedWitnessRegion d center L w (8*r) (2*r)
    hw0 hwL (by positivity) (by linarith) haL
  refine ⟨C,hlen,?_,?_⟩
  · change C.Transforms
      (completedPhysicalMap d center L w hw0 hwL (8*r) ''
        selectedCut u (8*r) (8*r) (fixedOuter d) (-5*r))
      (completedPhysicalMap d center L w hw0 hwL (8*r) '' visibleRegion (boundary d) (8*r)) at hrun
    rw [show -5*r = -(5*r) by ring,hin,hout] at hrun
    exact hrun
  · intro K hK j
    have h := hgate K hK j
    change HostedStandardGate micro r
      (completedPhysicalMap d center L w hw0 hwL (8*r) ''
        selectedWitnessRegion (boundary d) (8*r) (fixedOuter d) (2*r)) (K.gate j) at h
    rwa [hhost] at h

/-- The fixed closed R-collar reconstructs the complete closed 2R annulus.
The entire reference ball of every gate stays in the terminal strict 2r
inner witness. No circuit or step-recovery hypothesis is supplied. -/
theorem exists_standard_terminal_circuit (center : Ambient d) (L R : ℝ)
    (hR : 0 < R) (hL : 4*R ≤ L) {r micro : ℝ}
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R) :
    ∃ C : Circuit (Ambient d),
      C.Transforms (shell d center L R) (shell d center L (2*R)) ∧
      ∀ K ∈ C, ∀ j, HostedStandardGate micro r
        {x | L-2*R-2*r < dist x center ∧ dist x center ≤ L} (K.gate j) := by
  have hmono : Monotone (shell d center L) := by
    intro v w hvw x hx
    exact ⟨by have := hx.1; linarith,hx.2⟩
  apply Circuit.exists_bounded_strip_growth (shell d center L) hmono
    (HostedStandardGate micro r {x | L-2*R-2*r < dist x center ∧ dist x center ≤ L})
    (by linarith : R ≤ 2*R) (by positivity : 0 < 5*r)
    (by have := one_le_packingBound_thirtyTwo d; positivity : 0 < 61440*(packingBound d 32)^2)
  intro w hRw hw
  obtain ⟨C,hlen,hrun,hgate⟩ := exists_physical_strip_circuit d center L w R hR hRw hw hL
    hr hmicro (MainScales.constants_annulus_scale hr hscale)
    (MainScales.constants_annulus_microscopic_bound hsmall)
  refine ⟨C,hlen,hrun,?_⟩
  intro K hK j
  apply (hgate K hK j).mono
  intro x hx
  exact ⟨by have := hx.1; linarith,hx.2⟩

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_physical_strip_circuit,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.exists_standard_terminal_circuit] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
