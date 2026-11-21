import ExtendibilityPaper.SectionNine.MergingSmallRatioChannel
import ExtendibilityPaper.SectionNine.ReversePhysicalCapReference

/-! # Theorem 9.16 from the literal output of the attachment

`AdmitsBridgeAttachment` (Theorem 9.15 on the geometric half-collars)
returns, for a state `ρ` of the spectator and the witness region of the
host, a state `τ` of the glued source which

* lies in the information convex set with the spectator,
* restricts on the host core to `leftVisibleWith Z ρ`,
* equals `Φ ⊗ id` applied to `leftVisibleWith Z ρ` in the four blocks,

where `Φ` is fixed before `Z` and `ρ`. `merging_identities_of_gluing_output`
takes these three properties verbatim, for `ρ` the pullback of a pure state
`ψ` of the spectator and a physical region `Dreg` containing the embedded
host witness region. The left visible state is then the pullback of `ψ`
(`cap_visible_with_reference`), which is the form of the attachment used by
`merges_of_attachment_sheets`.

The two sheet statements are taken as implications from the first two
properties of `τ`. They are the conclusions of the uniqueness theorems of
Sections 6 and 7 on the two sheets: `ball_sheet` for `B ∪ C` once the traced
state is in the information convex set, and
`glued_annulus_sheet_of_marked` for the exterior annulus. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open SectionEight SectionEight.BoundaryQuantum
open Set Topology ImmersedConstraints MarkovTensor FiniteSystem FiniteEmbeddedWitness Matrix
open LocalPurifiabilityEntropy

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r : ℝ}
  (g : Placement sL sR s VL WL VR WR V W r)
local notation "CL" => (g.eL.map '' VL)
local notation "CR" => (g.eR.map '' VR)
local notation "A₀" => s.regionSites (CL \ g.B)
local notation "D₀" => s.regionSites (CR \ g.C)
local notation "Bₛ" => s.regionSites g.B
local notation "Cₛ" => s.regionSites g.C
local notation "Loc" => (s.localBasis)
variable (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))

/-- The host core of the glued source is embedded in the physical region as
soon as the witness region of the host is. -/
theorem host_core_injOn (hW : InjOn sL.map WL) : InjOn s.map CL := by
  have hVW : VL ⊆ WL := g.deepL.trans g.intoL
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg g.eL.map
    (hW (hVW hx) (hVW hy) ((g.eL.physical _).symm.trans (he.trans (g.eL.physical _))))

theorem host_core_subset {Dreg : Set E} (hWD : sL.map '' WL ⊆ Dreg) : s.map '' CL ⊆ Dreg := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [g.eL.physical]
  exact hWD (mem_image_of_mem _ (g.deepL.trans g.intoL hx))

/-- **Theorem 9.16 from the output of the attachment and two sheets.** The
channel is chosen before the purification `ψ'` and its purifying system. -/
theorem merging_identities_of_gluing_output
    {Dreg : Set E} (hD : Bornology.IsBounded Dreg)
    (hW : InjOn sL.map WL) (hWD : sL.map '' WL ⊆ Dreg)
    {U : Set E} {R : ℝ} (data : BallDataOn H U R) (hrR : r ≤ R)
    {B C D E : Finset H.Site}
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ H.regionSites Dreg hD)
    (Z : Type*) [Fintype Z] [DecidableEq Z] (ψ : QState (Z × H.RegionBasis Dreg hD))
    (pure : IsPure ψ)
    -- the output of the attachment for the pullback of `ψ` to the host
    (Φ : QChannel (Basis Loc Bₛ) (Basis Loc Bₛ × Basis Loc Cₛ × Basis Loc D₀))
    (output : ∃ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) ∧
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ) ∧
      relabel (g.visibleCoordinatesWith noSeam Z) τ =
        (Φ.ancilla (Z × Basis Loc A₀)).mapState (relabel (g.leftCoordinatesWith Z)
          (g.leftVisibleWith Z (((toSource sL hW hD hWD).ancilla Z).mapState ψ))))
    -- the seam half lies in `BE`; the old sites kept by some readout are `L₀` and the exterior
    {L₀ : Finset H.Site}
    (seam : (Bₛ).image (siteOf s) ⊆ B ∪ E) (hL₀ : L₀ ⊆ B ∪ E)
    (old : L₀ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))) ⊆ (A₀).image (siteOf s))
    -- the ball sheet
    {MX : Set X} (hMXV : MX ⊆ V) (hMX : InjOn s.map MX) (hMXD : s.map '' MX ⊆ Dreg)
    (oldX : (sheetOld g MX).image (siteOf s) ⊆ L₀)
    (insideX : (s.regionSites MX).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (coverX : B ∪ C ⊆ (s.regionSites MX).image (siteOf s))
    (coreX : Disjoint C ((sheetOld g MX).image (siteOf s)))
    (ballSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      (s.restriction hMXV).mapState ((QChannel.traceLeft Z _).mapState τ) =
        (toSource s hMX hD hMXD).mapState ((QChannel.traceLeft Z _).mapState ψ))
    -- the annulus sheet
    {MZ : Set X} (hMZV : MZ ⊆ V) (hMZ : InjOn s.map MZ) (hMZD : s.map '' MZ ⊆ Dreg)
    {LZ : Finset H.Site}
    (oldZ : (sheetOld g MZ).image (siteOf s) =
      LZ ∪ (H.regionSites Dreg hD \ (B ∪ (C ∪ (D ∪ E)))))
    (hLZ : LZ ⊆ L₀)
    (insideZ : (sheetOccurrences g MZ).image (siteOf s) ⊆ B ∪ (C ∪ (D ∪ E)))
    (annulusSheet : ∀ τ : QState (Z × s.RegionBasis V),
      τ ∈ (constraints s data W r hrR).informationConvexWithAncilla Z
        (s.regionSites_mono g.visible_subset_witness) →
      ((s.restriction g.leftCore_subset).ancilla Z).mapState τ =
        ((toSource s (host_core_injOn g hW) hD (host_core_subset g hWD)).ancilla Z).mapState ψ →
      ((s.restriction hMZV).ancilla Z).mapState τ =
        ((toSource s hMZ hD hMZD).ancilla Z).mapState ψ)
    (shared : ∀ k ∈ s.regionSites MX, siteOf s k ∈ B → k ∈ s.regionSites MZ) :
    ∃ T : QChannel (Basis H.siteBasis B × Basis H.siteBasis E)
        (Basis H.siteBasis B × Basis H.siteBasis C),
      ∀ (A : Type) [Fintype A] [DecidableEq A]
        (ψ' : QState (A × Basis H.siteBasis B × Basis H.siteBasis C × Basis H.siteBasis D ×
          Basis H.siteBasis E)),
        IsPure ψ' →
        partialTraceLeft ψ'.val = (hostReference H.siteBasis Z hB hC hDE hUY ψ).val →
        ((QChannel.traceRight _ _).ancilla A).mapState
            ((T.ancilla A).mapState ((readBE.ancilla A).mapState ψ')) =
          ((QChannel.traceRight _ _).ancilla A).mapState ((readBC.ancilla A).mapState ψ') ∧
        T.mapState (readBE.mapState (hostReference H.siteBasis Z hB hC hDE hUY ψ)) =
          readBC.mapState (hostReference H.siteBasis Z hB hC hDE hUY ψ) := by
  obtain ⟨τ,member,protect,formula⟩ := output
  obtain ⟨hC',hCD',visible⟩ := ReversePhysical.cap_visible_with_reference g hD hW hWD Z ψ
  rw [visible] at protect formula
  exact merging_identities_of_attachment_sheets g noSeam (host_core_injOn g hW) hD
    (host_core_subset g hWD) hB hC hDE hUY Z ψ pure Φ τ formula seam hL₀ old hMXV hMX hMXD oldX
    insideX coverX coreX (ballSheet τ member) hMZV hMZ hMZD oldZ hLZ insideZ
    (annulusSheet τ member protect) shared

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.host_core_injOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.host_core_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_identities_of_gluing_output] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.merging_identities_of_gluing_output
