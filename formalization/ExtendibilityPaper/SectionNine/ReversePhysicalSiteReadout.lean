import ExtendibilityPaper.SectionNine.ReversePhysicalCapCoordinates
import ExtendibilityPaper.SectionNine.ReversePhysicalCutFactors

/-! The singly capped channel in old bridge coordinates reproduces an
ordinary restriction of the finite physical purification. Both sides
are expressed in the site's own Hilbert-space labels. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem MarkovTensor Matrix ImmersedConstraints Set SectionEight SectionEight.BoundaryQuantum
variable {E L B X O : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace L] [CompactSpace L] [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace O] [CompactSpace O]
  {ls : Source H L} {bs : Source H B} {xs : Source H X} {os : Source H O}
  {VL WL : Set L} {VB WB : Set B} {V W : Set X} {r : ℝ}
  (g : Placement ls bs xs VL WL VB WB V W r) (e : SourceEmbedding bs os) (K : Set B)

local notation "M" => (cutActive g K)
local notation "ret" => (g.eR.map '' K)
local notation "oldK" => (os.regionSites (e.map '' K))
local notation "oldA" => (os.regionSites (e.map '' M))
local notation "rest" => (xs.RegionBasis (ret \ g.C))

theorem MarkedEndOutput.physical_cap_readout (hK : K⊆VB) (hC : g.C⊆ret)
    (free : Disjoint (xs.regionSites (g.eL.map '' VL)) (xs.regionSites (g.eR.map '' VB)))
    {OW : Set O} (hbW : e.map '' WB⊆OW) (η : os.RegionState OW)
    {D : Set E} (hD : Bornology.IsBounded D) (P : Type*) [Fintype P] [DecidableEq P]
    (ψ : QState (P × H.RegionBasis D hD)) (hW : InjOn ls.map WL) (hWD : ls.map '' WL⊆D)
    (Φ : QChannel (xs.RegionBasis g.B) (xs.RegionBasis g.B × xs.RegionBasis g.C))
    (outcome : MarkedEndOutput g free (g.eL.map '' VL ∪ ret) hD P ψ hW hWD
      ((e.pullback hbW).mapState η) Φ) :
    let hA : oldA⊆oldK := os.regionSites_mono (image_mono (inter_subset_left (t:=g.eR.map ⁻¹' g.C)))
    let hOW := (image_mono (hK.trans (g.deepR.trans g.intoR))).trans hbW
    let V₀ := g.eL.map '' VL ∪ ret
    let cap := ((FiniteEmbeddedWitness.toSource ls hW hD hWD).ancilla P).mapState ψ
    let attach := fromVisibleLeft Φ (relabel (g.leftCoordinatesWith P) (g.leftVisibleWith P cap))
    ∃ (active : Basis os.localBasis oldA ≃ xs.RegionBasis g.C)
      (pass : Basis os.localBasis (oldK \ oldA) ≃ rest)
      (hi : InjOn xs.map V₀) (hd : xs.map '' V₀⊆D),
      relabel (Equiv.prodCongr (Equiv.refl _) pass)
        ((amplifyLeft (attach.comp (QChannel.reindex active))).mapState
          (relabel (seamSplit os.localBasis oldK oldA hA) ((os.restriction hOW).mapState η))) =
      relabel (capPhysicalCoordinates xs hi (retained_parts g free hC (image_mono hK)) P (hD.subset hd))
        (((H.restriction (hD.subset hd) hD hd).ancilla P).mapState ψ) := by
  obtain ⟨active,pass,hi,hd,hout⟩ := MarkedEndOutput.old_seam_readout g e K hK hC free hbW η hD P ψ hW hWD Φ outcome
  exact ⟨active,pass,hi,hd,hout.trans (capPhysicalReadout xs hi _ P hD hd ψ)⟩

section Literal
variable {Ω : Type*} [DecidableEq Ω] (G : Ω → Type*) [∀i,Fintype (G i)] [∀i,DecidableEq (G i)]
variable {Z T P : Type*} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T] [Fintype P] [DecidableEq P]

/-- Two ordinary partial traces given by different physical-site
presentations are identified by equality of sites and a basis permutation. -/
theorem physical_cap_matches_sites {I J V : Finset Ω} (sites : I=J) (hlt : I⊆V) (hrt : J⊆V)
    (ρ : QState (P×Basis G V)) (τ : QState T) (left : T≃Z)
    (observed : P×Basis G I≃Z) (label : P×Basis G J≃T)
    (coordinates : ((Equiv.prodCongr (Equiv.refl P) (basisCast sites)).trans label).trans left=observed)
    (cap : relabel left τ=relabel observed (((restriction hlt).ancilla P).mapState ρ)) :
    τ=relabel label (((restriction hrt).ancilla P).mapState ρ) := by
  subst J
  apply relabel_injective left
  rw [cap,←coordinates]
  rfl
end Literal
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.MarkedEndOutput.physical_cap_readout,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.physical_cap_matches_sites] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
