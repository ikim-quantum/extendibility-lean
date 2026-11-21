import ExtendibilityPaper.SectionNine.ReversePhysicalMergingReadouts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem FiniteLocalAxioms
variable {E : Type*} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem E)
private theorem window_reference {U D : Set E} (hU : Bornology.IsBounded U) (hD : Bornology.IsBounded D)
    (hDU : D⊆U) (σ : H.RegionState U hU) (p : Configuration H.Site) (hp : p.support⊆H.regionSites D hD) :
    p.reference H.siteBasis hp ((H.restriction hD hU hDU).mapState σ)=
      p.reference H.siteBasis (hp.trans (H.regionSites_mono hD hU hDU)) σ := by
  simpa only [AmbientSpinSystem.restriction,FiniteSystem.restrictState,Configuration.reference] using
    FiniteSystem.restrictState_trans (H:=H.siteBasis) (s:=H.regionSites U hU) (t:=H.regionSites D hD)
      (u:=p.support) (H.regionSites_mono hD hU hDU) hp σ

theorem reverse_extendible_from_window {U D : Set E} (hU : Bornology.IsBounded U) (hD : Bornology.IsBounded D)
    (hDU : D⊆U) (σ : H.RegionState U hU) (p : Configuration H.Site) (hp : p.support⊆H.regionSites D hD)
    (h : ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState
      (p.reference H.siteBasis hp ((H.restriction hD hU hDU).mapState σ)))) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState
      (p.reference H.siteBasis (hp.trans (H.regionSites_mono hD hU hDU)) σ)) := by
  exact (congrArg (fun st => ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState st))
    (window_reference H hU hD hDU σ p hp)).mp h
end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_from_window do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
