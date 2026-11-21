import ExtendibilityPaper.SectionNine.ReversePhysicalCutSheet

/-! Transfer the cap marginal preserved by relative gluing to the fixed
annular collar on its actual physical site labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Metric Topology
namespace ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift
open ImmersedConstraints FiniteEmbeddedWitness
universe u v p q
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type p} [TopologicalSpace P] [CompactSpace P]
variable {T : Type q} [TopologicalSpace T] [CompactSpace T]
variable {s : Source H P} {t : Source H T} {W : Set P}
variable (j : SheetLift s t W) (hw : InjOn s.map W)

/-- A reference pulled back from the purification window to the cap and
then to a marked part of the annulus equals direct physical restriction. -/
theorem channel_toSource {C : Set T} (hc : range j.lift⊆C) (hi : InjOn t.map C)
    {D : Set E} (hD : Bornology.IsBounded D) (hCD : t.map '' C⊆D)
    (Z : Operator (H.RegionBasis D hD)) :
    (j.channel hw hc).toLinearMap ((toSource t hi hD hCD).toLinearMap Z)=
      (toSource s hw hD (j.image_subset.trans ((image_mono hc).trans hCD))).toLinearMap Z := by
  change (toSource s hw _ j.image_subset).toLinearMap
    ((toPhysical t (j.injOn_image hw) _).toLinearMap
      ((t.restriction hc).toLinearMap ((toSource t hi hD hCD).toLinearMap Z)))=_
  rw [restriction_toSource_operator,toPhysical_toSource_operator,
    FiniteEmbeddedReferenceWindow.toSource_restrict_operator]

/-- Gluing protects the entire cap. Any smaller marked part of the
annulus that lies on that cap consequently retains its full joint
spectator/reference marginal, in the annulus's own occurrence coordinates. -/
theorem protected_subset {V : Set P} (hv : V⊆W) {X C : Set T} (hCX : C⊆X)
    (hy : range j.lift⊆X) (hc : range (j.restrict hv).lift⊆C) (hi : InjOn t.map C)
    {D : Set E} (hD : Bornology.IsBounded D) (hCD : t.map '' C⊆D)
    (A : Type*) [Fintype A] [DecidableEq A] (ψ : QState (A × H.RegionBasis D hD))
    (γ : QState (A × t.RegionBasis X))
    (hγ : ((t.restriction hCX).ancilla A).mapState γ=((toSource t hi hD hCD).ancilla A).mapState ψ) :
    ((s.restriction hv).ancilla A).mapState (((j.channel hw hy).ancilla A).mapState γ)=
    ((toSource s (hw.mono hv) hD ((j.restrict hv).image_subset.trans
      ((image_mono hc).trans hCD))).ancilla A).mapState ψ := by
  let k := j.restrict hv
  have htrans : ((s.restriction hv).ancilla A).mapState (((j.channel hw hy).ancilla A).mapState γ)=
      ((k.channel (hw.mono hv) hc).ancilla A).mapState (((t.restriction hCX).ancilla A).mapState γ) := by
    apply QState.ext
    ext ⟨a,x⟩ ⟨b,y⟩
    exact congrFun (congrFun (j.restriction_channel hw hv hCX hy hc (Matrix.bipartiteBlock γ.val a b)) x) y
  rw [htrans,hγ]
  apply QState.ext
  ext ⟨a,x⟩ ⟨b,y⟩
  exact congrFun (congrFun (k.channel_toSource (hw.mono hv) hc hi hD hCD
    (Matrix.bipartiteBlock ψ.val a b)) x) y

end ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.SheetLift.protected_subset do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
