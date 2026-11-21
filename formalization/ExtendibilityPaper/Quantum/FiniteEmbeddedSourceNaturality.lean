import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-!
# Finite physical references commute with source inclusions

Only the selected image region is physically injective. Restricting a finite
physical reference to that image and pulling back its occurrence coordinates
is exactly the direct finite reference on the subsource. This holds on every
operator, with arbitrary spectator correlations, without a consistency premise.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
namespace ExtendibilityPaper.FiniteEmbeddedSourceNaturality
open ImmersedConstraints FiniteSystem
universe u v w z uA

private def siteCast {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W) :
    H.regionSites V hV ≃ H.regionSites W hW where
  toFun i := ⟨i.val,(H.mem_regionSites W hW _).mpr
    (h ▸ (H.mem_regionSites V hV _).mp i.property)⟩
  invFun i := ⟨i.val,(H.mem_regionSites V hV _).mpr
    (h.symm ▸ (H.mem_regionSites W hW _).mp i.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def basisCast {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W) :
    H.RegionBasis V hV ≃ H.RegionBasis W hW :=
  Equiv.piCongrLeft' (fun i : H.regionSites V hV => H.siteBasis i.val) (siteCast H hV hW h)

private theorem basisCast_symm_apply {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (h : V=W)
    (ψ : H.RegionBasis W hW) (i : H.regionSites V hV) :
    (basisCast H hV hW h).symm ψ i = ψ (siteCast H hV hW h i) := by
  subst W
  rfl

private theorem basisCast_restriction {E : Type*} [MetricSpace E] [ProperSpace E]
    (H : AmbientSpinSystem E) {V W U : Set E}
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W) (hU : Bornology.IsBounded U)
    (h : V=W) (hVU : V⊆U) (hWU : W⊆U) (X : Operator (H.RegionBasis U hU)) :
    (QChannel.reindex (basisCast H hV hW h)).toLinearMap
      ((H.restriction hV hU hVU).toLinearMap X) =
        (H.restriction hW hU hWU).toLinearMap X := by
  subst W
  ext x y
  rfl

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type z} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q}
variable (e : SourceEmbedding s t) (V : Set P)

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
/-- The physical image of the source region is unchanged by inclusion. -/
theorem physical_image : t.map '' (e.map '' V) = s.map '' V := by
  rw [image_image]
  congr 1
  funext x
  exact e.physical x

variable (hImage : InjOn t.map (e.map '' V))

include hImage in
omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
/-- Physical injectivity is needed only on the selected image region. -/
theorem source_injOn : InjOn s.map V := by
  intro x hx y hy hxy
  apply e.injective
  exact hImage (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    ((e.physical x).trans (hxy.trans (e.physical y).symm))

variable {U : Set E} (hU : Bornology.IsBounded U)
variable (hImageU : t.map '' (e.map '' V) ⊆ U)

include hImageU in
omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
theorem source_image_subset : s.map '' V ⊆ U := by
  rw [← physical_image e V]
  exact hImageU

private theorem coordinates_eq
    (hbT : Bornology.IsBounded (t.map '' (e.map '' V)))
    (hbS : Bornology.IsBounded (s.map '' V)) :
    (e.basisEquiv V).symm.trans
        (FiniteEmbeddedWitness.basisEquiv s (source_injOn e V hImage) hbS) =
      (FiniteEmbeddedWitness.basisEquiv t hImage hbT).trans
        (basisCast H hbT hbS (physical_image e V)) := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext i
  obtain ⟨j,rfl⟩ := (e.occurrenceEquiv V).surjective i
  change e.basisEquiv V
    ((FiniteEmbeddedWitness.basisEquiv s (source_injOn e V hImage) hbS).symm ψ)
      (e.occurrenceEquiv V j) =
    (FiniteEmbeddedWitness.basisEquiv t hImage hbT).symm
      ((basisCast H hbT hbS (physical_image e V)).symm ψ) (e.occurrenceEquiv V j)
  rw [e.basisEquiv_apply_occurrenceEquiv,FiniteEmbeddedWitness.basisEquiv_symm_apply,
    FiniteEmbeddedWitness.basisEquiv_symm_apply,basisCast_symm_apply]
  rfl

private theorem toPhysical_fromTarget
    (hbT : Bornology.IsBounded (t.map '' (e.map '' V)))
    (hbS : Bornology.IsBounded (s.map '' V))
    (X : Operator (t.RegionBasis (e.map '' V))) :
    (FiniteEmbeddedWitness.toPhysical s (source_injOn e V hImage) hbS).toLinearMap
      ((e.fromTarget V).toLinearMap X) =
      (QChannel.reindex (basisCast H hbT hbS (physical_image e V))).toLinearMap
        ((FiniteEmbeddedWitness.toPhysical t hImage hbT).toLinearMap X) := by
  change (QChannel.reindex ((e.basisEquiv V).symm.trans
    (FiniteEmbeddedWitness.basisEquiv s (source_injOn e V hImage) hbS))).toLinearMap X =
    (QChannel.reindex ((FiniteEmbeddedWitness.basisEquiv t hImage hbT).trans
      (basisCast H hbT hbS (physical_image e V)))).toLinearMap X
  rw [coordinates_eq e V hImage hbT hbS]

/-- The finite physical reference commutes with the actual source pullback
on every operator, without requiring injectivity outside the selected region. -/
theorem fromTarget_toSource (X : Operator (H.RegionBasis U hU)) :
    (e.fromTarget V).toLinearMap
      ((FiniteEmbeddedWitness.toSource t hImage hU hImageU).toLinearMap X) =
    (FiniteEmbeddedWitness.toSource s (source_injOn e V hImage) hU
      (source_image_subset e V hImageU)).toLinearMap X := by
  apply reindex_injective (FiniteEmbeddedWitness.basisEquiv s (source_injOn e V hImage)
    (hU.subset (source_image_subset e V hImageU)))
  change (FiniteEmbeddedWitness.toPhysical s (source_injOn e V hImage) _).toLinearMap
    ((e.fromTarget V).toLinearMap
      ((FiniteEmbeddedWitness.toSource t hImage hU hImageU).toLinearMap X)) =
    (FiniteEmbeddedWitness.toPhysical s (source_injOn e V hImage) _).toLinearMap
      ((FiniteEmbeddedWitness.toSource s (source_injOn e V hImage) hU
        (source_image_subset e V hImageU)).toLinearMap X)
  rw [toPhysical_fromTarget e V hImage (hU.subset hImageU),
    FiniteEmbeddedWitness.toPhysical_toSource_operator,
    FiniteEmbeddedWitness.toPhysical_toSource_operator]
  exact basisCast_restriction H (hU.subset hImageU)
    (hU.subset (source_image_subset e V hImageU)) hU (physical_image e V)
    hImageU (source_image_subset e V hImageU) X

/-- The same exact naturality holds for arbitrary spectator blocks. -/
theorem fromTarget_toSource_ancilla
    (A : Type uA) [Fintype A] [DecidableEq A] (X : Operator (A × H.RegionBasis U hU)) :
    ((e.fromTarget V).ancilla A).toLinearMap
      (((FiniteEmbeddedWitness.toSource t hImage hU hImageU).ancilla A).toLinearMap X) =
    ((FiniteEmbeddedWitness.toSource s (source_injOn e V hImage) hU
      (source_image_subset e V hImageU)).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun (fromTarget_toSource e V hImage hU hImageU
    (Matrix.bipartiteBlock X i j)) x) y

theorem fromTarget_toSource_ancilla_state
    (A : Type uA) [Fintype A] [DecidableEq A] (ρ : QState (A × H.RegionBasis U hU)) :
    ((e.fromTarget V).ancilla A).mapState
      (((FiniteEmbeddedWitness.toSource t hImage hU hImageU).ancilla A).mapState ρ) =
    ((FiniteEmbeddedWitness.toSource s (source_injOn e V hImage) hU
      (source_image_subset e V hImageU)).ancilla A).mapState ρ := by
  apply QState.ext
  exact fromTarget_toSource_ancilla e V hImage hU hImageU A ρ.val

end ExtendibilityPaper.FiniteEmbeddedSourceNaturality

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.physical_image,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.source_injOn,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.source_image_subset,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla,
      ``ExtendibilityPaper.FiniteEmbeddedSourceNaturality.fromTarget_toSource_ancilla_state] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
