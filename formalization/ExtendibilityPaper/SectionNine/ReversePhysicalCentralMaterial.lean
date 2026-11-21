import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality
import ExtendibilityPaper.Quantum.GluedSource

/-! Restricting to the common central material on either side of a marked
cut gives exactly the same physical channel on arbitrary operators. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open FiniteSystem ImmersedConstraints Matrix Set
variable {E M O X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace M] [CompactSpace M] [TopologicalSpace O] [CompactSpace O]
  [TopologicalSpace X] [CompactSpace X]
  {ms : Source H M} {os : Source H O} {xs : Source H X}
  (old : SourceEmbedding ms os) (host : SourceEmbedding ms xs)
  {Z K : Set M} (hZK : Z⊆K) (hi : InjOn ms.map Z) (hb : Bornology.IsBounded (ms.map '' Z))

def centralMaterialBasis : os.RegionBasis (old.map '' Z) ≃ H.RegionBasis (ms.map '' Z) hb :=
  (old.basisEquiv Z).symm.trans (FiniteEmbeddedWitness.basisEquiv ms hi hb)

/-- The coordinate map of central material is the direct physical-site
identification on the old/host sheet, with the same ambient spin at each label. -/
theorem centralMaterialBasis_eq (ht : InjOn os.map (old.map '' Z))
    (hb' : Bornology.IsBounded (os.map '' (old.map '' Z))) :
    let eq : H.regionSites (os.map '' (old.map '' Z)) hb'=H.regionSites (ms.map '' Z) hb := by
      ext i
      simp only [AmbientSpinSystem.mem_regionSites,FiniteEmbeddedSourceNaturality.physical_image]
    centralMaterialBasis old hi hb =
      (FiniteEmbeddedWitness.basisEquiv os ht hb').trans (basisCast eq) := by
  dsimp only
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro ψ
  funext j
  obtain ⟨i,rfl⟩ := (old.occurrenceEquiv Z).surjective j
  change old.basisEquiv Z ((FiniteEmbeddedWitness.basisEquiv ms hi hb).symm ψ) (old.occurrenceEquiv Z i) =
    (FiniteEmbeddedWitness.basisEquiv os ht hb').symm ((basisCast _).symm ψ) (old.occurrenceEquiv Z i)
  rw [old.basisEquiv_apply_occurrenceEquiv,FiniteEmbeddedWitness.basisEquiv_symm_apply,
    FiniteEmbeddedWitness.basisEquiv_symm_apply]
  rfl

/-- Arbitrary operators on the old retained sheet, including off-diagonal
ones, induce the same physical common-site operator after placement in the host. -/
theorem centralMaterial_restriction (T : Operator (os.RegionBasis (old.map '' K))) :
    (QChannel.reindex (centralMaterialBasis host hi hb)).toLinearMap
      ((xs.restriction (image_mono hZK)).toLinearMap
        ((host.toTarget K).toLinearMap ((old.fromTarget K).toLinearMap T))) =
    (QChannel.reindex (centralMaterialBasis old hi hb)).toLinearMap
      ((os.restriction (image_mono hZK)).toLinearMap T) := by
  rw [host.restriction_toTarget hZK,old.restriction_fromTarget hZK]
  let u := (os.restriction (image_mono hZK)).toLinearMap T
  let v := (old.fromTarget Z).toLinearMap u
  have cancel := host.fromTarget_toTarget Z v
  exact congrArg (FiniteEmbeddedWitness.toPhysical ms hi hb).toLinearMap cancel

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for d in #[``ExtendibilityPaper.SectionNine.ReversePhysical.centralMaterialBasis_eq,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.centralMaterial_restriction] do
  for ax in ← Lean.collectAxioms d do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
