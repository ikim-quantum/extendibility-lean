import ExtendibilityPaper.Quantum.FiniteEmbeddedWitness
import ExtendibilityPaper.Quantum.TensorProductExtendible

/-! Completing a channel between annuli to an endochannel on their host.
The auxiliary state fills precisely the physical sites outside the target image. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.SectionEleven
open Matrix FiniteSystem ImmersedConstraints FiniteEmbeddedWitness Set

universe u v w
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable (s : Source H P) {V : Set P} (hi : InjOn s.map V)
variable {Z : Set E} (hZ : Bornology.IsBounded Z) (hVZ : s.map '' V ⊆ Z)

abbrev HoleBasis := Basis H.siteBasis
  (H.regionSites Z hZ \ H.regionSites (s.map '' V) (hZ.subset hVZ))

/-- Write the target annulus in physical coordinates and attach the chosen
density on its complementary sites inside the host. -/
def refill (η : QState (HoleBasis s hZ hVZ)) :
    QChannel (s.RegionBasis V) (H.RegionBasis Z hZ) :=
  (QChannel.reindex (split (H := H.siteBasis)
    (H.regionSites_mono (hZ.subset hVZ) hZ hVZ)).symm).comp
    ((TensorExtendible.appendChannel _ η).comp (toPhysical s hi (hZ.subset hVZ)))

theorem read_refill (η : QState (HoleBasis s hZ hVZ)) (T : Operator (s.RegionBasis V)) :
    (toSource s hi hZ hVZ).toLinearMap ((refill s hi hZ hVZ η).toLinearMap T) = T := by
  let e := split (H := H.siteBasis) (H.regionSites_mono (hZ.subset hVZ) hZ hVZ)
  change (fromPhysical s hi (hZ.subset hVZ)).toLinearMap
    (partialTraceRight ((QChannel.reindex e).toLinearMap
      ((QChannel.reindex e.symm).toLinearMap
        ((TensorExtendible.appendChannel _ η).toLinearMap
          ((toPhysical s hi (hZ.subset hVZ)).toLinearMap T))))) = T
  rw [reindex_inverse_apply, TensorExtendible.appendChannel_apply,
    TensorExtendible.partialTraceRight_kronecker', η.trace_one, one_smul]
  exact reindex_inverse_apply (basisEquiv s hi (hZ.subset hVZ)).symm T

theorem read_refill_ancilla (η : QState (HoleBasis s hZ hVZ))
    {A : Type*} [Fintype A] [DecidableEq A] (ω : QState (A × s.RegionBasis V)) :
    ((toSource s hi hZ hVZ).ancilla A).mapState
      (((refill s hi hZ hVZ η).ancilla A).mapState ω) = ω := by
  apply QState.ext
  ext ⟨a,i⟩ ⟨b,j⟩
  exact congrFun (congrFun (read_refill s hi hZ hVZ η (bipartiteBlock ω.val a b)) i) j

end ExtendibilityPaper.SectionEleven
