import ExtendibilityPaper.SectionNine.TransportedSeed
import ExtendibilityPaper.SectionNine.BridgeShortening
import ExtendibilityPaper.Quantum.DoubledReadoutRecovery

/-! Cap truncation is a fixed partial trace on terminal source occurrences.
A single retained store supplies the protected and joint tube marginals. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.TransportedSeed
open FiniteSystem DoubledReadoutRecovery MarkovTensor Matrix
variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
variable [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
variable {A Z B C J : Type*}
variable [Fintype A] [DecidableEq A] [Fintype Z] [DecidableEq Z] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
variable (f : Factors H A Z B) {V : Finset Ω} (hV : f.support ⊆ V)

/-- Trace away cap sites and put the outside factor first. -/
def truncate (τ : QState (Basis H V)) : QState ((Z × A) × B) :=
  (QChannel.reindex (f.coordinates.trans ((Equiv.prodComm A Z).prodCongr (Equiv.refl B)))).mapState
    (restrictState hV τ)

/-- The truncated seed has precisely the original tube occurrence marginal. -/
theorem truncate_tube (τ : QState (Basis H V)) :
    (removeOutside Z A B).mapState (truncate f hV τ) = (f.rightReadout hV).mapState τ := by
  apply QState.ext
  ext ⟨a,b⟩ ⟨a',b'⟩
  change _ = (f.rightReadout hV).toLinearMap τ.val (a,b) (a',b')
  rw [f.rightReadout_eq]
  rfl

/-- The same truncated state retains all outside-endpoint correlations. -/
theorem truncate_protected (τ : QState (Basis H V)) :
    (QChannel.traceRight (Z × A) B).mapState (truncate f hV τ) =
      (QChannel.reindex (Equiv.prodComm A Z)).mapState ((f.leftReadout hV).mapState τ) := by
  apply QState.ext
  ext ⟨z,a⟩ ⟨z',a'⟩
  change _ = (f.leftReadout hV).toLinearMap τ.val (a,z) (a',z')
  rw [f.leftReadout_eq]
  rfl

/-- Any protected occurrence subset is recovered verbatim from the seed's
outside-endpoint marginal. -/
def protectedRestriction {T : Finset Ω} (hT : T ⊆ f.leftSites) : QChannel (Z × A) (Basis H T) :=
  (restriction hT).comp (QChannel.reindex ((Equiv.prodComm Z A).trans f.leftCoordinates'.symm))

theorem protectedRestriction_truncate (τ : QState (Basis H V)) {T : Finset Ω} (hT : T ⊆ f.leftSites) :
    (protectedRestriction f hT).mapState ((QChannel.traceRight (Z × A) B).mapState (truncate f hV τ)) =
      restrictState (hT.trans (f.left_subset.trans hV)) τ := by
  rw [truncate_protected,protectedRestriction,QChannel.mapState_comp]
  have he : (QChannel.reindex ((Equiv.prodComm Z A).trans f.leftCoordinates'.symm)).mapState
      ((QChannel.reindex (Equiv.prodComm A Z)).mapState ((f.leftReadout hV).mapState τ)) =
      restrictState (f.left_subset.trans hV) τ := by
    apply QState.ext
    ext x y
    change (restrictState (f.left_subset.trans hV) τ).val
      (f.leftCoordinates'.symm (f.leftCoordinates' x))
      (f.leftCoordinates'.symm (f.leftCoordinates' y)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [he]
  exact restrictState_trans _ _ _


/-- Compute the truncated tube density by first reading a larger occurrence
set. This permits arbitrary end cuts inside a jointly embedded pair of arms. -/
theorem truncate_tube_of_larger (τ : QState (Basis H V)) {T : Finset Ω}
    (hT : f.rightSites ⊆ T) (hTV : T ⊆ V) :
    (removeOutside Z A B).mapState (truncate f hV τ) =
      (QChannel.reindex f.rightCoordinates').mapState (restrictState hT (restrictState hTV τ)) := by
  rw [truncate_tube,restrictState_trans]
  rfl

section Source
open ImmersedConstraints
variable {E : Type*} [MetricSpace E] [ProperSpace E] {S : AmbientSpinSystem E}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
variable (s : Source S P) {U : Set E} {R r : ℝ} (data : BallDataOn S U R)
variable {V W : Set P} (hw : V ⊆ W) (hr : r ≤ R)
variable (f : Factors s.localBasis A Z B) (hV : f.support ⊆ s.regionSites V)

/-- Local consistency supplies every protected ball test after cap truncation.
The protected patch may cross the junction of an annulus with its arm. -/
theorem truncate_protected_branch (τ : s.RegionState V)
    (hτ : τ ∈ informationConvexOn s data V W hw r hr) (q : ReferenceQuery s U V R r)
    (hpatch : s.regionSites q.branch.patch ⊆ f.leftSites) :
    (protectedRestriction f hpatch).mapState
      ((QChannel.traceRight (Z × A) B).mapState (truncate f hV τ)) =
      q.branch.reference data hr q.data_admitted := by
  rw [protectedRestriction_truncate]
  obtain ⟨ξ,hξ,he⟩ := hτ
  exact (he ▸ IsConsistentOn.restrict s data hξ hw) q

end Source
end ExtendibilityPaper.SectionNine.TransportedSeed
