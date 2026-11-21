import ExtendibilityPaper.SectionNine.MixedReverseHost

/-! Reverse geometric monotonicity for a mixed reference on any finite host. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000

namespace ExtendibilityPaper.SectionNine
open Matrix FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.Configuration
open MarkovTensor LocalPurifiabilityEntropy
universe uΩ uH
variable {Ω : Type uΩ} [DecidableEq Ω] {V : Finset Ω}
variable (H : Ω → Type uH) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

namespace PurifiedHost

def lift (p : Configuration Ω) : Configuration (Option Ω) where
  B := sites p.B
  C := sites p.C
  D := sites p.D
  E := sites p.E
  disjoint_BC := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_BC
  disjoint_BD := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_BD
  disjoint_BE := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_BE
  disjoint_CD := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_CD
  disjoint_CE := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_CE
  disjoint_DE := (Finset.disjoint_image (Option.some_injective Ω)).mpr p.disjoint_DE

theorem lift_support (p : Configuration Ω) : (lift p).support = sites p.support := by
  simp only [lift,support,sites,Finset.image_union]

theorem lifted_subset {p : Configuration Ω} (hp : p.support ⊆ V) : (lift p).support ⊆ whole V := by
  rw [lift_support]
  exact (Finset.image_subset_image hp).trans (physical_subset V)

theorem lift_stronger {p q : Configuration Ω} (h : Stronger p q) : Stronger (lift p) (lift q) := by
  constructor
  · simpa only [lift,input,sites,Finset.image_union] using
      (Finset.image_subset_image (f := some) h.input_subset)
  · simpa only [lift,sites,Finset.image_union] using
      (Finset.image_subset_image (f := some) h.discarded_subset)
  · exact Finset.image_subset_image h.interior_subset
  · simpa only [lift_support] using (Finset.image_subset_image (f := some) h.support_subset)

theorem restrictState_equalSites {s t w : Finset Ω} (h : s = t) (hs : s ⊆ w) (ht : t ⊆ w)
    (σ : QState (Basis H w)) :
    relabel (relabelEqualSites H h) (restrictState hs σ) = restrictState ht σ := by
  subst t
  apply QState.ext
  rfl

/-- All four physical factors of a configuration in the pure extension
give exactly the original mixed BCDE reference. -/
theorem physicalBCDE_of_marginal (p : Configuration Ω) (hp : p.support ⊆ V) (σ : QState (Basis H V))
    (ψ : QState (Basis (spin H V) (whole V)))
    (hψ : restrictState (physical_subset V) ψ = relabel (physicalBasis H V V) σ) :
    relabel (factorCoordinates (physicalBasis H V p.B).symm (physicalBasis H V p.C).symm
      (physicalBasis H V p.D).symm (physicalBasis H V p.E).symm)
      (physicalBCDE (spin H V) (lift p) (lifted_subset hp) ψ) = physicalBCDE H p hp σ := by
  let K := relabelEqualSites (spin H V) (lift_support p)
  let f := factorCoordinates (physicalBasis H V p.B).symm (physicalBasis H V p.C).symm
    (physicalBasis H V p.D).symm (physicalBasis H V p.E).symm
  have hm : relabel K ((lift p).reference (spin H V) (lifted_subset hp) ψ) =
      relabel (physicalBasis H V p.support) (p.reference H hp σ) := by
    unfold reference
    rw [show ∀ ζ, relabel K (restrictState (lifted_subset hp) ζ) =
      restrictState ((Finset.image_subset_image hp).trans (physical_subset V)) ζ from
      restrictState_equalSites (spin H V) (lift_support p) _ _]
    rw [← restrictState_trans (physical_subset V) (Finset.image_subset_image hp), hψ]
    exact @restrictState_image_relabel Ω (Option Ω) _ _ (spin H V) _ _ (spinFinite H V)
      (spinDecidable H V) some (Option.some_injective Ω) hp σ
  have he : (supportCoordinates (spin H V) (lift p)).trans f =
      (K.trans (physicalBasis H V p.support).symm).trans (supportCoordinates H p) := by
    ext v <;> rfl
  unfold physicalBCDE
  rw [state_relabel_trans,he,←state_relabel_trans,←state_relabel_trans,hm]
  exact congrArg (relabel (supportCoordinates H p)) (QChannel.reindex_symm_mapState _ _)

theorem physicalBCDE_lift (p : Configuration Ω) (hp : p.support ⊆ V) (σ : QState (Basis H V)) :
    relabel (factorCoordinates (physicalBasis H V p.B).symm (physicalBasis H V p.C).symm
      (physicalBasis H V p.D).symm (physicalBasis H V p.E).symm)
      (physicalBCDE (spin H V) (lift p) (lifted_subset hp) (state H σ)) = physicalBCDE H p hp σ :=
  physicalBCDE_of_marginal H p hp σ (state H σ) (physical_marginal H σ)

theorem reverse_lift_iff (p : Configuration Ω) (hp : p.support ⊆ V) (σ : QState (Basis H V)) :
    ReverseExtendible (physicalBCDE (spin H V) (lift p) (lifted_subset hp) (state H σ)) ↔
    ReverseExtendible (physicalBCDE H p hp σ) := by
  rw [← physicalBCDE_lift H p hp σ,reverseExtendible_relabel_iff]

end PurifiedHost

/-- Proposition 9.3. The two BCDE references are restrictions of the same
arbitrary mixed finite physical state. -/
theorem reverse_geometric_monotonicity_mixed {p q : Configuration Ω}
    (hq : q.support ⊆ V) (h : Stronger p q) (σ : QState (Basis H V))
    (hp : ReverseExtendible (physicalBCDE H p (h.support_subset.trans hq) σ)) :
    ReverseExtendible (physicalBCDE H q hq σ) := by
  let ψ := PurifiedHost.state H σ
  let K := PurifiedHost.spin H V
  have hp' := (PurifiedHost.reverse_lift_iff H p (h.support_subset.trans hq) σ).mpr hp
  apply (PurifiedHost.reverse_lift_iff H q hq σ).mp
  apply (reversePhysicalState_iff_physical K _ _ ψ).mp
  apply reverse_geometric_monotonicity K (PurifiedHost.lifted_subset hq) (PurifiedHost.lift_stronger h)
    ψ (PurifiedHost.pure H σ)
  exact (reversePhysicalState_iff_physical K _ _ ψ).mpr hp'

end ExtendibilityPaper.SectionNine
