import ExtendibilityPaper.SectionNine.BridgeGeometricCollarCutoff

/-! Closing the inner rim at a smaller depth preserves the *physical vacuum
equation* whenever the two material regions select the same spin occurrences. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ImmersedConstraints FiniteSystem FiniteEmbeddedWitness
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
  {P : Type*} [TopologicalSpace P] [CompactSpace P] (s : Source H P)

private theorem injective_restriction {ι : Type*} [DecidableEq ι] (B : ι → Type*)
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] {a b : Finset ι} (sub : a⊆b) (same : a=b) :
    Injective (restrictState (H:=B) sub) := by
  subst b
  intro x y h
  exact (restrictState_self (H:=B) x).symm.trans (h.trans (restrictState_self (H:=B) y))

theorem vacuum_iff_same_register {C K V : Set P} (sub : C⊆K) (vis : K⊆V)
    (same : s.regionSites C=s.regionSites K) (emb : InjOn s.map K)
    {U : Set E} (hU : Bornology.IsBounded U) (window : s.map '' K⊆U)
    (ρ : s.RegionState V) (σ : H.RegionState U hU) :
    (s.restriction (sub.trans vis)).mapState ρ =
        (toSource s (emb.mono sub) hU ((image_mono sub).trans window)).mapState σ ↔
    (s.restriction vis).mapState ρ = (toSource s emb hU window).mapState σ := by
  rw [←s.restriction_trans sub vis,←restriction_toSource s emb hU window sub]
  exact (injective_restriction s.localBasis (s.regionSites_mono sub) same).eq_iff

theorem joint_vacuum_iff_same_register {C K : Bool → Set P} {V : Set P}
    (sub : ∀ i, C i ⊆ K i) (vis : K false ∪ K true ⊆ V)
    (same : ∀ i, s.regionSites (C i)=s.regionSites (K i))
    (emb : InjOn s.map (K false ∪ K true))
    {U : Set E} (hU : Bornology.IsBounded U) (window : s.map '' (K false ∪ K true) ⊆ U)
    (ρ : s.RegionState V) (σ : H.RegionState U hU) :
    let inner := union_subset_union (sub false) (sub true)
    (s.restriction (inner.trans vis)).mapState ρ =
        (toSource s (emb.mono inner) hU ((image_mono inner).trans window)).mapState σ ↔
    (s.restriction vis).mapState ρ = (toSource s emb hU window).mapState σ := by
  refine vacuum_iff_same_register s (union_subset_union (sub false) (sub true)) vis ?_ emb hU window ρ σ
  rw [s.regionSites_union,s.regionSites_union,same false,same true]

end ExtendibilityPaper.SectionNine.GeometricCollar
