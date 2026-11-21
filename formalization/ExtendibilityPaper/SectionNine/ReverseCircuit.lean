import ExtendibilityPaper.SectionNine.ReverseMonotonicity
import ExtendibilityPaper.Quantum.CircuitInvarianceFinite
import QICLean.Channel.FixedPoint.ExtremeDensityStates

/-! # Reverse recovery under finite circuits on a common pure host

The complement configurations use the same commuting gates as the original
circuit. The one-step interior buffer prevents a path from outside BCDE from
entering C without meeting one of the two boundary neighborhoods.
-/
noncomputable section
open scoped ComplexOrder
open Matrix
namespace ExtendibilityPaper.SectionNine
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.Configuration
open FiniteLocalAxioms.CircuitInvariance MarkovTensor LocalPurifiabilityEntropy

private theorem pure_fin_iff {n : ℕ} (ρ : QState (Fin n)) :
    IsPure ρ ↔ ρ.val ∈ (densityMatrices n).extremePoints ℝ := by
  rw [mem_extremePoints_densityMatrices_iff]
  constructor
  · rintro ⟨ψ,hψ⟩
    have hv : IsUnitVector ψ := by
      have ht := ρ.trace_one
      rw [hψ,trace_vecMulVec,dotProduct_comm] at ht
      exact ht
    exact hψ ▸ hv.isRankOneOrthogonalProjection_pureStateProj
  · intro h
    obtain ⟨ψ,_,hh⟩ := h.exists_isUnitVector_pureStateProj
    exact ⟨ψ,hh.symm⟩

private theorem reversible_pure_fin {n : ℕ} (T U : QChannel (Fin n) (Fin n))
    (hUT : ∀ X, U.toLinearMap (T.toLinearMap X) = X)
    (hTU : ∀ X, T.toLinearMap (U.toLinearMap X) = X)
    (ρ : QState (Fin n)) (hp : IsPure ρ) : IsPure (T.mapState ρ) := by
  apply (pure_fin_iff _).mpr
  obtain ⟨_,he⟩ := (pure_fin_iff ρ).mp hp
  refine ⟨⟨(T.mapState ρ).positive,(T.mapState ρ).trace_one⟩, ?_⟩
  intro X hX Y hY hseg
  have mem {Z : Operator (Fin n)} (hz : Z ∈ densityMatrices n) :
      U.toLinearMap Z ∈ densityMatrices n :=
    ⟨U.cptp.map_posSemidef hz.1,(U.cptp.trace_map Z).trans hz.2⟩
  have hs : ρ.val ∈ openSegment ℝ (U.toLinearMap X) (U.toLinearMap Y) := by
    obtain ⟨a,b,ha,hb,hsum,heq⟩ := hseg
    refine ⟨a,b,ha,hb,hsum,?_⟩
    have h := congrArg (U.toLinearMap.restrictScalars ℝ) heq
    simpa only [map_add,map_smul,LinearMap.coe_restrictScalars,QChannel.mapState,hUT] using h
  have h := congrArg T.toLinearMap (he (mem hX) (mem hY) hs)
  exact (hTU X).symm.trans h

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem reversible_pure (T U : QChannel I I) (hUT : ∀ X, U.toLinearMap (T.toLinearMap X) = X)
    (hTU : ∀ X, T.toLinearMap (U.toLinearMap X) = X) (ρ : QState I) (hp : IsPure ρ) :
    IsPure (T.mapState ρ) := by
  let e := Fintype.equivFin I
  let Tf := QChannel.relabel e e T
  let Uf := QChannel.relabel e e U
  have inv (P Q : QChannel I I) (hi : ∀ X, Q.toLinearMap (P.toLinearMap X) = X)
      (X : Operator (Fin (Fintype.card I))) :
      (QChannel.relabel e e Q).toLinearMap ((QChannel.relabel e e P).toLinearMap X) = X := by
    simp only [QChannel.relabel_apply]
    have h := reindex_inverse_apply e.symm (P.toLinearMap ((QChannel.reindex e.symm).toLinearMap X))
    simp only [Equiv.symm_symm] at h
    rw [h,hi,reindex_inverse_apply]
  have h := (reversible_pure_fin Tf Uf (inv T U hUT) (inv U T hTU)
    (relabel e ρ) (hp.relabel e)).relabel e.symm
  have he : relabel e.symm (Tf.mapState (relabel e ρ)) = T.mapState ρ := by
    change (QChannel.reindex e.symm).mapState
      ((QChannel.relabel e e T).mapState ((QChannel.reindex e).mapState ρ)) = _
    simp only [QChannel.relabel,QChannel.mapState_comp,QChannel.reindex_symm_mapState]
  rwa [he] at h

variable {Ω : Type*} [DecidableEq Ω] [Fintype Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

private theorem circuit_pure {V : Finset Ω} (c : List (Layer H V)) (ψ : QState (Basis H V))
    (hp : IsPure ψ) : IsPure (Layer.applyCircuit c ψ) := by
  have hg (g : Gate H V) (σ : QState (Basis H V)) (hσ : IsPure σ) : IsPure (g.apply σ) :=
    reversible_pure g.act g.symm.act
      (gateChannel_left_inverse g.supp_subset _ _ g.bwd_fwd)
      (gateChannel_left_inverse g.supp_subset _ _ g.fwd_bwd) σ hσ
  have hl (l : List (Gate H V)) (σ : QState (Basis H V)) (hσ : IsPure σ) :
      IsPure (l.foldl (fun τ g => g.apply τ) σ) := by
    induction l generalizing σ with
    | nil => exact hσ
    | cons g l ih => exact ih (g.apply σ) (hg g σ hσ)
  induction c generalizing ψ with
  | nil => exact hp
  | cons l c ih => exact ih (l.apply ψ) (hl l.gates ψ hp)

section Geometry
variable (adj : Ω → Ω → Prop) [DecidableRel adj] (hrefl : ∀ x, adj x x)
variable (hsym : ∀ ⦃x y⦄, adj x y → adj y x)
local notation "lc" => LightCone.ofRel adj hrefl
local notation "V" => (Finset.univ : Finset Ω)

private def boundary (p : Configuration Ω) := (p.B ∪ p.E) ∪ (p.D ∪ p.E)

private theorem exterior_classify (p : Configuration Ω) :
    V \ p.C ⊆ (V \ p.support) ∪ boundary p := by
  intro x hx
  by_cases hs : x ∈ p.support
  · apply Finset.mem_union_right
    simp only [support, Finset.mem_union] at hs
    have hc := (Finset.mem_sdiff.mp hx).2
    simp only [boundary,Finset.mem_union]
    tauto
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hs⟩)

include hsym

private theorem exterior_neighborhood (p : Configuration Ω) (hc : (lc).nb p.C ⊆ p.support) :
    (lc).nb (V \ p.support) ⊆ V \ p.C := by
  intro x hx
  obtain ⟨y,hy,hyx⟩ := (Finset.mem_filter.mp hx).2
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
  apply (Finset.mem_sdiff.mp hy).2
  exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,hsym hyx⟩)

private theorem exterior_iter (p : Configuration Ω) (hc : (lc).nb p.C ⊆ p.support) (n : ℕ) :
    (lc).iter n (V \ p.C) ⊆ (V \ p.support) ∪ (lc).iter n (boundary p) := by
  induction n with
  | zero => exact exterior_classify p
  | succ n ih =>
    have hs (X : Finset Ω) : (lc).iter (n+1) X = (lc).nb ((lc).iter n X) :=
      Function.iterate_succ_apply' _ n X
    rw [hs,hs]
    apply ((lc).mono ih).trans
    apply ((lc).nb_union _ _).trans
    apply Finset.union_subset
    · apply (exterior_neighborhood adj hrefl hsym p hc).trans
      apply (exterior_classify p).trans
      exact Finset.union_subset_union (Finset.Subset.refl _)
        (((lc).subset_iter n _).trans ((lc).subset_nb _))
    · exact Finset.subset_union_right

/-- The manuscript circuit theorem on finite sites with a symmetric gate
neighborhood. The common host includes the purifying system. The circuit
consists of the repository's reversible physical gates, commuting per layer. -/
theorem reverse_circuit_invariance (c : List (Layer H V)) (hc : ∀ l ∈ c, l.Local lc)
    (p q : Configuration Ω)
    (hBE : (lc).iter (2*c.length) (p.B ∪ p.E) ⊆ q.B ∪ q.E)
    (hDE : (lc).iter (2*c.length) (p.D ∪ p.E) ⊆ q.D ∪ q.E)
    (hC : q.C ⊆ p.C) (hs : (lc).iter (2*c.length) p.support ⊆ q.support)
    (hnb : (lc).nb p.C ⊆ p.support)
    (ψ : QState (Basis H V)) (hp : IsPure ψ)
    (hψ : ReverseExtendible (reversePhysicalState H p (Finset.subset_univ _) ψ)) :
    ReverseExtendible (reversePhysicalState H q (Finset.subset_univ _) (Layer.applyCircuit c ψ)) := by
  apply (reversePhysicalState_iff_dual H q _ _ (circuit_pure c ψ hp)).mpr
  have hp' := (reversePhysicalState_iff_dual H p _ ψ hp).mp hψ
  have hsup : (lc).iter (2*c.length) (dual V p).support ⊆ (dual V q).support := by
    rw [dual_support p (Finset.subset_univ _), dual_support q (Finset.subset_univ _)]
    apply (exterior_iter adj hrefl hsym p hnb _).trans
    apply Finset.union_subset
    · exact Finset.sdiff_subset_sdiff_right V (hC.trans
        (Finset.subset_union_left.trans Finset.subset_union_right))
    · intro x hx
      have hx' := (lc).iter_union (2*c.length) (p.B ∪ p.E) (p.D ∪ p.E) hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
      rcases Finset.mem_union.mp hx' with hb | hd
      · rcases Finset.mem_union.mp (hBE hb) with hB | hE
        · exact Finset.disjoint_left.mp q.disjoint_BC hB h
        · exact Finset.disjoint_left.mp q.disjoint_CE h hE
      · rcases Finset.mem_union.mp (hDE hd) with hD | hE
        · exact Finset.disjoint_left.mp q.disjoint_CD h hD
        · exact Finset.disjoint_left.mp q.disjoint_CE h hE
  have hn : (lc).nb (dual V p).C ⊆ (dual V p).support := by
    rw [dual_support p (Finset.subset_univ _)]
    exact exterior_neighborhood adj hrefl hsym p hnb
  obtain ⟨_,hq⟩ := circuit_invariance_reference lc c hc (p := dual V p) (p' := dual V q) hBE hDE
    (Finset.sdiff_subset_sdiff_right V (((lc).subset_iter _ _).trans hs))
    hsup hn (Finset.subset_univ _) ψ (Finset.subset_univ _) hp'
  exact hq

end Geometry
end ExtendibilityPaper.SectionNine
