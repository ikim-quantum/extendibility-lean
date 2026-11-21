import ExtendibilityPaper.SectionTen.GlobalPureGround

/-! Finite-window frustration freeness implies existence of a pure global
ground state. The site set may be infinite and need not be countable. -/
noncomputable section
open Set Matrix
namespace ExtendibilityPaper.SectionTen
open FiniteSystem
universe u
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] {ι : Type*}

private def partialGround (K : LocalHamiltonian H ι) (W : Finset Ω) :
    Set ((s : Finset Ω) → Operator (Basis H s)) :=
  (univ.pi fun s => range (QState.val (A:=Basis H s))) ∩
    {x | (∀ s, s ⊆ W → ∀ t (h : t ⊆ s), (restriction (H:=H) h).toLinearMap (x s) = x t) ∧
      ∀ i, K.support i ⊆ W → K.Q i * x (K.support i) = x (K.support i)}

private theorem compact_partialGround (K : LocalHamiltonian H ι) (W : Finset Ω) :
    IsCompact (partialGround K W) := by
  apply (isCompact_univ_pi fun s => isCompact_state_values (Basis H s)).inter_right
  apply IsClosed.inter
  · change IsClosed {x : (s : Finset Ω) → Operator (Basis H s) | ∀ s, s ⊆ W →
        ∀ t (h : t ⊆ s), (restriction (H:=H) h).toLinearMap (x s) = x t}
    simp only [setOf_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun t =>
      isClosed_iInter fun h => isClosed_eq
        ((restriction (H:=H) h).toLinearMap.continuous_of_finiteDimensional.comp (continuous_apply s))
        (continuous_apply t)
  · change IsClosed {x : (s : Finset Ω) → Operator (Basis H s) |
        ∀ i, K.support i ⊆ W → K.Q i * x (K.support i) = x (K.support i)}
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_eq
      (continuous_const.mul (continuous_apply (K.support i))) (continuous_apply (K.support i))

/-- The finite-window zero-energy states need not be supplied compatibly. -/
theorem exists_pure_ground_of_finite_windows (K : LocalHamiltonian H ι)
    (localGround : ∀ W : Finset Ω, ∃ ρ : QState (Basis H W), K.ZeroEnergy ρ) :
    ∃ ψ : GlobalState H, ψ.IsPure ∧ ψ.ZeroEnergy K := by
  classical
  choose ρ ground using localGround
  have antitone : Antitone (partialGround K) := by
    intro V W h x hx
    exact ⟨hx.1,fun s hs => hx.2.1 s (hs.trans h),fun i hi => hx.2.2 i (hi.trans h)⟩
  have nonempty (W : Finset Ω) : (partialGround K W).Nonempty := by
    let localState (s : Finset Ω) := if h : s ⊆ W then restrictState h (ρ W) else ρ s
    have val (s : Finset Ω) (hs : s ⊆ W) : localState s = restrictState hs (ρ W) := dif_pos hs
    refine ⟨fun s => (localState s).val,fun s _ => ⟨localState s,rfl⟩,?_,?_⟩
    · intro s hs t h
      change (restrictState h (localState s)).val = (localState t).val
      rw [val s hs,val t (h.trans hs),restrictState_trans]
    · intro i hi
      change K.Q i * (localState (K.support i)).val = (localState (K.support i)).val
      rw [val (K.support i) hi]
      exact ground W i hi
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (partialGround K) (fun V W => ⟨V ∪ W,antitone Finset.subset_union_left,
      antitone Finset.subset_union_right⟩) nonempty (compact_partialGround K)
      (fun W => (compact_partialGround K W).isClosed)
  have window := mem_iInter.mp hx
  have allGround : x ∈ groundCoordinates K :=
    ⟨(window ∅).1,fun s => (window s).2.1 s (Finset.Subset.refl s),
      fun i => (window (K.support i)).2.2 i (Finset.Subset.refl _)⟩
  obtain ⟨σ,hσ,_⟩ := (mem_groundCoordinates_iff K x).mp allGround
  exact exists_global_pure_zeroEnergy K hσ

end ExtendibilityPaper.SectionTen
#print axioms ExtendibilityPaper.SectionTen.exists_pure_ground_of_finite_windows
