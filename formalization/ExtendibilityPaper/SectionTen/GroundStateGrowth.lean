import ExtendibilityPaper.SectionTen.SiteRecovery
import ExtendibilityPaper.Quantum.FiniteSystemRecovery

/-! Lemma 10.17. Erasing the disposable sites and recovering the enlarged
right patch is one physical channel, shared by all input ground states. -/

noncomputable section
namespace ExtendibilityPaper.SectionTen.LocalHamiltonian
open Matrix FiniteSystem

variable {Ω ι : Type*} [DecidableEq Ω] [Fintype ι] {H : Ω → Type*}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (K : LocalHamiltonian H ι) {A B C D small large : Finset Ω}

/-- Here A is X', D is BB'E, and C is B'C in the manuscript. The two
reference states are normalized full ground projectors. -/
theorem ground_state_growth (had : Disjoint A D) (ha : Disjoint A (B ∪ C)) (hbc : Disjoint B C)
    (hBD : B ⊆ D) (hBs : B ⊆ small) (hsX : small ⊆ A ∪ D) (hpl : B ∪ C ⊆ large)
    (gs : K.GroundReference small) (gl : K.GroundReference large)
    (eqSupp : (restrictState hBs gs.state).positive.supportProj =
      (restrictState (Finset.subset_union_left.trans hpl : B ⊆ large) gl.state).positive.supportProj)
    (hc : K.CommutingOn (A ∪ (B ∪ C)))
    (cover : ∀ i, K.support i ⊆ A ∪ (B ∪ C) → K.support i ⊆ A ∪ B ∨ K.support i ⊆ B ∪ C) :
    ∃ R : QChannel (Basis H D) (Basis H (B ∪ C)), ∀ ρ : QState (Basis H (A ∪ D)),
      K.ZeroEnergy ρ → K.ZeroEnergy ((extendOnUnion had ha R).mapState ρ) := by
  obtain ⟨gp⟩ := K.groundReference_exists (restrictState hpl gl.state) ((gl.zeroEnergy K).restrict K hpl)
  let F := K.sitePetz hbc gp
  refine ⟨F.comp (restriction hBD), ?_⟩
  intro ρ hz
  let hAB := Finset.union_subset_union (Finset.Subset.refl A) hBD
  let ρ' := restrictState hAB ρ
  have hsup := K.growth_support_chain hBs hsX Finset.subset_union_left hpl gs gl gp eqSupp ρ hz
  have hσ : (restrictState (Finset.subset_union_right : B ⊆ A ∪ B) ρ').SupportedBy
      (restrictState Finset.subset_union_left gp.state) := by
    simpa only [ρ', restrictState_trans] using hsup
  have hg := K.sitePetz_zeroEnergy ha hbc gp hc cover ρ' (hz.restrict K hAB) hσ
  let hab := had.mono_right hBD
  have he : (extendOnUnion had ha (F.comp (restriction hBD))).mapState ρ =
      (extendOnUnion hab ha F).mapState ρ' := by
    apply QState.ext
    apply reindex_injective (unionSplit ha)
    change (QChannel.reindex (unionSplit ha)).toLinearMap
      ((extendOnUnion had ha (F.comp (restriction hBD))).toLinearMap ρ.val) =
      (QChannel.reindex (unionSplit ha)).toLinearMap ((extendOnUnion hab ha F).toLinearMap ρ'.val)
    rw [extendOnUnion_tensor, extendOnUnion_tensor]
    change (((F.comp (restriction hBD)).ancilla _).mapState ((QChannel.reindex (unionSplit had)).mapState ρ)).val =
      ((F.ancilla _).mapState ((QChannel.reindex (unionSplit hab)).mapState ρ')).val
    rw [QChannel.mapState_ancilla_comp]
    apply congrArg (fun s => ((F.ancilla _).mapState s).val)
    exact QState.ext (restriction_union_subregion had hBD ρ.val).symm
  rw [he]
  exact hg

end ExtendibilityPaper.SectionTen.LocalHamiltonian
