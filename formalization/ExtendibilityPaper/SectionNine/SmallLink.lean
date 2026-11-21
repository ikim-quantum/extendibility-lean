import ExtendibilityPaper.SectionNine.BridgeShortening
import ExtendibilityPaper.Quantum.ExistenceSmallCMI
import QICLean.Entropy.MutualInformationDataProcessing

/-! # Choosing a long-bridge recovery site

The weak link is selected by the entropy telescope before applying its
physical extension channel. The channel can enlarge the far endpoint
arbitrarily; data processing preserves the same CMI bound.
-/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace ExtendibilityPaper.SectionNine
open MarkovTensor LocalPurifiabilityEntropy ExistenceSmallCMI
variable {A B C D : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype D] [DecidableEq D]

private def encoded (ρ : QState (A × B)) :=
  relabel ((Fintype.equivFin A).prodCongr (Fintype.equivFin B)) ρ

private theorem mutualInfo_encode (ρ : QState (A × B)) :
    Entropy.mutualInformation (encoded ρ).val (encoded ρ).positive.isHermitian =
      mutualInfo ρ := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  have hA : discardRightChannel.mapState (encoded ρ) = relabel a (discardRightChannel.mapState ρ) := by
    apply QState.ext
    ext i j
    exact b.symm.sum_comp (fun x => ρ.val (a.symm i,x) (a.symm j,x))
  have hB : discardLeftChannel.mapState (encoded ρ) = relabel b (discardLeftChannel.mapState ρ) := by
    apply QState.ext
    ext i j
    exact a.symm.sum_comp (fun x => ρ.val (x,b.symm i) (x,b.symm j))
  change entropy (discardRightChannel.mapState (encoded ρ)) + entropy (discardLeftChannel.mapState
    (encoded ρ)) - entropy (encoded ρ) = _
  rw [hA,hB,entropy_relabel,entropy_relabel]
  unfold encoded
  rw [entropy_relabel]
  rfl

private theorem mutualInfo_channel (T : QChannel B C) (ρ : QState (A × B)) :
    mutualInfo ((T.ancilla A).mapState ρ) ≤ mutualInfo ρ := by
  let a := Fintype.equivFin A
  let b := Fintype.equivFin B
  let c := Fintype.equivFin C
  let T' := QChannel.relabel b c T
  have he : (T'.ancilla (Fin (Fintype.card A))).mapState (encoded ρ) =
      encoded ((T.ancilla A).mapState ρ) := by
    apply QState.ext
    ext ⟨i,j⟩ ⟨i',j'⟩
    change T.toLinearMap _ (c.symm j) (c.symm j') =
      T.toLinearMap _ (c.symm j) (c.symm j')
    apply congrArg (fun M : Operator B => T.toLinearMap M (c.symm j) (c.symm j'))
    ext x y
    change ρ.val (a.symm i, b.symm (b x)) (a.symm i', b.symm (b y)) =
      ρ.val (a.symm i,x) (a.symm i',y)
    simp
  rw [← mutualInfo_encode, ← mutualInfo_encode ρ, ← he]
  exact T'.cptp.mutualInformation_idTensorMap_le _ (encoded ρ).positive (encoded ρ).trace_one

private theorem cmi_as_difference (ρ : QState (A × B × C)) :
    conditionalMutualInfo ρ = mutualInfo ρ - mutualInfo (marginalAB ρ) := by
  unfold mutualInfo conditionalMutualInfo
  rw [discardRight_marginalAB]
  unfold marginalB marginalBC
  ring

/-- Data processing under the endpoint channel used to elongate the chosen link. -/
theorem cmi_right_endpoint (T : QChannel C D) (ρ : QState (A × B × C)) :
    conditionalMutualInfo (((T.ancilla B).ancilla A).mapState ρ) ≤ conditionalMutualInfo ρ := by
  have hab : marginalAB (((T.ancilla B).ancilla A).mapState ρ) = marginalAB ρ := by
    apply QState.ext
    ext ⟨a,b⟩ ⟨a',b'⟩
    exact congrFun (congrFun (FiniteSystem.ancilla_traceRight T (bipartiteBlock ρ.val a a')) b) b'
  rw [cmi_as_difference, cmi_as_difference, hab]
  exact sub_le_sub_right (mutualInfo_channel (T.ancilla B) ρ) _

private def exchange (ρ : QState (A × B × C)) := relabel (reverseEndpoints C B A) ρ

theorem cmi_exchange (ρ : QState (A × B × C)) : conditionalMutualInfo (exchange ρ) =
    conditionalMutualInfo ρ := by
  have hab : marginalAB (exchange ρ) = relabel (Equiv.prodComm B C) (marginalBC ρ) := by
    apply QState.ext
    ext ⟨c,b⟩ ⟨c',b'⟩
    rfl
  have hbc : marginalBC (exchange ρ) = relabel (Equiv.prodComm A B) (marginalAB ρ) := by
    apply QState.ext
    ext ⟨b,a⟩ ⟨b',a'⟩
    rfl
  have hb : marginalB (exchange ρ) = marginalB ρ := by
    apply QState.ext
    ext i j
    exact Finset.sum_comm
  unfold conditionalMutualInfo
  rw [hab,hbc,hb,entropy_relabel,entropy_relabel]
  unfold exchange
  rw [entropy_relabel]
  ring

universe u
variable (X : ℕ → Type u) [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
variable {Y : Type u} [Fintype Y] [DecidableEq Y]

/-- For a compatible chain and one available extension channel on each
candidate link, some *enlarged* tripartite state has CMI at most 2 S(Y)/n.
Its order is the one required to recover the arc Y from the prefix alone. -/
theorem exists_small_extended_link (chain : ∀ k, QState (Y × Prefix X k))
    (hc : ∀ k, marginalAB (chain (k+1)) = chain k)
    (ends : ℕ → Type*) [∀ k, Fintype (ends k)] [∀ k, DecidableEq (ends k)]
    (extend : ∀ k, QChannel (X k) (ends k)) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, conditionalMutualInfo
      (relabel (reverseEndpoints (ends k) (Prefix X k) Y)
        ((((extend k).ancilla (Prefix X k)).ancilla Y).mapState (chain (k+1)))) ≤
          2 * entropy (discardRightChannel.mapState (chain n)) / n := by
  obtain ⟨k,hk,hsmall⟩ := existence_small_cmi X chain hc hn
  refine ⟨k,hk,?_⟩
  exact (cmi_exchange _).le.trans ((cmi_right_endpoint (extend k) (chain (k+1))).trans hsmall)

/-- The physical long reference, after elongating the chosen endpoint and
placing the arc last (the output slot of its recovery channel). -/
def elongate {Y B X U : Type*} [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (T : QChannel X U) (ρ : QState (Y × B × X)) : QState (U × B × Y) :=
  relabel (reverseEndpoints U B Y) (((T.ancilla B).ancilla Y).mapState ρ)

private theorem prefix_nonempty (X : ℕ → Type u) [∀ i, Nonempty (X i)] :
    ∀ k, Nonempty (Prefix X k)
  | 0 => ⟨PUnit.unit⟩
  | k + 1 => ⟨Classical.choice (prefix_nonempty X k), Classical.choice (inferInstance : Nonempty (X k))⟩

open ImmersedConstraints
variable {E : Type*} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem E} {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- Construct one exact joint-vacuum bridge from variable-length physical
chains. Tensor dimensions and the selected link can change with chain length.
The remaining geometry is encoded by the endpoint channels, transported seed,
and shortening readouts for each possible link. -/
theorem bridge_nonempty_of_long_chains
    (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)
    {W Wx A12 : Set P} (hW : W ⊆ Wx) (hr : r ≤ R) (hA : A12 ⊆ W) (σg : s.State)
    (Y : ℕ → Type u) (X : ℕ → ℕ → Type u) (ends Z : ℕ → ℕ → Type*)
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)] [∀ i, Nonempty (Y i)]
    [∀ i k, Fintype (X i k)] [∀ i k, DecidableEq (X i k)] [∀ i k, Nonempty (X i k)]
    [∀ i k, Fintype (ends i k)] [∀ i k, DecidableEq (ends i k)] [∀ i k, Nonempty (ends i k)]
    [∀ i k, Fintype (Z i k)] [∀ i k, DecidableEq (Z i k)]
    (chain : ∀ i k, QState (Y i × Prefix (X i) k))
    (hc : ∀ i k, marginalAB (chain i (k+1)) = chain i k)
    (extend : ∀ i k, QChannel (X i k) (ends i k))
    (seed : ∀ i k, QState ((Z i k × ends i k) × Prefix (X i) k))
    (geom : ∀ i k, k < i+1 → HairpinReadouts s data hW hr hA σg
      (elongate (extend i k) (chain i (k+1))) (seed i k))
    (M : ℝ) (hM : ∀ i, entropy (discardRightChannel.mapState (chain i (i+1))) ≤ M) :
    (Sigma11 s data W Wx A12 hA hW σg r hr).Nonempty := by
  classical
  choose k hk hsmall using fun i => exists_small_extended_link (X i) (chain i) (hc i)
    (ends i) (extend i) (Nat.zero_lt_succ i)
  let ρ := fun i => elongate (extend i (k i)) (chain i (k i + 1))
  letI : ∀ i, Nonempty (Prefix (X i) (k i)) := fun i => prefix_nonempty _ _
  apply sigma11_nonempty_of_hairpins s data hW hr hA σg ρ (fun i => seed i (k i))
    (fun i => geom i (k i) (hk i))
  apply squeeze_zero (fun i => conditionalMutualInfo_nonneg (ρ i))
    (g := fun i : ℕ => 2 * M * (1 / ((i : ℝ) + 1)))
  · intro i
    apply (hsmall i).trans
    rw [Nat.cast_succ, ← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith [hM i]) (by positivity)
  · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * M)

end ExtendibilityPaper.SectionNine
