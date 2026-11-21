import ExtendibilityPaper.Quantum.LocalPurifiabilityEntropy
import ExtendibilityPaper.Quantum.Purification

/-!
# Existence of a small conditional mutual information

Manuscript `lem:existence_small_cmi`: for a state on `Y X₁ ⋯ Xₙ` there is a
step `k` with `I(Y : X_k | X_{<k}) ≤ 2 S(Y) / n`.

The prefix systems are encoded recursively: `Prefix X 0 = PUnit` and
`Prefix X (k+1) = Prefix X k × X k`.  A compatible family of prefix marginals
`ρ k : QState (Y × Prefix X k)` (each the `Y X_{<k}` marginal of the next) is
the finite-type encoding of the state `ρ ∈ St_{X^{(n)} Y}` together with all its
reductions to `Y X^{(k)}`.  The proof is the manuscript's: telescoping the mutual
information, `I(Y : X^{(n)}) ≤ 2 S(Y)` (Araki--Lieb, derived here from strong
subadditivity on the canonical purification), and averaging.
-/

noncomputable section

open Matrix ExtendibilityPaper.MarkovTensor ExtendibilityPaper.LocalPurifiabilityEntropy
open scoped ComplexOrder

namespace ExtendibilityPaper.ExistenceSmallCMI

open ExtendibilityPaper

universe u

variable {B C : Type*}
variable [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- Subadditivity: the mutual information of a bipartite state is nonnegative. -/
theorem mutualInfo_nonneg' {A : Type*} [Fintype A] [DecidableEq A]
    (ρ : QState (A × B)) : 0 ≤ mutualInfo ρ := by
  rw [← conditionalMutualInfo_insertMiddleUnit]
  exact conditionalMutualInfo_nonneg _

/-- Araki--Lieb: `S(B) ≤ S(C) + S(BC)`. -/
theorem entropy_left_le_add (ρ : QState (B × C)) :
    entropy (discardRightChannel.mapState ρ) ≤
      entropy (discardLeftChannel.mapState ρ) + entropy ρ := by
  let ψ : QState ((B × C) × B × C) := ExtendibilityPaper.QState.purification ρ
  have hψ : IsPure ψ := ⟨purificationVector _, rfl⟩
  have hBC : marginalBC ψ = ρ := QState.ext (canonicalPurification_marginal ρ)
  have hC := (hψ.relabel (Equiv.prodAssoc (B × C) B C).symm).entropy_complementary
  change entropy (marginalAB ψ) = entropy (discardLeftChannel.mapState (groupLeft ψ)) at hC
  rw [groupLeft_right, hBC] at hC
  have hB : marginalB ψ = discardRightChannel.mapState ρ := by
    rw [← hBC]
    apply QState.ext
    ext i j
    change (∑ f, ∑ c, ψ.val (f,i,c) (f,j,c)) = ∑ c, ∑ f, ψ.val (f,i,c) (f,j,c)
    exact Finset.sum_comm
  have h := conditionalMutualInfo_nonneg ψ
  unfold conditionalMutualInfo at h
  rw [hBC, hB, hC, hψ.entropy_eq_zero] at h
  linarith


/-- Araki--Lieb, the other way round: `S(C) ≤ S(B) + S(BC)`. -/
theorem entropy_right_le_add (ρ : QState (B × C)) :
    entropy (discardLeftChannel.mapState ρ) ≤
      entropy (discardRightChannel.mapState ρ) + entropy ρ := by
  have h := entropy_left_le_add (relabel (Equiv.prodComm B C) ρ)
  have h1 : discardRightChannel.mapState (relabel (Equiv.prodComm B C) ρ) =
      discardLeftChannel.mapState ρ := by
    apply QState.ext
    ext i j
    rfl
  have h2 : discardLeftChannel.mapState (relabel (Equiv.prodComm B C) ρ) =
      discardRightChannel.mapState ρ := by
    apply QState.ext
    ext i j
    change (∑ b, ρ.val (i,b) (j,b)) = ∑ b, ρ.val (i,b) (j,b)
    rfl
  rw [h1, h2, entropy_relabel] at h
  exact h

/-- Mutual information is at most twice the entropy of either side (the
inequality `I(Y:X) ≤ 2 S(Y)`). -/
theorem mutualInfo_le_two_mul_entropy_left (ρ : QState (B × C)) :
    mutualInfo ρ ≤ 2 * entropy (discardRightChannel.mapState ρ) := by
  have := entropy_right_le_add ρ
  unfold mutualInfo
  linarith

/-- Recursive prefix systems `X₀ × ⋯ × X_{k-1}`. -/
def Prefix (X : ℕ → Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => Prefix X k × X k


section Chain

variable (X : ℕ → Type u) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

instance instFintypePrefix : ∀ k, Fintype (Prefix X k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => haveI := instFintypePrefix k; inferInstanceAs (Fintype (Prefix X k × X k))

instance instDecidableEqPrefix : ∀ k, DecidableEq (Prefix X k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 => haveI := instDecidableEqPrefix k; inferInstanceAs (DecidableEq (Prefix X k × X k))

variable {Y : Type u} [Fintype Y] [DecidableEq Y]

theorem discardRight_marginalAB {A B' C' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B'] [DecidableEq B'] [Fintype C'] [DecidableEq C']
    (σ : QState (A × B' × C')) :
    discardRightChannel.mapState (marginalAB σ) = discardRightChannel.mapState σ := by
  apply QState.ext
  ext i j
  change (∑ b, ∑ c, σ.val (i,b,c) (j,b,c)) = ∑ bc, σ.val (i,bc) (j,bc)
  rw [Fintype.sum_prod_type]

/-- One step of the telescoping: `I(Y : X_k | X_{<k}) = I(Y : X_{≤k}) - I(Y : X_{<k})`. -/
theorem cmi_step_eq (ρ : ∀ k, QState (Y × Prefix X k))
    (hρ : ∀ k, marginalAB (ρ (k + 1)) = ρ k) (k : ℕ) :
    conditionalMutualInfo (ρ (k + 1)) = mutualInfo (ρ (k + 1)) - mutualInfo (ρ k) := by
  have hY : discardRightChannel.mapState (ρ (k + 1)) =
      discardRightChannel.mapState (ρ k) := by
    rw [← hρ k]
    exact (discardRight_marginalAB _).symm
  have hB : marginalB (ρ (k + 1)) = discardLeftChannel.mapState (ρ k) := by
    rw [← hρ k]
    rfl
  unfold conditionalMutualInfo mutualInfo
  rw [hρ k, hB, hY]
  have hBC : marginalBC (ρ (k + 1)) = discardLeftChannel.mapState (ρ (k + 1)) := rfl
  rw [hBC]
  have key : ∀ a b c d e : ℝ, a + b - c - d = (e + b - d) - (e + c - a) := fun a b c d e => by ring
  exact key _ _ _ _ _

/-- **Lemma `lem:existence_small_cmi`.**  For a compatible family of prefix
marginals `ρ k` on `Y X₀ ⋯ X_{k-1}` there is a step `k < n` with
`I(Y : X_k | X_{<k}) ≤ 2 S(Y) / n`. -/
theorem existence_small_cmi (ρ : ∀ k, QState (Y × Prefix X k))
    (hρ : ∀ k, marginalAB (ρ (k + 1)) = ρ k) {n : ℕ} (hn : 0 < n) :
    ∃ k < n, conditionalMutualInfo (ρ (k + 1)) ≤
      2 * entropy (discardRightChannel.mapState (ρ n)) / n := by
  have hsum : ∑ k ∈ Finset.range n, conditionalMutualInfo (ρ (k + 1)) =
      mutualInfo (ρ n) - mutualInfo (ρ 0) := by
    simp_rw [cmi_step_eq X ρ hρ]
    exact Finset.sum_range_sub (fun k => mutualInfo (ρ k)) n
  have hle : ∑ k ∈ Finset.range n, conditionalMutualInfo (ρ (k + 1)) ≤
      ∑ _k ∈ Finset.range n, 2 * entropy (discardRightChannel.mapState (ρ n)) / n := by
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [mul_div_cancel₀ _ hn']
    linarith [mutualInfo_le_two_mul_entropy_left (ρ n), mutualInfo_nonneg' (ρ 0)]
  obtain ⟨k, hk, hkle⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_range_iff.mpr hn.ne') hle
  exact ⟨k, Finset.mem_range.mp hk, hkle⟩

end Chain

end ExtendibilityPaper.ExistenceSmallCMI

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.ExistenceSmallCMI.entropy_left_le_add,
      ``ExtendibilityPaper.ExistenceSmallCMI.mutualInfo_le_two_mul_entropy_left,
      ``ExtendibilityPaper.ExistenceSmallCMI.existence_small_cmi] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
