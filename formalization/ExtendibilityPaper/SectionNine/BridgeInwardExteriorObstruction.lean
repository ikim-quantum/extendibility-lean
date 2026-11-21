import ExtendibilityPaper.Quantum.FiniteSystem

/-! A finite-site obstruction to sector agreement without an exterior tube.

The intrinsic completion of an immersed region may contain a second
occurrence `y'` of a physical site `y`, namely in the outer collar of a
sheet that faces the sheet of `y` across a narrow exterior gap. A tested
patch `l` on the first sheet then contains a site `x` together with `y'`,
while a labeled half-collar `t` contains `x` together with the original
occurrence `y` and omits `y'`.

If the patch marginal makes `y'` a perfect record of a label of `x`, every
marginal on a region omitting `y'` is block diagonal in that label. A
reference on `t` that is coherent between two labels, such as a pure
maximally entangled pair on `x` and `y`, is therefore unattainable. Only
positivity and the partial trace of the finite system are used. No geometry
is constructed here. -/
noncomputable section
open scoped BigOperators ComplexOrder
open Matrix

namespace ExtendibilityPaper.SectionNine.ExteriorObstruction
open FiniteSystem

section Entry
variable {A : Type*}

/-- A positive semidefinite matrix with a vanishing diagonal entry vanishes
on the whole corresponding row. -/
theorem row_eq_zero_of_diag_eq_zero {M : Matrix A A ℂ} (hM : M.PosSemidef) {i : A}
    (hi : M i i = 0) (j : A) : M i j = 0 := by
  by_contra hne
  have pos : 0 < Complex.normSq (M i j) := Complex.normSq_pos.mpr hne
  have herm : M j i = star (M i j) := (hM.isHermitian.apply j i).symm
  let t : ℝ := ((M j j).re + 1) / (2 * Complex.normSq (M i j))
  have h := (hM.submatrix ![i, j]).dotProduct_mulVec_nonneg ![-(t : ℂ) * M i j, 1]
  have re := (Complex.nonneg_iff.mp h).1
  simp only [dotProduct, mulVec, Fin.sum_univ_two, submatrix_apply, Pi.star_apply,
    cons_val_zero, cons_val_one, hi, herm] at re
  have expand : (star (-(t : ℂ) * M i j) * (0 * (-(t : ℂ) * M i j) + M i j * 1) +
      star (1 : ℂ) * (star (M i j) * (-(t : ℂ) * M i j) + M j j * 1)).re =
      (M j j).re - 2 * t * Complex.normSq (M i j) := by
    simp [Complex.normSq_apply]
    ring
  rw [expand] at re
  have ht : 2 * t * Complex.normSq (M i j) = (M j j).re + 1 := by
    simp only [t]
    field_simp
  linarith

/-- The same statement for the column, by Hermiticity. -/
theorem col_eq_zero_of_diag_eq_zero {M : Matrix A A ℂ} (hM : M.PosSemidef) {i : A}
    (hi : M i i = 0) (j : A) : M j i = 0 := by
  rw [← hM.isHermitian.apply j i, row_eq_zero_of_diag_eq_zero hM hi j, star_zero]

end Entry

variable {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {s t l : Finset Ω}

/-- A configuration has zero weight as soon as its restriction to a smaller
region has zero weight in the marginal. -/
theorem diag_eq_zero_of_marginal (ρ : QState (Basis H s)) (hl : l ⊆ s) (c : Basis H s)
    (h : (restrictState hl ρ).val (split hl c).1 (split hl c).1 = 0) : ρ.val c c = 0 := by
  change (restriction hl).toLinearMap ρ.val _ _ = 0 at h
  rw [restriction_apply] at h
  have term := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => ρ.positive.diag_nonneg)).mp h
    (split hl c).2 (Finset.mem_univ _)
  have e : paste hl (split hl c).1 (split hl c).2 = c := (split hl).left_inv c
  rwa [e] at term

/-- A perfect record decoheres its label. Suppose that in the marginal on
`l` the site `y'` always holds `φ` of the configuration of `x`. Then the
marginal on any region `t` omitting `y'` has no matrix element between
configurations whose labels differ. -/
theorem marginal_entry_eq_zero_of_record (ρ : QState (Basis H s)) (ht : t ⊆ s) (hl : l ⊆ s)
    {x y' : Ω} (hxt : x ∈ t) (hxl : x ∈ l) (hyl : y' ∈ l) (hyt : y' ∉ t) (φ : H x → H y')
    (record : ∀ c : Basis H l, c ⟨y', hyl⟩ ≠ φ (c ⟨x, hxl⟩) → (restrictState hl ρ).val c c = 0)
    (a b : Basis H t) (hab : φ (a ⟨x, hxt⟩) ≠ φ (b ⟨x, hxt⟩)) :
    (restrictState ht ρ).val a b = 0 := by
  change (restriction ht).toLinearMap ρ.val a b = 0
  rw [restriction_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  have hys : y' ∈ s \ t := Finset.mem_sdiff.mpr ⟨hl hyl, hyt⟩
  have weight (c : Basis H t) (hc : z ⟨y', hys⟩ ≠ φ (c ⟨x, hxt⟩)) :
      ρ.val (paste ht c z) (paste ht c z) = 0 := by
    apply diag_eq_zero_of_marginal ρ hl
    apply record
    change paste ht c z ⟨y', hl hyl⟩ ≠ φ (paste ht c z ⟨x, hl hxl⟩)
    simpa [paste, hyt, hxt] using hc
  by_cases hk : z ⟨y', hys⟩ = φ (a ⟨x, hxt⟩)
  · exact col_eq_zero_of_diag_eq_zero ρ.positive (weight b fun e => hab (hk.symm.trans e)) _
  · exact row_eq_zero_of_diag_eq_zero ρ.positive (weight a hk) _

/-- The obstruction. A reference `κ` on a tested patch `l` records the
label of `x` at `y'`, and a reference `τ` on a region `t` omitting `y'` is
coherent between two labels. No state on the larger system has both
marginals. -/
theorem no_state_of_record_and_coherence (ht : t ⊆ s) (hl : l ⊆ s)
    {x y' : Ω} (hxt : x ∈ t) (hxl : x ∈ l) (hyl : y' ∈ l) (hyt : y' ∉ t) (φ : H x → H y')
    (κ : QState (Basis H l))
    (record : ∀ c : Basis H l, c ⟨y', hyl⟩ ≠ φ (c ⟨x, hxl⟩) → κ.val c c = 0)
    (τ : QState (Basis H t)) (a b : Basis H t) (hab : φ (a ⟨x, hxt⟩) ≠ φ (b ⟨x, hxt⟩))
    (coherent : τ.val a b ≠ 0) :
    ¬∃ ρ : QState (Basis H s), restrictState ht ρ = τ ∧ restrictState hl ρ = κ := by
  rintro ⟨ρ, rfl, rfl⟩
  exact coherent (marginal_entry_eq_zero_of_record ρ ht hl hxt hxl hyl hyt φ record a b hab)

/-! The hypotheses are met by one maximally entangled pair of qubits.
Sites `0`, `1`, `2` stand for `x`, the original occurrence `y`, and the
second occurrence `y'`. -/
section Pair

local notation "Q" => fun _ : Fin 3 => Bool

/-- The unnormalized vector `|00⟩+|11⟩` on two sites of a region. -/
def pairVector {p : Finset (Fin 3)} (u v : p) : Basis Q p → ℂ :=
  fun c => if c u = c v then 1 else 0

/-- The maximally entangled pair on two sites of a two-site region. -/
def pairState {p : Finset (Fin 3)} (u v : p)
    (count : (Finset.univ.filter fun c : Basis Q p => c u = c v).card = 2) : QState (Basis Q p) where
  val := (1/2 : ℝ) • vecMulVec (pairVector u v) (star (pairVector u v))
  positive := (posSemidef_vecMulVec_self_star _).smul (by norm_num)
  trace_one := by
    have diag (c : Basis Q p) : pairVector u v c * star (pairVector u v c) =
        if c u = c v then 1 else 0 := by
      unfold pairVector
      split <;> simp
    have total : (vecMulVec (pairVector u v) (star (pairVector u v))).trace = 2 := by
      simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, diag, Finset.sum_boole, count]
      norm_num
    rw [trace_smul, total, Complex.real_smul]
    norm_num

theorem pairState_apply {p : Finset (Fin 3)} (u v : p) (count) (a b : Basis Q p) :
    (pairState u v count).val a b =
      (1/2 : ℝ) • ((if a u = a v then 1 else 0) * (if b u = b v then 1 else 0) : ℂ) := by
  change (1/2 : ℝ) • (pairVector u v a * star (pairVector u v b)) = _
  unfold pairVector
  split_ifs <;> simp

private theorem left_mem : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
private theorem right_mem : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
private theorem left_mem' : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
private theorem copy_mem : (2 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := by decide
private theorem copy_notMem : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide

/-- The pair on `x` and the original occurrence `y`. -/
def physicalPair : QState (Basis Q ({0, 1} : Finset (Fin 3))) :=
  pairState ⟨0, left_mem⟩ ⟨1, right_mem⟩ (by decide)

/-- The same pair on `x` and the second occurrence `y'`. -/
def recordedPair : QState (Basis Q ({0, 2} : Finset (Fin 3))) :=
  pairState ⟨0, left_mem'⟩ ⟨2, copy_mem⟩ (by decide)

/-- A maximally entangled pair cannot be held by `x` with both occurrences
of its partner. -/
theorem pair_not_shared (ht : ({0, 1} : Finset (Fin 3)) ⊆ Finset.univ)
    (hl : ({0, 2} : Finset (Fin 3)) ⊆ Finset.univ) :
    ¬∃ ρ : QState (Basis Q (Finset.univ : Finset (Fin 3))),
      restrictState ht ρ = physicalPair ∧ restrictState hl ρ = recordedPair := by
  apply no_state_of_record_and_coherence (H := Q) ht hl left_mem left_mem' copy_mem copy_notMem id
    recordedPair ?_ physicalPair (fun _ => false) (fun _ => true) (by simp)
  · rw [physicalPair, pairState_apply]
    norm_num
  · intro c hc
    have differ : ¬c ⟨0, left_mem'⟩ = c ⟨2, copy_mem⟩ := fun e => hc e.symm
    rw [recordedPair, pairState_apply]
    simp [differ]

end Pair

end ExtendibilityPaper.SectionNine.ExteriorObstruction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorObstruction.row_eq_zero_of_diag_eq_zero,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.col_eq_zero_of_diag_eq_zero,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.diag_eq_zero_of_marginal,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.marginal_entry_eq_zero_of_record,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.no_state_of_record_and_coherence,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.pair_not_shared] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
