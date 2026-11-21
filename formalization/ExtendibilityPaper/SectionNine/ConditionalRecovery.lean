import ExtendibilityPaper.SectionNine.RecoveryBound
import ExtendibilityPaper.Recovery.EntropyContinuity

/-! # A local recovery channel from small conditional mutual information -/

noncomputable section
open Matrix
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace ExtendibilityPaper.SectionNine
open Recovery MarkovTensor
variable {A B C I J : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

private theorem reindex_mul (e : J ≃ I) (X Y : Operator I) :
    (X * Y).submatrix e e = X.submatrix e e * Y.submatrix e e :=
  (Matrix.submatrix_mul_equiv X Y e e e).symm

private theorem cpow_congr {X Y : Operator I} (hx : X.PosDef) (hy : Y.PosDef)
    (h : X = Y) (z : ℂ) : cpow hx z = cpow hy z := by
  subst Y
  rfl

private theorem cpow_submatrix {X : Operator I} (h : X.PosDef) (e : J ≃ I) (z : ℂ) :
    cpow (h.submatrix e.injective) z = (cpow h z).submatrix e e := by
  let U := (h.isHermitian.eigenvectorUnitary : Operator I)
  let d := h.isHermitian.eigenvalues
  have hu : U.submatrix e e ∈ unitaryGroup J ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
    have hh := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
    rw [star_eq_conjTranspose] at hh
    change (Uᴴ * U).submatrix e e = 1
    rw [show Uᴴ * U = 1 from hh, Matrix.submatrix_one_equiv]
  let V : unitary (Operator J) := ⟨_,hu⟩
  have hdiag : X.submatrix e e =
      (V : Operator J) * diagonal (fun j => ((d (e j) : ℝ) : ℂ)) * star (V : Operator J) := by
    have hh := congrArg (fun M : Operator I => M.submatrix e e) (IsHermitian.spectral_form h.isHermitian)
    simpa only [reindex_mul, Matrix.submatrix_diagonal_equiv,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Function.comp_def, V, U, d] using hh
  rw [cpow_eq_of_conj _ V (d ∘ e) hdiag z, cpow_def]
  simp only [reindex_mul, Matrix.submatrix_diagonal_equiv,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, Function.comp_def, V, U, d]

private abbrev assoc := Equiv.prodAssoc A B C

private def groupedIdentity (S : Operator (B × C)) : Operator ((A × B) × C) :=
  ((1 : Operator A) ⊗ₖ S).submatrix assoc assoc

private theorem groupedIdentity_trace (S : Operator (B × C)) :
    partialTraceRight (groupedIdentity (A := A) S) = (1 : Operator A) ⊗ₖ partialTraceRight S := by
  ext ⟨a,b⟩ ⟨a',b'⟩
  simp [groupedIdentity, assoc, Matrix.kroneckerMap_apply, Finset.mul_sum]

private theorem groupedIdentity_pos {S : Operator (B × C)} (h : S.PosDef) :
    (groupedIdentity (A := A) S).PosDef :=
  (Matrix.PosDef.one.kronecker h).submatrix assoc.injective

private theorem groupedIdentity_cpow {S : Operator (B × C)} (h : S.PosDef) (z : ℂ) :
    cpow (groupedIdentity_pos (A := A) h) z = groupedIdentity (A := A) (cpow h z) := by
  change cpow ((Matrix.PosDef.one.kronecker h).submatrix assoc.injective) z = _
  rw [cpow_submatrix (Matrix.PosDef.one.kronecker h), cpow_one_kronecker h (Matrix.PosDef.one.kronecker h)]
  rfl

variable [Nonempty A] [Nonempty B] [Nonempty C]

/-- On the product reference with identity spectator, each full rotated Petz
map acts only on B. The channel leaves all quantum correlations with A intact. -/
private theorem rotatedPetz_grouped (S : Operator (B × C)) (h : S.PosDef) (t : ℝ)
    (X : Operator (A × B)) :
    (rotatedPetz (groupedIdentity_pos (A := A) h) t X).submatrix assoc.symm assoc.symm =
      idTensorMapLM (rotatedPetz h t) X := by
  let e : (A × B) × C ≃ A × B × C := assoc
  let G := groupedIdentity (A := A) S
  let hG := groupedIdentity_pos (A := A) h
  let lhs := (equivReindexMap e).comp (rotatedPetz hG t)
  have hh : lhs = idTensorMapLM (rotatedPetz h t) := by
    apply linearMap_eq_of_kronecker
    intro P Q
    change (rotatedPetz hG t (P ⊗ₖ Q)).submatrix e.symm e.symm = _
    rw [idTensorMapLM_apply, idTensorMap_kronecker, rotatedPetz_apply, rotatedPetz_apply]
    have hm (z : ℂ) : cpow hG.partialTraceRight z =
        (1 : Operator A) ⊗ₖ cpow h.partialTraceRight z := by
      rw [cpow_congr hG.partialTraceRight (Matrix.PosDef.one.kronecker h.partialTraceRight)
        (groupedIdentity_trace S), cpow_one_kronecker h.partialTraceRight]
    rw [groupedIdentity_cpow h, groupedIdentity_cpow h, hm, hm,
      ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one]
    rw [reindex_mul, reindex_mul]
    simp only [e, groupedIdentity, Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id, Matrix.kronecker_assoc', ← mul_kronecker_mul, one_mul, mul_one]
  exact LinearMap.congr_fun hh X

/-- Full-rank Fawzi–Renner recovery, with natural logarithms and the unsquared
fidelity. The recovered system is C and the channel acts only on B. -/
theorem conditional_recovery_posDef (ρ : QState (A × B × C)) (hp : ρ.val.PosDef)
    {n : ℕ} (e : A × B × C ≃ Fin n) :
    ∃ T : QChannel B (B × C),
      Real.exp (-conditionalMutualInfo ρ / 2) ≤ fidelity (ρ.val.submatrix e.symm e.symm)
        (((T.ancilla A).mapState (marginalAB ρ)).val.submatrix e.symm e.symm) := by
  let S := (marginalBC ρ).val
  have hS : S.PosDef := hp.partialTraceLeft
  let X := ρ.val.submatrix assoc assoc
  have hX : X.PosDef := hp.submatrix assoc.injective
  have hx1 : X.trace = 1 := (Matrix.trace_submatrix_equiv assoc ρ.val).trans ρ.trace_one
  let G := groupedIdentity (A := A) S
  have hG : G.PosDef := groupedIdentity_pos hS
  have hcy : partialTraceRight S = (marginalB ρ).val := by
    ext i j
    exact Finset.sum_comm
  have hgap : relEntGap X G = conditionalMutualInfo ρ := by
    rw [conditionalMutualInfo_eq_relEnt, relEntGap]
    change quantumRelativeEntropy _ (((1 : Operator A) ⊗ₖ S).submatrix assoc assoc) -
      quantumRelativeEntropy _ (partialTraceRight (groupedIdentity S)) = _
    rw [groupedIdentity_trace, hcy]
    apply congrArg (fun x : ℝ => x - quantumRelativeEntropy (marginalAB ρ).val
      ((1 : Operator A) ⊗ₖ (marginalB ρ).val))
    exact quantumRelativeEntropy_submatrix_equiv hp.isHermitian
      (Matrix.PosDef.one.kronecker hS).isHermitian assoc.symm
  obtain ⟨T,hT,hmax⟩ := exists_recovery_attaining_sup_rotatedPetz' hS e
    (ρ.val.submatrix e.symm e.symm) (marginalAB ρ).val (marginalAB ρ).positive
  refine ⟨⟨T,hT⟩, ?_⟩
  rw [← hgap]
  apply exp_neg_gap_le_of_rotatedPetz_bound hX hG hx1 (assoc.trans e)
  intro t
  have h := hmax t
  change fidelity _ ((idTensorMapLM (rotatedPetz hS t) (marginalAB ρ).val).submatrix e.symm e.symm) ≤ _ at h
  rw [← rotatedPetz_grouped] at h
  exact h

open Filter Topology

/-- Fawzi–Renner recovery for arbitrary finite-dimensional states, including
singular densities. The limiting map remains CPTP on B. -/
theorem conditional_recovery (ρ : QState (A × B × C)) {n : ℕ}
    (e : A × B × C ≃ Fin n) :
    ∃ T : QChannel B (B × C),
      Real.exp (-conditionalMutualInfo ρ / 2) ≤ fidelity (ρ.val.submatrix e.symm e.symm)
        (((T.ancilla A).mapState (marginalAB ρ)).val.submatrix e.symm e.symm) := by
  let ε := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have h1 (k : ℕ) : ε k ≤ 1 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    simp
  let ω := fun k => perturb ρ (ε k)
  choose T hT using fun k => conditional_recovery_posDef (ω k)
    (perturb_posDef ρ (hp k) (h1 k)) e
  let ops := fun k => (T k).toLinearMap
  have hK := isCompact_krausCPTP (α := B) (β := B × C)
  obtain ⟨L,hL,hcl⟩ := hK.exists_mapClusterPt (u := ops) (f := atTop)
    (tendsto_principal.mpr (Eventually.of_forall fun k => (T k).cptp))
  obtain ⟨U,hU,hops⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  let F := (U : Filter ℕ)
  let R : QChannel B (B × C) := ⟨L,hL⟩
  have he : Tendsto ε F (𝓝 0) := hε.mono_left hU
  have hω : Tendsto (fun k => (ω k).val) F (𝓝 ρ.val) := (tendsto_perturb_val ρ).comp he
  have hfixed (Z : Operator (A × B)) : Tendsto (fun k => idTensorMapLM (ops k) Z)
      F (𝓝 (idTensorMapLM L Z)) := ((continuous_idTensorMapLM_apply Z).tendsto L).comp hops
  let X := (marginalAB ρ).val
  have hmix (k : ℕ) : ((T k).ancilla A).toLinearMap (marginalAB (ω k)).val =
      (1 - ε k) • idTensorMapLM (ops k) X +
        (ε k / (Fintype.card (A × B) : ℝ)) • idTensorMapLM (ops k) (1 : Operator (A × B)) := by
    change idTensorMapLM (ops k) (marginalAB (perturb ρ (ε k))).val = _
    rw [marginalAB_perturb, perturb_val_of_mem _ (hp k).le (h1 k)]
    exact map_add ((idTensorMapLM (ops k)).restrictScalars ℝ) _ _ |>.trans
      (congrArg₂ (· + ·) (map_smul ((idTensorMapLM (ops k)).restrictScalars ℝ) _ X)
        (map_smul ((idTensorMapLM (ops k)).restrictScalars ℝ) _ 1))
  let τ := fun k => ((T k).ancilla A).mapState (marginalAB (ω k))
  let τ₀ := (R.ancilla A).mapState (marginalAB ρ)
  have hτ : Tendsto (fun k => (τ k).val) F (𝓝 τ₀.val) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub he).smul (hfixed X)
    have h' := (he.div_const (Fintype.card (A × B) : ℝ)).smul (hfixed 1)
    change Tendsto (fun k => ((T k).ancilla A).toLinearMap (marginalAB (ω k)).val) _ _
    simp_rw [hmix]
    have hsum := h.add h'
    simp only [sub_zero, one_smul, zero_div, zero_smul, add_zero] at hsum
    exact hsum
  have hsqrt {f : ℕ → QState (A × B × C)} {s : QState (A × B × C)}
      (hf : Tendsto (fun k => (f k).val) F (𝓝 s.val)) :
      Tendsto (fun k => CFC.sqrt ((f k).val.submatrix e.symm e.symm)) F
        (𝓝 (CFC.sqrt (s.val.submatrix e.symm e.symm))) := by
    apply (continuousOn_cfc_sqrt _ ((s.positive.submatrix e.symm).nonneg)).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr
      ⟨((Continuous.matrix_submatrix continuous_id _ _).tendsto s.val).comp hf,
        Eventually.of_forall fun k => ((f k).positive.submatrix e.symm).nonneg⟩
  have hfid := (continuous_traceNorm.tendsto _).comp ((hsqrt hω).mul (hsqrt hτ))
  refine ⟨R, le_of_tendsto_of_tendsto' ?_ hfid (fun k => hT k)⟩
  exact (Real.continuous_exp.tendsto _).comp ((tendsto_conditionalMutualInfo hω).neg.div_const 2)

end ExtendibilityPaper.SectionNine
