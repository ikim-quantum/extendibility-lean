import ExtendibilityPaper.Recovery.Fidelity
import ExtendibilityPaper.Recovery.RotatedPetz
import QICLean.Channel.ChoiRectangular
import QICLean.Channel.KrausCPTP
import QICLean.Channel.Basic
import QICLean.Channel.PartialTrace
import QICLean.Channel.TensorMap
import QICLean.Analysis.TraceNormVariational

/-!
# Compactness of the set of channels and attainment of the recovery supremum

* `isCompact_krausCPTP`: the set of Kraus CPTP maps `M_α(ℂ) → M_β(ℂ)` (`α` nonempty) is compact,
  in the topology of pointwise convergence on linear maps (scoped instance
  `instTopologicalSpaceMatrixLinearMap`; `open scoped ExtendibilityPaper.Recovery` to use it
  outside the namespace). Proof: Choi isomorphism onto the closed bounded set of PSD matrices of
  trace `1` with left marginal `1/d`, plus reindexing to `Fin`-indexed matrices.
* `continuousOn_fidelity_right`: `σ ↦ F(ρ, σ)` is continuous on the PSD cone.
* `exists_channel_attaining_sup`, `exists_channel_attaining_iSup`: a continuous objective on
  channels attains `sup_t J (Φ t)` at a single channel.
* `exists_recovery_attaining_sup_rotatedPetz`, `exists_recovery_attaining_sup_rotatedPetz'`:
  a single recovery map `id_A ⊗ R'` with `F(ρ, R^t ρ_AB) ≤ F(ρ, R ρ_AB)` for all `t`.
-/

open scoped Matrix ComplexOrder MatrixOrder

namespace ExtendibilityPaper.Recovery

open Matrix

variable {D : ℕ}

theorem traceNorm_neg (A : Matrix (Fin D) (Fin D) ℂ) : traceNorm (-A) = traceNorm A := by
  have := traceNorm_smul (-1 : ℂ) A
  simpa using this

section Frob

open scoped Matrix.Norms.Frobenius

theorem lipschitz_traceNorm :
    LipschitzWith (Real.toNNReal (Real.sqrt D)) (traceNorm : Matrix (Fin D) (Fin D) ℂ → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  have key : ∀ A B : Matrix (Fin D) (Fin D) ℂ, traceNorm A - traceNorm B ≤ traceNorm (A - B) := by
    intro A B
    have := traceNorm_add_le B (A - B)
    simp at this
    linarith
  have h1 := key A B
  have h2 := key B A
  rw [← traceNorm_neg (B - A), neg_sub] at h2
  have h3 := traceNorm_le_sqrt_dim_mul_frobenius_norm (A - B)
  rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _), dist_eq_norm]
  rw [abs_le]
  constructor <;> nlinarith

end Frob

section Frob2

open scoped Matrix.Norms.Frobenius

theorem continuous_traceNorm : Continuous (traceNorm : Matrix (Fin D) (Fin D) ℂ → ℝ) :=
  lipschitz_traceNorm.continuous

end Frob2

open scoped Matrix.Norms.L2Operator in
theorem continuousOn_cfc_sqrt :
    ContinuousOn (fun σ : Matrix (Fin D) (Fin D) ℂ => CFC.sqrt σ) {σ | 0 ≤ σ} :=
  CFC.continuousOn_sqrt

theorem continuousOn_fidelity_right (ρ : Matrix (Fin D) (Fin D) ℂ) :
    ContinuousOn (fun σ => fidelity ρ σ) {σ | 0 ≤ σ} := by
  unfold fidelity
  exact continuous_traceNorm.comp_continuousOn
    ((continuous_const.mul continuous_id).comp_continuousOn continuousOn_cfc_sqrt)


/-! ### Topology on linear maps -/

/-- The topology of pointwise convergence on linear maps between matrix algebras. On these
finite-dimensional spaces it is the usual topology. -/
noncomputable scoped instance instTopologicalSpaceMatrixLinearMap {α β : Type*} :
    TopologicalSpace (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :=
  TopologicalSpace.induced (fun Φ => (Φ : Matrix α α ℂ → Matrix β β ℂ)) inferInstance

section Topology

variable {α β : Type*}

theorem continuous_linearMap_iff {X : Type*} [TopologicalSpace X]
    (f : X → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)) :
    Continuous f ↔ ∀ Y, Continuous fun x => f x Y := by
  rw [continuous_induced_rng, continuous_pi_iff]
  rfl

theorem continuous_linearMap_apply (Y : Matrix α α ℂ) :
    Continuous fun Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ => Φ Y :=
  (continuous_linearMap_iff id).mp continuous_id Y

scoped instance instT2SpaceMatrixLinearMap : T2Space (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :=
  (Topology.IsEmbedding.mk ⟨rfl⟩ DFunLike.coe_injective).t2Space

end Topology

/-! ### Compactness of the set of Kraus channels (Choi route) -/

section Choi

variable {d d' : ℕ} [NeZero d]

/-- Choi matrices of channels `M_d → M_{d'}`: positive semidefinite, trace `1`, and left
partial trace `1/d`. -/
def choiSet (d d' : ℕ) : Set (Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ) :=
  {τ | τ.PosSemidef ∧ τ.trace = 1 ∧ Matrix.traceLeft τ = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)}

theorem continuous_traceLeft {a b : ℕ} :
    Continuous (fun X : Matrix (Fin a × Fin b) (Fin a × Fin b) ℂ => Matrix.traceLeft X) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.traceLeft_apply]
  fun_prop

omit [NeZero d] in
theorem isCompact_choiSet : IsCompact (choiSet d d') := by
  let e : Fin d' × Fin d ≃ Fin (d' * d) := finProdFinEquiv
  let Kf : Set (Matrix (Fin (d' * d)) (Fin (d' * d)) ℂ) :=
    densityMatrices (d' * d) ∩
      {σ | Matrix.traceLeft (σ.submatrix e e) = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)}
  have hcl : IsClosed {σ : Matrix (Fin (d' * d)) (Fin (d' * d)) ℂ |
      Matrix.traceLeft (σ.submatrix e e) = (1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)} :=
    isClosed_eq (continuous_traceLeft.comp (Continuous.matrix_submatrix continuous_id _ _))
      continuous_const
  have hKf : IsCompact Kf := densityMatrices_isCompact.inter_right hcl
  have himg : choiSet d d' = (fun σ : Matrix (Fin (d' * d)) (Fin (d' * d)) ℂ => σ.submatrix e e) '' Kf := by
    ext τ
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨τ.submatrix e.symm e.symm, ⟨⟨h1.submatrix e.symm, ?_⟩, ?_⟩, ?_⟩
      · rw [Matrix.trace_submatrix_equiv e.symm]; exact h2
      · simpa [Matrix.submatrix_submatrix] using h3
      · ext i j; simp
    · rintro ⟨σ, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨h1.submatrix e, by rw [Matrix.trace_submatrix_equiv e]; exact h2, h3⟩
  rw [himg]
  exact hKf.image (Continuous.matrix_submatrix continuous_id _ _)

omit [NeZero d] in
theorem continuous_mapOfChoiMatrix :
    Continuous (fun τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ =>
      ChoiRectangular.mapOfChoiMatrix τ) := by
  rw [continuous_linearMap_iff]
  intro Y
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun τ : Matrix (Fin d' × Fin d) (Fin d' × Fin d) ℂ =>
    (d : ℂ) * ∑ i₂ : Fin d, ∑ j₂ : Fin d, τ (i, i₂) (j, j₂) * Y i₂ j₂
  fun_prop

theorem setOf_isKrausCPTP_fin_eq :
    {T : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d') (Fin d') ℂ | IsKrausCPTP T} =
      ChoiRectangular.mapOfChoiMatrix '' choiSet d d' := by
  ext T
  constructor
  · intro hT
    refine ⟨ChoiRectangular.choiMatrix T, ?_, ChoiRectangular.mapOfChoiMatrix_choiMatrix T⟩
    have hpsd := (ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef T).mp hT.isKrausCP
    have htl := (ChoiRectangular.tracePreserving_iff_traceLeft_choiMatrix T).mp hT.trace_map
    refine ⟨hpsd, ?_, htl⟩
    rw [Matrix.trace_eq_trace_traceLeft, htl, Matrix.trace_smul, Matrix.trace_one]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    simp [hd]
  · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
    have hc := ChoiRectangular.choiMatrix_mapOfChoiMatrix τ
    refine isKrausCPTP_of_isKrausCP_trace_preserving ?_ ?_
    · rw [ChoiRectangular.isKrausCP_iff_choiMatrix_posSemidef, hc]; exact h1
    · exact (ChoiRectangular.tracePreserving_iff_traceLeft_choiMatrix _).mpr (by rw [hc]; exact h3)

end Choi

/-! ### General index types -/

section General

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem equivReindexMap_apply {γ δ : Type*} (g : γ ≃ δ) (X : Matrix γ γ ℂ) :
    equivReindexMap g X = X.submatrix g.symm g.symm := rfl

theorem continuous_equivReindexMap {γ δ : Type*} (g : γ ≃ δ) :
    Continuous (equivReindexMap g) := by
  show Continuous fun X : Matrix γ γ ℂ => X.submatrix g.symm g.symm
  exact continuous_id.matrix_submatrix _ _

/-- Conjugating a linear map by index equivalences `e`, `f`: `T ↦ R_{f⁻¹} ∘ T ∘ R_e`. -/
noncomputable def reindexMaps {γ δ : Type*} (e : α ≃ γ) (f : β ≃ δ) :
    (Matrix γ γ ℂ →ₗ[ℂ] Matrix δ δ ℂ) → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) :=
  fun T => equivReindexMap f.symm ∘ₗ T ∘ₗ equivReindexMap e

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
theorem continuous_reindexMaps {γ δ : Type*} (e : α ≃ γ) (f : β ≃ δ) :
    Continuous (reindexMaps e f) := by
  rw [continuous_linearMap_iff]
  intro Y
  exact (continuous_equivReindexMap f.symm).comp (continuous_linearMap_apply _)

/-- **Compactness of the set of Kraus CPTP maps.** For a nonempty input index type, the set of
trace-preserving completely positive maps `M_α(ℂ) → M_β(ℂ)` is compact. -/
theorem isCompact_krausCPTP [Nonempty α] :
    IsCompact {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ | IsKrausCPTP Φ} := by
  have : NeZero (Fintype.card α) := ⟨Fintype.card_ne_zero⟩
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let f : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  have heq : {Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ | IsKrausCPTP Φ} =
      reindexMaps e f '' {T | IsKrausCPTP T} := by
    ext Φ
    constructor
    · intro hΦ
      refine ⟨equivReindexMap f ∘ₗ Φ ∘ₗ equivReindexMap e.symm, ?_, ?_⟩
      · exact isKrausCPTP_comp (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _) hΦ)
          (equivReindexMap_isKrausCPTP _)
      · apply LinearMap.ext
        intro Y
        ext i j
        simp [reindexMaps, equivReindexMap_apply, Matrix.submatrix_submatrix]
    · rintro ⟨T, hT, rfl⟩
      exact isKrausCPTP_comp (isKrausCPTP_comp (equivReindexMap_isKrausCPTP _) hT)
        (equivReindexMap_isKrausCPTP _)
  rw [heq, setOf_isKrausCPTP_fin_eq]
  exact (isCompact_choiSet.image continuous_mapOfChoiMatrix).image (continuous_reindexMaps e f)

/-- **Attainment of a supremum over channels.** If `J` is continuous on the compact set of Kraus
CPTP maps, then for any nonempty family `S'` of channels there is a single channel `Φ` with
`J Ψ ≤ J Φ` for all `Ψ ∈ S'` (a maximizer over the closure of `S'`). -/
theorem exists_channel_attaining_sup [Nonempty α]
    (S' : Set (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ))
    (hS' : ∀ Ψ ∈ S', IsKrausCPTP Ψ) (hne : S'.Nonempty)
    (J : (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) → ℝ)
    (hJ : ContinuousOn J {Φ | IsKrausCPTP Φ}) :
    ∃ Φ, IsKrausCPTP Φ ∧ ∀ Ψ ∈ S', J Ψ ≤ J Φ := by
  have hsub : S' ⊆ {Φ | IsKrausCPTP Φ} := hS'
  have hcl : closure S' ⊆ {Φ | IsKrausCPTP Φ} :=
    (isCompact_krausCPTP (α := α) (β := β)).isClosed.closure_subset_iff.mpr hsub
  have hK : IsCompact (closure S') :=
    (isCompact_krausCPTP (α := α) (β := β)).of_isClosed_subset isClosed_closure hcl
  obtain ⟨Φ, hΦ, hmax⟩ := hK.exists_isMaxOn (hne.mono subset_closure) (hJ.mono hcl)
  exact ⟨Φ, hcl hΦ, fun Ψ hΨ => hmax (subset_closure hΨ)⟩

/-- Family version of `exists_channel_attaining_sup`: for a family `Φ t` of Kraus CPTP maps and
`J` continuous on the channels, some channel `Φ` satisfies `J (Φ t) ≤ J Φ` for all `t`, hence
`⨆ t, J (Φ t) ≤ J Φ`. -/
theorem exists_channel_attaining_iSup [Nonempty α] {ι : Type*} [Nonempty ι]
    (Φs : ι → (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)) (hΦs : ∀ t, IsKrausCPTP (Φs t))
    (J : (Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ) → ℝ)
    (hJ : ContinuousOn J {Φ | IsKrausCPTP Φ}) :
    ∃ Φ, IsKrausCPTP Φ ∧ (∀ t, J (Φs t) ≤ J Φ) ∧ ⨆ t, J (Φs t) ≤ J Φ := by
  obtain ⟨Φ, hΦ, h⟩ := exists_channel_attaining_sup (Set.range Φs)
    (by rintro _ ⟨t, rfl⟩; exact hΦs t) (Set.range_nonempty _) J hJ
  exact ⟨Φ, hΦ, fun t => h _ ⟨t, rfl⟩, ciSup_le fun t => h _ ⟨t, rfl⟩⟩

/-- For a fixed positive semidefinite input `X` and target state `ρ` (indexed by `Fin D`, with the
output indexed through an equivalence `e`), the fidelity objective `Φ ↦ F(ρ, Φ X)` is continuous on
the set of Kraus CPTP maps. -/
theorem continuousOn_fidelity_channel {D : ℕ} (e : β ≃ Fin D) (ρ : Matrix (Fin D) (Fin D) ℂ)
    (X : Matrix α α ℂ) (hX : X.PosSemidef) :
    ContinuousOn (fun Φ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ =>
        fidelity ρ (Matrix.reindex e e (Φ X))) {Φ | IsKrausCPTP Φ} := by
  refine (continuousOn_fidelity_right ρ).comp
    ((continuous_id.matrix_submatrix _ _).comp (continuous_linearMap_apply X)).continuousOn ?_
  intro Φ hΦ
  exact (hΦ.map_posSemidef hX).submatrix e.symm |>.nonneg

end General

/-! ### Application to the rotated Petz maps -/

section Petz

variable {A B C : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Nonempty C]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Nonempty C] in
theorem continuous_idTensorMapLM_apply (X : Matrix (A × B) (A × B) ℂ) :
    Continuous fun R : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ =>
      Matrix.idTensorMapLM (δ := A) R X := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  show Continuous fun R : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ =>
    R (Matrix.bipartiteBlock X i₁ j₁) i₂ j₂
  exact (continuous_linearMap_apply _).matrix_elem i₂ j₂

/-- **A single recovery channel dominating all rotated Petz maps.** For `σ_BC` positive definite,
`ρ` a state on `A × (B × C)` (indexed by `Fin D` via `e`), and `ρ_AB` positive semidefinite, there
is a trace-preserving CP map `R' : B → B × C` such that
`F(ρ, (id_A ⊗ R^t)(ρ_AB)) ≤ F(ρ, (id_A ⊗ R')(ρ_AB))` for every `t : ℝ`. -/
theorem exists_recovery_attaining_sup_rotatedPetz' [Nonempty B]
    {σ : Matrix (B × C) (B × C) ℂ} (hσ : σ.PosDef) {D : ℕ} (e : A × (B × C) ≃ Fin D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (ρAB : Matrix (A × B) (A × B) ℂ) (hρAB : ρAB.PosSemidef) :
    ∃ R' : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ, IsKrausCPTP R' ∧ ∀ t : ℝ,
      fidelity ρ (Matrix.reindex e e (rotatedPetzId hσ A t ρAB)) ≤
        fidelity ρ (Matrix.reindex e e (Matrix.idTensorMapLM (δ := A) R' ρAB)) := by
  have hJ : ContinuousOn (fun R : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ =>
      fidelity ρ (Matrix.reindex e e (Matrix.idTensorMapLM (δ := A) R ρAB)))
      {R | IsKrausCPTP R} := by
    refine (continuousOn_fidelity_right ρ).comp
      ((continuous_id.matrix_submatrix _ _).comp
        (continuous_idTensorMapLM_apply ρAB)).continuousOn ?_
    intro R hR
    exact ((Matrix.idTensorMapLM_isKrausCPTP hR).map_posSemidef hρAB).submatrix e.symm |>.nonneg
  obtain ⟨R', hR', hle, -⟩ := exists_channel_attaining_iSup (fun t : ℝ => rotatedPetz hσ t)
    (rotatedPetz_isKrausCPTP hσ) _ hJ
  exact ⟨R', hR', hle⟩

/-- **A single recovery channel dominating all rotated Petz maps** (channel `A × B → A × (B × C)`
form, of the form `id_A ⊗ R'`): see `exists_recovery_attaining_sup_rotatedPetz'`. -/
theorem exists_recovery_attaining_sup_rotatedPetz [Nonempty B]
    {σ : Matrix (B × C) (B × C) ℂ} (hσ : σ.PosDef) {D : ℕ} (e : A × (B × C) ≃ Fin D)
    (ρ : Matrix (Fin D) (Fin D) ℂ) (ρAB : Matrix (A × B) (A × B) ℂ) (hρAB : ρAB.PosSemidef) :
    ∃ R : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix (A × (B × C)) (A × (B × C)) ℂ,
      IsKrausCPTP R ∧ (∃ R' : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ, IsKrausCPTP R' ∧
        R = Matrix.idTensorMapLM (δ := A) R') ∧ ∀ t : ℝ,
      fidelity ρ (Matrix.reindex e e (rotatedPetzId hσ A t ρAB)) ≤
        fidelity ρ (Matrix.reindex e e (R ρAB)) := by
  obtain ⟨R', hR', h⟩ := exists_recovery_attaining_sup_rotatedPetz' hσ e ρ ρAB hρAB
  exact ⟨_, Matrix.idTensorMapLM_isKrausCPTP hR', ⟨R', hR', rfl⟩, h⟩

end Petz

end ExtendibilityPaper.Recovery

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Recovery.continuousOn_fidelity_right,
      ``ExtendibilityPaper.Recovery.isCompact_krausCPTP,
      ``ExtendibilityPaper.Recovery.exists_channel_attaining_sup,
      ``ExtendibilityPaper.Recovery.exists_channel_attaining_iSup,
      ``ExtendibilityPaper.Recovery.continuousOn_fidelity_channel,
      ``ExtendibilityPaper.Recovery.exists_recovery_attaining_sup_rotatedPetz',
      ``ExtendibilityPaper.Recovery.exists_recovery_attaining_sup_rotatedPetz] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
