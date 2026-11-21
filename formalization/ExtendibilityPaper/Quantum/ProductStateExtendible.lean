import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.Quantum.GeometricFiniteSource

/-!
# Non-vacuity of the microscopic extendibility hypotheses

The main theorems assume microscopic extendibility (`GlobalSource.IsExtendible`,
`Admission.IsReferenceExtendible`, `FiniteSource.IsExtendible`) of a global state
over a family of configurations.  This module shows that these hypotheses are
satisfiable: the pure product state, all of whose sites sit in a fixed basis
vector, is extendible for *every* family of configurations.

The point is that the recovery test is carried out on the canonical purification
of the full BCDE reference, so a recovery channel `BE → BC` that merely prepares
a fresh copy of a mixed factor on `C` would fail to reproduce its correlations
with the purifying system.  For a pure (rank-one) reference nothing is
correlated with the purifier, and the replacement channel
`ρ ↦ tr(ρ) · out(σ)` works.
-/

noncomputable section
open scoped ComplexOrder Matrix
open Matrix

namespace ExtendibilityPaper

variable {A B C : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C]

/-- The replacement map `X ↦ tr X • τ`. -/
def replaceMap (A : Type*) [Fintype A] [DecidableEq A] (τ : Operator B) :
    Operator A →ₗ[ℂ] Operator B :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight τ

omit [Fintype B] [DecidableEq B] in
@[simp] theorem replaceMap_apply (τ : Operator B) (X : Operator A) :
    replaceMap A τ X = X.trace • τ := rfl

/-- The replacement map is completely positive for positive `τ`. -/
theorem isKrausCP_replace {τ : Operator B} (hτ : τ.PosSemidef) :
    IsKrausCP (replaceMap A τ) := by
  set S : Operator B := hτ.isHermitian.cfc Real.sqrt with hS
  have hSS : S * S = τ := hτ.cfc_sqrt_mul_self
  have hSh : Sᴴ = S := hτ.cfc_sqrt_isHermitian.eq
  let K : A × B → Matrix B A ℂ := fun p => S * (single p.2 p.1 1 : Matrix B A ℂ)
  have hK : ∀ X : Operator A, replaceMap A τ X = ∑ p, K p * X * (K p)ᴴ := by
    intro X
    have h1 : ∀ p : A × B, K p * X * (K p)ᴴ = S * (single p.2 p.2 (X p.1 p.1) : Operator B) * S := by
      intro p
      simp only [K, conjTranspose_mul, conjTranspose_single, hSh, star_one]
      have : S * (single p.2 p.1 1 : Matrix B A ℂ) * X * ((single p.1 p.2 1 : Matrix A B ℂ) * S) =
          S * ((single p.2 p.1 1 : Matrix B A ℂ) * X * (single p.1 p.2 1 : Matrix A B ℂ)) * S := by
        simp only [Matrix.mul_assoc]
      rw [this, Matrix.single_mul_mul_single]
      simp
    simp_rw [h1]
    rw [Fintype.sum_prod_type]
    ext a b
    simp only [replaceMap_apply, Matrix.smul_apply, Matrix.sum_apply, mul_apply, single_apply,
      Finset.sum_mul, Matrix.trace, diag_apply]
    rw [← hSS]
    simp only [mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero,
      zero_mul]
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  obtain ⟨e⟩ := Nonempty.intro (Fintype.equivFin (A × B))
  refine ⟨Fintype.card (A × B), fun m => K (e.symm m), fun X => ?_⟩
  rw [hK X]
  exact (Equiv.sum_comp e.symm (fun p => K p * X * (K p)ᴴ)).symm

/-- The channel `ρ ↦ tr(ρ) · τ` that discards its input and prepares `τ`. -/
def QChannel.replace (A : Type*) [Fintype A] [DecidableEq A] (τ : QState B) : QChannel A B where
  toLinearMap := replaceMap A τ.val
  cptp := isKrausCPTP_of_isKrausCP_trace_preserving (isKrausCP_replace τ.positive)
    (fun X => by simp [Matrix.trace_smul, τ.trace_one])

/-- The pure state at a basis vector. -/
def pureState (x₀ : A) : QState A where
  val := single x₀ x₀ 1
  positive := by
    have h : (single x₀ x₀ (1 : ℂ) : Operator A) =
        vecMulVec (Pi.single x₀ (1 : ℂ)) (star (Pi.single x₀ (1 : ℂ))) := by
      ext a b
      simp only [single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
      split_ifs <;> simp_all
    rw [h]; exact posSemidef_vecMulVec_self_star _
  trace_one := by simp

/-- The support projection of a basis-vector state is the rank-one coordinate projector. -/
theorem supportProj_pureState (x₀ : A) :
    (pureState x₀).positive.supportProj = single x₀ x₀ 1 := by
  set P := (pureState x₀).positive.supportProj with hP
  have hPE : P * single x₀ x₀ 1 = single x₀ x₀ 1 :=
    (pureState x₀).positive.supportProj_mul_self
  have hcol : ∀ j, P *ᵥ Pi.single j 1 = (single x₀ x₀ 1 : Operator A) *ᵥ Pi.single j 1 := by
    intro j
    by_cases hj : j = x₀
    · subst hj
      have he : (single j j 1 : Operator A) *ᵥ Pi.single j 1 = Pi.single j 1 := by
        ext a; simp [Matrix.mulVec, dotProduct, single_apply, Pi.single_apply, eq_comm]
      have h2 : P *ᵥ Pi.single j 1 = P *ᵥ ((single j j 1 : Operator A) *ᵥ Pi.single j 1) := by
        rw [he]
      rw [h2, mulVec_mulVec, hPE]
    · have he : (single x₀ x₀ 1 : Operator A) *ᵥ Pi.single j 1 = 0 := by
        ext a; simp [Matrix.mulVec, dotProduct, single_apply, Pi.single_apply, ite_and, Ne.symm hj]
      rw [he]
      exact (pureState x₀).positive.supportProj_mulVec_eq_zero_of_mulVec_eq_zero _ he
  ext i j
  simpa [mulVec_single_one] using congrFun (hcol j) i

/-- Recovery for a basis-vector reference, for arbitrary channel readouts: discard the
input and prepare the output marginal.  This is the case in which nothing is correlated
with the purifying system. -/
theorem recoveryFor_pureState (x₀ : A) (input : QChannel A B) (output : QChannel A C) :
    RecoveryFor (pureState x₀) input output
      (QChannel.replace B (output.mapState (pureState x₀))) := by
  unfold RecoveryFor
  rw [purification_test_iff_support]
  intro X hX
  rw [supportProj_pureState] at hX
  have hXc : X = X x₀ x₀ • (single x₀ x₀ 1 : Operator A) := by
    rw [← hX, Matrix.single_mul_mul_single]
    simp [smul_single]
  have hE : (QChannel.replace B (output.mapState (pureState x₀))).toLinearMap
      (input.toLinearMap (single x₀ x₀ 1)) = output.toLinearMap (single x₀ x₀ 1) := by
    show (input.toLinearMap (single x₀ x₀ 1)).trace • (output.toLinearMap (single x₀ x₀ 1))
      = _
    rw [input.cptp.trace_map]
    simp
  rw [hXc]
  simp only [QChannel.comp, map_smul, LinearMap.comp_apply]
  rw [hE]

/-- Any state supported on a single basis vector is extendible for every readout pair. -/
theorem locallyRecoverable_pureState (x₀ : A) (input : QChannel A B)
    (output : QChannel A C) : LocallyRecoverable (pureState x₀) input output :=
  ⟨_, recoveryFor_pureState x₀ input output⟩



namespace FiniteSystem

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The product configuration `⊗_{i ∈ s} |x i⟩` on a finite region. -/
def productBasis (x : ∀ i, H i) (s : Finset Ω) : Basis H s := fun i => x i

/-- Restricting a basis-vector state gives the basis-vector state of the restricted vector. -/
theorem restrictState_pureState {s t : Finset Ω} (h : t ⊆ s) (x : Basis H s) :
    restrictState h (pureState x) = pureState (fun i : t => x ⟨i.val, h i.property⟩) := by
  apply QState.ext
  ext a b
  show (restriction h).toLinearMap (single x x 1) a b = _
  rw [restriction_apply]
  have hx : x = paste h (fun i : t => x ⟨i.val, h i.property⟩)
      (fun i : (s \ t : Finset Ω) =>
        x ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩) :=
    ((split h).symm_apply_apply x).symm
  set xt : Basis H t := fun i : t => x ⟨i.val, h i.property⟩
  set z₀ : Basis H (s \ t) := fun i => x ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩
  have key : ∀ (u : Basis H t) (z : Basis H (s \ t)),
      x = paste h u z ↔ u = xt ∧ z = z₀ := by
    intro u z
    constructor
    · intro hu
      have := congrArg (split h) hu.symm
      have h2 : split h (paste h u z) = (u, z) := (split h).apply_symm_apply (u, z)
      rw [h2] at this
      exact Prod.mk.inj this
    · rintro ⟨rfl, rfl⟩
      exact hx
  simp only [single_apply, key]
  show _ = (single xt xt (1 : ℂ) : Operator _) a b
  simp only [single_apply]
  have hc : ∀ z : Basis H (s \ t), ((a = xt ∧ z = z₀) ∧ b = xt ∧ z = z₀) ↔
      ((a = xt ∧ b = xt) ∧ z = z₀) := fun z => by tauto
  simp_rw [hc, ite_and]
  by_cases ha : a = xt <;> by_cases hb : b = xt <;>
    simp [ha, hb, eq_comm, Finset.sum_ite_eq']

end FiniteSystem


section Global

variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- The pure product global state `⊗_i |x i⟩`: a compatible family of actual finite
density matrices, each a basis-vector state. -/
def productState (x : ∀ i, H i) : GlobalState H where
  state s := pureState (FiniteSystem.productBasis x s)
  consistent {s t} h := by
    rw [FiniteSystem.restrictState_pureState h]
    rfl

/-- A single configuration is extendible for the pure product state. -/
theorem productState_extendible (x : ∀ i, H i) (p : FiniteLocalAxioms.Configuration Ω) :
    p.Extendible H ((productState x).state p.support) :=
  locallyRecoverable_pureState _ _ _

/-- Finite-patch version: every family is recovered on every available source. -/
theorem productState_finitePatchA1 (x : ∀ i, H i) (V : Finset Ω)
    (Λ : Set (FiniteLocalAxioms.Configuration Ω)) :
    FiniteLocalAxioms.FinitePatchA1 H V ((productState x).state V) Λ := by
  intro p _ hp
  have : p.reference H hp ((productState x).state V) = (productState x).state p.support :=
    (productState x).consistent hp
  rw [this]
  exact productState_extendible x p

end Global

namespace Geometry.MicroRecipe.GlobalSource

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E}

/-- The all-zero product state of an ambient spin system: every site is in its
first basis vector (site dimensions are positive). -/
def zeroState (H : AmbientSpinSystem.{u,v} E) : GlobalState H.siteBasis :=
  productState (fun i => (⟨0, H.dim_pos i⟩ : Fin (H.dim i)))

/-- Non-vacuity of `GlobalSource.IsExtendible`: the pure product state is
extendible over every family of configurations. -/
theorem productState_isExtendible (x : ∀ i, H.siteBasis i) (Γ : Set (Configuration E)) :
    IsExtendible (productState x) Γ :=
  fun _ _ _ => locallyRecoverable_pureState _ _ _

/-- The all-zero product state is extendible over every family. -/
theorem zeroState_isExtendible (Γ : Set (Configuration E)) :
    IsExtendible (zeroState H) Γ :=
  productState_isExtendible _ Γ

/-- Non-vacuity of the ball-data hypothesis `Admission.IsReferenceExtendible`,
for the ball data of the all-zero product state, any radius, domain and family. -/
theorem zeroState_isReferenceExtendible (R : ℝ) (U : Set E) (Γ : Set (Configuration E)) :
    Admission.IsReferenceExtendible
      (BallDataOn.ofGlobalState (U := U) (R := R) (zeroState H)) Γ :=
  (zeroState_isExtendible Γ).ofGlobalState R U

/-- Non-vacuity of the finite-source hypothesis `FiniteSource.IsExtendible` for the
restriction of the all-zero product state to any bounded source. -/
theorem zeroState_finiteSource_isExtendible {V : Set E} (hV : Bornology.IsBounded V)
    (Γ : Set (Configuration E)) :
    FiniteSource.IsExtendible hV ((zeroState H).state (H.regionSites V hV)) Γ :=
  (zeroState_isExtendible Γ).finiteSource hV

end Geometry.MicroRecipe.GlobalSource

open Geometry Geometry.MicroRecipe in
/-- Non-vacuity of the scheduled microscopic premise `MicroExtendible` (and hence, by
unfolding the abbreviation `ManuscriptMicroExtendible`, of the manuscript's premise
over `manuscriptConfigurations n D micro r`) in every ambient dimension. -/
theorem zeroState_microExtendible {d : ℕ} (H : AmbientSpinSystem.{0,u_1} (Ambient d))
    (micro r : ℝ) : MicroExtendible H (GlobalSource.zeroState H) micro r :=
  GlobalSource.zeroState_isExtendible _

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.recoveryFor_pureState,
      ``ExtendibilityPaper.locallyRecoverable_pureState,
      ``ExtendibilityPaper.productState_finitePatchA1,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.productState_isExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.zeroState_isExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.zeroState_isReferenceExtendible,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GlobalSource.zeroState_finiteSource_isExtendible,
      ``ExtendibilityPaper.zeroState_microExtendible] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
