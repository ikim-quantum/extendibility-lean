import ExtendibilityPaper.Geometry.OutwardNormal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Algebraic local formula and smooth dependence of outward normals

In fixed boundary coordinates, an invertible immersion differential transports
the boundary hyperplane. Its unit normal is the normalized negative inverse
adjoint of the inward conormal. The regularity theorem below derives normal
regularity from differential regularity and pointwise geometric certificates;
it never assumes continuity of the chosen normals. Identifying these fixed
coordinate certificates for a raw manifold family is a separate interface.
-/
noncomputable section
namespace ExtendibilityPaper.Geometry.OutwardNormalFamily
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The inverse adjoint transports the inward unit conormal. -/
def conormal (A : V ≃L[ℝ] E) (k : V) : E := A.symm.toContinuousLinearMap.adjoint k

theorem conormal_inner (A : V ≃L[ℝ] E) (k v : V) :
    inner ℝ (conormal A k) (A v) = inner ℝ k v := by
  rw [conormal, ContinuousLinearMap.adjoint_inner_left]
  simp

theorem conormal_ne_zero (A : V ≃L[ℝ] E) {k : V} (hk : ‖k‖ = 1) : conormal A k ≠ 0 := by
  intro hz
  have h := conormal_inner A k k
  rw [hz, inner_zero_left, real_inner_self_eq_norm_sq, hk] at h
  norm_num at h

/-- Tangency and the inward sign determine the literal normalized formula. -/
theorem normal_eq_formula (A : V ≃L[ℝ] E) {k : V} (hk : ‖k‖ = 1) {n : E}
    (hn : ‖n‖ = 1) (horth : ∀ v, inner ℝ k v = 0 → inner ℝ (A v) n = 0)
    (hinward : inner ℝ (A k) n ≤ 0) :
    n = -(‖conormal A k‖⁻¹ • conormal A k) := by
  let c := inner ℝ (A k) n
  have hkk : inner ℝ k k = 1 := by rw [real_inner_self_eq_norm_sq, hk]; norm_num
  have hc : n = c • conormal A k := by
    apply ext_inner_left ℝ
    intro y
    let v := A.symm y
    have ht : inner ℝ k (v - (inner ℝ k v) • k) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, hkk, mul_one, sub_self]
    have he := horth (v - (inner ℝ k v) • k) ht
    simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left] at he
    rw [real_inner_smul_right, real_inner_comm (conormal A k) y, conormal,
      ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ y n = c * inner ℝ k v
    have hAv : A v = y := A.apply_symm_apply y
    rw [hAv] at he
    dsimp only [c]
    nlinarith
  have hn' : (-c) * ‖conormal A k‖ = 1 := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_nonpos hinward] at hn
    exact hn
  have hnorm : ‖conormal A k‖ ≠ 0 := norm_ne_zero_iff.mpr (conormal_ne_zero A hk)
  have hscalar : c = -‖conormal A k‖⁻¹ := by
    have hh := (eq_div_iff hnorm).mpr hn'
    simpa using congrArg Neg.neg hh
  rw [hc, hscalar, neg_smul]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smoothness follows from smooth inversion, adjoint, evaluation, and normalization. -/
theorem contDiff_conormal {m : WithTop ℕ∞} (A : P → V ≃L[ℝ] E) (k : V)
    (hA : ContDiff ℝ m (fun p => (A p).toContinuousLinearMap)) :
    ContDiff ℝ m (fun p => conormal (A p) k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hi := (contDiffAt_map_inverse (A p)).comp p hA.contDiffAt
  have ha := (ContinuousLinearMap.adjoint : (E →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] E)).contDiff.contDiffAt.comp p hi
  have hh := ha.clm_apply (contDiffAt_const (c := k))
  simpa [conormal, ContinuousLinearMap.inverse] using hh

/-- Pointwise outward-normal certificates imply a smooth normal family.
There is no continuity or differentiability hypothesis on `n`. -/
theorem contDiff_normal {m : WithTop ℕ∞} (A : P → V ≃L[ℝ] E) {k : V} (hk : ‖k‖ = 1)
    (hA : ContDiff ℝ m (fun p => (A p).toContinuousLinearMap)) (n : P → E)
    (hn : ∀ p, ‖n p‖ = 1)
    (horth : ∀ p v, inner ℝ k v = 0 → inner ℝ (A p v) (n p) = 0)
    (hinward : ∀ p, inner ℝ (A p k) (n p) ≤ 0) : ContDiff ℝ m n := by
  have he : n = fun p => -(‖conormal (A p) k‖⁻¹ • conormal (A p) k) :=
    funext (fun p => normal_eq_formula (A p) hk (hn p) (horth p) (hinward p))
  rw [he]
  have hc := contDiff_conormal A k hA
  exact (((hc.norm ℝ (fun p => conormal_ne_zero (A p) hk)).inv
    (fun p => norm_ne_zero_iff.mpr (conormal_ne_zero (A p) hk))).smul hc).neg

/-- Local chart version: the certificates and derivative regularity are needed
only near the parameter under consideration. -/
theorem contDiffAt_normal {m : WithTop ℕ∞} (A : P → V ≃L[ℝ] E) {k : V} (hk : ‖k‖ = 1)
    {p : P} (hA : ContDiffAt ℝ m (fun q => (A q).toContinuousLinearMap) p) (n : P → E)
    (hgeom : ∀ᶠ q in nhds p, ‖n q‖ = 1 ∧
      (∀ v, inner ℝ k v = 0 → inner ℝ (A q v) (n q) = 0) ∧
      inner ℝ (A q k) (n q) ≤ 0) : ContDiffAt ℝ m n p := by
  have hi := (contDiffAt_map_inverse (A p)).comp p hA
  have ha := (ContinuousLinearMap.adjoint : (E →L[ℝ] V) ≃ₗᵢ[ℝ] (V →L[ℝ] E)).contDiff.contDiffAt.comp p hi
  have hc : ContDiffAt ℝ m (fun q => conormal (A q) k) p := by
    simpa [conormal, ContinuousLinearMap.inverse] using ha.clm_apply (contDiffAt_const (c := k))
  have hh := (((hc.norm ℝ (conormal_ne_zero (A p) hk)).inv
    (norm_ne_zero_iff.mpr (conormal_ne_zero (A p) hk))).smul hc).neg
  apply hh.congr_of_eventuallyEq
  filter_upwards [hgeom] with q hq
  exact normal_eq_formula (A q) hk hq.1 hq.2.1 hq.2.2

end ExtendibilityPaper.Geometry.OutwardNormalFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.OutwardNormalFamily.normal_eq_formula,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.contDiff_conormal,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.contDiff_normal,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.contDiffAt_normal] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
