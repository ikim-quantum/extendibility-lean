import ExtendibilityPaper.Geometry.SmoothLevelNormal
import Mathlib.Topology.Order.Compact

/-! # Actual unit normals of smooth families of regular levels

Spatial differentiation, the Riesz representative, and normalization produce
the actual normal family. Joint smoothness and continuity of its spatial
derivative are derived at regular points. Compactness then bounds that actual
derivative uniformly, without a supplied smooth-normal-family hypothesis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff

namespace ExtendibilityPaper.Geometry.SmoothLevelFamily

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The actual derivative with respect to the spatial variable alone. -/
def spatialDerivative (f : P×E→ℝ) (p : P×E) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z => f (p.1,z)) p.2

/-- The actual Riesz representative of the spatial derivative. -/
def scalarGradient (f : P×E→ℝ) (p : P×E) : E :=
  SmoothLevel.scalarGradient (fun z => f (p.1,z)) p.2

/-- The actual unit normal, with the original zero convention at singular points. -/
def normal (f : P×E→ℝ) (p : P×E) : E :=
  SmoothLevel.normal (fun z => f (p.1,z)) p.2

/-- The spatial derivative of the actual normal of each level function. -/
def normalDerivative (f : P×E→ℝ) (p : P×E) : E →L[ℝ] E :=
  fderiv ℝ (SmoothLevel.normal (fun z => f (p.1,z))) p.2

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
@[simp] theorem norm_scalarGradient (f : P×E→ℝ) (p : P×E) :
    ‖scalarGradient f p‖=‖spatialDerivative f p‖ :=
  SmoothLevel.norm_scalarGradient _ _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The spatial derivative in its actual unit-normal direction is positive
and equals its operator norm at every regular point. -/
theorem spatialDerivative_normal (f : P×E→ℝ) (p : P×E)
    (hp : 0<‖spatialDerivative f p‖) :
    spatialDerivative f p (normal f p)=‖spatialDerivative f p‖ := by
  change (fderiv ℝ (fun z => f (p.1,z)) p.2)
    (‖SmoothLevel.scalarGradient (fun z => f (p.1,z)) p.2‖⁻¹ •
      SmoothLevel.scalarGradient (fun z => f (p.1,z)) p.2)=_
  rw [map_smul,smul_eq_mul,← SmoothLevel.inner_scalarGradient,
    real_inner_self_eq_norm_sq,SmoothLevel.norm_scalarGradient]
  change ‖spatialDerivative f p‖⁻¹ * ‖spatialDerivative f p‖^2=‖spatialDerivative f p‖
  field_simp

omit [CompleteSpace E] in
theorem contDiff_spatialDerivative {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spatialDerivative f) := by
  have h : ContDiff ℝ ∞ (fun q : (P×E)×E => f (q.1.1,q.2)) :=
    hf.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

theorem contDiff_scalarGradient {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarGradient f) :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_spatialDerivative hf)

/-- Joint smoothness is derived at every spatially regular point. -/
theorem contDiffAt_normal {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) {p : P×E}
    (hp : 0<‖spatialDerivative f p‖) : ContDiffAt ℝ ∞ (normal f) p := by
  have hg := (contDiff_scalarGradient hf).contDiffAt (x:=p)
  have hne : scalarGradient f p≠0 := norm_ne_zero_iff.mp (by
    rw [norm_scalarGradient]
    exact hp.ne')
  exact ((hg.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hg

omit [CompleteSpace E] in
theorem isOpen_regular {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) :
    IsOpen {p : P×E | 0<‖spatialDerivative f p‖} :=
  isOpen_lt continuous_const (contDiff_spatialDerivative hf).continuous.norm

theorem contDiffOn_normal {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) {U : Set (P×E)}
    (hU : ∀p∈U, 0<‖spatialDerivative f p‖) : ContDiffOn ℝ ∞ (normal f) U :=
  fun p hp => (contDiffAt_normal hf (hU p hp)).contDiffWithinAt

/-- Spatial differentiation of the actual jointly smooth normal remains
jointly smooth near every regular point. -/
theorem contDiffAt_normalDerivative {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) {p : P×E}
    (hp : 0<‖spatialDerivative f p‖) : ContDiffAt ℝ ∞ (normalDerivative f) p := by
  have h : ContDiffAt ℝ ∞ (fun q : (P×E)×E => normal f (q.1.1,q.2)) (p,p.2) :=
    (contDiffAt_normal hf hp).comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact h.fderiv contDiffAt_snd (by simp)

theorem continuousAt_normalDerivative {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f) {p : P×E}
    (hp : 0<‖spatialDerivative f p‖) : ContinuousAt (normalDerivative f) p :=
  (contDiffAt_normalDerivative hf hp).continuousAt

theorem continuousOn_normalDerivative {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set (P×E)} (hreg : ∀p∈K, 0<‖spatialDerivative f p‖) :
    ContinuousOn (normalDerivative f) K :=
  fun p hp => (continuousAt_normalDerivative hf (hreg p hp)).continuousWithinAt

/-- One positive constant bounds the actual spatial normal derivative on
any compact set of regular parameter-position pairs. -/
theorem exists_pos_bound_normalDerivative {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set (P×E)} (hK : IsCompact K)
    (hreg : ∀p∈K, 0<‖spatialDerivative f p‖) :
    ∃ B : ℝ, 0<B ∧ ∀p∈K, ‖normalDerivative f p‖≤B := by
  obtain ⟨M,hM⟩ := hK.bddAbove_image (continuousOn_normalDerivative hf hreg).norm
  refine ⟨max 1 M,lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro p hp
  exact (hM ⟨p,hp,rfl⟩).trans (le_max_right _ _)

/-- The bound is stated literally with the original single-level normal
and its spatial Fréchet derivative. -/
theorem exists_pos_bound_fderiv_normal {f : P×E→ℝ} (hf : ContDiff ℝ ∞ f)
    {K : Set (P×E)} (hK : IsCompact K)
    (hreg : ∀p∈K, 0<‖fderiv ℝ (fun z => f (p.1,z)) p.2‖) :
    ∃ B : ℝ, 0<B ∧ ∀p∈K,
      ‖fderiv ℝ (SmoothLevel.normal (fun z => f (p.1,z))) p.2‖≤B :=
  exists_pos_bound_normalDerivative hf hK hreg

end ExtendibilityPaper.Geometry.SmoothLevelFamily

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.norm_scalarGradient,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.spatialDerivative_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiff_spatialDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiff_scalarGradient,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.isOpen_regular,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffOn_normal,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.contDiffAt_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.continuousAt_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.continuousOn_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_pos_bound_normalDerivative,
      ``ExtendibilityPaper.Geometry.SmoothLevelFamily.exists_pos_bound_fderiv_normal] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
