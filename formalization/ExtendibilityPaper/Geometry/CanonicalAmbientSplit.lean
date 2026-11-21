import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Algebra.BigOperators.Fin

/-!
# The canonical horizontal and last-coordinate split

The horizontal factor consists of the first d coordinates, and the vertical
factor is the last coordinate. This is an isometry for the Euclidean product
norm, so the coordinate hemispheres and equator are preserved literally.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.CanonicalAmbientSplit

/-- Split off exactly the last Euclidean coordinate. -/
def split (d : ℕ) : Ambient (d+1) ≃ₗᵢ[ℝ] WithLp 2 (Ambient d × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin d => x i.castSucc), x (Fin.last d))
  invFun p := WithLp.toLp 2 (Fin.lastCases p.snd (fun i => p.fst i))
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · ext i
      simp
    · simp
  map_add' x y := by rfl
  map_smul' c x := by rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    simp
    rfl

theorem split_fst (d : ℕ) (x : Ambient (d+1)) :
    (split d x).fst = WithLp.toLp 2 (fun i : Fin d => x i.castSucc) := rfl

@[simp] theorem split_fst_apply (d : ℕ) (x : Ambient (d+1)) (i : Fin d) :
    (split d x).fst i = x i.castSucc := rfl

@[simp] theorem split_snd (d : ℕ) (x : Ambient (d+1)) :
    (split d x).snd = x (Fin.last d) := rfl

/-- The inverse appends the vertical coordinate at the last index. -/
theorem split_symm_apply (d : ℕ) (p : WithLp 2 (Ambient d × ℝ)) :
    (split d).symm p = WithLp.toLp 2 (Fin.lastCases p.snd (fun i => p.fst i)) := rfl

@[simp] theorem split_symm_castSucc (d : ℕ) (p : WithLp 2 (Ambient d × ℝ)) (i : Fin d) :
    (split d).symm p i.castSucc = p.fst i := by
  simp [split_symm_apply]

@[simp] theorem split_symm_last (d : ℕ) (p : WithLp 2 (Ambient d × ℝ)) :
    (split d).symm p (Fin.last d) = p.snd := by
  simp [split_symm_apply]

@[simp] theorem norm_split (d : ℕ) (x : Ambient (d+1)) : ‖split d x‖ = ‖x‖ :=
  (split d).norm_map x

/-- The ordinary Pythagorean identity with the literal last coordinate. -/
theorem norm_sq (d : ℕ) (x : Ambient (d+1)) :
    ‖x‖^2 = ‖(split d x).fst‖^2 + (x (Fin.last d))^2 := by
  rw [← norm_split d x, WithLp.prod_norm_sq_eq_of_L2]
  simp

@[simp] theorem image_ball (d : ℕ) (r : ℝ) :
    split d '' ball (0 : Ambient (d+1)) r = ball 0 r := by
  simpa only [map_zero] using (split d).image_ball 0 r

@[simp] theorem image_closedBall (d : ℕ) (r : ℝ) :
    split d '' closedBall (0 : Ambient (d+1)) r = closedBall 0 r := by
  simpa only [map_zero] using (split d).image_closedBall 0 r

@[simp] theorem image_sphere (d : ℕ) (r : ℝ) :
    split d '' sphere (0 : Ambient (d+1)) r = sphere 0 r := by
  simpa only [map_zero] using (split d).image_sphere 0 r

private theorem image_sphere_coordinate (d : ℕ) (r : ℝ) (P : ℝ → Prop) :
    split d '' {x : Ambient (d+1) | x ∈ sphere 0 r ∧ P (x (Fin.last d))} =
      {p : WithLp 2 (Ambient d × ℝ) | p ∈ sphere 0 r ∧ P p.snd} := by
  ext p
  constructor
  · rintro ⟨x,⟨hx,hP⟩,rfl⟩
    exact ⟨by simpa only [mem_sphere_zero_iff_norm,norm_split] using hx,hP⟩
  · rintro ⟨hp,hP⟩
    refine ⟨(split d).symm p,⟨?_,?_⟩,(split d).apply_symm_apply p⟩
    · simpa only [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map] using hp
    · simpa only [split_symm_last] using hP

/-- The closed lower coordinate hemisphere maps onto the lower product hemisphere. -/
theorem image_lowerHemisphere (d : ℕ) :
    split d '' {x : Ambient (d+1) | x ∈ sphere 0 1 ∧ x (Fin.last d) ≤ 0} =
      {p : WithLp 2 (Ambient d × ℝ) | p ∈ sphere 0 1 ∧ p.snd ≤ 0} :=
  image_sphere_coordinate d 1 (fun t => t≤0)

/-- The closed upper coordinate hemisphere maps onto the upper product hemisphere. -/
theorem image_upperHemisphere (d : ℕ) :
    split d '' {x : Ambient (d+1) | x ∈ sphere 0 1 ∧ 0 ≤ x (Fin.last d)} =
      {p : WithLp 2 (Ambient d × ℝ) | p ∈ sphere 0 1 ∧ 0 ≤ p.snd} :=
  image_sphere_coordinate d 1 (fun t => 0≤t)

/-- The entire coordinate equator remains exactly at vertical coordinate zero. -/
theorem image_equator (d : ℕ) :
    split d '' {x : Ambient (d+1) | x ∈ sphere 0 1 ∧ x (Fin.last d) = 0} =
      {p : WithLp 2 (Ambient d × ℝ) | p ∈ sphere 0 1 ∧ p.snd = 0} :=
  image_sphere_coordinate d 1 (fun t => t=0)

end ExtendibilityPaper.Geometry.CanonicalAmbientSplit

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_fst,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_fst_apply,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_snd,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_symm_apply,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_symm_castSucc,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.split_symm_last,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.norm_split,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.norm_sq,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_ball,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_closedBall,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_sphere,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_lowerHemisphere,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_upperHemisphere,
      ``ExtendibilityPaper.Geometry.CanonicalAmbientSplit.image_equator] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
