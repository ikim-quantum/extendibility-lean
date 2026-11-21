import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuit

/-!
# Reference growth in ambient dimension one, and in every dimension

Manuscript reference: Proposition `prop:ball-unique-0` in dimension one.

A compact connected subset of the line is a closed ball. If it has two-sided
tangent balls of radius `R`, its radius is at least `R`, so the round-ball
circuit gives reference growth at radius `R`. Together with the tent circuit
in dimension at least two, every compact connected region with two-sided
tangent balls of radius `R` has reference growth at radius `R`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Geometry Geometry.TameGrowth Geometry.MicroRecipe
open EmbeddedReferenceGraph EmbeddedReferenceGate

/-- The distance of the line is the distance of coordinates. -/
theorem ambientOne_dist (x y : Ambient 1) : dist x y = |x 0 - y 0| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, Real.dist_eq, abs_abs]

theorem ambientOne_single_apply (s : ℝ) : (EuclideanSpace.single (0 : Fin 1) s : Ambient 1) 0 = s := by
  simp

/-- A compact connected subset of the line is a closed ball. -/
theorem exists_closedBall_eq_of_line {Y : Set (Ambient 1)} (hYc : IsCompact Y)
    (hconn : IsConnected Y) : ∃ c : Ambient 1, ∃ S : ℝ, 0 ≤ S ∧ Y = closedBall c S := by
  have hφ : Isometry (fun x : Ambient 1 => x 0) :=
    Isometry.of_dist_eq (fun x y => by rw [Real.dist_eq, ambientOne_dist])
  obtain ⟨a, b, himg⟩ : ∃ a b : ℝ, (fun x : Ambient 1 => x 0) '' Y = Icc a b :=
    ⟨_, _, eq_Icc_of_connected_compact (hconn.image _ hφ.continuous.continuousOn)
      (hYc.image hφ.continuous)⟩
  have hx : ∀ x : Ambient 1, x ∈ Y ↔ x 0 ∈ Icc a b := by
    intro x
    rw [← himg]
    constructor
    · exact fun hxY => ⟨x, hxY, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := hφ.injective hyx
      exact hyx' ▸ hy
  obtain ⟨y, hy⟩ := hconn.nonempty
  have hab := (hx y).mp hy
  refine ⟨EuclideanSpace.single (0 : Fin 1) ((a+b)/2), (b-a)/2, by linarith [hab.1, hab.2], ?_⟩
  ext x
  rw [hx x, mem_closedBall, ambientOne_dist, ambientOne_single_apply, abs_le, mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- A ball inside a closed ball of the line has at most its radius. -/
theorem le_of_ball_subset_closedBall_line {z c : Ambient 1} {R S : ℝ} (hS : 0 ≤ S)
    (hsub : ball z R ⊆ closedBall c S) : R ≤ S := by
  by_contra hlt
  push Not at hlt
  have hs0 : 0 ≤ (S + R)/2 := by linarith
  have hp : (EuclideanSpace.single (0 : Fin 1) (z 0 + (S + R)/2) : Ambient 1) ∈ ball z R := by
    rw [mem_ball, ambientOne_dist, ambientOne_single_apply, add_sub_cancel_left,
      abs_of_nonneg hs0]
    linarith
  have hm : (EuclideanSpace.single (0 : Fin 1) (z 0 - (S + R)/2) : Ambient 1) ∈ ball z R := by
    rw [mem_ball, ambientOne_dist, ambientOne_single_apply, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg hs0]
    linarith
  have hp' := hsub hp
  have hm' := hsub hm
  rw [mem_closedBall, ambientOne_dist, ambientOne_single_apply] at hp' hm'
  have h1 := (abs_le.mp hp').2
  have h2 := (abs_le.mp hm').1
  linarith

/-- A compact connected region of the line with two-sided tangent balls of
radius `R` is a closed ball of radius at least `R`. -/
theorem exists_closedBall_eq_of_twoSidedBalls_line {Y : Set (Ambient 1)}
    {ν : Ambient 1 → Ambient 1} {R : ℝ} (h : TwoSidedBalls Y ν R) (hYc : IsCompact Y)
    (hconn : IsConnected Y) : ∃ c : Ambient 1, ∃ S : ℝ, R ≤ S ∧ Y = closedBall c S := by
  obtain ⟨c, S, hS, hY⟩ := exists_closedBall_eq_of_line hYc hconn
  have hne : (frontier Y).Nonempty := by
    rw [nonempty_frontier_iff]
    refine ⟨hconn.nonempty, fun huniv => ?_⟩
    have hmem : (EuclideanSpace.single (0 : Fin 1) (c 0 + S + 1) : Ambient 1) ∈ Y := by
      rw [huniv]
      exact mem_univ _
    rw [hY, mem_closedBall, ambientOne_dist, ambientOne_single_apply] at hmem
    have := (abs_le.mp hmem).2
    linarith
  obtain ⟨q, hq⟩ := hne
  have hin := h.ballIn q hq
  rw [hY] at hin
  exact ⟨c, S, le_of_ball_subset_closedBall_line hS hin, hY⟩

/-- **Reference growth on the line.** -/
theorem hasReferenceGrowth_of_twoSidedBalls_line {Y : Set (Ambient 1)}
    {ν : Ambient 1 → Ambient 1} {R : ℝ} (h : TwoSidedBalls Y ν R) (hYc : IsCompact Y)
    (hconn : IsConnected Y) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ R/(294912*(packingBound 1 32 : ℝ)^2)) :
    HasReferenceGrowth (standardScheduledConfigurations 1 micro R) R
      (scheduleGrowth (packingBound 1 32) (macroNetScale R)) Y := by
  obtain ⟨c, S, hRS, rfl⟩ := exists_closedBall_eq_of_twoSidedBalls_line h hYc hconn
  exact hasReferenceGrowth_closedBall c h.pos hRS hmicro hmicroMax

/-- **Reference growth at the tame radius, in every dimension.** A compact
connected region with two-sided tangent balls of radius `R` has reference
growth at radius `R` in the fixed standard family. -/
theorem hasReferenceGrowth_of_twoSidedBalls_connected {d : ℕ} [NeZero d]
    {Y : Set (Ambient d)} {ν : Ambient d → Ambient d} {R : ℝ} (h : TwoSidedBalls Y ν R)
    (hYc : IsCompact Y) (hconn : IsConnected Y) {micro : ℝ} (hmicro : 0 < micro)
    (hmicroMax : micro ≤ R/(294912*(packingBound d 32 : ℝ)^2)) :
    HasReferenceGrowth (standardScheduledConfigurations d micro R) R
      (scheduleGrowth (packingBound d 32) (macroNetScale R)) Y := by
  have hd0 := NeZero.ne d
  rcases (by omega : d = 1 ∨ 2 ≤ d) with h1 | hd
  · subst h1
    exact hasReferenceGrowth_of_twoSidedBalls_line h hYc hconn hmicro hmicroMax
  · apply hasReferenceGrowth_of_twoSidedBalls hd h hYc.isClosed hYc.isBounded hmicro
    rwa [scheduleMicro_macroNetScale_eq]

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.exists_closedBall_eq_of_twoSidedBalls_line,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.hasReferenceGrowth_of_twoSidedBalls_line,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceTent.hasReferenceGrowth_of_twoSidedBalls_connected] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
