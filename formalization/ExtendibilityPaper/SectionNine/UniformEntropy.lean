import ExtendibilityPaper.Quantum.ConditionalInformation
import ExtendibilityPaper.Quantum.AmbientSystem
import ExtendibilityPaper.Geometry.SmoothRegion

/-! The uniform entropy bound in Theorem 9.11 follows from the manuscript's
unit-ball Hilbert-dimension assumption even when the observation patch moves
arbitrarily far from the origin. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open Geometry Metric Set FiniteSystem MarkovTensor

theorem entropy_le_log_card {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] (ρ : QState A) :
    entropy ρ ≤ Real.log (Fintype.card A) := by
  let s := relabel (Fintype.equivFin A) ρ
  rw [← entropy_relabel (Fintype.equivFin A) ρ]
  exact vonNeumannEntropy_le_log_dim ⟨s.positive,s.trace_one⟩ Fintype.card_pos

variable {d : ℕ} (H : AmbientSpinSystem (Ambient d))

/-- Overlapping covering balls are allowed. Restricting a basis assignment
to each member, and filling any unused coordinates, is injective. -/
private theorem dimension_of_cover {J : Type*} [Fintype J] (X : Finset H.Site)
    (W : J → Finset H.Site) (cover : ∀ i ∈ X, ∃ j, i ∈ W j) (D : ℕ)
    (bound : ∀ j, Fintype.card (Basis H.siteBasis (W j)) ≤ D) :
    Fintype.card (Basis H.siteBasis X) ≤ D ^ Fintype.card J := by
  classical
  let read (x : Basis H.siteBasis X) (j : J) : Basis H.siteBasis (W j) :=
    fun i => if h : i.val ∈ X then x ⟨i.val,h⟩ else ⟨0,H.dim_pos i.val⟩
  have hinj : Function.Injective read := by
    intro x y he
    funext i
    obtain ⟨j,hj⟩ := cover i.val i.property
    have hh := congrFun (congrFun he j) ⟨i.val,hj⟩
    simpa [read,i.property] using hh
  calc
    _ ≤ Fintype.card (∀ j, Basis H.siteBasis (W j)) := Fintype.card_le_of_injective _ hinj
    _ = ∏ j, Fintype.card (Basis H.siteBasis (W j)) := Fintype.card_pi
    _ ≤ ∏ _ : J, D := Finset.prod_le_prod' fun j _ => bound j
    _ = _ := by simp

/-- Fixed-radius windows have a single dimension bound for all centers,
even for inhomogeneous site dimensions. -/
theorem uniform_window_dimension (D : ℕ)
    (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) (L : ℝ) :
    ∃ K : ℕ, ∀ (y : Ambient d) (X : Finset H.Site),
      (∀ i ∈ X, H.position i ∈ closedBall y L) → Fintype.card (Basis H.siteBasis X) ≤ K := by
  classical
  let S := closedBall (0 : Ambient d) L
  obtain ⟨net,hnet⟩ := (isCompact_closedBall (0 : Ambient d) L).elim_finite_subcover
    (fun x : Ambient d => ball x 1) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (by norm_num)⟩)
  refine ⟨D ^ Fintype.card net, ?_⟩
  intro y X hX
  let W := fun z : net => H.regionSites (ball (y+z.val) 1) isBounded_ball
  apply dimension_of_cover H X W _ D (fun z => bound (y+z.val))
  intro i hi
  have h₀ : H.position i - y ∈ S := by
    simpa only [S, mem_closedBall,dist_zero_right,← dist_eq_norm] using hX i hi
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hnet h₀)
  obtain ⟨hz',hz₁⟩ := mem_iUnion.mp hz
  refine ⟨⟨z,hz'⟩,(H.mem_regionSites _ _ _).mpr ?_⟩
  change dist (H.position i) (y+z) < 1
  have hdist : dist (H.position i) (y+z) = dist (H.position i-y) z := by
    simp only [dist_eq_norm]; congr 1; abel
  rw [hdist]
  exact hz₁

theorem uniform_window_entropy (D : ℕ)
    (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) (L : ℝ) :
    ∃ M : ℝ, ∀ (y : Ambient d) (X : Finset H.Site),
      (∀ i ∈ X, H.position i ∈ closedBall y L) → ∀ ρ : QState (Basis H.siteBasis X), entropy ρ ≤ M := by
  obtain ⟨K,hK⟩ := uniform_window_dimension H D bound L
  refine ⟨Real.log K, ?_⟩
  intro y X hx ρ
  letI : Nonempty (Basis H.siteBasis X) := ⟨fun i => ⟨0,H.dim_pos i.val⟩⟩
  apply (entropy_le_log_card ρ).trans
  exact Real.log_le_log (by exact_mod_cast Fintype.card_pos (α := Basis H.siteBasis X))
    (by exact_mod_cast hK y X hx)
end ExtendibilityPaper.SectionNine
