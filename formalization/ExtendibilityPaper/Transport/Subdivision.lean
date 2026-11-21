import ExtendibilityPaper.Transport.Sequence
import Mathlib.Topology.Path

/-!
# Subdivision-independent transport

Finite subdivision is supplied by compactness. Independence is proved using the
rectangular array `γ (min (t i) (s j))`; each cell belongs to a segment of one of
the original subdivisions. Thus no common refinement is assumed as data.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

universe u v
variable {X : Type u} [TopologicalSpace X] {F : X → Type v}
namespace LocalTransport
variable (L : LocalTransport X F)
open scoped unitInterval

/-- A finite subdivision subordinate to the local comparison cover. Times past
`length` may repeat the final time; zero-length edges cause no difficulty. -/
structure Subdivision (γ : unitInterval → X) where
  time : ℕ → unitInterval
  time_zero : time 0 = 0
  monotone_time : Monotone time
  length : ℕ
  time_last : time length = 1
  covered : ∀ n, ∃ c, ∀ s ∈ Set.Icc (time n) (time (n + 1)), γ s ∈ L.neighbourhood c

theorem subdivision_nonempty (γ : C(unitInterval, X)) : Nonempty (L.Subdivision γ) := by
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, htc⟩ := L.path_subdivision γ
  exact ⟨⟨t, ht0, htm, N, hN N le_rfl, htc⟩⟩

/-- Endpoint-normalized finite composition. -/
def sequenceBetween (x : ℕ → X) (h : ∀ n, L.Near (x n) (x (n + 1)))
    (n : ℕ) {a b : X} (ha : x 0 = a) (hb : x n = b) : F a ≃ F b := by
  subst a b
  exact L.sequence x h n

theorem sequenceBetween_congr (x y : ℕ → X)
    (hx : ∀ n, L.Near (x n) (x (n + 1)))
    (hy : ∀ n, L.Near (y n) (y (n + 1))) (n : ℕ) {a b : X}
    (hx0 : x 0 = a) (hxn : x n = b) (hy0 : y 0 = a) (hyn : y n = b)
    (hxy : ∀ i, x i = y i) :
    L.sequenceBetween x hx n hx0 hxn = L.sequenceBetween y hy n hy0 hyn := by
  have hxy' := funext hxy
  subst y
  rfl

theorem sequenceBetween_const (a : X) (n : ℕ)
    (h : ∀ _i : ℕ, L.Near a a) :
    L.sequenceBetween (fun _ ↦ a) h n rfl rfl = Equiv.refl (F a) := by
  change sequenceEquiv (fun i ↦ L.identify (h i)) n = Equiv.refl (F a)
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sequenceEquiv_succ, ih, Equiv.refl_trans]
      exact L.identify_self a (h n)

/-- Grid coherence with the four corner fibres named independently of the mesh. -/
theorem grid_coherence_between (x : ℕ → ℕ → X)
    (hh : ∀ i j, L.Near (x i j) (x i (j + 1)))
    (hv : ∀ i j, L.Near (x i j) (x (i + 1) j))
    (hc : ∀ i j, ∃ c, x i j ∈ L.neighbourhood c ∧
      x i (j + 1) ∈ L.neighbourhood c ∧
      x (i + 1) j ∈ L.neighbourhood c ∧
      x (i + 1) (j + 1) ∈ L.neighbourhood c) (m n : ℕ)
    {a b c d : X} (ha : x 0 0 = a) (hb : x 0 n = b)
    (hc' : x m 0 = c) (hd : x m n = d) :
    (L.sequenceBetween (x 0) (hh 0) n ha hb).trans
      (L.sequenceBetween (fun i ↦ x i n) (fun i ↦ hv i n) m hb hd) =
    (L.sequenceBetween (fun i ↦ x i 0) (fun i ↦ hv i 0) m ha hc').trans
      (L.sequenceBetween (x m) (hh m) n hc' hd) := by
  subst a b c d
  exact L.grid_coherence x hh hv hc m n

namespace Subdivision
variable {L} {γ : unitInterval → X} (D : L.Subdivision γ)

theorem near (n : ℕ) : L.Near (γ (D.time n)) (γ (D.time (n + 1))) := by
  obtain ⟨c, hc⟩ := D.covered n
  exact ⟨c, hc _ ⟨le_rfl, D.monotone_time n.le_succ⟩,
    hc _ ⟨D.monotone_time n.le_succ, le_rfl⟩⟩

/-- The finite composite, with its endpoints identified with `γ 0` and `γ 1`. -/
def action : F (γ 0) ≃ F (γ 1) :=
  L.sequenceBetween (fun i ↦ γ (D.time i)) D.near D.length
    (congrArg γ D.time_zero) (congrArg γ D.time_last)

/-- Every cell in the min-grid for two subdivisions belongs to a single original
segment. This is the refinement argument used to compare arbitrary subdivisions. -/
theorem min_cell (E : L.Subdivision γ) (i j : ℕ) :
    ∃ c, γ (min (D.time i) (E.time j)) ∈ L.neighbourhood c ∧
      γ (min (D.time i) (E.time (j + 1))) ∈ L.neighbourhood c ∧
      γ (min (D.time (i + 1)) (E.time j)) ∈ L.neighbourhood c ∧
      γ (min (D.time (i + 1)) (E.time (j + 1))) ∈ L.neighbourhood c := by
  rcases le_total (D.time i) (E.time j) with h | h
  · obtain ⟨c, hc⟩ := D.covered i
    refine ⟨c, hc _ ?_, hc _ ?_, hc _ ?_, hc _ ?_⟩
    all_goals constructor
    all_goals first
      | exact le_min le_rfl h
      | exact le_min le_rfl (h.trans (E.monotone_time j.le_succ))
      | exact le_min (D.monotone_time i.le_succ) h
      | exact le_min (D.monotone_time i.le_succ) (h.trans (E.monotone_time j.le_succ))
      | exact (min_le_left _ _).trans (D.monotone_time i.le_succ)
      | exact min_le_left _ _
  · obtain ⟨c, hc⟩ := E.covered j
    refine ⟨c, hc _ ?_, hc _ ?_, hc _ ?_, hc _ ?_⟩
    all_goals constructor
    all_goals first
      | exact le_min h le_rfl
      | exact le_min h (E.monotone_time j.le_succ)
      | exact le_min (h.trans (D.monotone_time i.le_succ)) le_rfl
      | exact le_min (h.trans (D.monotone_time i.le_succ)) (E.monotone_time j.le_succ)
      | exact (min_le_right _ _).trans (E.monotone_time j.le_succ)
      | exact min_le_right _ _

/-- Transport is independent of every subdivision choice. -/
theorem action_eq (E : L.Subdivision γ) : D.action = E.action := by
  let x (i j : ℕ) := γ (min (D.time i) (E.time j))
  have hc : ∀ i j, ∃ c, x i j ∈ L.neighbourhood c ∧
      x i (j + 1) ∈ L.neighbourhood c ∧
      x (i + 1) j ∈ L.neighbourhood c ∧
      x (i + 1) (j + 1) ∈ L.neighbourhood c := D.min_cell E
  have hh : ∀ i j, L.Near (x i j) (x i (j + 1)) := by
    intro i j
    obtain ⟨c, ha, hb, _, _⟩ := hc i j
    exact ⟨c, ha, hb⟩
  have hv : ∀ i j, L.Near (x i j) (x (i + 1) j) := by
    intro i j
    obtain ⟨c, ha, _, hd, _⟩ := hc i j
    exact ⟨c, ha, hd⟩
  have ha : x 0 0 = γ 0 := by simp [x, D.time_zero, E.time_zero]
  have hb : x 0 E.length = γ 0 := by simp [x, D.time_zero, E.time_last]
  have hc' : x D.length 0 = γ 0 := by simp [x, D.time_last, E.time_zero]
  have hd : x D.length E.length = γ 1 := by simp [x, D.time_last, E.time_last]
  have hgrid := L.grid_coherence_between x hh hv hc D.length E.length ha hb hc' hd
  have htop : L.sequenceBetween (x 0) (hh 0) E.length ha hb = Equiv.refl _ := by
    calc
      _ = L.sequenceBetween (fun _ ↦ γ 0) (fun _ ↦ L.near_refl _) E.length rfl rfl :=
        L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, D.time_zero])
      _ = _ := L.sequenceBetween_const _ _ _
  have hleft : L.sequenceBetween (fun i ↦ x i 0) (fun i ↦ hv i 0) D.length ha hc' =
      Equiv.refl _ := by
    calc
      _ = L.sequenceBetween (fun _ ↦ γ 0) (fun _ ↦ L.near_refl _) D.length rfl rfl :=
        L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, E.time_zero])
      _ = _ := L.sequenceBetween_const _ _ _
  have hright : L.sequenceBetween (fun i ↦ x i E.length) (fun i ↦ hv i E.length)
      D.length hb hd = D.action := by
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, E.time_last, min_eq_left (show D.time i ≤ 1 from le_top)])
  have hbottom : L.sequenceBetween (x D.length) (hh D.length) E.length hc' hd = E.action := by
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, D.time_last, min_eq_right (show E.time i ≤ 1 from le_top)])
  simpa only [htop, hleft, hright, hbottom, Equiv.refl_trans] using hgrid

end Subdivision

/-- The canonical action along a continuous interval map, chosen by compactness.
The preceding theorem proves that the choice of subdivision does not matter. -/
def along (γ : C(unitInterval, X)) : F (γ 0) ≃ F (γ 1) :=
  (Classical.choice (L.subdivision_nonempty γ)).action

theorem along_eq (γ : C(unitInterval, X)) (D : L.Subdivision γ) : L.along γ = D.action :=
  Subdivision.action_eq _ D

end LocalTransport
end ExtendibilityPaper.Transport
