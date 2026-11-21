import ExtendibilityPaper.SectionTen.RoundPreparationActivity

/-! Number of uses of a physical site by radial passes with disjoint parallel gates. -/
noncomputable section
open Set
namespace ExtendibilityPaper.SectionTen
open Geometry

/-- The number of parallel layers in which a gate acts on the specified point. -/
def siteActivity {X : Type*} (C : Circuit X) (x : X) : ℕ := by
  classical
  exact (C.filter (fun L => decide (∃ j, x ∈ (L.gate j).support))).length

/-- Within each counted layer the site belongs to exactly one gate. -/
theorem gate_unique_at_site {X : Type*} (L : Layer X) (x : X) {i j : Fin L.count}
    (hi : x ∈ (L.gate i).support) (hj : x ∈ (L.gate j).support) : i=j := by
  by_contra ne
  exact Set.disjoint_left.mp (L.disjoint ne) hi hj

theorem siteActivity_append {X : Type*} (C D : Circuit X) (x : X) :
    siteActivity (C++D) x = siteActivity C x + siteActivity D x := by
  classical
  simp [siteActivity,List.filter_append]

theorem siteActivity_le_length {X : Type*} (C : Circuit X) (x : X) :
    siteActivity C x ≤ C.length := List.length_filter_le _ _

theorem siteActivity_eq_zero {X : Type*} (C : Circuit X) (x : X)
    (off : ∀ L ∈ C, ∀ j, x ∉ (L.gate j).support) : siteActivity C x=0 := by
  classical
  have h : C.filter (fun L => decide (∃ j, x ∈ (L.gate j).support))=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro L hL
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hL
    obtain ⟨j,hj⟩ := of_decide_eq_true hit
    exact off L mem j hj
  simp [siteActivity,h]

/-- At most nine pass indices lie within four increments of a given radius. -/
theorem radial_pass_card (n : ℕ) (t a : ℝ) {s : ℝ} (hs : 0<s) :
    ((Finset.range n).filter (fun (k : ℕ) => |t-(a+k*s)|≤4*s)).card ≤ 9 := by
  classical
  let A := (Finset.range n).filter (fun (k : ℕ) => |t-(a+k*s)|≤4*s)
  change A.card ≤ 9
  by_cases nonempty : A.Nonempty
  · let k := A.min' nonempty
    have hk : k ∈ A := A.min'_mem nonempty
    have bound i (hi : i ∈ A) := abs_le.mp (Finset.mem_filter.mp hi).2
    have sub : A ⊆ Finset.Icc k (k+8) := by
      intro i hi
      refine Finset.mem_Icc.mpr ⟨A.min'_le i hi,?_⟩
      have dist : (i:ℝ)*s ≤ ((k:ℝ)+8)*s := by linarith [(bound k hk).2,(bound i hi).1]
      have h := (mul_le_mul_iff_left₀ hs).mp dist
      exact_mod_cast h
    exact (Finset.card_le_card sub).trans (by simp <;> omega)
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem siteActivity_passes {X : Type*} (D : ℕ → Circuit X) (n : ℕ) (x : X) :
    siteActivity (Circuit.passes D n) x = ∑ k ∈ Finset.range n, siteActivity (D k) x := by
  induction n with
  | zero => simp [Circuit.passes,siteActivity]
  | succ n ih => rw [Circuit.passes_succ,siteActivity_append,ih,Finset.sum_range_succ]

/-- Each site is touched at most nine times the pass depth in the full circuit,
independently of the target radius and the number of passes. -/
theorem activity_of_radial_passes {d : ℕ} (D : ℕ → Circuit (Ambient d)) (n m : ℕ)
    (a : ℝ) {s : ℝ} (hs : 0<s) (depth : ∀ k<n, (D k).length≤m)
    (band : ∀ k<n, ∀ L∈D k, ∀ j, ∀ x∈(L.gate j).support, |‖x‖-(a+k*s)|≤4*s)
    (x : Ambient d) : siteActivity (Circuit.passes D n) x ≤ 9*m := by
  classical
  let hits (k : ℕ) := |‖x‖-(a+k*s)|≤4*s
  rw [siteActivity_passes]
  calc
    _ ≤ ∑ k ∈ Finset.range n, if hits k then m else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      have lt := Finset.mem_range.mp hk
      by_cases hit : hits k
      · simpa [hit] using (siteActivity_le_length (D k) x).trans (depth k lt)
      · have zero := siteActivity_eq_zero (D k) x (fun L hL j hx => hit (band k lt L hL j x hx))
        simp [hit,zero]
    _ = ((Finset.range n).filter hits).card * m := by simp [← Finset.sum_filter]
    _ ≤ 9*m := Nat.mul_le_mul_right _ (radial_pass_card n ‖x‖ a hs)

end ExtendibilityPaper.SectionTen
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionTen.activity_of_radial_passes do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the per-site gate count"
