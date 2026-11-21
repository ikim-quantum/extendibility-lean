import ExtendibilityPaper.Geometry.TameGrowthCircuit

/-! Actual causal cones either leave a query unchanged or meet a gate.
In the active case, support lower bounds and the query's height diameter
control the whole cone, without an assumed cone slab. -/
namespace ExtendibilityPaper.Geometry.Circuit
open Set
variable {X : Type*}

/-- Every new cone point belongs to an actual gate support. -/
theorem mem_cone_output_or_support (C : Circuit X) (S : Set X)
    {x : X} (hx : x ∈ C.cone S) :
    x ∈ S ∨ ∃ L ∈ C, ∃ j, x ∈ (L.gate j).support := by
  induction C with
  | nil => exact Or.inl hx
  | cons L C ih =>
    rcases hx with hx | ⟨j,hj,_⟩
    · rcases ih hx with h | ⟨K,hK,j,hj⟩
      · exact Or.inl h
      · exact Or.inr ⟨K,List.mem_cons_of_mem L hK,j,hj⟩
    · exact Or.inr ⟨L,List.mem_cons_self,j,hj⟩

/-- No gate hits the original query, so no backwards step can activate. -/
theorem cone_eq_self_of_disjoint_support (C : Circuit X) (S : Set X)
    (h : ∀ L ∈ C, ∀ j, Disjoint (L.gate j).support S) : C.cone S = S := by
  induction C with
  | nil => rfl
  | cons L C ih =>
    rw [cone,ih (fun K hK => h K (List.mem_cons_of_mem L hK))]
    apply Subset.antisymm _ (L.subset_backward S)
    rintro x (hx | ⟨j,hj,y,hy,hyS⟩)
    · exact hx
    · exact (Set.disjoint_left.mp (h L List.mem_cons_self j) hy hyS).elim

/-- The alternatives concern the actual target query, not an assumed cone enclosure. -/
theorem inactive_or_support_hit (C : Circuit X) (S : Set X) :
    C.cone S = S ∨ ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty := by
  classical
  by_cases h : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty
  · exact Or.inr h
  · left
    apply C.cone_eq_self_of_disjoint_support S
    intro L hL j
    apply Set.disjoint_left.mpr
    intro x hx hS
    exact h ⟨L,hL,j,x,hx,hS⟩

/-- A single support hit bounds every query height, hence every cone height. -/
theorem cone_height_lower_of_support_hit {N : Type*}
    (C : Circuit (N × ℝ)) (S : Set (N × ℝ)) {lo span : ℝ}
    (hspan : 0 ≤ span)
    (hbottom : ∀ L ∈ C, ∀ j, ∀ x ∈ (L.gate j).support, lo ≤ x.2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x.2-y.2| ≤ span)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty) :
    ∀ x ∈ C.cone S, lo-span ≤ x.2 := by
  obtain ⟨L,hL,j,y,hy,hyS⟩ := hactive
  intro x hx
  rcases C.mem_cone_output_or_support S hx with hS | ⟨K,hK,k,hk⟩
  · have hb := hbottom L hL j y hy
    have hd := (abs_le.mp (hdiam x hS y hyS)).1
    linarith
  · have hb := hbottom K hK k x hk
    linarith

/-- Intersecting the genuine cone with the input cut supplies the upper
bound; the lower bound is derived from support activity. -/
theorem causal_slice_height_bounds {N : Type*}
    (C : Circuit (N × ℝ)) (S : Set (N × ℝ)) {lo span hi : ℝ}
    (hspan : 0 ≤ span)
    (hbottom : ∀ L ∈ C, ∀ j, ∀ x ∈ (L.gate j).support, lo ≤ x.2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x.2-y.2| ≤ span)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty) :
    ∀ x ∈ C.cone S ∩ {x | x.2 ≤ hi}, x.2 ∈ Icc (lo-span) hi := by
  intro x hx
  exact ⟨C.cone_height_lower_of_support_hit S hspan hbottom hdiam hactive x hx.1,hx.2⟩

/-- The buffered macro-growth constants give the required input slab. -/
theorem macro_causal_slice_height_bounds {N : Type*}
    (C : Circuit (N × ℝ)) (S : Set (N × ℝ)) {r : ℝ} (hr : 0 ≤ r)
    (hbottom : ∀ L ∈ C, ∀ j, ∀ x ∈ (L.gate j).support, -(5/2:ℝ)*r ≤ x.2)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x.2-y.2| ≤ 2*r)
    (hactive : ∃ L ∈ C, ∃ j, ((L.gate j).support ∩ S).Nonempty) :
    ∀ x ∈ C.cone S ∩ {x | x.2 ≤ -2*r}, x.2 ∈ Icc (-(9/2:ℝ)*r) (-2*r) := by
  intro x hx
  have h := C.causal_slice_height_bounds S (by positivity : 0≤2*r) hbottom hdiam hactive x hx
  constructor
  · linarith [h.1]
  · exact h.2

end ExtendibilityPaper.Geometry.Circuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.Circuit.mem_cone_output_or_support,
      ``ExtendibilityPaper.Geometry.Circuit.cone_eq_self_of_disjoint_support,
      ``ExtendibilityPaper.Geometry.Circuit.inactive_or_support_hit,
      ``ExtendibilityPaper.Geometry.Circuit.cone_height_lower_of_support_hit,
      ``ExtendibilityPaper.Geometry.Circuit.causal_slice_height_bounds,
      ``ExtendibilityPaper.Geometry.Circuit.macro_causal_slice_height_bounds] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
