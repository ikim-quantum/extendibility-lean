import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-!
# Geometric gates, circuits, and backwards causal cones

The gate relation is exactly manuscript Definition `geom_gate`: all input is
available, output inside the support is allowed, and no new points appear
outside the support. Shrinking is permitted at every gate. Circuit semantics
records an actual sequence of such steps. Causal cones are defined from the
gate supports and have a proved metric bound in terms of circuit depth.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

variable {X : Type*}

/-- A geometric gate, independent of any smoothness or quantum-state data. -/
structure Gate (X : Type*) where
  support : Set X
  input : Set X
  output : Set X
  input_subset : input ⊆ support
  output_subset : output ⊆ support

namespace Gate

/-- The three conditions of manuscript equation `geom_gate`. -/
def Transforms (g : Gate X) (Y Y' : Set X) : Prop :=
  g.input ⊆ Y ∧ Y' ∩ g.support ⊆ g.output ∧ Y' \ g.support ⊆ Y \ g.support

/-- The largest permitted output, when the input is available. -/
def maxOutput (g : Gate X) (Y : Set X) : Set X := (Y \ g.support) ∪ g.output

theorem transforms_iff (g : Gate X) (Y Y' : Set X) :
    g.Transforms Y Y' ↔ g.input ⊆ Y ∧ Y' ⊆ g.maxOutput Y := by
  constructor
  · rintro ⟨hi, ho, he⟩
    refine ⟨hi, ?_⟩
    intro x hx
    by_cases hg : x ∈ g.support
    · exact Or.inr (ho ⟨hx,hg⟩)
    · exact Or.inl (he ⟨hx,hg⟩)
  · rintro ⟨hi, ho⟩
    refine ⟨hi, ?_, ?_⟩
    · rintro x ⟨hx,hg⟩
      rcases ho hx with h | h
      · exact (h.2 hg).elim
      · exact h
    · rintro x ⟨hx,hg⟩
      rcases ho hx with h | h
      · exact h
      · exact (hg (g.output_subset h)).elim

theorem maxOutput_mono (g : Gate X) : Monotone g.maxOutput := by
  intro Y Z h x hx
  rcases hx with hxy | hxo
  · exact Or.inl ⟨h hxy.1,hxy.2⟩
  · exact Or.inr hxo

theorem transforms_maxOutput (g : Gate X) {Y : Set X} (h : g.input ⊆ Y) :
    g.Transforms Y (g.maxOutput Y) := (g.transforms_iff _ _).mpr ⟨h,subset_rfl⟩

/-- A larger available region and a smaller requested output preserve a gate step. -/
theorem Transforms.mono {g : Gate X} {Y Y' Z Z' : Set X}
    (h : g.Transforms Y Y') (hin : Y ⊆ Z) (hout : Z' ⊆ Y') : g.Transforms Z Z' := by
  rw [transforms_iff] at h ⊢
  exact ⟨h.1.trans hin, hout.trans (h.2.trans (g.maxOutput_mono hin))⟩

theorem Transforms.new_points_in_support {g : Gate X} {Y Y' : Set X}
    (h : g.Transforms Y Y') : Y' \ Y ⊆ g.support := by
  rintro x ⟨hx,hy⟩
  by_contra hs
  exact hy (h.2.2 ⟨hx,hs⟩).1

end Gate

/-- A finite collection of gates with pairwise disjoint supports. -/
structure Layer (X : Type*) where
  count : ℕ
  gate : Fin count → Gate X
  disjoint : Pairwise (fun i j ↦ Disjoint (gate i).support (gate j).support)

namespace Layer

/-- A parallel layer acts as the gate formed by the three unions. -/
def combined (L : Layer X) : Gate X where
  support := ⋃ i, (L.gate i).support
  input := ⋃ i, (L.gate i).input
  output := ⋃ i, (L.gate i).output
  input_subset := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,(L.gate i).input_subset hi⟩
  output_subset := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i,(L.gate i).output_subset hi⟩

abbrev Transforms (L : Layer X) (Y Y' : Set X) : Prop := L.combined.Transforms Y Y'

/-- Disjointness ensures that a different gate cannot supply output inside
this gate's support. -/
theorem output_inter_support (L : Layer X) (i : Fin L.count) :
    L.combined.output ∩ (L.gate i).support = (L.gate i).output := by
  ext x
  constructor
  · rintro ⟨hx,hi⟩
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    by_cases hji : j = i
    · simpa [hji] using hj
    · exact (Set.disjoint_left.mp (L.disjoint hji) ((L.gate j).output_subset hj) hi).elim
  · intro hx
    exact ⟨Set.mem_iUnion.mpr ⟨i,hx⟩,(L.gate i).output_subset hx⟩

/-- The combined gate has precisely the componentwise input/output checks
and a single no-growth check outside the union of supports. -/
theorem transforms_iff (L : Layer X) (Y Y' : Set X) :
    L.Transforms Y Y' ↔
      (∀ i, (L.gate i).input ⊆ Y) ∧
      (∀ i, Y' ∩ (L.gate i).support ⊆ (L.gate i).output) ∧
      Y' \ L.combined.support ⊆ Y \ L.combined.support := by
  constructor
  · rintro ⟨hi,ho,he⟩
    refine ⟨?_,?_,he⟩
    · intro i x hx
      exact hi (Set.mem_iUnion.mpr ⟨i,hx⟩)
    · intro i x hx
      have hxout := ho ⟨hx.1,Set.mem_iUnion.mpr ⟨i,hx.2⟩⟩
      rw [← L.output_inter_support i]
      exact ⟨hxout,hx.2⟩
  · rintro ⟨hi,ho,he⟩
    refine ⟨?_,?_,he⟩
    · intro x hx
      obtain ⟨i,hi'⟩ := Set.mem_iUnion.mp hx
      exact hi i hi'
    · rintro x ⟨hx,hg⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hg
      exact Set.mem_iUnion.mpr ⟨i,ho i ⟨hx,hi⟩⟩

/-- One backwards layer adds the whole support of each gate meeting `S`. -/
def backward (L : Layer X) (S : Set X) : Set X :=
  S ∪ {x | ∃ i, x ∈ (L.gate i).support ∧ ((L.gate i).support ∩ S).Nonempty}

theorem subset_backward (L : Layer X) (S : Set X) : S ⊆ L.backward S := Set.subset_union_left

theorem backward_mono (L : Layer X) : Monotone L.backward := by
  intro S T h x hx
  rcases hx with hx | ⟨i,hi,y,hyi,hys⟩
  · exact Or.inl (h hx)
  · exact Or.inr ⟨i,hi,y,hyi,h hys⟩

end Layer

/-- Layers are listed in chronological order. -/
abbrev Circuit (X : Type*) := List (Layer X)

namespace Circuit

/-- A run records one permitted geometric transformation per layer. -/
inductive Transforms : Circuit X → Set X → Set X → Prop
  | nil (Y : Set X) : Transforms [] Y Y
  | cons {L : Layer X} {C : Circuit X} {Y Z W : Set X}
      (step : L.Transforms Y Z) (tail : Transforms C Z W) : Transforms (L :: C) Y W

/-- Execute all maximal gate outputs, in chronological order. -/
def runMax : Circuit X → Set X → Set X
  | [], Y => Y
  | L :: C, Y => runMax C (L.combined.maxOutput Y)

def Applicable : Circuit X → Set X → Prop
  | [], _ => True
  | L :: C, Y => L.combined.input ⊆ Y ∧ Applicable C (L.combined.maxOutput Y)

theorem runMax_mono (C : Circuit X) : Monotone C.runMax := by
  induction C with
  | nil => exact fun _ _ h ↦ h
  | cons L C ih => exact fun _ _ h ↦ ih (L.combined.maxOutput_mono h)

theorem transforms_runMax {C : Circuit X} {Y : Set X} (h : C.Applicable Y) :
    C.Transforms Y (C.runMax Y) := by
  induction C generalizing Y with
  | nil => exact .nil Y
  | cons L C ih => exact .cons (L.combined.transforms_maxOutput h.1) (ih h.2)

/-- Enlarging the initial region preserves applicability of the maximal run. -/
theorem Applicable.mono {C : Circuit X} {Y Z : Set X}
    (h : C.Applicable Y) (hYZ : Y ⊆ Z) : C.Applicable Z := by
  induction C generalizing Y Z with
  | nil => trivial
  | cons L C ih =>
    exact ⟨h.1.trans hYZ, ih h.2 (L.combined.maxOutput_mono hYZ)⟩

/-- A nonempty circuit can start from any larger region, using the freedom
to shrink at its first layer. Zero-depth runs retain strict identity semantics. -/
theorem Transforms.mono_source {C : Circuit X} {Y Y' Z : Set X}
    (h : C.Transforms Y Y') (hne : C ≠ []) (hYZ : Y ⊆ Z) : C.Transforms Z Y' := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons hstep htail => exact .cons (hstep.mono hYZ subset_rfl) htail


/-- Every permitted run is contained in the maximal run. -/
theorem Transforms.subset_runMax {C : Circuit X} {Y Y' : Set X}
    (h : C.Transforms Y Y') : Y' ⊆ C.runMax Y := by
  induction h with
  | nil Y => exact subset_rfl
  | @cons L C Y Z W hstep htail ih =>
    exact ih.trans (C.runMax_mono ((L.combined.transforms_iff _ _).mp hstep).2)

theorem runMax_append (C D : Circuit X) (Y : Set X) :
    (C ++ D).runMax Y = D.runMax (C.runMax Y) := by
  induction C generalizing Y with
  | nil => rfl
  | cons L C ih => exact ih _

/-- Circuit runs compose by concatenating their lists of layers. -/
theorem Transforms.append {C D : Circuit X} {Y Z W : Set X}
    (hC : C.Transforms Y Z) (hD : D.Transforms Z W) : (C ++ D).Transforms Y W := by
  induction hC with
  | nil => exact hD
  | cons hstep htail ih => exact .cons hstep (ih hD)

theorem transforms_append_iff (C D : Circuit X) (Y W : Set X) :
    (C ++ D).Transforms Y W ↔ ∃ Z, C.Transforms Y Z ∧ D.Transforms Z W := by
  constructor
  · intro h
    induction C generalizing Y with
    | nil => exact ⟨Y,.nil Y,h⟩
    | cons L C ih =>
      cases h with
      | cons hstep htail =>
        obtain ⟨Z,hC,hD⟩ := ih _ htail
        exact ⟨Z,.cons hstep hC,hD⟩
  · rintro ⟨Z,hC,hD⟩
    exact hC.append hD

/-- The tail is processed first, so this is the backwards cone of the
chronologically ordered circuit. -/
def cone : Circuit X → Set X → Set X
  | [], S => S
  | L :: C, S => L.backward (cone C S)

theorem subset_cone (C : Circuit X) (S : Set X) : S ⊆ C.cone S := by
  induction C with
  | nil => exact subset_rfl
  | cons L C ih => exact ih.trans (L.subset_backward _)

theorem cone_mono (C : Circuit X) : Monotone C.cone := by
  induction C with
  | nil => exact fun _ _ h ↦ h
  | cons L C ih => exact fun _ _ h ↦ L.backward_mono (ih h)

theorem cone_append (C D : Circuit X) (S : Set X) :
    (C ++ D).cone S = C.cone (D.cone S) := by
  induction C with
  | nil => rfl
  | cons L C ih => simp only [List.cons_append, cone, ih]

end Circuit

section Metric

variable [PseudoMetricSpace X]

/-- A bound on all pairwise distances within each individual gate support. -/
def Layer.SupportBound (L : Layer X) (δ : ℝ) : Prop :=
  ∀ i, ∀ x ∈ (L.gate i).support, ∀ y ∈ (L.gate i).support, dist x y ≤ δ

/-- Radius-`r` support balls give diameter at most `2*r` in any pseudometric space. -/
theorem Layer.supportBound_of_closedBall (L : Layer X) {r : ℝ}
    (hL : ∀ i, ∃ p, (L.gate i).support ⊆ Metric.closedBall p r) :
    L.SupportBound (2*r) := by
  intro i x hx y hy
  obtain ⟨p,hp⟩ := hL i
  have hx' := hp hx
  have hy' := hp hy
  change dist x p ≤ r at hx'
  change dist y p ≤ r at hy'
  have ht := dist_triangle x p y
  rw [dist_comm p y] at ht
  linarith


/-- One backwards layer moves any point by at most the support diameter. -/
theorem Layer.backward_near (L : Layer X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hL : L.SupportBound δ) {S : Set X} {x : X} (hx : x ∈ L.backward S) :
    ∃ y ∈ S, dist x y ≤ δ := by
  rcases hx with hx | ⟨i,hi,y,hyi,hys⟩
  · exact ⟨x,hx,by simpa using hδ⟩
  · exact ⟨y,hys,hL i x hi y hyi⟩

/-- At depth `n`, the backwards cone lies within distance `n * δ` of the
requested output region. In particular `δ = 2*r` gives the manuscript bound. -/
theorem Circuit.cone_near (C : Circuit X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ L ∈ C, L.SupportBound δ) {S : Set X} {x : X} (hx : x ∈ C.cone S) :
    ∃ y ∈ S, dist x y ≤ (C.length : ℝ) * δ := by
  induction C generalizing x with
  | nil => exact ⟨x,hx,by simp⟩
  | cons L C ih =>
    obtain ⟨z,hz,hxz⟩ := L.backward_near hδ (hC L (by simp)) hx
    obtain ⟨y,hy,hzy⟩ := ih (fun K hK ↦ hC K (by simp [hK])) hz
    refine ⟨y,hy,?_⟩
    have htri := dist_triangle x z y
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- Any pairwise diameter bound on the initial region grows by at most
`2 * depth * supportDiameter` when passing to the causal cone. -/
theorem Circuit.cone_pairwise_dist_le (C : Circuit X) {δ D : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ L ∈ C, L.SupportBound δ) {S : Set X}
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {x y : X} (hx : x ∈ C.cone S) (hy : y ∈ C.cone S) :
    dist x y ≤ D + 2 * (C.length : ℝ) * δ := by
  obtain ⟨x',hx',hxx'⟩ := C.cone_near hδ hC hx
  obtain ⟨y',hy',hyy'⟩ := C.cone_near hδ hC hy
  have hs := hS x' hx' y' hy'
  have ht₁ := dist_triangle x x' y
  have ht₂ := dist_triangle x' y' y
  rw [dist_comm y' y] at ht₂
  linarith

/-- The manuscript's constant `2(2n+1)`: an output in a radius-`r` ball and
radius-`r` gate supports give this diameter bound for the entire causal cone. -/
theorem Circuit.cone_ball_diameter_bound (C : Circuit X) {r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ L ∈ C, L.SupportBound (2*r)) {S : Set X} {p : X}
    (hS : S ⊆ Metric.closedBall p r) {x y : X}
    (hx : x ∈ C.cone S) (hy : y ∈ C.cone S) :
    dist x y ≤ 2 * (2 * (C.length : ℝ) + 1) * r := by
  have hs : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ 2*r := by
    intro a ha b hb
    have ha' := hS ha
    have hb' := hS hb
    have ht := dist_triangle a p b
    change dist a p ≤ r at ha'
    change dist b p ≤ r at hb'
    rw [dist_comm p b] at ht
    linarith
  have h := C.cone_pairwise_dist_le (by linarith : 0 ≤ 2*r) hC hs hx hy
  nlinarith

/-- A directly usable lightcone bound for gates contained in radius-`r` balls. -/
theorem Circuit.cone_near_of_closedBall_supports (C : Circuit X) {r : ℝ} (hr : 0 ≤ r)
    (hC : ∀ L ∈ C, ∀ i, ∃ p, (L.gate i).support ⊆ Metric.closedBall p r)
    {S : Set X} {x : X} (hx : x ∈ C.cone S) :
    ∃ y ∈ S, dist x y ≤ 2 * (C.length : ℝ) * r := by
  obtain ⟨y,hy,hxy⟩ := C.cone_near (by linarith : 0 ≤ 2*r)
    (fun L hL ↦ L.supportBound_of_closedBall (hC L hL)) hx
  exact ⟨y,hy,by nlinarith⟩

/-- The part of the original region that lies in the backwards cone. -/
def Circuit.causalBase (C : Circuit X) (initial output : Set X) : Set X :=
  initial ∩ C.cone output

omit [PseudoMetricSpace X] in
theorem Circuit.causalBase_subset_initial (C : Circuit X) (initial output : Set X) :
    C.causalBase initial output ⊆ initial := Set.inter_subset_left

theorem Circuit.causalBase_near (C : Circuit X) {δ : ℝ} (hδ : 0 ≤ δ)
    (hC : ∀ L ∈ C, L.SupportBound δ) {initial output : Set X} {x : X}
    (hx : x ∈ C.causalBase initial output) :
    ∃ y ∈ output, dist x y ≤ (C.length : ℝ) * δ :=
  C.cone_near hδ hC hx.2


end Metric

end ExtendibilityPaper.Geometry
