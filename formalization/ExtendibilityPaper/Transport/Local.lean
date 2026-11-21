import ExtendibilityPaper.Quantum.StateSet
import Mathlib.Topology.UnitInterval

/-!
# Coherent local comparisons

These hypotheses are local: an open neighbourhood cover and comparisons between
points in one member of the cover, with identity and triangle laws there. They
contain no path transport or homotopy assignment. Fibres may be empty.
-/

noncomputable section
namespace ExtendibilityPaper.Transport

universe u v
variable {X : Type u} [TopologicalSpace X] {F : X → Type v}

/-- An open neighbourhood cover with consistent comparisons on its triangles.
The comparison depends on its endpoints, not on the chosen cover member. -/
structure LocalTransport (X : Type u) [TopologicalSpace X] (F : X → Type v) where
  neighbourhood : X → Set X
  isOpen_neighbourhood : ∀ x, IsOpen (neighbourhood x)
  mem_neighbourhood : ∀ x, x ∈ neighbourhood x
  identify : ∀ {x y}, (∃ c, x ∈ neighbourhood c ∧ y ∈ neighbourhood c) → F x ≃ F y
  identify_self : ∀ x h, identify (x := x) (y := x) h = Equiv.refl (F x)
  identify_triangle : ∀ c x y z (hx : x ∈ neighbourhood c)
    (hy : y ∈ neighbourhood c) (hz : z ∈ neighbourhood c),
    (identify ⟨c, hx, hy⟩).trans (identify ⟨c, hy, hz⟩) = identify ⟨c, hx, hz⟩

namespace LocalTransport
variable (L : LocalTransport X F)

/-- Endpoints sharing one local comparison neighbourhood. -/
def Near (x y : X) : Prop := ∃ c, x ∈ L.neighbourhood c ∧ y ∈ L.neighbourhood c

theorem near_refl (x : X) : L.Near x x := ⟨x, L.mem_neighbourhood x, L.mem_neighbourhood x⟩
theorem near_symm {x y : X} (h : L.Near x y) : L.Near y x := by
  obtain ⟨c, hx, hy⟩ := h
  exact ⟨c, hy, hx⟩

theorem identify_reverse {x y : X} (h : L.Near x y) :
    (L.identify h).symm = L.identify (L.near_symm h) := by
  obtain ⟨c, hx, hy⟩ := h
  ext v
  apply (L.identify ⟨c, hx, hy⟩).injective
  have htri := congrArg (fun e : F y ≃ F y ↦ e v)
    (L.identify_triangle c y x y hy hx hy)
  simpa only [L.identify_self, Equiv.trans_apply, Equiv.refl_apply,
    Equiv.apply_symm_apply] using htri.symm

/-- A finite chain of locally comparable points. -/
inductive Chain : X → X → Type u
  | nil (x : X) : Chain x x
  | cons {x y z : X} (near : L.Near x y) (rest : Chain y z) : Chain x z

namespace Chain
variable {L} {x y z w : X}

def append : {x y z : X} → L.Chain x y → L.Chain y z → L.Chain x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

def toEquiv : {x y : X} → L.Chain x y → (F x ≃ F y)
  | _, _, .nil x => Equiv.refl (F x)
  | _, _, .cons h p => (L.identify h).trans p.toEquiv

@[simp] theorem toEquiv_nil (x : X) : (Chain.nil (L := L) x).toEquiv = Equiv.refl (F x) := rfl
@[simp] theorem toEquiv_cons (h : L.Near x y) (p : L.Chain y z) :
    (Chain.cons h p).toEquiv = (L.identify h).trans p.toEquiv := rfl

@[simp] theorem toEquiv_append (p : L.Chain x y) (q : L.Chain y z) :
    (p.append q).toEquiv = p.toEquiv.trans q.toEquiv := by
  induction p with
  | nil => rfl
  | cons h p ih => simp only [append, toEquiv_cons, ih, Equiv.trans_assoc]

def reverse : {x y : X} → L.Chain x y → L.Chain y x
  | _, _, .nil x => .nil x
  | _, _, .cons h p => p.reverse.append (.cons (L.near_symm h) (.nil _))

@[simp] theorem toEquiv_reverse (p : L.Chain x y) : p.reverse.toEquiv = p.toEquiv.symm := by
  induction p with
  | nil => rfl
  | cons h p ih =>
      simp only [reverse, toEquiv_append, toEquiv_cons, toEquiv_nil, Equiv.trans_refl,
        ih, L.identify_reverse, Equiv.symm_trans]

/-- Replacing two sides of one local triangle by its third side has no effect. -/
theorem triangle (c x y z : X) (hx : x ∈ L.neighbourhood c)
    (hy : y ∈ L.neighbourhood c) (hz : z ∈ L.neighbourhood c) :
    (Chain.cons (L := L) ⟨c, hx, hy⟩ (.cons ⟨c, hy, hz⟩ (.nil z))).toEquiv =
    (Chain.cons (L := L) ⟨c, hx, hz⟩ (.nil z)).toEquiv := by
  simpa only [toEquiv, Equiv.trans_refl] using
    L.identify_triangle c x y z hx hy hz

end Chain

open scoped unitInterval

/-- Compactness gives an actual finite subdivision subordinate to the local
comparison cover for every continuous path (represented here as a map). -/
theorem path_subdivision (γ : C(unitInterval, X)) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧
      (∃ N, ∀ n ≥ N, t n = 1) ∧
      ∀ n, ∃ c, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ L.neighbourhood c := by
  obtain ⟨t, ht0, htmono, htlast, htcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun c ↦ (L.isOpen_neighbourhood c).preimage γ.continuous)
      (fun s _ ↦ Set.mem_iUnion.mpr ⟨γ s, L.mem_neighbourhood (γ s)⟩)
  exact ⟨t, ht0, htmono, htlast, htcover⟩

/-- The corresponding compactness result for a genuine continuous square.
It produces one finite grid whose every closed rectangle is contained in a
local comparison neighbourhood, including its edges and corners. -/
theorem homotopy_subdivision (H : C(unitInterval × unitInterval, X)) :
    ∃ t : ℕ → unitInterval, t 0 = 0 ∧ Monotone t ∧
      (∃ N, ∀ n ≥ N, t n = 1) ∧
      ∀ n m, ∃ c, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        ∀ r ∈ Set.Icc (t m) (t (m + 1)), H (s, r) ∈ L.neighbourhood c := by
  obtain ⟨t, ht0, htmono, htlast, htcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (fun c ↦ (L.isOpen_neighbourhood c).preimage H.continuous)
      (fun s _ ↦ Set.mem_iUnion.mpr ⟨H s, L.mem_neighbourhood (H s)⟩)
  refine ⟨t, ht0, htmono, htlast, ?_⟩
  intro n m
  obtain ⟨c, hc⟩ := htcover n m
  exact ⟨c, fun s hs r hr ↦ hc ⟨hs, hr⟩⟩

end LocalTransport
end ExtendibilityPaper.Transport
