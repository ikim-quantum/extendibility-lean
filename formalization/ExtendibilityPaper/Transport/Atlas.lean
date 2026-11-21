import ExtendibilityPaper.Transport.Assignment
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local comparison atlases with germ compatibility

Comparisons retain their chart index. On an overlap they need agree only
near each point, not between arbitrary endpoints in different connected
components of the overlap. The first consequence is agreement along any
continuous curve which stays in the overlap. Fibres need not be nonempty.
-/

noncomputable section
namespace ExtendibilityPaper.Transport

universe u v w
variable {X : Type u} [TopologicalSpace X] {F : X → Type v} {ι : Type w}

/-- An open atlas of equivalences with only local compatibility on overlaps. -/
structure AtlasTransport (X : Type u) [TopologicalSpace X] (F : X → Type v) (ι : Type w) where
  domain : ι → Set X
  isOpen_domain : ∀ c, IsOpen (domain c)
  covers : ∀ x, ∃ c, x ∈ domain c
  identify : ∀ c {x y}, x ∈ domain c → y ∈ domain c → F x ≃ F y
  identify_self : ∀ c x (hx : x ∈ domain c), identify c hx hx = Equiv.refl (F x)
  identify_triangle : ∀ c x y z (hx : x ∈ domain c)
    (hy : y ∈ domain c) (hz : z ∈ domain c),
    (identify c hx hy).trans (identify c hy hz) = identify c hx hz
  overlap : ∀ c d x (_hc : x ∈ domain c) (_hd : x ∈ domain d),
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ hV : V ⊆ domain c ∩ domain d,
      ∀ y z (hy : y ∈ V) (hz : z ∈ V),
        identify c (hV hy).1 (hV hz).1 = identify d (hV hy).2 (hV hz).2

namespace AtlasTransport
variable (L : AtlasTransport X F ι)

theorem identify_reverse (c : ι) {x y : X}
    (hx : x ∈ L.domain c) (hy : y ∈ L.domain c) :
    (L.identify c hx hy).symm = L.identify c hy hx := by
  symm
  apply Equiv.trans_eq_refl_iff_eq_symm.mp
  rw [L.identify_triangle, L.identify_self]

/-- Germ compatibility extends along a connected continuous image in an
overlap. It does not assert equality between unrelated overlap components. -/
theorem identify_eq_of_continuous {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (γ : T → X) (hγ : Continuous γ) (c d : ι)
    (hc : ∀ t, γ t ∈ L.domain c) (hd : ∀ t, γ t ∈ L.domain d) (a b : T) :
    L.identify c (hc a) (hc b) = L.identify d (hd a) (hd b) := by
  let transition (t : T) : F (γ a) ≃ F (γ a) :=
    (L.identify c (hc a) (hc t)).trans (L.identify d (hd a) (hd t)).symm
  have hloc : IsLocallyConstant transition := by
    apply (IsLocallyConstant.iff_eventually_eq transition).mpr
    intro t
    obtain ⟨V,hVo,ht,hV,hagree⟩ := L.overlap c d (γ t) (hc t) (hd t)
    filter_upwards [(hγ.isOpen_preimage V hVo).mem_nhds ht] with s hs
    dsimp only [transition]
    rw [← L.identify_triangle c (γ a) (γ t) (γ s) (hc a) (hc t) (hc s),
      ← L.identify_triangle d (γ a) (γ t) (γ s) (hd a) (hd t) (hd s),
      hagree (γ t) (γ s) ht hs]
    simp only [Equiv.symm_trans, Equiv.trans_assoc, ← Equiv.trans_assoc
      (L.identify d (hd t) (hd s)) (L.identify d (hd t) (hd s)).symm,
      Equiv.self_trans_symm, Equiv.refl_trans]
  have heq := hloc.apply_eq_of_preconnectedSpace b a
  have ha : transition a = Equiv.refl (F (γ a)) := by
    dsimp only [transition]
    rw [L.identify_self, L.identify_self]
    rfl
  rw [ha] at heq
  exact Equiv.trans_eq_refl_iff_eq_symm.mp heq |>.trans (Equiv.symm_symm _)

open scoped unitInterval

/-- Any common continuous segment gives the same comparison in both charts. -/
theorem identify_eq_on_interval (γ : C(unitInterval, X)) {a b : unitInterval} (hab : a ≤ b)
    (c d : ι) (hc : ∀ t ∈ Set.Icc a b, γ t ∈ L.domain c)
    (hd : ∀ t ∈ Set.Icc a b, γ t ∈ L.domain d) :
    L.identify c (hc a ⟨le_rfl,hab⟩) (hc b ⟨hab,le_rfl⟩) =
      L.identify d (hd a ⟨le_rfl,hab⟩) (hd b ⟨hab,le_rfl⟩) := by
  let : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact L.identify_eq_of_continuous (fun t : Set.Icc a b => γ t.val)
    (γ.continuous.comp continuous_subtype_val) c d
    (fun t => hc t.val t.property) (fun t => hd t.val t.property)
    ⟨a,le_rfl,hab⟩ ⟨b,hab,le_rfl⟩

end AtlasTransport
end ExtendibilityPaper.Transport
