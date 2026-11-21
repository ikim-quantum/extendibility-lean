import ExtendibilityPaper.Transport.Homotopy

/-!
# One quantum homotopy transport assignment

The construction takes only the local comparison cover, local identity/triangle
laws, and local CPTP representatives. Subdivision, its independence, all path
laws, and genuine representatives for the resulting actions are proved.
-/

noncomputable section

namespace ExtendibilityPaper.Transport

universe u v

variable {X : Type u} [TopologicalSpace X] {F : X → Type v}

namespace LocalTransport

variable (L : LocalTransport X F)

open scoped unitInterval

/-- Concatenation is respected by the single subdivision-independent assignment. -/
theorem pathAction_trans {a b c : X} (p : Path a b) (q : Path b c) :
    L.pathAction (p.trans q) = (L.pathAction p).trans (L.pathAction q) := by
  let H : C(unitInterval × unitInterval, X) :=
    ⟨fun z ↦ (p.trans q).extend ((z.1 : ℝ) * (1 + (z.2 : ℝ)) / 2), by fun_prop⟩
  have hp : ∀ t, H (0, t) = (Path.refl a) t := by
    intro t
    change (p.trans q).extend ((0 : ℝ) * (1 + (t : ℝ)) / 2) = a
    simp
  have hq : ∀ t, H (1, t) = q t := by
    intro t
    change (p.trans q).extend ((1 : ℝ) * (1 + (t : ℝ)) / 2) = q t
    rw [one_mul, Path.extend_trans_of_half_le p q (by linarith [unitInterval.nonneg t])]
    convert q.extend_extends' t using 1
    congr 1
    ring
  have hl : ∀ s, H (s, 0) = p s := by
    intro s
    change (p.trans q).extend ((s : ℝ) * (1 + (0 : ℝ)) / 2) = p s
    rw [add_zero, mul_one, Path.extend_trans_of_le_half p q (by linarith [unitInterval.le_one s])]
    convert p.extend_extends' s using 1
    congr 1
    ring
  have hr : ∀ s, H (s, 1) = (p.trans q) s := by
    intro s
    change (p.trans q).extend ((s : ℝ) * (1 + (1 : ℝ)) / 2) = (p.trans q) s
    convert (p.trans q).extend_extends' s using 1
    congr 1
    ring
  have hsquare := L.square (Path.refl a) q p (p.trans q) H hp hq hl hr
  simpa only [L.pathAction_refl, Equiv.refl_trans] using hsquare

/-- Reversing a path gives the inverse action on its constrained state set. -/
@[simp] theorem pathAction_symm {a b : X} (p : Path a b) :
    L.pathAction p.symm = (L.pathAction p).symm := by
  apply Equiv.trans_eq_refl_iff_eq_symm.mp
  rw [← L.pathAction_trans, L.pathAction_homotopic (Path.Homotopic.symm_trans p), L.pathAction_refl]

/-- Every finite comparison inside one neighbourhood is its direct comparison. -/
theorem sequence_local (x : ℕ → X)
    (h : ∀ n, L.Near (x n) (x (n + 1))) (c : X)
    (hx : ∀ n, x n ∈ L.neighbourhood c) (n : ℕ) :
    L.sequence x h n = L.identify ⟨c, hx 0, hx n⟩ := by
  induction n with
  | zero => exact (L.identify_self (x 0) _).symm
  | succ n ih =>
      change (L.sequence x h n).trans (L.identify (h n)) = _
      rw [ih]
      exact L.identify_triangle c (x 0) (x n) (x (n + 1)) (hx 0) (hx n) (hx (n + 1))

/-- The assembled action agrees with the supplied comparison whenever a whole
path lies in one comparison neighbourhood. -/
theorem pathAction_local {a b : X} (p : Path a b) (c : X)
    (hp : ∀ t, p t ∈ L.neighbourhood c) :
    L.pathAction p = L.identify ⟨c, by simpa using hp 0, by simpa using hp 1⟩ := by
  let D := Classical.choice (L.subdivision_nonempty p.toContinuousMap)
  rw [L.pathAction_eq p D]
  have norm {x : ℕ → X} (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ)
      {a b : X} (ha : x 0 = a) (hb : x n = b) (hx : ∀ i, x i ∈ L.neighbourhood c) :
      L.sequenceBetween x h n ha hb =
        L.identify ⟨c, ha ▸ hx 0, hb ▸ hx n⟩ := by
    subst a b
    exact L.sequence_local x h c hx n
  exact norm _ _ _ _ (fun i ↦ hp (D.time i))

end LocalTransport

/-- A coherent action of paths on possibly empty fibres, invariant under
endpoint-fixed homotopies. Equality refers to fibre actions. -/
structure HomotopyTransport (X : Type u) [TopologicalSpace X] (F : X → Type v) where
  /-- The equivalence assigned to a path, on its endpoint fibres. -/
  action : ∀ {a b}, Path a b → F a ≃ F b
  /-- The constant path acts as the identity. -/
  action_refl : ∀ a, action (Path.refl a) = Equiv.refl (F a)
  /-- Concatenation acts by composition in path order. -/
  action_trans : ∀ {a b c} (p : Path a b) (q : Path b c),
    action (p.trans q) = (action p).trans (action q)
  /-- Path reversal acts by the inverse equivalence. -/
  action_symm : ∀ {a b} (p : Path a b), action p.symm = (action p).symm
  /-- Homotopies in `X` fixing both endpoints preserve the action. -/
  action_homotopic : ∀ {a b} {p q : Path a b}, p.Homotopic q → action p = action q

namespace LocalTransport

variable (L : LocalTransport X F)

/-- The homotopy transport assignment constructed from local data. -/
def homotopyTransport : HomotopyTransport X F where
  action := L.pathAction
  action_refl := L.pathAction_refl
  action_trans := L.pathAction_trans
  action_symm := L.pathAction_symm
  action_homotopic := L.pathAction_homotopic

end LocalTransport

variable {X : Type*} [TopologicalSpace X]
  {B : X → Type*} [∀ x, Fintype (B x)] [∀ x, DecidableEq (B x)]
  (S : ∀ x, StateSet (B x))

/-- One coherent path assignment whose equivalences have actual forward and
inverse CPTP representatives. The laws compare actions on `S`, rather than
channel values on arbitrary unconstrained inputs. -/
def HasQuantumHomotopyTransport : Prop :=
  ∃ T : HomotopyTransport X (fun x ↦ S x),
    ∀ a b (p : Path a b), HasCPTPRepresentative (T.action p)

namespace LocalTransport

variable {S}
  (L : LocalTransport X (fun x ↦ S x))
  (hlocal : ∀ x y (h : L.Near x y), HasCPTPRepresentative (L.identify h))
include hlocal

/-- The assembled action of any path has forward and inverse CPTP
representatives obtained from the local comparisons. -/
theorem pathAction_hasCPTPRepresentative {a b : X} (p : Path a b) :
    HasCPTPRepresentative (L.pathAction p) := by
  let D := Classical.choice (L.subdivision_nonempty p.toContinuousMap)
  rw [L.pathAction_eq p D]
  exact L.sequenceBetween_hasCPTPRepresentative hlocal _ _ _ _ _

/-- The abstract assembly lemma highlighted in the exposition summary. All
hypotheses are local, and the resulting identity, composition, reversal and
homotopy laws hold for one assignment simultaneously. -/
theorem hasQuantumHomotopyTransport : HasQuantumHomotopyTransport S := by
  refine ⟨L.homotopyTransport, ?_⟩
  intro a b p
  exact L.pathAction_hasCPTPRepresentative hlocal p

end LocalTransport

/-- A simultaneous choice of physical forward and inverse channels for every
path. Its laws compare induced actions on the constrained fibres. -/
structure QuantumHomotopyTransport where
  /-- Actual forward and inverse channels representing each path action. -/
  comparison : ∀ {a b}, Path a b → ChannelIso (S a) (S b)
  /-- The constant path induces the identity on its constrained state set. -/
  comparison_refl : ∀ a, (comparison (Path.refl a)).toEquiv = Equiv.refl (S a)
  /-- Composition is asserted for the induced constrained-state actions. -/
  comparison_trans : ∀ {a b c} (p : Path a b) (q : Path b c),
    (comparison (p.trans q)).toEquiv = (comparison p).toEquiv.trans (comparison q).toEquiv
  /-- Reversing a path induces the inverse constrained-state action. -/
  comparison_symm : ∀ {a b} (p : Path a b),
    (comparison p.symm).toEquiv = (comparison p).toEquiv.symm
  /-- Endpoint-fixed homotopies in the parameter space preserve the action. -/
  comparison_homotopic : ∀ {a b} {p q : Path a b}, p.Homotopic q →
    (comparison p).toEquiv = (comparison q).toEquiv

namespace LocalTransport

variable {S}
  (L : LocalTransport X (fun x ↦ S x))
  (hlocal : ∀ x y (h : L.Near x y), HasCPTPRepresentative (L.identify h))

/-- The physical representatives can be chosen for all paths simultaneously. -/
def quantumHomotopyTransport : QuantumHomotopyTransport S where
  comparison p := Classical.choose (L.pathAction_hasCPTPRepresentative hlocal p)
  comparison_refl a := by
    rw [Classical.choose_spec (L.pathAction_hasCPTPRepresentative hlocal (Path.refl a))]
    exact L.pathAction_refl a
  comparison_trans p q := by
    simp only [Classical.choose_spec (L.pathAction_hasCPTPRepresentative hlocal _)]
    exact L.pathAction_trans p q
  comparison_symm p := by
    simp only [Classical.choose_spec (L.pathAction_hasCPTPRepresentative hlocal _)]
    exact L.pathAction_symm p
  comparison_homotopic h := by
    simp only [Classical.choose_spec (L.pathAction_hasCPTPRepresentative hlocal _)]
    exact L.pathAction_homotopic h

/-- It suffices to provide one-direction CPTP representatives for every local
comparison: the representative for the reversed comparison supplies the inverse. -/
theorem hasQuantumHomotopyTransport_of_forward
    (hforward : ∀ x y (h : L.Near x y), HasForwardCPTPRepresentative (L.identify h)) :
    HasQuantumHomotopyTransport S := by
  apply L.hasQuantumHomotopyTransport
  intro x y h
  apply HasForwardCPTPRepresentative.toChannelIso (hforward x y h)
  rw [L.identify_reverse h]
  exact hforward y x (L.near_symm h)

end LocalTransport
end ExtendibilityPaper.Transport
