import ExtendibilityPaper.Transport.Quantum
import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Continuous-square and endpoint-fixed homotopy laws

Compactness supplies the finite grid, and local triangle coherence supplies its
commuting squares. Boundary transport is the already constructed, subdivision-
independent finite channel composite.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

universe u v
variable {X : Type u} [TopologicalSpace X] {F : X → Type v}
namespace LocalTransport
variable (L : LocalTransport X F)
open scoped unitInterval

/-- Transport with the endpoints named as in `Path a b`. -/
def pathAction {a b : X} (p : Path a b) : F a ≃ F b := by
  have h0 := p.source
  have h1 := p.target
  exact (Equiv.cast (congrArg F h0.symm)).trans
    ((L.along p.toContinuousMap).trans (Equiv.cast (congrArg F h1)))

/-- Normalizing the endpoints commutes with evaluating a finite subdivision. -/
theorem Subdivision.cast_action {γ : unitInterval → X} (D : L.Subdivision γ)
    {a b : X} (ha : γ 0 = a) (hb : γ 1 = b) :
    (Equiv.cast (congrArg F ha.symm)).trans
      (D.action.trans (Equiv.cast (congrArg F hb))) =
    L.sequenceBetween (fun i ↦ γ (D.time i)) D.near D.length
      ((congrArg γ D.time_zero).trans ha) ((congrArg γ D.time_last).trans hb) := by
  subst a b
  rfl

/-- Compute path transport using any subordinate subdivision. -/
theorem pathAction_eq {a b : X} (p : Path a b) (D : L.Subdivision p) :
    L.pathAction p = L.sequenceBetween (fun i ↦ p (D.time i)) D.near D.length
      (by rw [D.time_zero]; exact p.source) (by rw [D.time_last]; exact p.target) := by
  unfold pathAction
  rw [L.along_eq p.toContinuousMap D]
  exact D.cast_action L p.source p.target

/-- Boundary actions around any continuous square commute. The four edge paths
are arbitrary and need not be endpoint-fixed or injective. -/
theorem square {a b c d : X} (p : Path a b) (q : Path c d)
    (l : Path a c) (r : Path b d) (H : C(unitInterval × unitInterval, X))
    (hp : ∀ t, H (0, t) = p t) (hq : ∀ t, H (1, t) = q t)
    (hl : ∀ s, H (s, 0) = l s) (hr : ∀ s, H (s, 1) = r s) :
    (L.pathAction p).trans (L.pathAction r) = (L.pathAction l).trans (L.pathAction q) := by
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, hcover⟩ := L.homotopy_subdivision H
  have htN := hN N le_rfl
  let x (i j : ℕ) := H (t i, t j)
  have hc : ∀ i j, ∃ z, x i j ∈ L.neighbourhood z ∧
      x i (j + 1) ∈ L.neighbourhood z ∧
      x (i + 1) j ∈ L.neighbourhood z ∧
      x (i + 1) (j + 1) ∈ L.neighbourhood z := by
    intro i j
    obtain ⟨z, hz⟩ := hcover i j
    exact ⟨z, hz _ ⟨le_rfl, htm i.le_succ⟩ _ ⟨le_rfl, htm j.le_succ⟩,
      hz _ ⟨le_rfl, htm i.le_succ⟩ _ ⟨htm j.le_succ, le_rfl⟩,
      hz _ ⟨htm i.le_succ, le_rfl⟩ _ ⟨le_rfl, htm j.le_succ⟩,
      hz _ ⟨htm i.le_succ, le_rfl⟩ _ ⟨htm j.le_succ, le_rfl⟩⟩
  have hh : ∀ i j, L.Near (x i j) (x i (j + 1)) := by
    intro i j
    obtain ⟨z, ha, hb, _, _⟩ := hc i j
    exact ⟨z, ha, hb⟩
  have hv : ∀ i j, L.Near (x i j) (x (i + 1) j) := by
    intro i j
    obtain ⟨z, ha, _, hd, _⟩ := hc i j
    exact ⟨z, ha, hd⟩
  let Dp : L.Subdivision p := ⟨t, ht0, htm, N, htN, by
    intro j
    obtain ⟨z, hz⟩ := hcover 0 j
    exact ⟨z, fun s hs ↦ by
      rw [← hp s]
      exact hz _ ⟨ht0.le, bot_le⟩ s hs⟩⟩
  let Dq : L.Subdivision q := ⟨t, ht0, htm, N, htN, by
    intro j
    obtain ⟨z, hz⟩ := hcover N j
    exact ⟨z, fun s hs ↦ by
      rw [← hq s]
      exact hz _ ⟨htN.le, by rw [hN (N + 1) N.le_succ]⟩ s hs⟩⟩
  let Dl : L.Subdivision l := ⟨t, ht0, htm, N, htN, by
    intro i
    obtain ⟨z, hz⟩ := hcover i 0
    exact ⟨z, fun s hs ↦ by
      rw [← hl s]
      exact hz s hs _ ⟨ht0.le, bot_le⟩⟩⟩
  let Dr : L.Subdivision r := ⟨t, ht0, htm, N, htN, by
    intro i
    obtain ⟨z, hz⟩ := hcover i N
    exact ⟨z, fun s hs ↦ by
      rw [← hr s]
      exact hz s hs _ ⟨htN.le, by rw [hN (N + 1) N.le_succ]⟩⟩⟩
  have ha : x 0 0 = a := by simp [x, ht0, hp]
  have hb : x 0 N = b := by simp [x, ht0, htN, hp]
  have hc' : x N 0 = c := by simp [x, ht0, htN, hq]
  have hd : x N N = d := by simp [x, htN, hq]
  have hgrid := L.grid_coherence_between x hh hv hc N N ha hb hc' hd
  have htop : L.sequenceBetween (x 0) (hh 0) N ha hb = L.pathAction p := by
    rw [L.pathAction_eq p Dp]
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, Dp, ht0, hp])
  have hbottom : L.sequenceBetween (x N) (hh N) N hc' hd = L.pathAction q := by
    rw [L.pathAction_eq q Dq]
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, Dq, htN, hq])
  have hleft : L.sequenceBetween (fun i ↦ x i 0) (fun i ↦ hv i 0) N ha hc' = L.pathAction l := by
    rw [L.pathAction_eq l Dl]
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, Dl, ht0, hl])
  have hright : L.sequenceBetween (fun i ↦ x i N) (fun i ↦ hv i N) N hb hd = L.pathAction r := by
    rw [L.pathAction_eq r Dr]
    exact L.sequenceBetween_congr _ _ _ _ _ _ _ _ _ (by intro i; simp [x, Dr, htN, hr])
  simpa only [htop, hbottom, hleft, hright] using hgrid

@[simp] theorem pathAction_refl (a : X) : L.pathAction (Path.refl a) = Equiv.refl (F a) := by
  let D := Classical.choice (L.subdivision_nonempty (Path.refl a).toContinuousMap)
  rw [L.pathAction_eq (Path.refl a) D]
  exact L.sequenceBetween_const a D.length _

/-- Endpoint-fixed homotopies induce identical actions on the constrained fibres. -/
theorem pathAction_homotopic {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    L.pathAction p = L.pathAction q := by
  obtain ⟨H⟩ := h
  have hsquare := L.square p q (Path.refl a) (Path.refl b) H.toHomotopy.toContinuousMap
    H.apply_zero H.apply_one (fun s ↦ H.source s) (fun s ↦ H.target s)
  simpa only [L.pathAction_refl, Equiv.trans_refl, Equiv.refl_trans] using hsquare

end LocalTransport
end ExtendibilityPaper.Transport
