import ExtendibilityPaper.Transport.AtlasHomotopy

/-!
# Physical path channels from a germ-compatible comparison atlas

Chart representatives are chosen first. Each path comparison is their
literal finite composition along a subdivision depending only on the base
cover and path. The homotopy laws concern the induced constrained actions.
-/
noncomputable section
namespace ExtendibilityPaper.Transport
open scoped unitInterval

/-- Finite composition of the actual physical channel isomorphisms. -/
def sequenceComparison {B : ℕ → Type*} [∀ n,Fintype (B n)] [∀ n,DecidableEq (B n)]
    {S : ∀ n,StateSet (B n)} (R : ∀ n,ChannelIso (S n) (S (n+1))) :
    ∀ n,ChannelIso (S 0) (S n)
  | 0 => ChannelIso.refl (S 0)
  | n+1 => (sequenceComparison R n).trans (R n)

theorem sequenceComparison_toEquiv {B : ℕ → Type*}
    [∀ n,Fintype (B n)] [∀ n,DecidableEq (B n)] {S : ∀ n,StateSet (B n)}
    (R : ∀ n,ChannelIso (S n) (S (n+1))) (n : ℕ) :
    (sequenceComparison R n).toEquiv = sequenceEquiv (fun i => (R i).toEquiv) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((sequenceComparison R n).trans (R n)).toEquiv = _
    have he : ((sequenceComparison R n).trans (R n)).toEquiv =
        (sequenceComparison R n).toEquiv.trans (R n).toEquiv := by ext ρ; rfl
    rw [he,ih,sequenceEquiv_succ]

namespace AtlasTransport
variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable {B : X → Type*} [∀ x,Fintype (B x)] [∀ x,DecidableEq (B x)]
variable {S : ∀ x,StateSet (B x)} (L : AtlasTransport X (fun x => S x) ι)
variable (R : ∀ c x y, x ∈ L.domain c → y ∈ L.domain c → ChannelIso (S x) (S y))
variable (hR : ∀ c x y hx hy, (R c x y hx hy).toEquiv = L.identify c hx hy)

/-- A segment uses the representative in its geometrically chosen chart. -/
def segmentComparison (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) : ChannelIso (S (γ a)) (S (γ b)) :=
  R h.choose (γ a) (γ b) (h.choose_spec a ⟨le_rfl,hab⟩) (h.choose_spec b ⟨hab,le_rfl⟩)

include hR in
theorem segmentComparison_toEquiv (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) :
    (L.segmentComparison R γ a b hab h).toEquiv = L.segment γ a b hab h :=
  hR _ _ _ _ _

/-- The physical comparison for the supplied geometry-only subdivision. -/
def intervalComparison (γ : C(unitInterval,X)) (t : ℕ → unitInterval)
    (hm : Monotone t) (hc : ∀ n,L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) : ChannelIso (S a) (S b) := by
  subst a b
  exact sequenceComparison (fun i => L.segmentComparison R γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n

include hR in
theorem intervalComparison_toEquiv (γ : C(unitInterval,X)) (t : ℕ → unitInterval)
    (hm : Monotone t) (hc : ∀ n,L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) :
    (L.intervalComparison R γ t hm hc n ha hb).toEquiv = L.intervalSequence γ t hm hc n ha hb := by
  subst a b
  change (sequenceComparison
    (fun i => L.segmentComparison R γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n).toEquiv = _
  rw [sequenceComparison_toEquiv]
  simp only [L.segmentComparison_toEquiv R hR]
  rfl

/-- The subdivision and segment chart choices contain no state, fibre,
or spectator data. Both physical channels are finite local composites. -/
def pathComparison {a b : X} (p : Path a b) : ChannelIso (S a) (S b) :=
  let D := L.subdivision p.toContinuousMap
  L.intervalComparison R p.toContinuousMap D.time D.monotone_time D.covered D.length
    (by rw [D.time_zero]; exact p.source) (by rw [D.time_last]; exact p.target)

include hR in
theorem pathComparison_toEquiv {a b : X} (p : Path a b) :
    (L.pathComparison R p).toEquiv = L.pathAction p := by
  rw [L.pathAction_eq p (L.subdivision p.toContinuousMap)]
  exact L.intervalComparison_toEquiv R hR _ _ _ _ _ _ _

/-- One simultaneous physical assignment from the retained chart channels. -/
def quantumHomotopyTransport : QuantumHomotopyTransport S where
  comparison := L.pathComparison R
  comparison_refl a := by rw [L.pathComparison_toEquiv R hR,L.pathAction_refl]
  comparison_trans p q := by
    simp only [L.pathComparison_toEquiv R hR]
    exact L.pathAction_trans p q
  comparison_symm p := by
    simp only [L.pathComparison_toEquiv R hR]
    exact L.pathAction_symm p
  comparison_homotopic h := by
    simp only [L.pathComparison_toEquiv R hR]
    exact L.pathAction_homotopic h

omit R hR in
/-- Germ-compatible local equivalences with genuine CPTP representatives
assemble into one path and homotopy transport, including empty fibres. -/
theorem hasQuantumHomotopyTransport
    (hlocal : ∀ c x y (hx : x ∈ L.domain c) (hy : y ∈ L.domain c),
      HasCPTPRepresentative (L.identify c hx hy)) : HasQuantumHomotopyTransport S := by
  let R c x y hx hy := Classical.choose (hlocal c x y hx hy)
  have hR c x y hx hy : (R c x y hx hy).toEquiv = L.identify c hx hy :=
    Classical.choose_spec (hlocal c x y hx hy)
  refine ⟨L.homotopyTransport,fun a b p => ⟨L.pathComparison R p,?_⟩⟩
  exact L.pathComparison_toEquiv R hR p

omit R hR in
theorem hasQuantumHomotopyTransport_of_forward
    (hlocal : ∀ c x y (hx : x ∈ L.domain c) (hy : y ∈ L.domain c),
      HasForwardCPTPRepresentative (L.identify c hx hy)) : HasQuantumHomotopyTransport S := by
  apply L.hasQuantumHomotopyTransport
  intro c x y hx hy
  apply HasForwardCPTPRepresentative.toChannelIso (hlocal c x y hx hy)
  rw [L.identify_reverse]
  exact hlocal c y x hy hx

end AtlasTransport
end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Transport.AtlasTransport.identify_eq_of_continuous,
      ``ExtendibilityPaper.Transport.AtlasTransport.AtlasSubdivision.action_eq,
      ``ExtendibilityPaper.Transport.AtlasTransport.square,
      ``ExtendibilityPaper.Transport.AtlasTransport.homotopyTransport,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathComparison,
      ``ExtendibilityPaper.Transport.AtlasTransport.quantumHomotopyTransport,
      ``ExtendibilityPaper.Transport.AtlasTransport.hasQuantumHomotopyTransport,
      ``ExtendibilityPaper.Transport.AtlasTransport.hasQuantumHomotopyTransport_of_forward] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
