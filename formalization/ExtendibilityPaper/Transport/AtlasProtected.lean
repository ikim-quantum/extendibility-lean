import ExtendibilityPaper.Transport.AtlasQuantum
import ExtendibilityPaper.Transport.Protected

/-!
# Protected readouts from germs of atlas comparisons

Readout preservation is required only on some sufficiently small chart
neighborhood at each point. Germ compatibility and local constancy extend
this law along any covered continuous segment. The existing subdivision,
path action, and physical channel composite are unchanged.
-/

noncomputable section
namespace ExtendibilityPaper.Transport

universe u v w z
variable {X : Type u} [TopologicalSpace X] {F : X → Type v}
variable {ι : Type w} {K : Type z}

namespace AtlasTransport

variable (L : AtlasTransport X F ι) (readout : ∀ x, F x → K)

/-- Some germ of chart comparisons at each point preserves the readout.
No topology on the readout type and no globally preserved chart are required. -/
def LocallyPreservesReadout : Prop :=
  ∀ x, ∃ c, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ hV : V ⊆ L.domain c,
    ∀ y z (hy : y ∈ V) (hz : z ∈ V) (ρ : F y),
      readout z (L.identify c (hV hy) (hV hz) ρ) = readout y ρ

variable (hlocal : L.LocallyPreservesReadout readout)
include hlocal

/-- Local preservation passes to any chart along a connected continuous
curve in that chart, using overlap germs near each curve point. -/
theorem identify_preserves_readout_of_continuous
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (γ : T → X) (hγ : Continuous γ) (c : ι)
    (hc : ∀ t, γ t ∈ L.domain c) (a b : T) (ρ : F (γ a)) :
    readout (γ b) (L.identify c (hc a) (hc b) ρ) = readout (γ a) ρ := by
  let f : T → K := fun t => readout (γ t) (L.identify c (hc a) (hc t) ρ)
  have hconst : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro t
    obtain ⟨d,V,hVo,htV,hV,hpres⟩ := hlocal (γ t)
    obtain ⟨W,hWo,htW,hW,hagree⟩ := L.overlap c d (γ t) (hc t) (hV htV)
    filter_upwards [(hγ.isOpen_preimage (V ∩ W) (hVo.inter hWo)).mem_nhds
      (show γ t ∈ V ∩ W from ⟨htV,htW⟩)] with s hs
    dsimp only [f]
    rw [← L.identify_triangle c (γ a) (γ t) (γ s) (hc a) (hc t) (hc s)]
    change readout (γ s) (L.identify c (hc t) (hc s)
      (L.identify c (hc a) (hc t) ρ)) = _
    rw [hagree (γ t) (γ s) htW hs.2]
    exact hpres (γ t) (γ s) htV hs.1 (L.identify c (hc a) (hc t) ρ)
  have he := hconst.apply_eq_of_preconnectedSpace b a
  change readout (γ b) (L.identify c (hc a) (hc b) ρ) =
    readout (γ a) (L.identify c (hc a) (hc a) ρ) at he
  rw [L.identify_self] at he
  exact he

open scoped unitInterval

theorem identify_preserves_readout_on_interval (γ : C(unitInterval,X))
    {a b : unitInterval} (hab : a ≤ b) (c : ι)
    (hc : ∀ t ∈ Set.Icc a b, γ t ∈ L.domain c) (ρ : F (γ a)) :
    readout (γ b)
      (L.identify c (hc a ⟨le_rfl,hab⟩) (hc b ⟨hab,le_rfl⟩) ρ) = readout (γ a) ρ := by
  let : PreconnectedSpace (Set.Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  exact L.identify_preserves_readout_of_continuous readout hlocal
    (fun t : Set.Icc a b => γ t.val) (γ.continuous.comp continuous_subtype_val) c
    (fun t => hc t.val t.property) ⟨a,le_rfl,hab⟩ ⟨b,hab,le_rfl⟩ ρ

/-- Preservation holds for the segment chart already chosen by the atlas. -/
theorem segment_preserves_readout (γ : C(unitInterval,X)) (a b : unitInterval)
    (hab : a ≤ b) (h : L.Covered γ a b) (ρ : F (γ a)) :
    readout (γ b) (L.segment γ a b hab h ρ) = readout (γ a) ρ :=
  L.identify_preserves_readout_on_interval readout hlocal γ hab h.choose h.choose_spec ρ

/-- The same finite sequence of chart comparisons preserves the readout. -/
theorem intervalSequence_preserves_readout (γ : C(unitInterval,X))
    (t : ℕ → unitInterval) (hm : Monotone t)
    (hc : ∀ n, L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) (ρ : F a) :
    readout b (L.intervalSequence γ t hm hc n ha hb ρ) = readout a ρ := by
  subst a b
  change readout (γ (t n))
    (sequenceEquiv (fun i => L.segment γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n ρ) = _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sequenceEquiv_succ,Equiv.trans_apply,
      L.segment_preserves_readout readout hlocal,ih]

/-- A germ of preservation at each point protects the readout under the
existing subdivision-independent path action. -/
theorem pathAction_preserves_readout {a b : X} (p : Path a b) (ρ : F a) :
    readout b (L.pathAction p ρ) = readout a ρ := by
  rw [L.pathAction_eq p (L.subdivision p.toContinuousMap)]
  exact L.intervalSequence_preserves_readout readout hlocal _ _ _ _ _ _ _ ρ

end AtlasTransport

namespace AtlasTransport

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable {B : X → Type*} [∀ x,Fintype (B x)] [∀ x,DecidableEq (B x)]
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : ∀ x,StateSet (B x)} (L : AtlasTransport X (fun x => S x) ι)
variable (R : ∀ c x y, x ∈ L.domain c → y ∈ L.domain c → ChannelIso (S x) (S y))
variable (hR : ∀ c x y hx hy, (R c x y hx hy).toEquiv = L.identify c hx hy)
variable (readout : ∀ x, QChannel (B x) K)
variable (hlocal : L.LocallyPreservesReadout (fun x ρ => (readout x).mapState ρ.val))

include hlocal in
/-- The original physical path composite preserves the complete readout;
the smaller preservation neighborhoods never select new path channels. -/
theorem quantumHomotopyTransport_preservesReadout :
    (L.quantumHomotopyTransport R hR).PreservesReadout readout := by
  intro a b p ρ hρ
  have hp := L.pathAction_preserves_readout (fun x σ => (readout x).mapState σ.val)
    hlocal p ⟨ρ,hρ⟩
  have he := congrArg (fun e : S a ≃ S b => (e ⟨ρ,hρ⟩).val)
    (L.pathComparison_toEquiv R hR p)
  change (L.pathComparison R p).forward.mapState ρ = (L.pathAction p ⟨ρ,hρ⟩).val at he
  change (readout b).mapState ((L.pathComparison R p).forward.mapState ρ) = _
  rw [he]
  exact hp

/-- Every prescribed readout fiber uses exactly the retained physical
assignment, chosen before the readout or its prescribed density matrix. -/
def protectedHomotopyTransport (τ : QState K) :
    QuantumHomotopyTransport (fun x => (S x).fiber (readout x) τ) :=
  (L.quantumHomotopyTransport R hR).onFiber readout
    (L.quantumHomotopyTransport_preservesReadout R hR readout hlocal) τ

@[simp] theorem protectedHomotopyTransport_forward (τ : QState K)
    {a b : X} (p : Path a b) :
    ((L.protectedHomotopyTransport R hR readout hlocal τ).comparison p).forward =
      (L.pathComparison R p).forward := rfl

@[simp] theorem protectedHomotopyTransport_backward (τ : QState K)
    {a b : X} (p : Path a b) :
    ((L.protectedHomotopyTransport R hR readout hlocal τ).comparison p).backward =
      (L.pathComparison R p).backward := rfl

theorem protectedHomotopyTransport_toEquiv (τ : QState K)
    {a b : X} (p : Path a b) (ρ : (S a).fiber (readout a) τ) :
    ⟨(((L.protectedHomotopyTransport R hR readout hlocal τ).comparison p).toEquiv ρ).val,
      (((L.protectedHomotopyTransport R hR readout hlocal τ).comparison p).toEquiv ρ).property.1⟩ =
      L.pathAction p ⟨ρ.val,ρ.property.1⟩ := by
  change (L.pathComparison R p).toEquiv ⟨ρ.val,ρ.property.1⟩ = _
  rw [L.pathComparison_toEquiv R hR]

include hlocal in
/-- One existing physical assignment acts on all prescribed readout fibers,
including empty fibers. -/
theorem exists_uniform_protected_transport :
    ∃ T : QuantumHomotopyTransport S,
      T = L.quantumHomotopyTransport R hR ∧ T.PreservesReadout readout ∧
      ∀ τ : QState K,
        ∃ Tτ : QuantumHomotopyTransport (fun x => (S x).fiber (readout x) τ),
          ∀ a b (p : Path a b),
            (Tτ.comparison p).forward = (T.comparison p).forward ∧
            (Tτ.comparison p).backward = (T.comparison p).backward := by
  refine ⟨L.quantumHomotopyTransport R hR,rfl,
    L.quantumHomotopyTransport_preservesReadout R hR readout hlocal,?_⟩
  intro τ
  exact ⟨L.protectedHomotopyTransport R hR readout hlocal τ,fun _ _ _ => ⟨rfl,rfl⟩⟩

end AtlasTransport
end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Transport.AtlasTransport.identify_preserves_readout_of_continuous,
      ``ExtendibilityPaper.Transport.AtlasTransport.segment_preserves_readout,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_preserves_readout,
      ``ExtendibilityPaper.Transport.AtlasTransport.quantumHomotopyTransport_preservesReadout,
      ``ExtendibilityPaper.Transport.AtlasTransport.protectedHomotopyTransport,
      ``ExtendibilityPaper.Transport.AtlasTransport.protectedHomotopyTransport_toEquiv,
      ``ExtendibilityPaper.Transport.AtlasTransport.exists_uniform_protected_transport] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
