import ExtendibilityPaper.Transport.Protected
import ExtendibilityPaper.Transport.Pullback

/-! # Homotopy transport represented by untensored physical channels

A fixed finite spectator is acted on by the identity. The representatives
are actual channels on the varying physical systems, with exact channel
equalities after adjoining the spectator. Path and homotopy laws are the
laws of the admitted state fibers; no all-operator composition law is added.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

universe uX uA uB uK uY
variable {X : Type uX} [TopologicalSpace X]
variable (A : Type uA) [Fintype A] [DecidableEq A]
variable {B : X → Type uB} [∀ x, Fintype (B x)] [∀ x, DecidableEq (B x)]
variable (S : ∀ x, StateSet (A × B x))
variable {K : Type uK} [Fintype K] [DecidableEq K]
variable (readout : ∀ x, QChannel (A × B x) K)

/-- Actual physical representatives together with their joint readout law.
The tensor equalities are equalities of complete channels on all operators. -/
structure PhysicalQuantumHomotopyTransport where
  transport : QuantumHomotopyTransport S
  physicalForward : ∀ {x y}, Path x y → QChannel (B x) (B y)
  physicalBackward : ∀ {x y}, Path x y → QChannel (B y) (B x)
  forward_eq : ∀ {x y} (p : Path x y),
    (transport.comparison p).forward = (physicalForward p).ancilla A
  backward_eq : ∀ {x y} (p : Path x y),
    (transport.comparison p).backward = (physicalBackward p).ancilla A
  preservesReadout : transport.PreservesReadout readout

/-- Existence records untensored physical representatives, not only joint
channels on the spectator and physical system. -/
def HasPhysicalQuantumHomotopyTransport : Prop :=
  Nonempty (PhysicalQuantumHomotopyTransport A S readout)

namespace PhysicalQuantumHomotopyTransport
variable {A S readout}

/-- Package a constructed transport and its existing physical path channels.
No channels or representatives are selected by this constructor. -/
def ofQuantum (T : QuantumHomotopyTransport S)
    (Φ : ∀ {x y}, Path x y → QChannel (B x) (B y))
    (Ψ : ∀ {x y}, Path x y → QChannel (B y) (B x))
    (hΦ : ∀ {x y} (p : Path x y), (T.comparison p).forward = (Φ p).ancilla A)
    (hΨ : ∀ {x y} (p : Path x y), (T.comparison p).backward = (Ψ p).ancilla A)
    (hreadout : T.PreservesReadout readout) :
    PhysicalQuantumHomotopyTransport A S readout :=
  ⟨T,Φ,Ψ,hΦ,hΨ,hreadout⟩

variable (T : PhysicalQuantumHomotopyTransport A S readout)

include T in
theorem hasPhysicalQuantumHomotopyTransport : HasPhysicalQuantumHomotopyTransport A S readout :=
  ⟨T⟩

/-- The exact forward channel equality evaluated on an arbitrary operator. -/
theorem forward_operator {x y : X} (p : Path x y) (Z : Operator (A × B x)) :
    (T.transport.comparison p).forward.toLinearMap Z =
      ((T.physicalForward p).ancilla A).toLinearMap Z := by rw [T.forward_eq]

/-- The exact backward channel equality evaluated on an arbitrary operator. -/
theorem backward_operator {x y : X} (p : Path x y) (Z : Operator (A × B y)) :
    (T.transport.comparison p).backward.toLinearMap Z =
      ((T.physicalBackward p).ancilla A).toLinearMap Z := by rw [T.backward_eq]

/-- Prescribed readout fibers inherit the identical untensored channels.
In particular their representative choice does not depend on τ. -/
def onFiber (τ : QState K) : PhysicalQuantumHomotopyTransport A
    (fun x => (S x).fiber (readout x) τ) readout where
  transport := T.transport.onFiber readout T.preservesReadout τ
  physicalForward := T.physicalForward
  physicalBackward := T.physicalBackward
  forward_eq p := T.forward_eq p
  backward_eq p := T.backward_eq p
  preservesReadout x y p ρ hρ := T.preservesReadout x y p ρ hρ.1

@[simp] theorem onFiber_transport (τ : QState K) :
    (T.onFiber τ).transport = T.transport.onFiber readout T.preservesReadout τ := rfl

@[simp] theorem onFiber_physicalForward (τ : QState K) {x y : X} (p : Path x y) :
    (T.onFiber τ).physicalForward p = T.physicalForward p := rfl

@[simp] theorem onFiber_physicalBackward (τ : QState K) {x y : X} (p : Path x y) :
    (T.onFiber τ).physicalBackward p = T.physicalBackward p := rfl

variable {Y : Type uY} [TopologicalSpace Y]

/-- A continuous family uses exactly the physical representatives of its
image paths, including their spectator and joint readout properties. -/
def pullback (f : Y → X) (hf : Continuous f) :
    PhysicalQuantumHomotopyTransport A (fun y => S (f y)) (fun y => readout (f y)) where
  transport := T.transport.pullback f hf
  physicalForward p := T.physicalForward (p.map hf)
  physicalBackward p := T.physicalBackward (p.map hf)
  forward_eq p := T.forward_eq (p.map hf)
  backward_eq p := T.backward_eq (p.map hf)
  preservesReadout x y p ρ hρ := T.preservesReadout (f x) (f y) (p.map hf) ρ hρ

@[simp] theorem pullback_physicalForward (f : Y → X) (hf : Continuous f)
    {x y : Y} (p : Path x y) :
    (T.pullback f hf).physicalForward p = T.physicalForward (p.map hf) := rfl

@[simp] theorem pullback_physicalBackward (f : Y → X) (hf : Continuous f)
    {x y : Y} (p : Path x y) :
    (T.pullback f hf).physicalBackward p = T.physicalBackward (p.map hf) := rfl

end PhysicalQuantumHomotopyTransport

namespace HasPhysicalQuantumHomotopyTransport
variable {A S readout}

theorem onFiber (h : HasPhysicalQuantumHomotopyTransport A S readout) (τ : QState K) :
    HasPhysicalQuantumHomotopyTransport A (fun x => (S x).fiber (readout x) τ) readout := by
  obtain ⟨T⟩ := h
  exact ⟨T.onFiber τ⟩

theorem pullback (h : HasPhysicalQuantumHomotopyTransport A S readout)
    {Y : Type uY} [TopologicalSpace Y] (f : Y → X) (hf : Continuous f) :
    HasPhysicalQuantumHomotopyTransport A (fun y => S (f y)) (fun y => readout (f y)) := by
  obtain ⟨T⟩ := h
  exact ⟨T.pullback f hf⟩

end HasPhysicalQuantumHomotopyTransport
end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Transport.PhysicalQuantumHomotopyTransport.ofQuantum,
      ``ExtendibilityPaper.Transport.PhysicalQuantumHomotopyTransport.forward_operator,
      ``ExtendibilityPaper.Transport.PhysicalQuantumHomotopyTransport.backward_operator,
      ``ExtendibilityPaper.Transport.PhysicalQuantumHomotopyTransport.onFiber,
      ``ExtendibilityPaper.Transport.PhysicalQuantumHomotopyTransport.pullback,
      ``ExtendibilityPaper.Transport.HasPhysicalQuantumHomotopyTransport.onFiber,
      ``ExtendibilityPaper.Transport.HasPhysicalQuantumHomotopyTransport.pullback] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
