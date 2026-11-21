import ExtendibilityPaper.Transport.Assignment

/-!
# Pulling quantum homotopy transport back along a continuous family

A path is sent through the family map and uses precisely the existing
comparison channels for that image path. No new representatives are selected.
-/

noncomputable section
namespace ExtendibilityPaper.Transport

universe uX uY uF
variable {X : Type uX} [TopologicalSpace X]
variable {Y : Type uY} [TopologicalSpace Y]

namespace HomotopyTransport
variable {F : X → Type uF}

/-- Restrict a coherent path action to an arbitrary continuous family. -/
def pullback (T : HomotopyTransport X F) (f : Y → X) (hf : Continuous f) :
    HomotopyTransport Y (fun y => F (f y)) where
  action p := T.action (p.map hf)
  action_refl y := T.action_refl (f y)
  action_trans p q := by
    rw [Path.map_trans]
    exact T.action_trans (p.map hf) (q.map hf)
  action_symm p := T.action_symm (p.map hf)
  action_homotopic h := T.action_homotopic (h.map ⟨f,hf⟩)

@[simp] theorem pullback_action (T : HomotopyTransport X F) (f : Y → X)
    (hf : Continuous f) {a b : Y} (p : Path a b) :
    (T.pullback f hf).action p = T.action (p.map hf) := rfl

end HomotopyTransport

variable {B : X → Type uF} [∀ x, Fintype (B x)] [∀ x, DecidableEq (B x)]
variable {S : ∀ x, StateSet (B x)}

namespace QuantumHomotopyTransport

/-- The physical representatives are literally those of the image path. -/
def pullback (T : QuantumHomotopyTransport S) (f : Y → X) (hf : Continuous f) :
    QuantumHomotopyTransport (fun y => S (f y)) where
  comparison p := T.comparison (p.map hf)
  comparison_refl y := T.comparison_refl (f y)
  comparison_trans p q := by
    rw [Path.map_trans]
    exact T.comparison_trans (p.map hf) (q.map hf)
  comparison_symm p := T.comparison_symm (p.map hf)
  comparison_homotopic h := T.comparison_homotopic (h.map ⟨f,hf⟩)

@[simp] theorem pullback_comparison (T : QuantumHomotopyTransport S)
    (f : Y → X) (hf : Continuous f) {a b : Y} (p : Path a b) :
    (T.pullback f hf).comparison p = T.comparison (p.map hf) := rfl

@[simp] theorem pullback_forward (T : QuantumHomotopyTransport S)
    (f : Y → X) (hf : Continuous f) {a b : Y} (p : Path a b) :
    ((T.pullback f hf).comparison p).forward = (T.comparison (p.map hf)).forward := rfl

@[simp] theorem pullback_backward (T : QuantumHomotopyTransport S)
    (f : Y → X) (hf : Continuous f) {a b : Y} (p : Path a b) :
    ((T.pullback f hf).comparison p).backward = (T.comparison (p.map hf)).backward := rfl

end QuantumHomotopyTransport

/-- Existence of physical homotopy transport is inherited by any continuous
family, using the representatives already supplied for its image paths. -/
theorem HasQuantumHomotopyTransport.pullback (h : HasQuantumHomotopyTransport S)
    (f : Y → X) (hf : Continuous f) :
    HasQuantumHomotopyTransport (fun y => S (f y)) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨T.pullback f hf,fun _ _ p => hT _ _ (p.map hf)⟩

end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Transport.HomotopyTransport.pullback,
      ``ExtendibilityPaper.Transport.QuantumHomotopyTransport.pullback,
      ``ExtendibilityPaper.Transport.QuantumHomotopyTransport.pullback_forward,
      ``ExtendibilityPaper.Transport.QuantumHomotopyTransport.pullback_backward,
      ``ExtendibilityPaper.Transport.HasQuantumHomotopyTransport.pullback] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
