import ExtendibilityPaper.Quantum.TameNearbyInverseReverse
import ExtendibilityPaper.Quantum.TameTrivialAncilla

/-! Actual local CPTP isomorphisms on the manuscript's full information
convex. The same two physical channels represent every spectator extension.
Only the stated nearby finite-domain buffer remains a hypothesis; no inverse
law or protected-readout equation is assumed by the existence theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameNearbyIsomorphism
open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe WorkingCollar TameStateFamily
open TameNearbyComparisonPair TameNearbyBidirectional

universe u v w uA
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R r : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {p q : Point b R} {hr : 0 < r} {hw : 8*r < R}



variable (P : Pair H p q hr hw) (C : Channels P)
variable (data : BallDataOn H U R) (hrR : r ≤ R)
variable {micro : ℝ} (hmicro : 0 < micro) (hsmall : micro ≤ MainScales.microscopic d*r)
variable (hscale : r ≤ MainScales.macroscopic d*R)
variable (hpbuffer : p.HasDataBuffer U (8*r)) (hqbuffer : q.HasDataBuffer U (8*r))
variable (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
variable (hp : MacroCore.{u,v,w,uA} p C.macroForward)
variable (hq : MacroCore.{u,v,w,uA} q C.macroBackward)
variable (hpres : PreservesA.{u,v,w,uA} data hrR C)
variable (hreverse : P.forward.map '' (original b (4*r) '' deepOriginal q.collar (5*r)) ⊆
  original b (8*r) '' deepOriginal p.collar (3*r))

/-- Actual retained channels, extended by the identity on the spectator. -/
def ancillaIso (A : Type uA) [Fintype A] [DecidableEq A] :
    ChannelIso (statesA data hr hw hrR p A) (statesA data hr hw hrR q A) where
  forward := C.forward.ancilla A
  backward := C.backward.ancilla A
  forward_mem := fun _ hρ => (hpres A).1 hρ
  backward_mem := fun _ hρ => (hpres A).2 hρ
  backward_forward := TameNearbyInverse.backward_forward_of_mainScales P C data hrR
    hmicro hsmall hscale hpbuffer hdata hp hq hpres A
  forward_backward := TameNearbyInverseReverse.forward_backward_of_mainScales P C data hrR
    hmicro hsmall hscale hpbuffer hqbuffer hdata hp hq hpres hreverse A

/-- The ordinary isomorphism has definitionally the same physical channels. -/
def physicalIso : ChannelIso (states data hr hw hrR p) (states data hr hw hrR q) :=
  let e := ancillaIso P C data hrR hmicro hsmall hscale hpbuffer hqbuffer hdata hp hq hpres
    hreverse PUnit.{uA+1}
  ChannelIso.ofTrivialAncilla C.forward C.backward
    (mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw hr hrR (by linarith) p)
    (mem_stateSet_iff_trivialAncilla data (8*r) (by linarith) hw hr hrR (by linarith) q)
    (fun _ hρ => e.forward_mem _ hρ) (fun _ hρ => e.backward_mem _ hρ)
    e.backward_forward e.forward_backward

/-- Every sufficiently nearby admissible point has an actual information
convex isomorphism, with the physical representatives chosen before every
spectator. Empty fibers require no separate existence assumption. -/
theorem exists_open_channelIso (p : Point b R) (data : BallDataOn H U R)
    {micro : ℝ} (hr : 0<r) (hmicro : 0<micro)
    (hsmall : micro≤MainScales.microscopic d*r) (hscale : r≤MainScales.macroscopic d*R)
    (hpbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let hw := MainScales.working_width_lt hr hscale
    let hrR := MainScales.reference_le_data hr hscale
    ∃ (O : Set (Point b R)), IsOpen O ∧ p∈O ∧
      ∀ q : O, q.val.HasDataBuffer U (8*r) →
        ∃ e : ChannelIso (states data hr hw hrR p) (states data hr hw hrR q.val),
          ∀ (A : Type uA) [Fintype A] [DecidableEq A],
            ∃ eA : ChannelIso (statesA data hr hw hrR p A) (statesA data hr hw hrR q.val A),
              eA.forward = e.forward.ancilla A ∧ eA.backward = e.backward.ancilla A := by
  intro hw hrR
  obtain ⟨O,hO,hpO,P,hreverse,hchannels⟩ :=
    exists_open_core_channels (H:=H) p data hr hmicro hsmall hscale hpbuffer hdata
  refine ⟨O,hO,hpO,?_⟩
  intro q hqbuffer
  obtain ⟨C,_hpWitness,_hqWitness,hp,hq,hpres⟩ := hchannels q hqbuffer
  refine ⟨physicalIso (P q) C data hrR hmicro hsmall hscale hpbuffer hqbuffer hdata
    hp hq hpres (hreverse q),?_⟩
  intro A _ _
  exact ⟨ancillaIso (P q) C data hrR hmicro hsmall hscale hpbuffer hqbuffer hdata
    hp hq hpres (hreverse q) A,rfl,rfl⟩

end ExtendibilityPaper.TameNearbyIsomorphism

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.TameNearbyIsomorphism.ancillaIso,
      ``ExtendibilityPaper.TameNearbyIsomorphism.physicalIso,
      ``ExtendibilityPaper.TameNearbyIsomorphism.exists_open_channelIso] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
