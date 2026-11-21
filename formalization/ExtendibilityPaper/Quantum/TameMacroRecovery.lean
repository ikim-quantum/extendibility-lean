import ExtendibilityPaper.Geometry.TameGrowthCompletionAdmission
import ExtendibilityPaper.Quantum.TameStateFamily
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit

/-!
# Quantum recovery from the constructed tame growth circuit

Actual curvature and collar hypotheses construct all geometric layers and
their complete reference-ball branches. A full data buffer admits those
branches, and raw local extendibility supplies one physical recovery channel
for every positive consistent witness and every correlated spectator.

The witness region here is the whole width-eight working completion. This
intermediate theorem does not assume that a usual width-two IC witness
extends consistently to that larger region.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroRecovery

open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints
open Geometry.MicroRecipe

universe u v w

private theorem gate_ext {X : Type*} {g h : Geometry.Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input)
    (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- A source cut, using the actual inward collar of this parameter. -/
def cut (p : Point b R) (a t : ℝ) : Set (WorkingCollar.Completion b a) :=
  p.boundary_eq ▸ WorkingCollar.cutRegion p.collar a a t

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem cut_mono (p : Point b R) (a : ℝ) : Monotone (cut p a) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact WorkingCollar.cutRegion_mono hu.some a a

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
  [CompactSpace M] [T2Space M] in
@[simp] theorem cut_zero (p : Point b R) {a : ℝ} (ha : 0 ≤ a) :
    cut p a 0 = WorkingCollar.visibleRegion b a := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact WorkingCollar.cutRegion_zero hu.some a a ha

/-- All geometric and branch-provenance obligations are derived from genuine
tameness. The data buffer is tested on the entire working completion. -/
theorem exists_admitted_circuit (p : Point b R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ C : Geometry.Circuit (WorkingCollar.Completion b (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cut p (8*r) (-2*r)) (cut p (8*r) (3*r)) ∧
      HasAdmittedRecipeProvenance s (U := U) (R := R) univ r
        (standardScheduledConfigurations d micro r) C := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨C,hlen,hrun,hg⟩ := hc.exists_admitted_completion_circuit_eight
    hu.some hr hscale hmicro hmicroMax
  refine ⟨C,hlen,hrun,?_⟩
  intro L hL j
  obtain ⟨cfg,hcfg,c,_,hsupp,branch,hopen,hright,hs,hi,ho⟩ :=
    (hg L hL j).exists_exact_branch
  let p : Point f.boundary R := ⟨f,rfl,n,hR,hc,hu⟩
  let s := workingSource H p (8*r) (by linarith) (by linarith)
  let branch' : BallSection s c r := ⟨branch,hopen,hright⟩
  let q : AdmittedRecipe s (U := U) (R := R) univ r
      (standardScheduledConfigurations d micro r) := {
    query := ⟨c,branch',subset_univ _,branch_data_admitted (8*r) (by linarith)
      (by linarith) hr p hbuffer branch'⟩
    configuration := cfg
    allowed := hcfg
    enclosed := hsupp }
  refine ⟨q,?_⟩
  apply gate_ext
  · exact hs.symm
  · exact hi.symm
  · exact ho.symm

/-- The constructed growth circuit has one physical recovery channel valid
for all consistent positive witnesses and every correlated finite spectator.
Its input is the actual deep cut and its output is the actual enlarged cut. -/
theorem exists_recovery (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data
      (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) (-2*r)))
        (s.RegionBasis (cut p (8*r) (3*r))),
      ∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((constraints s data univ r (by linarith)).witnessStatesWithAncilla A)
          ((s.restriction (subset_univ (cut p (8*r) (-2*r)))).ancilla A)
          ((s.restriction (subset_univ (cut p (8*r) (3*r)))).ancilla A)
          (Φ.ancilla A) := by
  dsimp only
  obtain ⟨C,_,hC,hp⟩ := exists_admitted_circuit (H := H) p hr hscale
    hmicro hmicroMax hbuffer
  exact exists_channel_of_admittedCircuit _ data hC hp (subset_univ _)
    (subset_univ _) (by linarith) hdata

end ExtendibilityPaper.TameMacroRecovery

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroRecovery.exists_admitted_circuit,
      ``ExtendibilityPaper.TameMacroRecovery.exists_recovery] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
