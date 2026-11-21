import ExtendibilityPaper.Quantum.TameMacroRecovery
import ExtendibilityPaper.Quantum.ImmersedBranchUntouched

/-!
# The actual macro recovery channel fixes its deep core

The constructed source circuit avoids the depth `-3*r` core. Literal
restriction and placement retain this fact, and the admitted compiler
retains the same geometric circuit. Consequently one physical channel has
both the witness-recovery identity and an unconditional core readout
identity on every operator, with every spectator.

Recovery still uses witnesses on the whole width-eight completion. No
extension of a usual width-two witness is asserted here.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- Placement adds only the unchanged core outside the working band;
inside the band it preserves disjointness by injectivity. -/
theorem transferGate_disjoint_cutRegion (u : f.InnerNormalCollar normal R)
    (a b : ℝ) (hb : 0 ≤ b) (hbR : b < R) {t : ℝ} {g : Gate (N × ℝ)}
    (hdis : Disjoint {p : N × ℝ | p.2 ≤ t} g.support) :
    Disjoint (cutRegion u a b t) (transferGate u a b g).support := by
  apply Set.disjoint_left.mpr
  rintro z (hz | ⟨p,hp,rfl⟩) ⟨q,hq,he⟩
  · exact hz ⟨q,he⟩
  · have hqp := outwardPlacement_injective u a b hb hbR he
    subst q
    exact Set.disjoint_left.mp hdis hp hq

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.Geometry.ImmersedRegion
open TameGrowth WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable [IsManifold (𝓡 (d - 1)) ∞ N] [T3Space N] [CompactSpace N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

theorem CurvatureBound.exists_admitted_completion_circuit_eight_untouched
    (hc : f.CurvatureBound normal R) (u : f.InnerNormalCollar normal R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    ∃ C : Circuit (Completion f.boundary (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cutRegion u (8*r) (8*r) (-2*r)) (cutRegion u (8*r) (8*r) (3*r)) ∧
      (∀ L ∈ C, ∀ j, CompletedBallRealization f normal (8*r) micro r (L.gate j)) ∧
      ∀ L ∈ C, ∀ j, Disjoint (cutRegion u (8*r) (8*r) (-3*r)) (L.gate j).support := by
  have hb : 0 ≤ 8*r := by linarith
  have hbR : 8*r < R := by linarith
  obtain ⟨C₀,hlen,hrun,hgate,_,hcore,_⟩ := hc.exists_standard_macro_circuit hr hscale hmicro hmicroMax
  refine ⟨transferCircuit u (8*r) (8*r) hb hbR C₀,?_,
    transferCircuit_transforms u (8*r) (8*r) hb hbR hrun,?_,?_⟩
  · rw [transferCircuit_length,hlen]
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r) (8*r) hb hbR C₀ hL
    exact transferGate_standardBallRealization u (8*r) (8*r) hr le_rfl le_rfl hbR (hgate L₀ hL₀ j)
  · intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance u (8*r) (8*r) hb hbR C₀ hL
    exact transferGate_disjoint_cutRegion u (8*r) (8*r) hb hbR (hcore L₀ hL₀ j)

end ExtendibilityPaper.Geometry.ImmersedRegion

namespace ExtendibilityPaper.TameMacroUntouched

open Geometry Geometry.TameParameterSpace TameStateFamily ImmersedConstraints
open Geometry.MicroRecipe TameMacroRecovery

universe u v w

private theorem gate_ext {X : Type*} {g h : Geometry.Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input) (ho : g.output = h.output) : g = h := by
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

/-- The admitted circuit retains the actual disjoint deep core. -/
theorem exists_admitted_circuit (p : Point b R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ C : Geometry.Circuit (WorkingCollar.Completion b (8*r)),
      C.length = 61440*(packingBound d 32)^2 ∧
      C.Transforms (cut p (8*r) (-2*r)) (cut p (8*r) (3*r)) ∧
      HasAdmittedRecipeProvenance s (U := U) (R := R) univ r
        (standardScheduledConfigurations d micro r) C ∧
      ∀ L ∈ C, ∀ j, Disjoint (cut p (8*r) (-3*r)) (L.gate j).support := by
  dsimp only
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨C,hlen,hrun,hg,hcore⟩ := hc.exists_admitted_completion_circuit_eight_untouched
    hu.some hr hscale hmicro hmicroMax
  refine ⟨C,hlen,hrun,?_,hcore⟩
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
  exact gate_ext hs.symm hi.symm ho.symm

/-- Retain the compiled circuit itself, so later consistency arguments use
exactly these channels and the original parallel geometry. -/
theorem exists_compiled_circuit (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    ∃ c : (admittedRecipeFamily s data univ r (standardScheduledConfigurations d micro r)).SourceLayerCircuit
        (cut p (8*r) (-2*r)) (cut p (8*r) (3*r)),
      c.geometric.length = 61440*(packingBound d 32)^2 ∧
      ∀ L ∈ c.geometric, ∀ j, Disjoint (cut p (8*r) (-3*r)) (L.gate j).support := by
  dsimp only
  obtain ⟨C,hlen,hrun,hp,hcore⟩ := exists_admitted_circuit (H := H) p hr hscale hmicro hmicroMax hbuffer
  refine ⟨compileAdmittedCircuit _ data hrun hp (subset_univ _) (subset_univ _),?_,?_⟩
  · simpa only [compileAdmittedCircuit_geometric] using hlen
  · simpa only [compileAdmittedCircuit_geometric] using hcore

/-- One actual physical channel simultaneously reconstructs compatible
witnesses and fixes the entire deep-core joint readout on all operators. -/
theorem exists_recovery (p : Point b R) (data : BallDataOn H U R)
    {r micro : ℝ} (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r))
    (hdata : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r)) :
    let s := workingSource H p (8*r) (by linarith) (by linarith)
    let hcoreIn : cut p (8*r) (-3*r) ⊆ cut p (8*r) (-2*r) := cut_mono p (8*r) (by linarith)
    let hcoreOut : cut p (8*r) (-3*r) ⊆ cut p (8*r) (3*r) := cut_mono p (8*r) (by linarith)
    ∃ Φ : QChannel (s.RegionBasis (cut p (8*r) (-2*r))) (s.RegionBasis (cut p (8*r) (3*r))),
      (∀ (A : Type*) [Fintype A] [DecidableEq A],
        Realizes ((constraints s data univ r (by linarith)).witnessStatesWithAncilla A)
          ((s.restriction (subset_univ (cut p (8*r) (-2*r)))).ancilla A)
          ((s.restriction (subset_univ (cut p (8*r) (3*r)))).ancilla A) (Φ.ancilla A)) ∧
      (∀ X : Operator (s.RegionBasis (cut p (8*r) (-2*r))),
        (s.restriction hcoreOut).toLinearMap (Φ.toLinearMap X) =
          (s.restriction hcoreIn).toLinearMap X) ∧
      (∀ (A : Type*) [Fintype A] [DecidableEq A]
          (X : Operator (A × s.RegionBasis (cut p (8*r) (-2*r)))),
        ((s.restriction hcoreOut).ancilla A).toLinearMap ((Φ.ancilla A).toLinearMap X) =
          ((s.restriction hcoreIn).ancilla A).toLinearMap X) := by
  intro s hcoreIn hcoreOut
  obtain ⟨c,_,hcore⟩ := exists_compiled_circuit p data hr hscale hmicro hmicroMax hbuffer
  have hrR : r ≤ R := by linarith
  refine ⟨c.channel hrR hdata,c.realizes_ancilla hrR hdata,?_,?_⟩
  · exact c.readout_untouched hrR hdata hcoreIn hcoreOut hcore
  · exact c.readout_untouched_ancilla hrR hdata hcoreIn hcoreOut hcore

end ExtendibilityPaper.TameMacroUntouched

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.transferGate_disjoint_cutRegion,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.CurvatureBound.exists_admitted_completion_circuit_eight_untouched,
      ``ExtendibilityPaper.TameMacroUntouched.exists_admitted_circuit,
      ``ExtendibilityPaper.TameMacroUntouched.exists_compiled_circuit,
      ``ExtendibilityPaper.TameMacroUntouched.exists_recovery] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
