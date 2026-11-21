import ExtendibilityPaper.Quantum.TameMacroCircuit
import ExtendibilityPaper.Quantum.TameRoundBranch
import ExtendibilityPaper.Geometry.WorkingCollarCausalTransfer

/-!
# Exact source-coordinate transfer for tame macro circuits

These wrappers retain the fixed boundary of a tame parameter. Original
source cones, input heights, support strips, and actual gate intersections
survive the width-eight working-collar transfer. Only collar placement is
used injectively; the physical immersion may have overlapping sheets.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroCircuit

open Geometry Geometry.TameParameterSpace Geometry.WorkingCollar
open TameRoundBranch TameMacroRecovery

universe v w
variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Placement is monotone in the original signed source set. -/
theorem placedSourceSet_mono (p : Point b R) (a depth : ℝ) :
    Monotone (placedSourceSet p a depth) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  intro A E hAE
  exact Set.image_mono (Set.preimage_mono hAE)

/-- The complete transferred cone stays in the placement of its raw source
cone, with the same chronological circuit. -/
theorem transfer_cone_subset_placed (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ))
    {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A) :
    (transfer p r hw hwR C).cone Q ⊆ placedSourceSet p (8*r) (8*r) (C.cone A) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_cone_subset_placed hu.some (8*r) (8*r) hw hwR C hQ

/-- The initial cut also retains the original source-height bound. -/
theorem transfer_cone_inter_cut_subset_placed (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ)) (t : ℝ)
    {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A) :
    (transfer p r hw hwR C).cone Q ∩ cut p (8*r) t ⊆
      placedSourceSet p (8*r) (8*r) (C.cone A ∩ {z : N × ℝ | z.2 ≤ t}) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_cone_inter_cut_subset_placed hu.some (8*r) (8*r) hw hwR C t hQ

/-- An actual transferred causal input has its original source coordinates,
height and physical image; exact placement is recorded as well. -/
theorem exists_source_of_mem_transfer_cone_cut (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ))
    {t : ℝ} {Q : Set (Completion b (8*r))} {A : Set (N × ℝ)}
    (hQ : Q ⊆ placedSourceSet p (8*r) (8*r) A) {z : Completion b (8*r)}
    (hz : z ∈ (transfer p r hw hwR C).cone Q) (hcut : z ∈ cut p (8*r) t) :
    ∃ x ∈ C.cone A, x ∈ sourceBand (8*r) (8*r) ∧ x.2 ≤ t ∧
      p.completedMap (8*r) z = p.f.sourceOffsetMap p.normal x ∧
      z ∈ placedSourceSet p (8*r) (8*r) ({x} : Set (N × ℝ)) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact exists_source_of_mem_transferCircuit_cone_cut hu.some (8*r) (8*r) hw hwR C hQ hz hcut

/-- Every transferred gate has the exact support of a placed original gate.
The original parallel index is retained, without clipping it after placement. -/
theorem transfer_gate_support_provenance (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ))
    {L : Geometry.Layer (Completion b (8*r))} (hL : L ∈ transfer p r hw hwR C)
    (j : Fin L.count) :
    ∃ L₀ ∈ C, ∃ j₀ : Fin L₀.count,
      (L.gate j).support = placedSourceSet p (8*r) (8*r) (L₀.gate j₀).support := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance hu.some (8*r) (8*r) hw hwR C hL
  exact ⟨L₀,hL₀,j,rfl⟩

/-- A raw support strip contains every transferred gate after its actual
placement in the completed source. -/
theorem transfer_support_subset_placed (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ))
    {strip : Set (N × ℝ)} (hsupport : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ strip)
    (L : Geometry.Layer (Completion b (8*r))) (hL : L ∈ transfer p r hw hwR C)
    (j : Fin L.count) :
    (L.gate j).support ⊆ placedSourceSet p (8*r) (8*r) strip := by
  obtain ⟨L₀,hL₀,j₀,he⟩ := transfer_gate_support_provenance p r hw hwR C hL j
  rw [he]
  exact placedSourceSet_mono p (8*r) (8*r) (hsupport L₀ hL₀ j₀)

/-- An intersection of actual placed source sets gives an intersection of
original source labels, independently of the physical immersion. -/
theorem raw_inter_nonempty_of_placed_inter_nonempty (p : Point b R) (a depth : ℝ)
    (hdepth : 0 ≤ depth) (hdepthR : depth < R) {A E : Set (N × ℝ)}
    (hhit : (placedSourceSet p a depth A ∩ placedSourceSet p a depth E).Nonempty) :
    (A ∩ E).Nonempty := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨z,⟨x,hx,hxz⟩,⟨y,hy,hyz⟩⟩ := hhit
  have hxy := outwardPlacement_injective hu.some a depth hdepth hdepthR (hxz.trans hyz.symm)
  subst y
  exact ⟨bandProjection a depth x,hx,hy⟩

/-- Any gate that actually hits a placed query comes from a raw gate that
hits that same query in its original intrinsic source coordinates. -/
theorem raw_hit_of_transfer_hit (p : Point b R) (r : ℝ)
    (hw : 0 ≤ 8*r) (hwR : 8*r < R) (C : Geometry.Circuit (N × ℝ))
    {A : Set (N × ℝ)} {L : Geometry.Layer (Completion b (8*r))}
    (hL : L ∈ transfer p r hw hwR C) (j : Fin L.count)
    (hhit : ((L.gate j).support ∩ placedSourceSet p (8*r) (8*r) A).Nonempty) :
    ∃ L₀ ∈ C, ∃ j₀ : Fin L₀.count, ((L₀.gate j₀).support ∩ A).Nonempty := by
  obtain ⟨L₀,hL₀,j₀,he⟩ := transfer_gate_support_provenance p r hw hwR C hL j
  rw [he] at hhit
  exact ⟨L₀,hL₀,j₀,raw_inter_nonempty_of_placed_inter_nonempty p (8*r) (8*r) hw hwR hhit⟩

/-- The actual deep input cut always lies in the strict original witness.
Only positivity of the reference radius is needed. -/
theorem initial_cut_subset_witness (p : Point b R) {r : ℝ} (hr : 0 < r) :
    cut p (8*r) (-2*r) ⊆ witnessRegion b (8*r) (2*r) := by
  apply (cut_mono p (8*r) (show -2*r ≤ 0 by linarith)).trans
  rw [cut_zero p (by positivity : 0 ≤ 8*r)]
  exact visibleRegion_subset_witnessRegion b (8*r) (by positivity)

end ExtendibilityPaper.TameMacroCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroCircuit.placedSourceSet_mono,
      ``ExtendibilityPaper.TameMacroCircuit.transfer_cone_subset_placed,
      ``ExtendibilityPaper.TameMacroCircuit.transfer_cone_inter_cut_subset_placed,
      ``ExtendibilityPaper.TameMacroCircuit.exists_source_of_mem_transfer_cone_cut,
      ``ExtendibilityPaper.TameMacroCircuit.transfer_gate_support_provenance,
      ``ExtendibilityPaper.TameMacroCircuit.transfer_support_subset_placed,
      ``ExtendibilityPaper.TameMacroCircuit.raw_inter_nonempty_of_placed_inter_nonempty,
      ``ExtendibilityPaper.TameMacroCircuit.raw_hit_of_transfer_hit,
      ``ExtendibilityPaper.TameMacroCircuit.initial_cut_subset_witness] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
