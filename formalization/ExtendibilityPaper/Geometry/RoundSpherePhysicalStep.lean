import ExtendibilityPaper.Geometry.RoundSphereRadial
import ExtendibilityPaper.Geometry.TameGrowthPhysicalCircuit

/-!
# From a spherical source circuit to an actual closed-ball step

The radial map is used only on a band on which it is injective. A narrower
support strip leaves a strict gap from the unchanged inner core. Adjoining
that core turns the shell transformation into an exact transformation of
closed Euclidean balls without changing depth or any physical gate.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.RoundSphere

variable {d : ℕ} {S : ℝ}

/-- Physical placement of a spherical circuit on the radial band of half
width S/64. This needs no injectivity outside that band. -/
def physicalCircuit (hS : 0 < S) (C : Circuit (Sphere d S × ℝ)) : Circuit (Ambient d) :=
  C.imageOn (offsetBand (S/64) (S/64)) (sourceOffset hS)
    (sourceOffset_injOn_band hS (by linarith : S/64 < S))

@[simp] theorem physicalCircuit_length (hS : 0 < S) (C : Circuit (Sphere d S × ℝ)) :
    (physicalCircuit hS C).length = C.length := Circuit.imageOn_length _ _ _ _

@[simp] theorem physicalCircuit_counts (hS : 0 < S) (C : Circuit (Sphere d S × ℝ)) :
    (physicalCircuit hS C).map Layer.count = C.map Layer.count := Circuit.imageOn_counts _ _ _ _

theorem support_subset_offsetBand (hS : 0 < S) {gate : Gate (Sphere d S × ℝ)}
    (hgate : ∀ p ∈ gate.support, |p.2| ≤ S/128) :
    gate.support ⊆ offsetBand (S/64) (S/64) := by
  intro p hp
  have ht := abs_le.mp (hgate p hp)
  exact ⟨Set.mem_univ _,by linarith [ht.1],by linarith [ht.2]⟩

/-- The stricter gate strip avoids the closed inner core, including its
boundary sphere. -/
theorem core_disjoint_sourceOffset_support (hS : 0 < S) {gate : Gate (Sphere d S × ℝ)}
    (hgate : ∀ p ∈ gate.support, |p.2| ≤ S/128) :
    Disjoint (closedBall (0 : Ambient d) (S-S/64)) (sourceOffset hS '' gate.support) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨p,hp,rfl⟩
  have ht := abs_le.mp (hgate p hp)
  have hnorm := sourceOffset_norm_of_nonneg hS p (by linarith [ht.1])
  rw [mem_closedBall, dist_zero_right, hnorm] at hx
  linarith [ht.1]

/-- Every gate is the literal image of an original source gate; the wider
radial restriction clips none of its support, input, or output. -/
theorem physicalCircuit_gate_provenance (hS : 0 < S) (C : Circuit (Sphere d S × ℝ))
    (hstrip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128)
    {L : Layer (Ambient d)} (hL : L ∈ physicalCircuit hS C) (j : Fin L.count) :
    ∃ L₀ ∈ C, ∃ j₀ : Fin L₀.count, L.gate j = (L₀.gate j₀).image (sourceOffset hS) := by
  exact Circuit.imageOn_gate_provenance C _ _ _
    (fun L hL j => support_subset_offsetBand hS (hstrip L hL j)) hL j

theorem physicalCircuit_gate_property (hS : 0 < S) (C : Circuit (Sphere d S × ℝ))
    (hstrip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128)
    (P : Gate (Ambient d) → Prop)
    (hP : ∀ L ∈ C, ∀ j, P ((L.gate j).image (sourceOffset hS))) :
    ∀ L ∈ physicalCircuit hS C, ∀ j, P (L.gate j) := by
  intro L hL j
  obtain ⟨L₀,hL₀,j₀,heq⟩ := physicalCircuit_gate_provenance hS C hstrip hL j
  rw [heq]
  exact hP L₀ hL₀ j₀

/-- Adjoining the untouched inner core gives the exact physical closed-ball
step, with no extra layers or gates. -/
theorem physicalCircuit_transforms_closedBall (hS : 0 < S)
    (C : Circuit (Sphere d S × ℝ)) {start stop : ℝ}
    (hrun : C.Transforms {p | p.2 ≤ start} {p | p.2 ≤ stop})
    (hstrip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128)
    (hstart : start ∈ Icc (-(S/64)) (S/64))
    (hstop : stop ∈ Icc (-(S/64)) (S/64)) :
    (physicalCircuit hS C).Transforms
      (closedBall (0 : Ambient d) (S+start)) (closedBall 0 (S+stop)) := by
  have hband := sourceOffset_injOn_band (d := d) (a := S/64) hS (by linarith : S/64 < S)
  have hphysical := hrun.imageOn_union_untouched (offsetBand (S/64) (S/64))
    (sourceOffset hS) hband
    (fun L hL j => support_subset_offsetBand hS (hstrip L hL j))
    (fun L hL j => core_disjoint_sourceOffset_support hS (hstrip L hL j))
  have hfill (t : ℝ) (ht : t ∈ Icc (-(S/64)) (S/64)) :
      sourceOffset (d := d) hS '' (offsetBand (S/64) (S/64) ∩ {p | p.2 ≤ t}) ∪
        closedBall 0 (S-S/64) = closedBall 0 (S+t) := by
    rw [Set.union_comm]
    exact closedBall_union_sourceOffset_image_band_subgraph hS (by linarith) ht.1 ht.2
  rw [hfill start hstart,hfill stop hstop] at hphysical
  exact hphysical

/-- A convenient existential version preserving depth and complete gate
provenance for subsequent microscopic-recipe and iteration arguments. -/
theorem exists_physical_closedBall_step (hS : 0 < S)
    (C : Circuit (Sphere d S × ℝ)) {start stop : ℝ}
    (hrun : C.Transforms {p | p.2 ≤ start} {p | p.2 ≤ stop})
    (hstrip : ∀ L ∈ C, ∀ j, ∀ p ∈ (L.gate j).support, |p.2| ≤ S/128)
    (hstart : start ∈ Icc (-(S/64)) (S/64))
    (hstop : stop ∈ Icc (-(S/64)) (S/64)) :
    ∃ D : Circuit (Ambient d), D.length = C.length ∧
      D.Transforms (closedBall (0 : Ambient d) (S+start)) (closedBall 0 (S+stop)) ∧
      ∀ L ∈ D, ∀ j, ∃ L₀ ∈ C, ∃ j₀ : Fin L₀.count,
        L.gate j = (L₀.gate j₀).image (sourceOffset hS) := by
  exact ⟨physicalCircuit hS C,physicalCircuit_length hS C,
    physicalCircuit_transforms_closedBall hS C hrun hstrip hstart hstop,
    fun L hL j => physicalCircuit_gate_provenance hS C hstrip hL j⟩

end ExtendibilityPaper.Geometry.RoundSphere

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundSphere.core_disjoint_sourceOffset_support,
      ``ExtendibilityPaper.Geometry.RoundSphere.physicalCircuit_gate_provenance,
      ``ExtendibilityPaper.Geometry.RoundSphere.physicalCircuit_transforms_closedBall,
      ``ExtendibilityPaper.Geometry.RoundSphere.exists_physical_closedBall_step] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
