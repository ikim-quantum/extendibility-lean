import ExtendibilityPaper.SectionNine.MergingWorkingSeamSupport
import ExtendibilityPaper.SectionNine.MergingOldWitnessGlued
import ExtendibilityPaper.SectionEight.GluedExtensionSwap

/-! # The working section of a geometric section

A continuous section of the glued quotient over a physical set gives a
continuous section of the glued working source by the inclusion of original
points. It is a right inverse of the physical map of the spin source, its
range is visible, and it is an embedding when the geometric section is one.
Where the geometric section takes values on the sheet of one parent, the
working section takes values in the visible region of that parent.

The matching facts are stated on the swapped selected placement, where the
old parent is on the left and the bridge is on the right, together with the
physical locations of its two seam registers and of the bridge. These are
the section hypotheses of the channel assembly. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
namespace ExtendibilityPaper.SectionEight
open Set Topology _root_.ExtendibilityPaper.Geometry Geometry.ImmersedRegion Geometry.WorkingCollar
  ExtensionSide ExtensionPair ImmersedConstraints
open TameParameterSpace TameStateFamily
open scoped Manifold ContDiff

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T

/-- **The working section.** A continuous map into the glued quotient,
followed by the inclusion of original points of the glued completion. -/
def workingSection {V : Type*} [TopologicalSpace V] :
    letI := (A).chartedSpace
    C(V,Glued l k) → C(V,Completion B₀ a) := by
  letI := (A).chartedSpace
  exact fun sec => ⟨fun x => original B₀ a (sec x),(continuous_original B₀ a).comp sec.continuous⟩

local notation "wsec" => workingSection u v hc hc' j j' hj hj' ha haR agree opposite

section Facts
variable {V : Type*} [TopologicalSpace V]
  (sec : C(V,Glued (boundaryMark (f := f) j) (boundaryMark (f := g) j')))

@[simp] theorem workingSection_apply (x : V) :
    letI := (A).chartedSpace
    wsec sec x=original B₀ a (sec x) := rfl

/-- The range of a working section is visible. -/
theorem workingSection_visible :
    letI := (A).chartedSpace
    range (wsec sec) ⊆ visibleRegion B₀ a := by
  letI := (A).chartedSpace
  rintro _ ⟨x,rfl⟩
  exact ⟨sec x,rfl⟩

/-- The extended glued map of a working section is the glued physical map
of the geometric section. -/
theorem workingSection_extendedMap (x : V) :
    letI := (A).chartedSpace
    extendedMap G₀ ν a (wsec sec x)=Glued.physicalMap l k f.map g.map agree (sec x) := by
  letI := (A).chartedSpace
  exact glued_extendedMap_original u v hc hc' j j' hj hj' ha haR agree opposite (sec x)

/-- A working section is injective when the geometric section is. -/
theorem workingSection_injective (inj : Function.Injective sec) :
    letI := (A).chartedSpace
    Function.Injective (wsec sec) := by
  letI := (A).chartedSpace
  intro x y h
  exact inj (original_injective B₀ a h)

/-- Values on the left sheet lie in the visible region of the left parent. -/
theorem workingSection_mem_left {x : V} (hx : sec x ∈ range (Glued.left l k)) :
    letI := (A).chartedSpace
    wsec sec x ∈ ιL '' visibleRegion f.boundary a := by
  letI := (A).chartedSpace
  obtain ⟨p,eq⟩ := hx
  exact ⟨original f.boundary a p,mem_range_self p,
    (left_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite p).trans
      (congrArg (original B₀ a) eq)⟩

/-- Values on the right sheet lie in the visible region of the right parent. -/
theorem workingSection_mem_right {x : V} (hx : sec x ∈ range (Glued.right l k)) :
    letI := (A).chartedSpace
    wsec sec x ∈ ιR '' visibleRegion g.boundary a := by
  letI := (A).chartedSpace
  obtain ⟨p,eq⟩ := hx
  exact ⟨original g.boundary a p,mem_range_self p,
    (right_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite p).trans
      (congrArg (original B₀ a) eq)⟩

/-- A value in the visible region of the left parent comes from the left
sheet. -/
theorem workingSection_left_iff (x : V) :
    letI := (A).chartedSpace
    wsec sec x ∈ ιL '' visibleRegion f.boundary a ↔ sec x ∈ range (Glued.left l k) := by
  letI := (A).chartedSpace
  refine ⟨?_,workingSection_mem_left u v hc hc' j j' hj hj' ha haR agree opposite sec⟩
  rintro ⟨_,⟨p,rfl⟩,eq⟩
  rw [left_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite p] at eq
  exact ⟨p,original_injective B₀ a eq⟩

/-- A value in the visible region of the right parent comes from the right
sheet. -/
theorem workingSection_right_iff (x : V) :
    letI := (A).chartedSpace
    wsec sec x ∈ ιR '' visibleRegion g.boundary a ↔ sec x ∈ range (Glued.right l k) := by
  letI := (A).chartedSpace
  refine ⟨?_,workingSection_mem_right u v hc hc' j j' hj hj' ha haR agree opposite sec⟩
  rintro ⟨_,⟨p,rfl⟩,eq⟩
  rw [right_embedding_original u v hc hc' j j' hj hj' ha haR agree opposite p] at eq
  exact ⟨p,original_injective B₀ a eq⟩

end Facts

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

/-- **Right inverse.** The working section of a section of the glued
physical map is a section of the physical map of the glued working source. -/
theorem workingSection_rightInverse {V : Set (Ambient d)} (sec : C(↥V,Glued l k))
    (phys : ∀ x, Glued.physicalMap l k f.map g.map agree (sec x)=x.val) :
    letI := (A).chartedSpace
    ∀ x, (sG).map (wsec sec x)=x.val := by
  letI := (A).chartedSpace
  exact fun x =>
    (workingSection_extendedMap u v hc hc' j j' hj hj' ha haR agree opposite sec x).trans (phys x)

/-- **The working section on the swapped selected placement.** Let the
bridge be the left parent of the gluing and the old parent the right one,
and let `place` be the selected placement with the two parents interchanged,
so that the bridge is its right parent. For a section `sec` of the glued
physical map over `V` which uses the bridge sheet over `core`:

* the working section is a right inverse of the spin-source map over `V`;
* its range is visible;
* over `core` it takes values in the visible bridge parent;
* the visible bridge parent maps into `support`;
* both seam registers map into `input`.

The last two use only that the bridge maps into `support` and that the
seam, marked on the spheres `∂(O side)`, has a buffer `b ≥ r` in `input`. -/
theorem selected_working_section {r b : ℝ} (hr : 0 < r) (h2 : 2*r < a)
    (KL : Set S) (KR : Set S') (hL : ∀ z, j z ∉ KL) (hR : ∀ z, j' z ∉ KR)
    {V core : Set (Ambient d)} (sec : C(↥V,Glued l k))
    (phys : ∀ x, Glued.physicalMap l k f.map g.map agree (sec x)=x.val)
    (onBridge : ∀ x : ↥V, x.val ∈ core → sec x ∈ range (Glued.left l k))
    {input support : Set (Ambient d)} {O : Bool → SmoothDiskEmbedding d}
    (marked : ∀ x, ∃ side, f.boundaryMap (j x) ∈ frontier (O side).image)
    (buffer : ∀ side, Metric.cthickening b (frontier (O side).image) ⊆ input) (fit : r ≤ b)
    (inside : range f.map ⊆ support) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let source := gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
    let place := (actualSelectedBoundaryPlacement u v hc hc' j j' hj hj' ha haR agree opposite
      hr H KL KR h2 hL hR).swap
    let sect := workingSection u v hc hc' j j' hj hj' ha haR agree opposite sec
    (∀ x, source.map (sect x)=x.val) ∧
      range sect ⊆ visibleRegion B₀ a ∧
      (∀ x : ↥V, x.val ∈ core → sect x ∈ place.eR.map '' visibleRegion f.boundary a) ∧
      source.map '' (place.eR.map '' visibleRegion f.boundary a) ⊆ support ∧
      source.map '' place.B ⊆ input ∧ source.map '' place.C ⊆ input := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro source place sect
  obtain ⟨inB,inC,bridge⟩ := selected_working_registers_in_regions u v hc hc' j j' hj hj' ha haR
    agree opposite H hr h2 KL KR hL hR marked buffer fit inside
  exact ⟨workingSection_rightInverse u v hc hc' j j' hj hj' ha haR agree opposite H sec phys,
    workingSection_visible u v hc hc' j j' hj hj' ha haR agree opposite sec,
    fun x hx => workingSection_mem_left u v hc hc' j j' hj hj' ha haR agree opposite sec
      (onBridge x hx),bridge,inC,inB⟩

end ExtendibilityPaper.SectionEight

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionEight.workingSection,
      ``ExtendibilityPaper.SectionEight.workingSection_visible,
      ``ExtendibilityPaper.SectionEight.workingSection_injective,
      ``ExtendibilityPaper.SectionEight.workingSection_left_iff,
      ``ExtendibilityPaper.SectionEight.workingSection_right_iff,
      ``ExtendibilityPaper.SectionEight.workingSection_rightInverse,
      ``ExtendibilityPaper.SectionEight.selected_working_section] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
