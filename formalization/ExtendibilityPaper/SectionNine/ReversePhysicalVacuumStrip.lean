import ExtendibilityPaper.SectionNine.ReversePhysicalRetainedRay
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! The signed cut belongs to the chosen original annular occurrence.
Only the zero-depth occurrence needs a mark. The physical normal segment
and uniqueness of continuous lifts determine the rest of the strip. -/
set_option Elab.async false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option quotPrecheck false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.SectionEight Set Metric Topology ExtendibilityPaper.Geometry
open ImmersedRegion WorkingCollar ExtensionSide ExtensionPair ImmersedConstraints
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
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c

local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T
variable {r : ℝ} (hr : 0 < r) (hra : r < a)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']

local notation "pG" => gluedWorkingPoint u v hc hc' j j' hj hj' ha haR agree opposite
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR

local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H

local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H



variable {O : Type*} [TopologicalSpace O] [CompactSpace O] [T2Space O] (old : Source H O)


/-- Direct continuity of a signed cut in the incoming completion. -/
theorem continuous_rightCutPoint (hj'c : IsOpenEmbedding j') (hw : 0≤a) (haR : a<R) :
    Continuous (rightCutPoint (a:=a) v j') := by
  have hm (p : Slab N a) : (rightCutPoint v j' p).val =
      (v.chart (j' p.1,inwardHalf p.2.val),min p.2.val 0) := by
    unfold rightCutPoint
    split
    · rename_i h; simp only [original_val,min_eq_right h]
    · rename_i h
      have ht := (lt_of_not_ge h).le
      rw [inwardHalf_eq_zero ht,v.boundary_eq,min_eq_left ht]
      rfl
  apply continuous_induced_rng.mpr
  have hmap : Continuous (fun p : Slab N a => v.chart (j' p.1,inwardHalf p.2.val)) :=
    v.chart.continuousOn.comp_continuous
      ((hj'c.continuous.comp continuous_fst).prodMk
        (continuous_inwardHalf.comp (continuous_subtype_val.comp continuous_snd))) fun p => by
          rw [v.source_eq]; exact (max_le hw p.2.property.2).trans_lt haR
  exact (hmap.prodMk ((continuous_subtype_val.comp continuous_snd).min continuous_const)).congr fun x => (hm x).symm

theorem signed_cut_in_original_annulus (e : SourceEmbedding sR old) {Z : Set O} (hZ : IsCompact Z) (hi : InjOn old.map Z)
    (he' : IsEmbedding e.map) (zero : ∀ z, e.map (original g.boundary a (k z))∈Z)
    (cover : ∀z : N, ∀t∈Icc (-r) r, g.boundaryMap (j' z)-t • n'.map (j' z)∈old.map '' Z)
    (hr' : 0<r) (hra' : r<a) (hj'c : IsOpenEmbedding j') :
    ∀p : Slab N a, -r≤p.2.val → p.2.val<r → e.map (rightCutPoint v j' p)∈Z := by
  have hpoint := continuous_rightCutPoint v j' hj'c ha.le haR
  intro p hneg hpos
  let I := Icc (-r) r
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let pt (t : I) : Slab N a := (p.1,⟨t.val,(neg_le_neg hra'.le).trans t.property.1,t.property.2.trans hra'.le⟩)
  have hcpt : Continuous pt := continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
  let lift : C(I,O) := ⟨fun t => e.map (rightCutPoint v j' (pt t)),he'.continuous.comp (hpoint.comp hcpt)⟩
  let zeroT : I := ⟨0,neg_nonpos.mpr hr'.le,hr'.le⟩
  have hz : lift zeroT∈Z := by
    change e.map (rightCutPoint v j' (pt zeroT))∈Z
    unfold rightCutPoint
    simp only [pt,zeroT,le_refl,dif_pos,inwardHalf_eq_zero le_rfl,v.boundary_eq]
    exact zero p.1
  have hphys (t : I) : old.map (lift t)∈old.map '' Z := by
    change old.map (e.map (rightCutPoint v j' (pt t)))∈_
    rw [e.physical]
    change extendedMap g n' a (rightCutPoint v j' (pt t))∈_
    have hf : extendedMap g n' a (rightCutPoint v j' (pt t))=
        g.boundaryMap (j' p.1)-t.val • n'.map (j' p.1) := by
      unfold rightCutPoint
      split
      · rename_i h
        rw [extendedMap_original]
        have hsrc : (j' p.1,inwardHalf t.val)∈v.chart.source := by
          rw [v.source_eq]
          exact (max_eq_right h).trans_lt (t.property.2.trans_lt (hra'.trans haR))
        simpa only [pt,collarParameter,inwardHalf_coord,max_eq_right h] using v.normal_formula _ hsrc
      · exact extendedMap_outer g n' a _
    rw [hf]; exact cover p.1 t.val t.property
  exact lift_stays_on_retained ⟨old.map,old.continuous_map⟩ old.locally_injective Z hZ hi lift
    zeroT hz hphys ⟨p.2.val,hneg,hpos.le⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.signed_cut_in_original_annulus do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
