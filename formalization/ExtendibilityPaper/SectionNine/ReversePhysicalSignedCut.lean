import ExtendibilityPaper.SectionEight.GluedExtensionRegisters
import ExtendibilityPaper.SectionEight.GluedExtensionFromReference
import ExtendibilityPaper.Quantum.TameCoreReadout

/-! Signed attachment coordinates and the full right-parent witness in the
actual quotient gluing. They are independent of the material parent used
on the left of the cut. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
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

/-- Both signs of the normal coordinate of a cut in the incoming bridge.
The positive side belongs to the original trimmed parent, and the negative
side is represented by its outer completion. -/
def rightCutPoint (p : Slab N a) : Completion g.boundary a :=
  if h : 0≤p.2.val then original g.boundary a (v.chart (j' p.1,inwardHalf p.2.val))
  else parentPoint g.boundary j' a (.inr (.inr (p.1,⟨p.2.val,p.2.property.1,lt_of_not_ge h⟩)))

/-- Section 8 places both representatives at the same signed chart point. -/
theorem map_rightCutPoint (p : Slab N a) :
    letI := (A).chartedSpace
    (ιR) (rightCutPoint v j' p)=original B₀ a ((c).chart p) := by
  let := (A).chartedSpace
  unfold rightCutPoint
  split
  · rename_i h
    exact (embedding_parentPoint (B:=B₀) g.boundary T (.inl ((c).high ⟨p,h⟩))).trans
      (congrArg (original B₀ a) ((c).chart_upper ⟨p,h⟩).symm)
  · rename_i h
    let q : N × Ico (-a) 0 := (p.1,⟨p.2.val,p.2.property.1,lt_of_not_ge h⟩)
    exact (embedding_parentPoint (B:=B₀) g.boundary T (.inr (.inr q))).trans
      (congrArg (original B₀ a) ((c).chart_lower (lowerExterior ha q)).symm)

include hr hra in
/-- The right coordinates of the common seam are the actual signed strip
of the right parent, independently of the cap used to present the quotient. -/
theorem right_cut_overlap :
    letI := (A).chartedSpace
    Wr ∩ (ιR) ⁻¹' ((ιL) '' Wl) =
      rightCutPoint v j' '' {p : Slab N a | -r≤p.2.val ∧ p.2.val<r} := by
  let := (A).chartedSpace
  have hs := glued_extension_overlap u v hc hc' j j' hj hj' ha haR agree opposite hr hra
  have hm := map_rightCutPoint u v hc hc' j j' hj hj' ha haR agree opposite
  ext z
  constructor
  · intro hz
    have hz' := hs.subset ⟨hz.2,⟨z,hz.1,rfl⟩⟩
    obtain ⟨p,hp,he⟩ := hz'
    exact ⟨p,hp,(ιR).injective ((hm p).trans he)⟩
  · rintro ⟨p,hp,rfl⟩
    have hz := hs.symm.subset ⟨p,hp,(hm p).symm⟩
    obtain ⟨y,hy,he⟩ := hz.2
    exact ⟨(ιR).injective he ▸ hy,hz.1⟩

/-- Restoring the material outside the cut places its full incoming
positive witness in the uncut full working witness. -/
theorem full_right_witness {w : ℝ} (hw : 0<w) :
    letI := (A).chartedSpace
    (ιR) '' witnessRegion g.boundary a w ⊆ witnessRegion B₀ a w := by
  let := (A).chartedSpace
  intro z hz
  obtain ⟨y,hy,he⟩ := hz
  rw [←he]
  obtain ⟨p,rfl⟩ := (parentPoint_bijective g.boundary j' a).surjective y
  rw [embedding_parentPoint]
  rcases p with p | (p | p)
  · exact neg_neg_of_pos hw
  · exact hy
  · exact neg_neg_of_pos hw

/-- When the original exterior of the bridge is restored, both signs
lie in the original annulus if that annulus contains the closed
macroscopic strip. The containment can be checked in original bridge
coordinates before the cap or the state is chosen. -/
theorem restored_signed_strip {w : ℝ} (hrw : r≤w)
    (Z : Set (Glued l k))
    (inside : ∀ p : Slab N a, p.2.val∈Icc (-w) w → (c).chart p∈Z) :
    letI := (A).chartedSpace
    (ιR) '' (rightCutPoint v j' '' {p : Slab N a | -r≤p.2.val ∧ p.2.val<r}) ⊆
      original B₀ a '' Z := by
  let := (A).chartedSpace
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  exact ⟨_,inside p ⟨(neg_le_neg hrw).trans hp.1,hp.2.le.trans hrw⟩,
    (map_rightCutPoint u v hc hc' j j' hj hj' ha haR agree opposite p).symm⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.right_cut_overlap,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.full_right_witness,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.restored_signed_strip] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
