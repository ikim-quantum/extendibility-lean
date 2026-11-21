import ExtendibilityPaper.SectionNine.MergingOldWitness
import ExtendibilityPaper.SectionNine.MergingOldWitnessGlued
import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostQuotient

/-! # The old host as a parent of the actual gluing placement

The working source of the old host is the spin source of the right parent in
the gluing placement of Sections 8 and 9.15. Its physical map is injective on
the whole working completion, so on every witness region. With the outer
sphere fixed, the selected witness maps into the closed host ball. The full
witness of width `w` maps into the open ball of radius `L + w`, and the
selected witness with the seam fixed maps onto that ball minus the two open
disks. A purification of a ball of radius `L + w` therefore serves the host
with its outer working strip. Data on the closed ball of radius `L + a + τ`
buffer the whole completion.

On the glued working source, the signed seam chart at height `s` over a seam
parameter is the point of signed normal height `s` over `∂(O j)`. The seam
strips lie within their height of the two boundary spheres, the half on the
host side inside the host and the half on the bridge side inside the disks.
The host core of the glued source maps onto the host.

For the bridge quotient `Q`, the glued working source restricted to original
points is the enlarged quotient `Q'` over physical positions, and the
buffered retained section of `Q'` is an embedded visible region of the glued
working source. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost
open ExtendibilityPaper.Geometry MaterialCollar ImmersedHalfSpaceAtlas ImmersedRegion WorkingCollar
  ImmersedConstraints TameParameterSpace TameStateFamily

variable {d : ℕ} [NeZero d] {O : Bool → SmoothDiskEmbedding d} {c : Ambient d} {L R δ : ℝ}

section Host
variable (P : Placement O c L R δ) (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) (H : AmbientSpinSystem (Ambient d))

include P edge in
/-- **Host witness injectivity.** The physical map of the working source of
the old host is injective on its whole completion, hence on every witness. -/
theorem hostSource_injective :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), τ ≤ R →
      Injective (workingSource H (SectionEight.pointOfCollar v hc' (ha.trans haτ)) a ha.le haτ).map := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a n' v hc' ha haτ hτR
  exact extendedMap_injective P A edge v (ha.trans haτ) (haτ.trans_le hτR)

/-- The visible region of the host source is the host. -/
theorem hostSource_image_visible :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ),
      (workingSource H (SectionEight.pointOfCollar v hc' (ha.trans haτ)) a ha.le haτ).map ''
        visibleRegion A.immersedRegion.boundary a=oldHost O c L := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a n' v hc' ha haτ
  exact image_visibleRegion (O:=O) (c:=c) (L:=L) A n' a

/-- **The selected witness with the outer sphere fixed** maps into the
closed host ball, within the witness width of the two disk boundaries. -/
theorem hostSource_image_selected_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), τ ≤ R →
      ∀ (K : Set A.Boundary), range (outerLabel P A edge) ⊆ K → ∀ w : ℝ,
      (workingSource H (SectionEight.pointOfCollar v hc' (ha.trans haτ)) a ha.le haτ).map ''
          selectedWitnessRegion A.immersedRegion.boundary a K w ⊆
        (oldHost O c L ∪ ⋃ j, (O j).image ∩ thickening w (frontier (O j).image)) ∩
          closedBall c L := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a n' v hc' ha haτ hτR K hK w
  exact image_selected_outerFixed_subset P A edge v (ha.trans haτ) (haτ.trans_le hτR) K hK w

include P edge in
/-- **The full witness** of width `w` maps into the open ball of radius
`L + w`: a purification of that ball contains the outer working strip. -/
theorem hostSource_image_witness_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), τ ≤ R → ∀ w : ℝ,
      (workingSource H (SectionEight.pointOfCollar v hc' (ha.trans haτ)) a ha.le haτ).map ''
          witnessRegion A.immersedRegion.boundary a w ⊆ ball c (L+w) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a n' v hc' ha haτ hτR w
  exact image_witnessRegion_subset P A edge v (ha.trans haτ) (haτ.trans_le hτR) w

/-- **The selected witness with the seam fixed** keeps the outer working
strip only. It maps onto the open ball of radius `L + w` minus the two open
disks. -/
theorem hostSource_image_seamFixed :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a w : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), 0 < w → w ≤ a →
      (workingSource H (SectionEight.pointOfCollar v hc' (ha.trans haτ)) a ha.le haτ).map ''
          selectedWitnessRegion A.immersedRegion.boundary a (range (hostMark P A edge)) w=
        ball c (L+w) \ ⋃ j, interior (O j).image := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a w n' v hc' ha haτ hw hwa
  exact image_selected_seamFixed P A edge v (ha.trans haτ) hw hwa

include P edge in
/-- **The data buffer of the host.** Data on the closed ball of radius
`L + a + τ` contain the `τ`-ball about every point of the completion. -/
theorem host_hasDataBuffer :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {τ a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), τ ≤ R →
      ∀ U : Set (Ambient d), closedBall c (L+a+τ) ⊆ U →
      (SectionEight.pointOfCollar v hc' (ha.trans haτ)).HasDataBuffer U a := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro τ a n' v hc' ha haτ hτR U hU z x hx
  apply hU
  have inside : extendedMap A.immersedRegion n' a z ∈ closedBall c (L+a) :=
    range_extendedMap_subset P A edge v (ha.trans haτ) ha.le (haτ.trans_le hτR) ⟨z,rfl⟩
  have near : dist x (extendedMap A.immersedRegion n' a z) < τ := hx
  rw [mem_closedBall] at inside ⊢
  linarith [dist_triangle x (extendedMap A.immersedRegion n' a z) c]

/-- The seam labels of the host are not fixed when the outer sphere is. -/
theorem hostMark_notMem_outerLabel (z : Bool × RoundBall.Boundary d) :
    hostMark P A edge z ∉ range (outerLabel P A edge) := by
  rintro ⟨x,hx⟩
  exact outerLabel_notMem_hostMark P A edge x ⟨z,hx.symm⟩

end Host

/-- The seam carries no spin when the two boundary spheres carry none. -/
theorem EndLabels.seam_spinFree {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
    {f : ImmersedRegion d M S} (E : EndLabels f O) (P : Placement O c L R δ)
    (H : AmbientSpinSystem (Ambient d))
    (free : ∀ j i, H.position i ∉ frontier (O j).image) :
    ∀ z i, f.boundaryMap (E.seamMark P z) ≠ H.position i := by
  intro z i eq
  apply free z.1 i
  rw [←eq]
  change f.boundaryMap (E.lab z.1 z.2) ∈ _
  rw [E.mark]
  exact boundaryMap_mem_frontier (O z.1) z.2

section Glued
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [CompactSpace M] [IsManifold (𝓡∂ d) ∞ M] [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S] {f : ImmersedRegion d M S}
  {n : f.UnitNormal} {τ : ℝ} (E : EndLabels f O) (u : f.InnerNormalCollar n τ)
  (hc : f.CurvatureBound n τ) (P : Placement O c L R δ)
  (A : AtlasData (Subtype.val : ↥(oldHost O c L) → Ambient d))
  (edge : A.boundarySet={p | p.val ∈ frontier (oldHost O c L)}) (H : AmbientSpinSystem (Ambient d))

set_option quotPrecheck false
local notation "jB" => E.seamMark P
local notation "jH" => hostMark P A edge
local notation "oB" => E.seamMark_isOpenEmbedding P
local notation "oH" => hostMark_isOpenEmbedding P A edge
local notation "agr" => agree_marks P A edge E
local notation "opp[" x1 "," x3 "," x4 "]" =>
  opposite_marks P A edge E u (LT.lt.trans x3 x4) x1 (LT.lt.trans x3 x4)
local notation "At[" x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.immersedGluedAtlas u x1 hc x2 jB jH oB oH x3 x4 agr opp[x1,x3,x4]
local notation "Bd[" x1 "," x2 "," x3 "," x4 "]" => ImmersedRegion.boundary
  (SectionEight.parametrizedGluedRegion u x1 hc x2 jB jH oB oH x3 x4 agr opp[x1,x3,x4])
local notation "cl[" x1 "," x3 "," x4 "]" =>
  SectionEight.immersedCollars u x1 jB jH (IsOpenEmbedding.continuous oB)
    (IsOpenEmbedding.continuous oH) (le_of_lt x3) x4
local notation "sH[" x1 "," x2 "," x3 "," x4 "]" =>
  workingSource H (SectionEight.pointOfCollar x1 x2 (LT.lt.trans x3 x4)) _ (le_of_lt x3) x4
local notation "sG[" x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.gluedWorkingSource u x1 hc x2 jB jH oB oH x3 x4 agr opp[x1,x3,x4] H
local notation "eH[" x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.rightWorkingEmbedding u x1 hc x2 jB jH oB oH x3 x4 agr opp[x1,x3,x4] H
local notation "strip[" x1 "," x2 "," x3 "," x4 "]" =>
  SectionEight.signedWorkingStrip u x1 hc x2 jB jH oB oH x3 x4 agr opp[x1,x3,x4]

/-- **The seam chart on the glued source.** The point of the signed seam
chart at height `s` over the seam parameter `(j, y)` is the point of signed
normal height `s` over `(O j).boundaryMap y`. -/
theorem gluedSource_seamChart :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ),
      letI := (At[v,hc',ha,haτ]).chartedSpace
      ∀ (z : Bool × RoundBall.Boundary d) (s : Icc (-a) a)
        (ν₀ : (O z.1).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
        (tb : InjOn (WorkingCollar.normalTube (O z.1).toImmersedRegion ν₀) (univ ×ˢ Ioo (-r) r)),
        (sG[v,hc',ha,haτ]).map (original Bd[v,hc',ha,haτ] a ((cl[v,ha,haτ]).chart (z,s)))=
          (O z.1).normalRay ((O z.1).outwardNormal ν₀ hr tb) z.2 s.val := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro a n' v hc' ha haτ
  letI := (At[v,hc',ha,haτ]).chartedSpace
  intro z s ν₀ r hr tb
  refine (SectionEight.glued_extendedMap_seamChart u v hc hc' jB jH oB oH ha haτ agr opp[v,ha,haτ] z s).trans ?_
  change (O z.1).boundaryMap z.2-s.val • n'.map (holeLabel P A edge z.1 z.2)=_
  rw [normal_holeLabel P A edge v (ha.trans haτ) z.1 ν₀ hr tb z.2,smul_neg,sub_neg_eq_add]
  rfl

/-- **Buffered seam containment.** A signed seam strip with heights in
`[-w, w]` lies within `w` of the two boundary spheres. Its part on the bridge
side lies in the two disks. -/
theorem gluedSource_strip_subset :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ), τ ≤ R →
      letI := (At[v,hc',ha,haτ]).chartedSpace
      ∀ (lo hi w : ℝ), -w ≤ lo → hi ≤ w →
        (sG[v,hc',ha,haτ]).map '' strip[v,hc',ha,haτ] lo hi ⊆ ⋃ j, cthickening w (frontier (O j).image) ∧
        (hi ≤ 0 → (sG[v,hc',ha,haτ]).map '' strip[v,hc',ha,haτ] lo hi ⊆ ⋃ j, (O j).image) := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro a n' v hc' ha haτ hτR
  letI := (At[v,hc',ha,haτ]).chartedSpace
  intro lo hi w hlo hhi
  have key := SectionEight.glued_extendedMap_strip u v hc hc' jB jH oB oH ha haτ agr opp[v,ha,haτ] lo hi
  have point (p : Ambient d) (hp : p ∈ (sG[v,hc',ha,haτ]).map '' strip[v,hc',ha,haτ] lo hi) :
      ∃ (z : Bool × RoundBall.Boundary d) (s : Icc (-a) a), lo ≤ s.val ∧ s.val < hi ∧
        ∀ (ν₀ : (O z.1).toImmersedRegion.UnitNormal) {r : ℝ} (hr : 0 < r)
          (tb : InjOn (WorkingCollar.normalTube (O z.1).toImmersedRegion ν₀) (univ ×ˢ Ioo (-r) r)),
          p=(O z.1).normalRay ((O z.1).outwardNormal ν₀ hr tb) z.2 s.val := by
    obtain ⟨z,s,h1,h2,rfl⟩ := (Set.ext_iff.mp key p).mp hp
    refine ⟨z,s,h1,h2,fun ν₀ r hr tb => ?_⟩
    change (O z.1).boundaryMap z.2-s.val • n'.map (holeLabel P A edge z.1 z.2)=_
    rw [normal_holeLabel P A edge v (ha.trans haτ) z.1 ν₀ hr tb z.2,smul_neg,sub_neg_eq_add]
    rfl
  constructor
  · intro p hp
    obtain ⟨z,s,h1,h2,form⟩ := point p hp
    obtain ⟨hR,ν₀,_,tb⟩ := P.tame z.1
    rw [form ν₀ hR tb]
    refine mem_iUnion.mpr ⟨z.1,mem_cthickening_of_dist_le _ ((O z.1).boundaryMap z.2) w _
      (boundaryMap_mem_frontier (O z.1) z.2) ?_⟩
    rw [show dist ((O z.1).normalRay ((O z.1).outwardNormal ν₀ hR tb) z.2 s.val)
      ((O z.1).boundaryMap z.2)=|s.val| from (O z.1).toImmersedRegion.normalTube_dist _ z.2 s.val]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro neg p hp
    obtain ⟨z,s,h1,h2,form⟩ := point p hp
    obtain ⟨hR,ν₀,_,tb⟩ := P.tame z.1
    rw [form ν₀ hR tb]
    have small : |s.val| < R := abs_lt.mpr ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
    exact mem_iUnion.mpr ⟨z.1,((O z.1).outwardNormal_mem_image_iff ν₀ hR tb z.2 small).mpr
      (by linarith)⟩

/-- **The host core of the glued source maps onto the host.** In particular
every seam strip on the host side maps into the host. -/
theorem gluedSource_hostCore :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    letI := A.compactSpace_boundary
    ∀ {a : ℝ} {n' : A.immersedRegion.UnitNormal} (v : A.immersedRegion.InnerNormalCollar n' τ)
      (hc' : A.immersedRegion.CurvatureBound n' τ) (ha : 0 < a) (haτ : a < τ),
      letI := (At[v,hc',ha,haτ]).chartedSpace
      (sG[v,hc',ha,haτ]).map '' ((eH[v,hc',ha,haτ]).map '' visibleRegion A.immersedRegion.boundary a)=oldHost O c L ∧
        ∀ r : ℝ, (sG[v,hc',ha,haτ]).map '' strip[v,hc',ha,haτ] 0 r ⊆ oldHost O c L := by
  letI := A.chartedSpace
  letI := A.boundaryChartedSpace
  letI := A.isManifold
  letI := A.boundary_isManifold
  letI := A.compactSpace_boundary
  intro a n' v hc' ha haτ
  letI := (At[v,hc',ha,haτ]).chartedSpace
  have core : (sG[v,hc',ha,haτ]).map '' ((eH[v,hc',ha,haτ]).map '' visibleRegion A.immersedRegion.boundary a)=oldHost O c L := by
    rw [image_image]
    have eq : (fun x => (sG[v,hc',ha,haτ]).map ((eH[v,hc',ha,haτ]).map x))=(sH[v,hc',ha,haτ]).map := funext (eH[v,hc',ha,haτ]).physical
    rw [eq]
    exact image_visibleRegion (O:=O) (c:=c) (L:=L) A n' a
  exact ⟨core,fun r => (image_mono (SectionEight.half_strips_visible (r:=r) u v hc hc' jB jH oB oH
    ha haτ agr opp[v,ha,haτ]).2).trans core.subset⟩

end Glued
end ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.hostSource_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.hostSource_image_selected_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.hostSource_image_witness_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.hostSource_image_seamFixed,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.host_hasDataBuffer,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.EndLabels.seam_spinFree,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.gluedSource_seamChart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.gluedSource_strip_subset,
      ``ExtendibilityPaper.SectionNine.StandardMerging.PuncturedOldHost.gluedSource_hostCore] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
