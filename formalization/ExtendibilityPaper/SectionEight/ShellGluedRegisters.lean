import ExtendibilityPaper.SectionEight.ShellGlued

/-! The source-to-register identifications for both actual oriented collar
channels. Opposite orientations give opposite signed depths on the quotient. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
  ImmersedConstraints Set Metric Topology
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
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "T" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary T

local notation "img" => shellImage u v hc hc' j j' hj hj' ha haR agree opposite
local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "Vₗ" => range j ×ˢ Ico (-r) (2*r)
local notation "Vᵣ" => range j' ×ˢ Ioo (-r) (2*r)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)
variable (hr : 0 < r) (hra : 2*r < a)

private theorem split_shell_cut {P X : Type*} (K : Set X) (D : Set ℝ) (φ : X × ℝ → P) (t : ℝ) :
    shellCut (K ×ˢ D) φ t = φ '' (K ×ˢ (D ∩ Iic t)) := by
  apply congrArg (φ '' ·)
  ext p
  exact and_assoc

include hr hra in
theorem left_shell_cuts :
    letI := (A).chartedSpace
    ιL '' shellCut Vₗ (shellPlacement u ha) 0 = img (Icc (-r) 0) ∧
    ιL '' shellCut Vₗ (shellPlacement u ha) r = img (Icc (-r) r) := by
  letI := (A).chartedSpace
  have eval (b : ℝ) (hb : b ≤ r) :
      ιL '' shellCut Vₗ (shellPlacement u ha) b = img (Icc (-r) b) := by
    rw [split_shell_cut]
    have he : Ico (-r) (2*r) ∩ Iic b = Icc (-r) b := by
      ext t
      change ((-r ≤ t ∧ t < 2*r) ∧ t ≤ b) ↔ -r ≤ t ∧ t ≤ b
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,by linarith [h.2]⟩,h.2⟩
    rw [he]
    apply left_shell_image
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  exact ⟨eval 0 hr.le,eval r le_rfl⟩

include hr hra in
theorem right_shell_cuts :
    letI := (A).chartedSpace
    ιR '' shellCut Vᵣ (shellPlacement v ha) 0 = strip 0 r ∧
    ιR '' shellCut Vᵣ (shellPlacement v ha) r = strip (-r) r := by
  letI := (A).chartedSpace
  have eval (b : ℝ) (hb : b ≤ r) :
      ιR '' shellCut Vᵣ (shellPlacement v ha) b = strip (-b) r := by
    rw [split_shell_cut, right_shell_image u v hc hc' j j' hj hj' ha haR agree opposite _ (by
      intro t ht; constructor <;> linarith [ht.1.1,ht.1.2])]
    change img _ = img (Ico (-b) r)
    apply congrArg (img)
    ext t
    change ((-r < -t ∧ -t < 2*r) ∧ -t ≤ b) ↔ -b ≤ t ∧ t < r
    constructor
    · exact fun h => ⟨by linarith [h.2],by linarith [h.1.1]⟩
    · exact fun h => ⟨⟨by linarith [h.2],by linarith [h.1]⟩,by linarith [h.1]⟩
  exact ⟨by simpa only [neg_zero] using eval 0 hr.le,eval r le_rfl⟩

include hr hra in
theorem left_shell_input_sites :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)] {H : AmbientSpinSystem (Ambient d)} (s : Source H (Completion B₀ a)),
      (∀ x, s.map x = extendedMap G₀ ν a x) →
      (∀ z i, f.boundaryMap (j z) ≠ H.position i) →
      s.regionSites (ιL '' shellCut Vₗ (shellPlacement u ha) 0) = s.regionSites (strip (-r) 0) := by
  letI := (A).chartedSpace
  intro _ H s hs hseam
  rw [(left_shell_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra).1]
  ext i
  rw [s.mem_regionSites,s.mem_regionSites]
  constructor
  · rintro ⟨p,hp,he⟩
    refine ⟨p,⟨hp.1,lt_of_le_of_ne hp.2 ?_⟩,he⟩
    intro hz
    apply hseam p.1 i.val.1
    have hphys := (hs i.val.2).symm.trans i.property
    rw [← he] at hphys
    change extendedMap G₀ ν a (original B₀ a ((c).chart p)) = _ at hphys
    rw [extendedMap_original] at hphys
    have h := immersedCollars_physical u v j j' hj.continuous hj'.continuous ha.le haR agree opposite p
    change (G₀).map ((c).chart p) = _ at h
    rw [h,hz,zero_smul,add_zero] at hphys
    exact hphys
  · rintro ⟨p,⟨hp,hq⟩,he⟩
    exact ⟨p,⟨hp,hq.le⟩,he⟩

include hr hra in
theorem left_shell_output_contains :
    letI := (A).chartedSpace
    strip (-r) r ⊆ ιL '' shellCut Vₗ (shellPlacement u ha) r := by
  letI := (A).chartedSpace
  rw [(left_shell_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr hra).2]
  exact image_mono (fun _ h => ⟨h.1,h.2.le⟩)

private theorem shell_inside_witness {P D : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace d) P]
    [TopologicalSpace D] [ChartedSpace (Ambient (d-1)) D] {f₀ : ImmersedRegion d P D}
    {n₀ : f₀.UnitNormal} (u₀ : f₀.InnerNormalCollar n₀ R) (ha₀ : 0 < a) (hr₀ : 0 < r)
    (V : Set (D × ℝ)) (hV : ∀ p ∈ V, p.2 ∈ Icc (-a) a ∧ p.2 < 2*r) :
    shellPlacement u₀ ha₀ '' V ⊆ witnessRegion f₀.boundary a (2*r) := by
  rintro _ ⟨p,hp,rfl⟩
  rw [shellPlacement_on_band u₀ ha₀ p (hV p hp).1,mem_witnessRegion,outwardPlacement_height,lt_min_iff]
  constructor <;> linarith [(hV p hp).2]

include hr hra in
theorem shell_parent_subsets :
    shellPlacement u ha '' Vₗ ⊆ witnessRegion f.boundary a (2*r) ∧
    shellPlacement v ha '' Vᵣ ⊆ witnessRegion g.boundary a (2*r) := by
  constructor <;> apply shell_inside_witness _ ha hr <;> intro p hp <;>
    exact ⟨⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩,hp.2.2⟩

include hr hra in
theorem shell_exclusive_disjoint :
    letI := (A).chartedSpace
    Disjoint ((ιL '' Wl) \ (ιR '' Wr)) (ιL '' (shellPlacement u ha '' Vₗ)) ∧
    Disjoint ((ιR '' Wr) \ (ιL '' Wl)) (ιR '' (shellPlacement v ha '' Vᵣ)) := by
  letI := (A).chartedSpace
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding (k).injective
  obtain ⟨hL,hR⟩ := glued_extension_cuts u v hc hc' j j' hj hj' ha haR agree opposite hr (by linarith : r < a)
  rw [hL,hR,left_shell_image u v hc hc' j j' hj hj' ha haR agree opposite _ (by
    intro t ht; constructor <;> linarith [ht.1,ht.2]),
    right_shell_image u v hc hc' j j' hj hj' ha haR agree opposite _ (by
    intro t ht; constructor <;> linarith [ht.1,ht.2])]
  constructor <;> apply Set.disjoint_left.mpr <;> rintro _ ⟨hw,hn⟩ ⟨p,hp,rfl⟩ <;>
    apply hn <;> refine ⟨hw.1,?_⟩
  · change -r ≤ (c).height ((c).chart p)
    rw [(c).height_chart hl hk]
    exact hp.1
  · change (c).height ((c).chart p) < r
    rw [(c).height_chart hl hk]
    change -r < -p.2.val ∧ -p.2.val < 2*r at hp
    linarith [hp.1]

end ExtendibilityPaper.SectionEight
