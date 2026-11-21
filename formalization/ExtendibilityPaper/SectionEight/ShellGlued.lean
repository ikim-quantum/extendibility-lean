import ExtendibilityPaper.SectionEight.ShellWorking
import ExtendibilityPaper.SectionEight.GluedExtensionRegisters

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

theorem left_shell_position (z : N) (t : ℝ) (ht : t ∈ Icc (-a) a) :
    letI := (A).chartedSpace
    ιL (shellPlacement u ha (j z,t)) = original B₀ a ((c).chart (z,⟨t,ht⟩)) := by
  letI := (A).chartedSpace
  rw [shellPlacement_on_band u ha _ ht,outwardPlacement]
  rcases le_or_gt t 0 with hlo | hhi
  · rw [signedChart_of_nonneg u a a _ (neg_nonneg.mpr hlo)]
    rw [show original f.boundary a _ = parentPoint f.boundary j a (.inl (u.chart (j z,inwardHalf (-t)))) by rfl]
    refine (embedding_parentPoint (B := B₀) f.boundary L (.inl (u.chart (j z,inwardHalf (-t))))).trans ?_
    exact congrArg (original B₀ a) ((c).chart_lower ⟨(z,⟨t,ht⟩),hlo⟩).symm
  · let s : Ico (-a) 0 := ⟨-t,by constructor <;> linarith [ht.2]⟩
    rw [signedChart_of_nonpos u a a _ (neg_nonpos.mpr hhi.le)]
    rw [show outer f.boundary a _ = parentPoint f.boundary j a (.inr (.inr (z,s))) by rfl]
    refine (embedding_parentPoint (B := B₀) f.boundary L (.inr (.inr (z,s)))).trans ?_
    change original B₀ a (Glued.right _ _ ((c).high (ExtensionPair.upperExterior ha (z,s)))) = _
    rw [← (c).chart_upper]
    congr 2
    exact Prod.ext rfl (Subtype.ext (neg_neg t))

theorem right_shell_position (z : N) (t : ℝ) (ht : t ∈ Icc (-a) a) :
    letI := (A).chartedSpace
    ιR (shellPlacement v ha (j' z,t)) =
      original B₀ a ((c).chart (z,⟨-t,by constructor <;> linarith [ht.1,ht.2]⟩)) := by
  letI := (A).chartedSpace
  rw [shellPlacement_on_band v ha _ ht,outwardPlacement]
  rcases le_or_gt t 0 with hlo | hhi
  · rw [signedChart_of_nonneg v a a _ (neg_nonneg.mpr hlo)]
    rw [show original g.boundary a _ = parentPoint g.boundary j' a (.inl (v.chart (j' z,inwardHalf (-t)))) by rfl]
    refine (embedding_parentPoint (B := B₀) g.boundary T (.inl (v.chart (j' z,inwardHalf (-t))))).trans ?_
    exact congrArg (original B₀ a) ((c).chart_upper ⟨(z,⟨-t,by constructor <;> linarith [ht.1,ht.2]⟩),neg_nonneg.mpr hlo⟩).symm
  · let s : Ico (-a) 0 := ⟨-t,by constructor <;> linarith [ht.2]⟩
    rw [signedChart_of_nonpos v a a _ (neg_nonpos.mpr hhi.le)]
    rw [show outer g.boundary a _ = parentPoint g.boundary j' a (.inr (.inr (z,s))) by rfl]
    refine (embedding_parentPoint (B := B₀) g.boundary T (.inr (.inr (z,s)))).trans ?_
    exact congrArg (original B₀ a) ((c).chart_lower (ExtensionPair.lowerExterior ha (z,s))).symm

/-- A shell with an arbitrary choice of strict endpoints, expressed once in
the common signed coordinates. -/
def shellImage (D : Set ℝ) :
    letI := (A).chartedSpace
    Set (Completion B₀ a) := by
  letI := (A).chartedSpace
  exact (original B₀ a ∘ (c).chart) '' {p : Slab N a | p.2.val ∈ D}

local notation "img" => shellImage u v hc hc' j j' hj hj' ha haR agree opposite

theorem left_shell_image (D : Set ℝ) (hD : D ⊆ Icc (-a) a) :
    letI := (A).chartedSpace
    ιL '' (shellPlacement u ha '' (range j ×ˢ D)) = img D := by
  letI := (A).chartedSpace
  ext x
  constructor
  · rintro ⟨_,⟨⟨_,t⟩,⟨⟨z,rfl⟩,ht⟩,rfl⟩,rfl⟩
    exact ⟨(z,⟨t,hD ht⟩),ht,(left_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z t (hD ht)).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨(j p.1,p.2.val),⟨mem_range_self _,hp⟩,rfl⟩,
      left_shell_position u v hc hc' j j' hj hj' ha haR agree opposite p.1 p.2.val p.2.property⟩

theorem right_shell_image (D : Set ℝ) (hD : D ⊆ Icc (-a) a) :
    letI := (A).chartedSpace
    ιR '' (shellPlacement v ha '' (range j' ×ˢ D)) = img {t | -t ∈ D} := by
  letI := (A).chartedSpace
  ext x
  constructor
  · rintro ⟨_,⟨⟨_,t⟩,⟨⟨z,rfl⟩,ht⟩,rfl⟩,rfl⟩
    refine ⟨(z,⟨-t,by constructor <;> linarith [(hD ht).1,(hD ht).2]⟩),?_,
      (right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite z t (hD ht)).symm⟩
    simpa only [mem_ofPred_eq,neg_neg] using ht
  · rintro ⟨p,hp,rfl⟩
    change -p.2.val ∈ D at hp
    refine ⟨_,⟨(j' p.1,-p.2.val),⟨mem_range_self _,hp⟩,rfl⟩,?_⟩
    rw [right_shell_position u v hc hc' j j' hj hj' ha haR agree opposite p.1 _ (hD hp)]
    congr 2
    exact Prod.ext rfl (Subtype.ext (neg_neg _))

end ExtendibilityPaper.SectionEight
