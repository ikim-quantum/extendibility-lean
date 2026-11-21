import ExtendibilityPaper.SectionNine.BridgeSpineIndependentEndpoints
import ExtendibilityPaper.Geometry.TamePointSimilarity
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity

/-! # Dilation of both labeled filled ends of a bridge -/
noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R r : ℝ} {p : Point b R} {j : ImmersedRegion d M N}
  {u v : Ambient d} {F : Bool → SmoothDiskEmbedding d} (a : OuterFaceLabels j p u v r F)
  (s : ℝ) (hs : 0<s)
local notation "L" => LinearIsometryEquiv.refl ℝ (Ambient d)

/-- Changing physical length units changes neither the material chart
nor its sphere parametrizations. -/
def OuterFaceLabels.dilate : OuterFaceLabels j (Point.similarity 0 s hs L p) u v r
    (fun i => (F i).similarity 0 s hs L) where
  label := a.label
  continuous := a.continuous
  open_range := a.open_range
  material := a.material
  face := by
    intro i
    let e := ambientSimilarity (0:Ambient d) s hs L
    rw [SmoothDiskEmbedding.similarity,SmoothDiskEmbedding.postcompose_image]
    change range (e ∘ (p.f.boundaryMap ∘ a.label i))=frontier (e '' (F i).image)
    rw [range_comp,a.face]
    exact e.toHomeomorph.image_frontier _
  embedded := fun i => (ambientSimilarity (0:Ambient d) s hs L).injective.comp (a.embedded i)
  inward := by
    intro i n
    have tends : Tendsto (fun t : ℝ => t/s) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have h : Continuous (fun t : ℝ => t/s) := continuous_id.div_const s
        simpa only [zero_div] using (h.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
      · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht
        exact div_pos ht hs
    filter_upwards [tends (a.inward i n)] with t ht
    rw [SmoothDiskEmbedding.similarity_image]
    refine ⟨p.f.boundaryMap (a.label i n)-(t/s) • p.normal.map (a.label i n),ht,?_⟩
    change 0+s • (p.f.boundaryMap (a.label i n)-(t/s) • p.normal.map (a.label i n)) =
      (0+s • p.f.boundaryMap (a.label i n))-t • p.normal.map (a.label i n)
    simp only [zero_add,smul_sub,smul_smul,mul_div_cancel₀ _ hs.ne']

theorem dilated_filling_gap {δ : ℝ}
    (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y) :
    ∀ x∈((F false).similarity 0 s hs L).image, ∀ y∈((F true).similarity 0 s hs L).image,
      s*δ ≤ dist x y := by
  intro x hx y hy
  rw [SmoothDiskEmbedding.similarity_image] at hx hy
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b',hb,rfl⟩ := hy
  simp only [zero_add]
  change s*δ ≤ dist (s • a) (s • b')
  rw [dist_smul₀,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left (gap a ha b' hb) hs.le

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.OuterFaceLabels.dilate
