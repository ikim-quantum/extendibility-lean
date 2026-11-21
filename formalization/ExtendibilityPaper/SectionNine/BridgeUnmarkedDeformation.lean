import ExtendibilityPaper.SectionNine.BridgeUnmarkedSourceChart
import ExtendibilityPaper.SectionNine.BridgeFrameOuterTube

/-! The whole-bridge deformation using only unmarked source topology and
the physical annuli at the two endpoints. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace BridgeFrame
variable {d : ℕ} [NeZero d] {M N M' N' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (EuclideanHalfSpace d) M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [TopologicalSpace N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N]
  [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡 (d-1)) ∞ N] [IsManifold (𝓡 (d-1)) ∞ N']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ : ℝ}

theorem unmarked_bridge_deformation (hd : 2≤d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source) (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1)∈interior (c i).source)
    (tame : ∀ i, (a i).outer.IsTameBoundary R) (tame' : ∀ i, (c i).outer.IsTameBoundary R)
    (pos : 0≤δ) (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    (gap' : ∀ x∈(c false).outer.image, ∀ y∈(c true).outer.image, δ≤dist x y) :
    ∃ (e : SmoothBoundaryReparametrization b b') (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i)=b'.inclusion ⁻¹' (c i).outerSource) ∧
      StandardConnection labels δ p (e.point q) := by
  let v := RoundBall.e0 d
  have unit : ‖v‖=1 := RoundBall.norm_e0 d
  have vneg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨j,ij,m,L,lab⟩ := chart_from_unmarked_source hd p P a apart near v (-v) unit.le vneg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨k,ik,m',L',lab'⟩ := chart_from_unmarked_source hd q Q c apart' near' v (-v) unit.le vneg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  obtain ⟨e,transport,H⟩ := charted_bridge_deformation hd j k p q ij ik v (-v) unit.le vneg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num) m m' _ _ tame tame' L L' pos gap gap'
  exact ⟨e,L.label,lab,fun i => (transport i).trans (lab' i),H⟩

/-- For a qualitative common tame scale the outer tubes are constructed
from the physical endpoint disks. The spatial clearance retains its original
value, also when the two endpoint fillings overlap. -/
theorem unmarked_bridge_deformation_some_radius (hd : 2≤d) (p : Point b R) (q : Point b' R)
    (P : PuncturedPresentation d M N) (Q : PuncturedPresentation d M' N')
    (a : Bool → MarkedAnnularEnd p.f) (c : Bool → MarkedAnnularEnd q.f)
    (apart : Disjoint (a false).source (a true).source) (apart' : Disjoint (c false).source (c true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (near' : ∀ i n, (c i).mark (n,1)∈interior (c i).source)
    (pos : 0≤δ) (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    (gap' : ∀ x∈(c false).outer.image, ∀ y∈(c true).outer.image, δ≤dist x y) :
    ∃ (r : ℝ) (hr : 0<r) (sub : r≤R) (e : SmoothBoundaryReparametrization b b')
      (labels : Bool → RoundBall.Boundary d → N),
      (∀ i, range (labels i)=b.inclusion ⁻¹' (a i).outerSource) ∧
      (∀ i, e.boundary '' range (labels i)=b'.inclusion ⁻¹' (c i).outerSource) ∧
      StandardConnection labels δ (p.restrictScale hr sub) (e.point (q.restrictScale hr sub)) := by
  have pairRadius (F : Bool → SmoothDiskEmbedding d) : ∃ r : ℝ, 0<r ∧ ∀ i, (F i).IsTameBoundary r := by
    have radii (i : Bool) : ∃ r : ℝ, 0<r ∧ (F i).IsTameBoundary r := by
      obtain ⟨r,hr,h⟩ := uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F i)
        ((F i).map.contMDiff.comp contMDiff_snd)
      exact ⟨r,hr,h 0⟩
    obtain ⟨s,hs,h₁⟩ := radii false
    obtain ⟨t,ht,h₂⟩ := radii true
    have h := lt_min hs ht
    refine ⟨min s t,h,?_⟩
    intro i
    cases i
    · exact h₁.mono h (min_le_left ..)
    · exact h₂.mono h (min_le_right ..)
  obtain ⟨s,hs,h₁⟩ := pairRadius fun i => (a i).outer
  obtain ⟨t,ht,h₂⟩ := pairRadius fun i => (c i).outer
  let r := min R (min s t)
  have hr : 0<r := lt_min p.positive (lt_min hs ht)
  have sub : r≤R := min_le_left ..
  exact ⟨r,hr,sub,unmarked_bridge_deformation hd (p.restrictScale hr sub) (q.restrictScale hr sub)
    P Q a c apart apart' near near' (fun i => (h₁ i).mono hr ((min_le_right ..).trans (min_le_left ..)))
    (fun i => (h₂ i).mono hr ((min_le_right ..).trans (min_le_right ..))) pos gap gap'⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_bridge_deformation_some_radius
