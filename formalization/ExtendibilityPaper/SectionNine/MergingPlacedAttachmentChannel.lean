import ExtendibilityPaper.SectionNine.MergingPlacedJointVacuum
import ExtendibilityPaper.SectionNine.BridgeAttachmentGlobalCollars

/-! The attachment channel of 9.15 with the vacuum of 9.11 on the
prescribed old-host seams. The seam labels and inward normals in the
conclusion are the ones used in the host placement. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost SectionEight
  WorkingCollar ImmersedRegion TameStateFamily SectionEight.ExtensionSide BridgeAttachment
universe q z
variable {d : ℕ} {M N M' N' : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace N] [T2Space N]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (d+2)) M']
  [IsManifold (𝓡∂ (d+2)) ∞ M'] [CompactSpace M'] [T2Space M'] [TopologicalSpace N']
  [ChartedSpace (Ambient ((d+2)-1)) N'] [IsManifold (𝓡 ((d+2)-1)) ∞ N'] [CompactSpace N'] [T2Space N']
  {f : ImmersedRegion (d+2) M N} {g : ImmersedRegion (d+2) M' N'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {a s L R micro r : ℝ}
variable (u : f.InnerNormalCollar n (a/2048000)) (v : g.InnerNormalCollar n' (a/2048000))
  (hc : f.CurvatureBound n (a/2048000)) (hc' : g.CurvatureBound n' (a/2048000))
  {O : Bool → SmoothDiskEmbedding (d+2)} {center : (Ambient (d+2))}
  (P : Placement O center L (a/512) (s/2)) (E : EndLabels f O)
variable (j' : (Bool × RoundBall.Boundary (d+2)) ↪ N') (hj' : IsOpenEmbedding j')
  (agree : ∀ x, f.boundaryMap ((E.seamMark P) x) = g.boundaryMap (j' x))
  (opposite : ∀ x, n'.map (j' x) = -n.map ((E.seamMark P) x))
  (H : AmbientSpinSystem.{0,q} (Ambient (d+2))) (σ : GlobalState H.siteBasis)

/-- Apply both bridge theorems on one source with the same labeled faces
and collar choices. A spin-free physical frontier suffices. -/
theorem attachment_on_placed_ends (model : PuncturedPresentation (d+2) M N)
    (ha : 0 < a) (small : a ≤ ratio (d+2)*s) (hr : 0 < r)
    (hMacro : r ≤ (MainScales.constants (d+2)).macroscopic*R)
    (thick : 16384000*R ≤ a) (hm : 0 < micro) (ext : MicroExtendible H σ micro r)
    (microBound : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (free : ∀ j, Disjoint (frontier (O j).image) (range H.position)) :
    let scale : 256*r ≤ (a/2048000) := by linarith [MainScales.constants_annulus_scale hr hMacro]
    let hwidth : 8*r < (a/2048000) := by linarith only [scale,hr]
    let p := pointOfCollar u hc (by positivity : 0 < (a/2048000))
    let hnonnegative := mul_nonneg (zero_le_ofNat : (0:ℝ) ≤ 8) hr.le
    let src := workingSource H p (8*r) hnonnegative hwidth
    let marks j := occurrence p (8*r) (range (E.lab j))
    let marked : ∀ x, (E.seamMark P) x ∈ range (E.lab false) ∪ range (E.lab true) := by
      rintro ⟨j,x⟩
      cases j
      · exact Set.mem_union_left _ (Set.mem_range_self x)
      · exact Set.mem_union_right _ (Set.mem_range_self x)
    ∃ (hf : ∀ x k, f.boundaryMap ((E.seamMark P) x) ≠ H.position k)
      (hi : InjOn src.map (marks false ∪ marks true))
      (state : src.RegionState (visibleRegion f.boundary (8*r))),
      state ∈ globalJointSector σ p hnonnegative hwidth hr
        (show r ≤ a/2048000 by linarith only [scale,hr]) (fun j => range (E.lab j)) hi ∧
      AdmitsBridgeAttachment.{_,_,_,_,_,z,_} u v hc hc' (E.seamMark P) j'
        (E.seamMark_isOpenEmbedding P) hj' (by positivity) hwidth agree opposite
        hr (by linarith : 2*r < 8*r) H hf (BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=(a/2048000)) σ)
        (marks false) (marks true) (seam_in_labeled_half_collars u hc (E.seamMark P) (by positivity) hwidth hr
          scale (fun j => range (E.lab j)) marked) hi σ state (show r ≤ (a/2048000) by linarith only [scale,hr]) := by
  intro scale hwidth p hnonnegative src marks marked
  have hf (x : Bool × RoundBall.Boundary (d+2)) (k : H.Site) :
      f.boundaryMap ((E.seamMark P) x) ≠ H.position k := by
    rw [EndLabels.seamMark_apply,E.mark]
    intro eq
    apply Set.disjoint_left.mp (free x.1) _ ⟨k,eq.symm⟩
    rw [←(O x.1).boundaryMap_range_eq_frontier]
    exact mem_range_self _
  have joint := joint_vacuum_at_placed_ends p O P E model ha small hr hMacro thick hm H σ ext
    microBound step D dim
  have budget : micro ≤ r/(294912*(packingBound (d+2) 32 : ℝ)^2) := by
    simpa only [MainScales.constants,MainScales.microscopic,MainScales.colors,one_div,
      div_eq_mul_inv,one_mul,mul_comm] using microBound
  obtain ⟨hi,state,member,attach⟩ := attach_global_half_collars.{_,_,_,_,_,z,_} u v hc hc' (E.seamMark P) j'
    (E.seamMark_isOpenEmbedding P) hj' (by positivity) hwidth agree opposite hr (by linarith) H hf scale hm budget σ ext
    (fun j => range (E.lab j)) marked joint
  exact ⟨hf,hi,state,member,attach⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.attachment_on_placed_ends
