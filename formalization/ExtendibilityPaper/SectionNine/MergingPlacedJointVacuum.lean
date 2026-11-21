import ExtendibilityPaper.SectionNine.MergingSmallRatioScales
import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostAttachment
import ExtendibilityPaper.SectionNine.MergingPhysicalOuterSector

/-! The joint state for the particular marks used to glue the old host.
The normal and the two parametrized ends can be chosen by the attachment.
The only topological input is the unmarked two-hole presentation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace
  GeometricCollar ImmersedConstraints BridgeSpine PuncturedOldHost

universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {β : SmoothBoundary (d+2) M N}

/-- At the bridge's constructed radius, the ordinary microscopic and
macroscopic scale separation suffices for the vacuum at its actual seams. -/
theorem joint_vacuum_at_placed_ends {a s r R micro L : ℝ} (p : Point β (a/2048000))
    (O : Bool → SmoothDiskEmbedding (d+2)) {center : Ambient (d+2)}
    (placed : Placement O center L (a/512) (s/2)) (ends : EndLabels p.f O)
    (model : PuncturedPresentation (d+2) M N) (ha : 0 < a) (small : a ≤ ratio (d+2)*s)
    (hr : 0 < r) (hMacro : r ≤ (MainScales.constants (d+2)).macroscopic*R)
    (thick : 16384000*R ≤ a) (hm : 0 < micro)
    (H : AmbientSpinSystem.{0,u} (Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r)
    (microBound : micro ≤ (MainScales.constants (d+2)).microscopic*r)
    (step : micro ≤ r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    let bound := hMacro.trans (mul_le_mul_of_nonneg_left
      (by linarith only [thick,ha] : R ≤ a/2048000) (MainScales.constants (d+2)).macroscopic_pos.le)
    GlobalJointSectorNonempty (H:=H) σ p (by positivity : 0 ≤ 8*r)
      (MainScales.constants_working_width_lt hr bound) hr (MainScales.constants_reference_le_data hr bound)
      (fun j => range (ends.lab j)) := by
  intro bound
  have sq := hMacro.trans (mul_le_mul_of_nonneg_left
    (by linarith only [thick] : R ≤ (a/2048000)/8) (MainScales.constants (d+2)).macroscopic_pos.le)
  have apart := ends.disjoint placed
  have inject (j : Bool) : Injective (p.f.boundaryMap ∘ ends.lab j) := by
    rw [show p.f.boundaryMap ∘ ends.lab j = (O j).boundaryMap from funext (ends.mark j)]
    exact (O j).boundaryMap_injective
  have inward j x := inward_ray_of_material_side p.collar p.positive (ends.lab j x)
    (D:=(O j).image) (ends.side j x)
  let v := RoundBall.e0 (d+2)
  have unit : ‖v‖=1 := RoundBall.norm_e0 _
  have neg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,image,labels,eq⟩ := chart_from_boundary_labels (by omega) p model O ends.lab
    ends.emb apart ends.face inject inward v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have vac := charted_bridge_physical_nonempty p v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik image O (fun j => (placed.tame j).mono (by positivity) (by linarith only [ha]))
    labels placed.gap_pos.le (fun x hx y hy => (placed.apart x hx y hy).le)
    hr hm sq H σ ext microBound step D dim
  have gap : 16*r < s/2 := by
    have := MainScales.constants_reference_le_data hr hMacro
    linarith [wide small]
  simpa only [eq] using vac.2 gap

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.joint_vacuum_at_placed_ends
