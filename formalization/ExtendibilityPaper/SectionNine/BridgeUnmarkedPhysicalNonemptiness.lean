import ExtendibilityPaper.SectionNine.BridgeAnnularFillingTube
import ExtendibilityPaper.SectionNine.BridgeUnmarkedSourceChart
import ExtendibilityPaper.SectionNine.BridgeChartedPhysicalNonemptiness

/-! Theorem 9.11 in physical units when only the unmarked smooth
material type is known. All sector readouts are on the given annuli. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar ImmersedConstraints
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {Q : ℝ}

theorem unmarked_bridge_physical_nonempty (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (ft : ∀ i, (a i).outer.IsTameBoundary Q) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    {r micro : ℝ} (hr : 0<r) (hm : 0 < micro) (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  intro sr hw ref ha marks
  let v := RoundBall.e0 (d+2)
  have unit : ‖v‖=1 := RoundBall.norm_e0 _
  have neg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,image,L,eq⟩ := chart_from_unmarked_source (by omega) p P a apart near v (-v) unit.le neg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have h := charted_bridge_physical_nonempty p v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik image _ ft L hδ gap hr hm sq H σ ext small step D dim
  simpa only [funext eq] using h
/-- On the original bridge decomposition, the embedded annuli provide the
signed outer strips and determine the material readout neighborhoods. -/
theorem standard_annuli_physical_nonempty (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    {T : Set M} (closed : IsClosed T)
    (cover : ∀ x, x∈(a false).source ∨ x∈(a true).source ∨ x∈T)
    (seam : ∀ i x, x∈(a i).source∩T → ∃ n, x=(a i).mark (n,0))
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q)
    (normal : ∀ i, (a i).annulus.UnitNormal)
    (tube : ∀ i, InjOn (WorkingCollar.normalTube (a i).annulus (normal i)) (univ ×ˢ Ioo (-Q) Q)) {δ : ℝ} (hδ : 0≤δ)
    (gap : ∀ x∈(a false).outer.image, ∀ y∈(a true).outer.image, δ≤dist x y)
    {r micro : ℝ} (hr : 0<r) (hm : 0 < micro) (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
    GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref marks ∧
      (16*r<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref marks) := by
  have near (i : Bool) : ∀ n, (a i).mark (n,1)∈interior (a i).source := by
    cases i
    · exact outer_face_in_source_interior _ _ closed apart cover (seam false)
    · apply outer_face_in_source_interior _ _ closed apart.symm _ (seam true)
      intro x
      rcases cover x with h|h|h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  exact unmarked_bridge_physical_nonempty p P a apart near
    (fun i => (a i).filling_tube (tame i) (normal i) (tube i)) hδ gap hr hm sq H σ ext small step D dim

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.unmarked_bridge_physical_nonempty
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_annuli_physical_nonempty
