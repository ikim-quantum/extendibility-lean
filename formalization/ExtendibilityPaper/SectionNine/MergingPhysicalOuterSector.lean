import ExtendibilityPaper.SectionNine.MergingPhysicalCollarOccurrences
import ExtendibilityPaper.SectionNine.BridgeUnmarkedPhysicalNonemptiness

/-! The model vacuum on the two outer faces of the actual merging
quotient, conditional only on its unmarked smooth presentation and the
physical scale and reference-state assumptions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeSpine GeometricCollar ImmersedConstraints
universe u
variable {d : ℕ} {T S K Wn D : Set (Geometry.Ambient (d+2))} {r : ℝ}
    (Q : Overlap T S K Wn D r) (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys)
    (O : Bool → SmoothDiskEmbedding (d+2)) {κ δ data micro : ℝ}

/-- The labels are chosen from the physical geometry before any source
chart or reference state. Both sectors are on precisely those labels. -/
theorem physical_outer_sector (labels : PhysicalOuterLabels A O (range Q.annulusPoint ∩ Q.phys ⁻¹' Wnᶜ))
    (fit : κ/2≤2*r) :
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    letI := A.isManifold
    letI := A.boundary_isManifold
    ∀ (tame : A.immersedRegion.IsTame κ),
    let p := Point.ofTame A.immersedRegion rfl tame
    ∃ n : Bool → RoundBall.Boundary (d+2) → A.Boundary,
      (∀ j x, Q.phys (n j x).val=(O j).boundaryMap x) ∧
      (∀ j, halfCollar p (range (n j)) ⊆ range Q.annulusPoint) ∧
      (∀ j, (O j).IsTameBoundary κ → InjOn Q.phys (halfCollar p (range (n j))) ∧
        Q.phys '' halfCollar p (range (n j))=(O j).image ∩ {y | infDist y (frontier (O j).image)<κ/2}) ∧
      ∀ (_ : PuncturedPresentation (d+2) Q.Bridge A.Boundary) (_ : ∀ j,(O j).IsTameBoundary κ)
        (_ : 0≤δ) (_ : ∀ x∈(O false).image,∀ y∈(O true).image,δ≤dist x y)
        (hr : 0<data) (_ : 0 < micro) (sq : data≤(MainScales.constants (d+2)).macroscopic*(κ/8))
        (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
        (_ : MicroExtendible H σ micro data) (_ : micro≤(MainScales.constants (d+2)).microscopic*data)
        (_ : micro≤data*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
        (D : ℕ) (_ : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D),
        let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : κ/8≤κ)
          (MainScales.constants (d+2)).macroscopic_pos.le)
        let hw := MainScales.constants_working_width_lt hr sr
        let ref := MainScales.constants_reference_le_data hr sr
        let ha : 0≤8*data := by positivity
        GlobalSeparateSectorNonempty (H:=H) σ p ha hw hr ref (fun j => range (n j)) ∧
          (16*data<δ → GlobalJointSectorNonempty (H:=H) σ p ha hw hr ref (fun j => range (n j))) := by
  let := A.chartedSpace
  let := A.boundaryChartedSpace
  let := A.isManifold
  let := A.boundary_isManifold
  intro tame p
  obtain ⟨n,emb,mark,onSheet,side,apart⟩ := labels
  have eq (j) : p.f.boundaryMap ∘ n j=(O j).boundaryMap := funext (mark j)
  have face j : range (p.f.boundaryMap ∘ n j)=frontier (O j).image := by rw [eq,(O j).boundaryMap_range_eq_frontier]
  have inject j : Injective (p.f.boundaryMap ∘ n j) := eq j ▸ (O j).boundaryMap_injective
  have inside j x := inward_ray_of_material_side p.collar p.positive (n j x) (D:=(O j).image) (side j x)
  refine ⟨n,mark,?_,?_,?_⟩
  · intro j
    exact halfCollar_on_annulus Q A tame _ (by rintro _ ⟨x,rfl⟩; exact (onSheet j x).1)
      (by rintro _ ⟨x,rfl⟩; exact (onSheet j x).2) fit
  · rintro j ⟨_,v,_,tube⟩
    exact ⟨embedded_halfCollar p (O j) (n j) (emb j).1.isOpen_range (face j) (inside j) v tube (inject j),
      physical_image_halfCollar p (O j) (n j) (emb j).1.isOpen_range (face j) (inside j) v tube⟩
  intro P outer pos gap hr hm sq H σ ext small step D dim sr hw ref ha
  let v := RoundBall.e0 (d+2)
  have unit : ‖v‖=1 := RoundBall.norm_e0 _
  have neg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,image,L,marks⟩ := chart_from_boundary_labels (by omega) p P O n (fun j => (emb j).1)
    apart face inject inside v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have vac := charted_bridge_physical_nonempty p v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik image O outer L pos gap hr hm sq H σ ext small step D dim
  simpa only [marks] using vac

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.physical_outer_sector
