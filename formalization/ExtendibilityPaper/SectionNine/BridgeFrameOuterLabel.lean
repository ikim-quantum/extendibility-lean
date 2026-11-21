import ExtendibilityPaper.SectionNine.BridgeRegularBoundaryOpen
import ExtendibilityPaper.SectionNine.BridgeFrameWholeSourceNarrow

/-! Recover the smooth angular label of an outer face on the actual host
boundary from the original marked annulus. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] {f : ImmersedRegion d M N}

theorem MarkedAnnularEnd.outer_label_intrinsic (a : MarkedAnnularEnd f) (v : f.UnitNormal)
    (face : a.outerSource ⊆ range f.boundary.inclusion) :
    ∃ j : RoundBall.Boundary d → N, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j ∧
      (∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x)) ∧
      IsOpenEmbedding j ∧ ∀ x, f.boundary.inclusion (j x)=a.mark (x,1) := by
  let i := RoundAnnulus.innerInclusion d
  have si : ContMDiff (𝓡 (d-1)) (𝓡∂ d) ∞ i :=
    (ProductHalfSpaceModel.contMDiff_toHalfSpace d (RoundAnnulus.Source d)).comp
      (RoundAnnulus.contMDiff_innerInclusion d)
  have proj : ContMDiff (𝓡∂ d) (𝓡 (d-1)) ∞ (Prod.fst : RoundAnnulus.Source d → RoundBall.Boundary d) :=
    contMDiff_fst.comp (ProductHalfSpaceModel.contMDiff_fromHalfSpace d (RoundAnnulus.Source d))
  have ri (x : RoundBall.Boundary d) : Injective (mfderiv (𝓡 (d-1)) (𝓡∂ d) i x) := by
    have h := mfderiv_comp x (proj.mdifferentiableAt (x:=i x) (by simp)) (si.mdifferentiableAt (x:=x) (by simp))
    change mfderiv (𝓡 (d-1)) (𝓡 (d-1)) id x=_ at h
    rw [mfderiv_id] at h
    intro y z eq
    exact (show Injective (ContinuousLinearMap.id ℝ _) from injective_id) (by
      rw [h]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 (d-1)) Prod.fst (i x)) eq)
  let D := f.boundary.embedding.toHomeomorph
  let j (x : RoundBall.Boundary d) := D.symm ⟨a.mark (i x),face (mem_range_self x)⟩
  have label (x : RoundBall.Boundary d) : f.boundary.inclusion (j x)=a.mark (x,1) :=
    congrArg Subtype.val (D.apply_symm_apply _)
  have cj : Continuous j := D.symm.continuous.comp ((a.mark.continuous.comp si.continuous).subtype_mk _)
  have phys : f.boundaryMap ∘ j=a.annulus.map ∘ i := funext (fun x =>
    (congrArg f.map (label x)).trans (a.physical (x,1)))
  have sj := smooth_boundary_parameter_lift f v j cj (by rw [phys]; exact a.annulus.map.contMDiff.comp si)
  have ij : Injective j := by
    intro x y h
    have eq := a.embedded ((congrFun phys x).symm.trans
      ((congrArg f.boundaryMap h).trans (congrFun phys y)))
    exact congrArg Prod.fst eq
  have reg (x : RoundBall.Boundary d) : Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x) := by
    have h := mfderiv_comp x (f.boundaryMap.contMDiff.mdifferentiableAt (x:=j x) (by simp))
      (sj.mdifferentiableAt (x:=x) (by simp))
    rw [phys,mfderiv_comp x (a.annulus.map.contMDiff.mdifferentiableAt (by simp))
      (si.mdifferentiableAt (by simp))] at h
    intro y z he
    apply (a.annulus.differential_injective (i x)).comp (ri x)
    exact ((DFunLike.congr_fun h y).trans (congrArg (mfderiv (𝓡 (d-1)) (𝓡 d) f.boundaryMap (j x)) he)).trans
      (DFunLike.congr_fun h z).symm
  let emb := (cj.isClosedEmbedding ij).isEmbedding
  exact ⟨j,sj,reg,⟨emb,(regular_boundary_map_isOpen sj reg).isOpen_range⟩,label⟩

theorem MarkedAnnularEnd.outer_label (a : MarkedAnnularEnd f) (v : f.UnitNormal)
    (face : a.outerSource ⊆ range f.boundary.inclusion)
    (component : IsOpen (f.boundary.inclusion ⁻¹' a.outerSource)) :
    ∃ j : RoundBall.Boundary d → N, ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ j ∧
      (∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) j x)) ∧
      IsOpenEmbedding j ∧ ∀ x, f.boundary.inclusion (j x)=a.mark (x,1) :=
  a.outer_label_intrinsic v face

end ExtendibilityPaper.SectionNine.BridgeFrame
