import ExtendibilityPaper.SectionNine.BridgeSpineUnmarkedFaces

/-! The placed physical face hypotheses follow from the manuscript's
labeled outer face, inward ray and collar hypotheses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry ImmersedRegion
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N] [Nonempty M]

theorem sphere_lift_of_point (j : ImmersedRegion d M N) (ij : Injective j.map) {u : Ambient d} {r : ℝ} {x : M}
    (hx : j.map x∈sphere u r) : ∃ n : RoundBall.Boundary d, sphereLift j u r n=x := by
  let n := unitDirection (j.map x-u)
  have eq : u+r • n.val=j.map x := by
    rw [←(show ‖j.map x-u‖=r from hx),radial_unitDirection]; abel
  refine ⟨n,?_⟩
  change invFun j.map (u+r • n.val)=x
  rw [eq]; exact leftInverse_invFun ij x

theorem sphere_of_closed_face (j : ImmersedRegion d M N) {u v : Ambient d} {r : ℝ}
    (model : range j.map=roundSource u v r) {x : M} (hx : j.map x∈closedBall u r) :
    j.map x∈sphere u r := by
  have inModel : j.map x∈roundSource u v r := model ▸ mem_range_self x
  exact le_antisymm hx (le_of_not_gt (fun h => inModel.2 (Or.inl h)))

theorem placed_face_of_label (j f : ImmersedRegion d M N) (ij : Injective j.map) (u v : Ambient d)
    (hu : ‖u‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (D : SmoothDiskEmbedding d)
    (n : RoundBall.Boundary d → N) (no : IsOpen (range n))
    (marks : f.boundary.inclusion '' range n=j.map ⁻¹' closedBall u r)
    (face : range (f.boundaryMap ∘ n)=frontier D.image) (emb : Injective (f.boundaryMap ∘ n))
    {ν : f.UnitNormal} {R : ℝ} (collar : f.InnerNormalCollar ν R) (pos : 0<R)
    (inward : ∀ w, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (n w)-s • ν.map (n w)∈D.image) :
    PlacedOuterFace j f u r D := by
  have hits (m : RoundBall.Boundary d) : ∃ w, f.boundary.inclusion (n w)=sphereLift j u r m := by
    have h : sphereLift j u r m∈j.map ⁻¹' closedBall u r := by
      change j.map (sphereLift j u r m)∈closedBall u r; rw [sphere_chart_point j u v hu sep hr hl model]
      simp [mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mem_sphere_zero_iff_norm.mp m.property]
    rw [←marks] at h
    obtain ⟨_,⟨w,rfl⟩,e⟩ := h; exact ⟨w,e⟩
  have covers (w) : ∃ m : RoundBall.Boundary d, sphereLift j u r m=f.boundary.inclusion (n w) :=
    sphere_lift_of_point j ij (sphere_of_closed_face j model
      (show f.boundary.inclusion (n w)∈j.map ⁻¹' closedBall u r from
        marks ▸ mem_image_of_mem _ (mem_range_self w)))
  refine ⟨?_,?_,?_⟩
  · intro m m' eq
    obtain ⟨w,hw⟩ := hits m
    obtain ⟨z,hz⟩ := hits m'
    have h : w=z := emb (by change f.map _=f.map _; rw [hw,hz]; exact eq)
    have same := congrArg (fun X => j.map X) (hw.symm.trans (h ▸ hz))
    rw [sphere_chart_point j u v hu sep hr hl model,sphere_chart_point j u v hu sep hr hl model] at same
    exact Subtype.ext (smul_right_injective (Ambient d) hr.ne' (add_left_cancel same))
  · rw [←face]
    apply Set.Subset.antisymm
    · rintro _ ⟨m,rfl⟩
      obtain ⟨w,hw⟩ := hits m; exact ⟨w,congrArg f.map hw⟩
    · rintro _ ⟨w,rfl⟩
      obtain ⟨m,hm⟩ := covers w; exact ⟨m,congrArg f.map hm⟩
  · intro m
    obtain ⟨w,hw⟩ := hits m
    rw [←hw]
    exact material_side_of_inward_rays collar pos n no D face inward w

end ExtendibilityPaper.SectionNine.BridgeSpine
