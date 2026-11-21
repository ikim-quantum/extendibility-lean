import ExtendibilityPaper.SectionNine.BridgeSpineLabelPlacement
import ExtendibilityPaper.SectionNine.BridgeSpineStandardComparison
import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryRelabel

/-! Deformation of bridges with independently parameterized round source
charts and the same placed fillings, at the original tame radius and clearance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame TameParameterSpace
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N} {R : ℝ}

/-- The labeled outer faces of a single endpoint in its own chart.
The coordinates on the two physical boundaries can be chosen independently. -/
structure OuterFaceLabels (j : ImmersedRegion d M N) (p : Point b R) (u v : Ambient d)
    (r : ℝ) (F : Bool → SmoothDiskEmbedding d) where
  label : Bool → RoundBall.Boundary d → N
  continuous : ∀ i, Continuous (label i)
  open_range : ∀ i, IsOpen (range (label i))
  material : ∀ i, b.inclusion '' range (label i)=j.map ⁻¹' closedBall (if i then v else u) r
  face : ∀ i, range (p.f.boundaryMap ∘ label i)=frontier (F i).image
  embedded : ∀ i, Injective (p.f.boundaryMap ∘ label i)
  inward : ∀ i n, ∀ᶠ s in 𝓝[>] (0:ℝ), p.f.boundaryMap (label i n)-s • p.normal.map (label i n)∈(F i).image

private theorem OuterFaceLabels.placed [Nonempty M] {j : ImmersedRegion d M N} {p : Point b R} {u v : Ambient d}
    {r : ℝ} {F : Bool → SmoothDiskEmbedding d} (L : OuterFaceLabels j p u v r F)
    (ij : Injective j.map) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) (hr : 0<r) (hl : r<1/2)
    (model : range j.map=roundSource u v r) (i : Bool) :
    PlacedOuterFace j p.f (if i then v else u) r (F i) := by
  have flip : roundSource u v r=roundSource v u r := by simp only [roundSource,union_comm]
  have marks : p.f.boundary.inclusion '' range (L.label i)=j.map ⁻¹' closedBall (if i then v else u) r := by
    rw [p.boundary_eq]; exact L.material i
  cases i with
  | false =>
    exact placed_face_of_label j p.f ij u v hu sep hr hl model _ _ (L.open_range _) marks
      (L.face _) (L.embedded _) p.collar p.positive (L.inward _)
  | true =>
    exact placed_face_of_label j p.f ij v u hv (by rwa [dist_comm]) hr hl (model.trans flip)
      _ _ (L.open_range _) marks (L.face _) (L.embedded _) p.collar p.positive (L.inward _)

private theorem OuterFaceLabels.locate {j : ImmersedRegion d M N} {p : Point b R} {u v : Ambient d}
    {r : ℝ} {F : Bool → SmoothDiskEmbedding d} (L : OuterFaceLabels j p u v r F)
    (model : range j.map=roundSource u v r) (i : Bool) (z : N) :
    z∈range (L.label i) ↔ j.map (b.inclusion z)∈sphere (if i then v else u) r := by
  letI : Nonempty M := ⟨b.inclusion z⟩
  have flip : range j.map=roundSource v u r := model.trans (by simp only [roundSource,union_comm])
  constructor
  · intro hz
    have hit := L.material i ▸ mem_image_of_mem b.inclusion hz
    cases i with
    | false => exact sphere_of_closed_face j model hit
    | true => exact sphere_of_closed_face j flip hit
  · intro hx
    have h : b.inclusion z∈j.map ⁻¹' closedBall (if i then v else u) r := sphere_subset_closedBall hx
    rw [←L.material i] at h
    obtain ⟨w,hw,eq⟩ := h
    exact b.embedding.injective eq ▸ hw

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

theorem independently_charted_bridge_deformation (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (hl : r<1/2) (model : range j.map=roundSource u v r)
    (model' : range k.map=roundSource u v r)
    (F : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v r F) (c : OuterFaceLabels k q u v r F)
    {δ : ℝ} (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (round : 0<δ → ∃ z z' : Ambient d, ∃ A B : ℝ, 0<A ∧ 0<B ∧
      (F false).image=closedBall z A ∧ (F true).image=closedBall z' B) :
    ∃ (e : SmoothBoundaryReparametrization b b') (H : ℝ → Point b R) (D : Bool → ℝ → SmoothDiskEmbedding d),
      (∀ i, e.boundary '' range (a.label i)=range (c.label i)) ∧ H 0=p ∧ H 1=e.point q ∧
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (H z.1).f.map z.2) ∧
      (∀ i t, (D i t).IsTameBoundary R ∧ Injective ((H t).f.boundaryMap ∘ a.label i) ∧
        range ((H t).f.boundaryMap ∘ a.label i)=frontier (D i t).image ∧
        ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), (H t).f.boundaryMap (a.label i n)-s • (H t).normal.map (a.label i n)∈(D i t).image) ∧
      ∀ t, ∀ x∈(D false t).image, ∀ y∈(D true t).image, δ≤dist x y := by
  letI : Nonempty M := ⟨b.inclusion (a.label false (RoundBall.boundaryBasepoint d))⟩
  letI : Nonempty M' := ⟨b'.inclusion (c.label false (RoundBall.boundaryBasepoint d))⟩
  have right := c.placed ik hu hv sep hr hl model'
  obtain ⟨E,align⟩ := match_placed_bridge_faces hd j p.f k q.f ij ik u v hu hv sep hr hl model model'
    F ft (a.placed ij hu hv sep hr hl model) right
  obtain ⟨e,he⟩ : ∃ e : SmoothBoundaryReparametrization b b', e.source=E := by
    rw [←p.boundary_eq,←q.boundary_eq]
    exact reparametrize_boundary_of_material q.f p.f q.normal p.normal E
  let Q := e.point q
  have mapped (x) : Q.f.map x=q.f.map (E x) := by rw [←he]; rfl
  let center (i : Bool) := if i then v else u
  have coords (i : Bool) (z) := a.locate model i z
  have compare (i : Bool) (z : N) := align (center i)
    (show center i∈({u,v} : Set (Ambient d)) by cases i <;> simp [center]) (b.inclusion z)
  have labels (i : Bool) : e.boundary '' range (a.label i)=range (c.label i) := by
    have test (z : N) : z∈range (a.label i) ↔ e.boundary z∈range (c.label i) := by
      rw [a.locate model,c.locate model',←e.commute,he]
      exact (compare i z).1
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩; exact (test z).mp hz
    · intro hy
      exact ⟨e.boundary.symm y,(test _).mpr (by simpa using hy),e.boundary.apply_symm_apply _⟩
  have same (i : Bool) : EqOn p.f.boundaryMap Q.f.boundaryMap (range (a.label i)) := by
    intro z hz
    change p.f.map (p.f.boundary.inclusion z)=Q.f.map (b.inclusion z)
    rw [p.boundary_eq,mapped]; exact ((compare i z).2 ((coords i z).mp hz)).symm
  have inward (i) (z : RoundBall.Boundary d) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), Q.f.boundaryMap (a.label i z)-s • Q.normal.map (a.label i z)∈(F i).image := by
    apply inward_ray_of_material_side Q.collar Q.positive
    obtain ⟨n,hn⟩ := sphere_lift_of_point k ik ((compare i _).1.mp ((coords i _).mp (mem_range_self z)))
    have side := (right i).inward n
    rw [hn] at side
    filter_upwards [E.continuous.continuousAt side] with x hx
    exact (mapped x).symm ▸ hx
  obtain ⟨H,D,h⟩ := aligned_standard_bridge_deformation hd j p Q ij u v hu hv sep hr hl model
    a.label a.continuous a.open_range F ft a.material same a.face a.embedded a.inward inward hδ gap round
  exact ⟨e,H,D,labels,h⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
