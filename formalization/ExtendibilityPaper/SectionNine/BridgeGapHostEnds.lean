import ExtendibilityPaper.SectionNine.BridgeGapHostMap
import ExtendibilityPaper.SectionNine.BridgeSpineFillingPlacement
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialRoundify
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates
import ExtendibilityPaper.Geometry.ImmersedRegionAmbientDiffeomorph

/-! The standard ends of a planar bridge after the exponential.

A labeled end of an immersed bridge is standard when its labeled material
points are mapped onto the boundary of a smooth filled disk and an open
material neighborhood of them is embedded into that disk. These are
pointwise conditions on the immersion near the labeled points. They say
nothing about the topology of the source.

Let `ψ` be an ambient diffeomorphism that places the filled disk inside a
closed disk of radius one. For `0 < b < π` the map `exp (b ψ)` is
injective on the filled disk, so its image is again a smooth filled disk
and the end stays standard. A labeled annulus is transported in the same
way.

Two filled disks at positive distance can be placed simultaneously, one
of them onto the closed unit disk at the origin. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.GapHost
open ExtendibilityPaper.Geometry ExteriorGap BridgeFrame

section Ends
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N]

/-- The standard-end conditions at a set `S` of labeled material points,
relative to the filled disk `G`. -/
structure StandardEnd (f : ImmersedRegion 2 M N) (S : Set M) (G : SmoothDiskEmbedding 2) :
    Prop where
  face : f.map '' S = frontier G.image
  germ : ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ InjOn f.map U ∧ MapsTo f.map U G.image

theorem StandardEnd.injOn {f : ImmersedRegion 2 M N} {S : Set M} {G : SmoothDiskEmbedding 2}
    (h : StandardEnd f S G) : InjOn f.map S := by
  obtain ⟨U, -, sub, inj, -⟩ := h.germ
  exact inj.mono sub

/-- An immersed planar region followed by an ambient diffeomorphism and
then by the exponential. -/
def hostRegion (f : ImmersedRegion 2 M N) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) (b : ℝ) (hb : b ≠ 0) :
    ImmersedRegion 2 M N :=
  expRegion (f.postcompose ψ) b hb

@[simp] theorem hostRegion_map (f : ImmersedRegion 2 M N) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) (b : ℝ)
    (hb : b ≠ 0) (x : M) : (hostRegion f ψ b hb).map x = expMap b (ψ (f.map x)) := rfl

@[simp] theorem hostRegion_boundary (f : ImmersedRegion 2 M N) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    (b : ℝ) (hb : b ≠ 0) : (hostRegion f ψ b hb).boundary = f.boundary := rfl

/-- The filled disk after the placement and the exponential. -/
def hostDisk (G : SmoothDiskEmbedding 2) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b)
    (small : b < π) {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) :
    SmoothDiskEmbedding 2 :=
  expDisk (G.postcompose ψ) pos small (c := c) (by rwa [SmoothDiskEmbedding.postcompose_image])

theorem hostDisk_image (G : SmoothDiskEmbedding 2) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ}
    (pos : 0 < b) (small : b < π) {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) :
    (hostDisk G ψ pos small inside).image = expMap b '' (ψ '' G.image) := by
  rw [hostDisk, expDisk_image, SmoothDiskEmbedding.postcompose_image]

theorem hostDisk_toImmersedRegion (G : SmoothDiskEmbedding 2) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2)
    {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) :
    (hostDisk G ψ pos small inside).toImmersedRegion =
      expRegion (G.postcompose ψ).toImmersedRegion b pos.ne' := rfl

/-- The exponential sends the boundary of the placed disk onto the
boundary of its image. -/
theorem frontier_exp_image (G : SmoothDiskEmbedding 2) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ}
    (pos : 0 < b) (small : b < π) {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) :
    frontier (expMap b '' (ψ '' G.image)) = expMap b '' (ψ '' frontier G.image) := by
  rw [← hostDisk_image G ψ pos small inside, ← SmoothDiskEmbedding.boundaryMap_range_eq_frontier,
    ← G.boundaryMap_range_eq_frontier, ← range_comp, ← range_comp]
  rfl

/-- A standard end stays standard. The labeled points and the embedded
neighborhood are unchanged. -/
theorem StandardEnd.host {f : ImmersedRegion 2 M N} {S : Set M} {G : SmoothDiskEmbedding 2}
    (h : StandardEnd f S G) (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b) (small : b < π)
    {c : Ambient 2} (inside : ψ '' G.image ⊆ closedBall c 1) {G' : SmoothDiskEmbedding 2}
    (image : G'.image = expMap b '' (ψ '' G.image)) :
    StandardEnd (hostRegion f ψ b pos.ne') S G' where
  face := by
    rw [image, frontier_exp_image G ψ pos small inside, ← h.face, image_image, image_image]
    rfl
  germ := by
    obtain ⟨U, op, sub, inj, into⟩ := h.germ
    refine ⟨U, op, sub, ?_, ?_⟩
    · intro x hx y hy eq
      apply inj hx hy
      apply ψ.injective
      exact expMap_injOn_closedBall pos small c (inside ⟨_, into hx, rfl⟩)
        (inside ⟨_, into hy, rfl⟩) eq
    · intro x hx
      rw [image]
      exact ⟨_, ⟨_, into hx, rfl⟩, rfl⟩

/-- A labeled annulus with its outer filling is transported to a labeled
annulus of the new bridge. The material marking is unchanged. -/
def hostMarkedEnd {f : ImmersedRegion 2 M N} (a : MarkedAnnularEnd f)
    (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2}
    (inside : ψ '' a.outer.image ⊆ closedBall c 1) (G' : SmoothDiskEmbedding 2)
    (image : G'.image = expMap b '' (ψ '' a.outer.image)) :
    MarkedAnnularEnd (hostRegion f ψ b pos.ne') where
  annulus := hostRegion a.annulus ψ b pos.ne'
  embedded x y eq := by
    apply a.embedded
    apply ψ.injective
    exact expMap_injOn_closedBall pos small c (inside ⟨_, a.contained ⟨x, rfl⟩, rfl⟩)
      (inside ⟨_, a.contained ⟨y, rfl⟩, rfl⟩) eq
  mark := a.mark
  physical z := congrArg (fun w => expMap b (ψ w)) (a.physical z)
  outer := G'
  contained := by
    rintro _ ⟨z, rfl⟩
    rw [image]
    exact ⟨_, ⟨_, a.contained ⟨z, rfl⟩, rfl⟩, rfl⟩
  outer_face := by
    rw [G'.boundaryMap_range_eq_frontier, image, frontier_exp_image a.outer ψ pos small inside,
      ← a.outer.boundaryMap_range_eq_frontier, a.outer_face, ← range_comp, ← range_comp]
    rfl

@[simp] theorem hostMarkedEnd_mark {f : ImmersedRegion 2 M N} (a : MarkedAnnularEnd f)
    (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2}
    (inside : ψ '' a.outer.image ⊆ closedBall c 1) (G' : SmoothDiskEmbedding 2)
    (image : G'.image = expMap b '' (ψ '' a.outer.image)) :
    (hostMarkedEnd a ψ pos small inside G' image).mark = a.mark := rfl

@[simp] theorem hostMarkedEnd_outer {f : ImmersedRegion 2 M N} (a : MarkedAnnularEnd f)
    (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) {b : ℝ} (pos : 0 < b) (small : b < π) {c : Ambient 2}
    (inside : ψ '' a.outer.image ⊆ closedBall c 1) (G' : SmoothDiskEmbedding 2)
    (image : G'.image = expMap b '' (ψ '' a.outer.image)) :
    (hostMarkedEnd a ψ pos small inside G' image).outer = G' := rfl

end Ends

section Placement

private theorem scale_closedBall {s : ℝ} (hs : 0 < s) (a c : Ambient 2) (ρ : ℝ) :
    (fun x : Ambient 2 => s • (x - a)) '' closedBall c ρ = closedBall (s • (c - a)) (s * ρ) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs.le,
      sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) hs.le
  · intro hy
    refine ⟨a + s⁻¹ • y, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hy ⊢
      have same : a + s⁻¹ • y - c = s⁻¹ • (y - s • (c - a)) := by
        rw [smul_sub, inv_smul_smul₀ hs.ne']
        abel
      rw [same, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
      exact hy
    · change s • (a + s⁻¹ • y - a) = y
      rw [add_sub_cancel_left, smul_inv_smul₀ hs.ne']

/-- A similarity sends the larger of two round disks onto the closed unit
disk at the origin. The other one lands in a closed disk of radius one. -/
private theorem exists_unit_scale (a c : Ambient 2) {ρ σ : ℝ} (hρ : 0 < ρ) (le : σ ≤ ρ) :
    ∃ T : Ambient 2 ≃ₘ[ℝ] Ambient 2, T '' closedBall a ρ = closedBall 0 1 ∧
      ∃ c' : Ambient 2, T '' closedBall c σ ⊆ closedBall c' 1 := by
  have hs : 0 < ρ⁻¹ := inv_pos.mpr hρ
  let T := ambientSimilarity (-(ρ⁻¹ • a)) ρ⁻¹ hs (LinearIsometryEquiv.refl ℝ (Ambient 2))
  have formula : (T : Ambient 2 → Ambient 2) = fun x => ρ⁻¹ • (x - a) := by
    funext x
    change -(ρ⁻¹ • a) + ρ⁻¹ • x = _
    rw [smul_sub]
    abel
  refine ⟨T, ?_, ρ⁻¹ • (c - a), ?_⟩
  · rw [formula, scale_closedBall hs, sub_self, smul_zero, inv_mul_cancel₀ hρ.ne']
  · rw [formula, scale_closedBall hs]
    apply closedBall_subset_closedBall
    rw [inv_mul_le_iff₀ hρ]
    linarith

/-- Two smooth filled disks at positive distance can be placed by one
ambient diffeomorphism so that one of them is the closed unit disk at the
origin and the other lies in a closed disk of radius one. -/
theorem exists_unit_placement (G : Bool → SmoothDiskEmbedding 2) {δ : ℝ} (hδ : 0 < δ)
    (sep : ∀ x ∈ (G false).image, ∀ y ∈ (G true).image, δ ≤ dist x y) :
    ∃ (ψ : Ambient 2 ≃ₘ[ℝ] Ambient 2) (i₀ : Bool) (c : Ambient 2),
      ψ '' (G i₀).image = closedBall 0 1 ∧ ψ '' (G (!i₀)).image ⊆ closedBall c 1 := by
  obtain ⟨e, v, ⟨A, -, -, first, second, -⟩, -⟩ :=
    common_round_fillings (le_refl 2) (G false) (G true) (G false) (G true) hδ sep sep
  rcases le_total v.radius e.radius with le | le
  · obtain ⟨T, unit, c, small⟩ := exists_unit_scale e.center v.center e.positive le
    refine ⟨(A 1).trans T, false, c, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, image_comp, first]
      exact unit
    · change ((A 1).trans T) '' (G true).image ⊆ _
      rw [Diffeomorph.coe_trans, image_comp, second]
      exact small
  · obtain ⟨T, unit, c, small⟩ := exists_unit_scale v.center e.center v.positive le
    refine ⟨(A 1).trans T, true, c, ?_, ?_⟩
    · rw [Diffeomorph.coe_trans, image_comp, second]
      exact unit
    · change ((A 1).trans T) '' (G false).image ⊆ _
      rw [Diffeomorph.coe_trans, image_comp, first]
      exact small

end Placement

end ExtendibilityPaper.SectionNine.GapHost

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GapHost.StandardEnd.injOn,
      ``ExtendibilityPaper.SectionNine.GapHost.hostDisk_image,
      ``ExtendibilityPaper.SectionNine.GapHost.frontier_exp_image,
      ``ExtendibilityPaper.SectionNine.GapHost.StandardEnd.host,
      ``ExtendibilityPaper.SectionNine.GapHost.hostMarkedEnd,
      ``ExtendibilityPaper.SectionNine.GapHost.exists_unit_placement] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
