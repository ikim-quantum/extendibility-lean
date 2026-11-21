import ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
import ExtendibilityPaper.SectionNine.BridgeShellRimHeight

/-! A transverse cut at an actual annulus–tube contact of a material bridge.

At a point where the boundary of the whole bridge meets the inner sphere of
a material annulus, `exists_inner_filling_height_at_rim` describes the inner
filling in the normal coordinates of the bridge as the points above the
graph of a smooth height `h ≤ 0`. The two boundaries are tangent wherever
`h = 0`.

Here the cut is moved off the inner sphere, into the filling: there are
cut functions `k = h + c + ⟪a,· - v⟫` with `c` and `a` arbitrarily small such
that

* `k` lies strictly above `h`, by between `c/2` and `3c/2`, so the graph of
  `k` is in the open filling, every point outside the open filling is
  strictly on the end side of the cut, and the outer part of the annulus is
  not touched;
* every zero of `k` near the contact has nonzero differential, so the cut
  meets the free boundary transversely there;
* at each such zero a local diffeomorphism of the normal coordinates which
  fixes the depth makes `k` linear, so the material, the new end and the new
  tube are a half space and its two wedges.

Only the data of the contact lemma are used. No regularity of the contact
set or of the tube as a separate piece is assumed. The cut is constructed in
one graph chart: the tilt `a` is a vector of that chart. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace StandardMerging.MaterialCollar
open ExtendibilityPaper.SectionNine.BridgeMaterialContactRecut
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- A cut inside the inner filling, arbitrarily close to its sphere, which
meets the boundary of the bridge transversely near a contact point. -/
theorem exists_transverse_recut_at_rim {A : Set M} (hA : IsCompact A)
    (inj : InjOn p.f.map A) {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image) {n : N}
    (onA : b.inclusion n∈A) (inF : p.f.map (b.inclusion n)∈interior F)
    {s : ℝ} (tame : G.IsTameBoundary s) (q : RoundBall.Boundary d)
    (touch : p.f.map (b.inclusion n)=G.boundaryMap q)
    {r : ℝ} (hr : 0 < r) (g : p.f.LocalBoundaryGraph p.normal n r) {ε : ℝ} (hε : 0 < ε) :
    let v := p.f.projectedBoundary p.normal n n
    ∃ (h k : normalHyperplane (p.normal.map n) → ℝ) (c : ℝ), 0 < c ∧ c < ε ∧
      h v = 0 ∧ (∀ᶠ y in 𝓝 v, h y ≤ 0) ∧
      (∀ᶠ z in 𝓝 (v,(0:ℝ)), (g.offsetMap z∈G.image ↔ h z.1≤z.2) ∧
        (g.offsetMap z∈interior G.image ↔ h z.1<z.2) ∧
        (g.offsetMap z∈frontier G.image ↔ h z.1=z.2)) ∧
      (∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ k y ∧ h y + c/2 < k y ∧ k y < h y + 3*c/2) ∧
      (∀ᶠ z in 𝓝 (v,(0:ℝ)), (g.offsetMap z∉interior G.image → z.2 < k z.1) ∧
        (k z.1 ≤ z.2 → g.offsetMap z∈interior G.image)) ∧
      (∀ᶠ y in 𝓝 v, k y = 0 → fderiv ℝ k y ≠ 0 ∧
        ∃ Ψ : OpenPartialHomeomorph (normalHyperplane (p.normal.map n) × ℝ)
            (normalHyperplane (p.normal.map n) × ℝ),
          (y,(0:ℝ)) ∈ Ψ.source ∧ Ψ (y,0) = (y,0) ∧
          ContDiffAt ℝ ∞ Ψ (y,0) ∧ ContDiffAt ℝ ∞ Ψ.symm (y,0) ∧
          (∀ z, (Ψ z).2 = z.2) ∧ (∀ z, fderiv ℝ k y ((Ψ z).1 - y) = k z.1) ∧
          (∀ z, z ∈ recutEnd k ↔ Ψ z ∈ recutEnd fun w => fderiv ℝ k y (w - y)) ∧
          (∀ z, z ∈ recutTube k ↔ Ψ z ∈ recutTube fun w => fderiv ℝ k y (w - y))) := by
  dsimp only
  obtain ⟨h,h0,-,-,nearSmooth,nonpos,described⟩ :=
    exists_inner_filling_height_at_rim p hA inj G shell onA inF tame q touch hr g
  obtain ⟨U,subU',openU,vU⟩ := _root_.mem_nhds_iff.mp nearSmooth
  have subU (y : normalHyperplane (p.normal.map n)) (hy : y ∈ U) : ContDiffAt ℝ ∞ h y :=
    subU' hy
  have two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have smoothU : ContDiffOn ℝ 2 h U := fun y hy =>
    ((subU y hy).of_le two_le_infty).contDiffWithinAt
  obtain ⟨a,c,cpos,csmall,-,regular,near⟩ :=
    exists_transverse_recut openU smoothU (p.f.projectedBoundary p.normal n n) 1 hε
  let k : normalHyperplane (p.normal.map n) → ℝ :=
    fun y => h y + c + ⟪a,y - p.f.projectedBoundary p.normal n n⟫_ℝ
  have smoothK (y : normalHyperplane (p.normal.map n)) (hy : y ∈ U) : ContDiffAt ℝ ∞ k y :=
    ((subU y hy).add contDiffAt_const).add
      (contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const))
  have unitBall : ∀ᶠ y in 𝓝 (p.f.projectedBoundary p.normal n n),
      ‖y - p.f.projectedBoundary p.normal n n‖ ≤ 1 := by
    have ball := closedBall_mem_nhds (p.f.projectedBoundary p.normal n n) one_pos
    filter_upwards [ball] with y hy
    rwa [mem_closedBall,dist_eq_norm] at hy
  have inU : ∀ᶠ y in 𝓝 (p.f.projectedBoundary p.normal n n), y ∈ U := openU.mem_nhds vU
  have lift : Tendsto (fun z : normalHyperplane (p.normal.map n) × ℝ => z.1)
      (𝓝 (p.f.projectedBoundary p.normal n n,(0:ℝ)))
      (𝓝 (p.f.projectedBoundary p.normal n n)) := continuous_fst.tendsto _
  refine ⟨h,k,c,cpos,csmall,h0,nonpos,described,?_,?_,?_⟩
  · filter_upwards [unitBall,inU] with y hy yU
    exact ⟨smoothK y yU,near y hy⟩
  · filter_upwards [described,lift.eventually unitBall] with z hz hb
    obtain ⟨above,-⟩ := near z.1 hb
    have gap : h z.1 < k z.1 := by linarith
    refine ⟨fun out => ?_,fun le => hz.2.1.mpr (lt_of_lt_of_le gap le)⟩
    exact lt_of_le_of_lt (not_lt.mp fun inside => out (hz.2.1.mpr inside)) gap
  · filter_upwards [inU] with y yU zero
    have reg := regular y yU zero
    obtain ⟨Ψ,src,fix,sΨ,sInv,depth,linear,-,ends,tubes,-⟩ :=
      exists_wedge_chart (smoothK y yU) zero reg
    exact ⟨reg,Ψ,src,fix,sΨ,sInv,depth,linear,ends,tubes⟩

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.exists_transverse_recut_at_rim] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exists_transverse_recut_at_rim
