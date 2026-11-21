import ExtendibilityPaper.SectionNine.MergingNativeBallChart

/-!
# The boundary sphere of the middle disk in a stereographic chart

For a global extension `Ψ` of the middle disk `Dm` and a pole `q`,
`sphereChart Ψ q y = Ψ ((chartAt q).symm y)` is the boundary point of `Dm`
with stereographic coordinate `y` about `q`. It is a smooth injective map of
the chart space into the ambient space with injective differential
(`contDiff_sphereChart`, `sphereChart_injective`, `sphereChart_regular`) and
equals `Dm.boundaryMap ∘ (chartAt q).symm` (`sphereChart_eq`).

`sphereChart_mem_iff`: a round cap of the parametrization about `q` is the
closed chart ball of the cap radius. `sphereChart_surj_of_inner`: every
boundary point of the cap is a chart point of that ball.

`injective_fderiv_of_leftInverse`: a map with a differentiable local left
inverse has injective differential.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-- A map with a differentiable local left inverse has injective
differential. -/
theorem injective_fderiv_of_leftInverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} {g : Y → X} {x : X}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x))
    (left : ∀ᶠ z in 𝓝 x, g (f z) = z) : Injective (fderiv ℝ f x) := by
  have inv : (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ X := by
    have h1 : HasFDerivAt (g ∘ f) ((fderiv ℝ g (f x)).comp (fderiv ℝ f x)) x :=
      HasFDerivAt.comp (g := g) (f := f) x dg.hasFDerivAt df.hasFDerivAt
    have h2 : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ X) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq left
    exact h1.unique h2
  intro u w h
  have eu : fderiv ℝ g (f x) (fderiv ℝ f x u) = u := by
    have := congrArg (fun L : X →L[ℝ] X => L u) inv
    simpa using this
  have ew : fderiv ℝ g (f x) (fderiv ℝ f x w) = w := by
    have := congrArg (fun L : X →L[ℝ] X => L w) inv
    simpa using this
  rw [← eu,← ew,h]

variable {m : ℕ} [NeZero m]
local notation "Sph" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × Ambient m

variable (Ψ : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : RoundBall.Boundary (m+1))

/-- The boundary point of the middle disk with stereographic coordinate `y`
about the pole `q`. -/
def sphereChart (y : E) : V := Ψ (BridgeSpine.TubeFaces.polarCollar q 1 one_pos (0,y))

variable {Ψ q}

theorem contDiff_sphereChart : ContDiff ℝ ∞ (sphereChart Ψ q) :=
  Ψ.contMDiff.contDiff.comp ((BridgeSpine.TubeFaces.contDiff_polarCollar q one_pos).comp
    (contDiff_const.prodMk contDiff_id))

private theorem zero_mem_source (y : E) :
    ((0:ℝ),y) ∈ (BridgeSpine.TubeFaces.polarCollar q 1 one_pos).source :=
  ⟨show (-1:ℝ) < 0 by norm_num,mem_univ _⟩

theorem sphereChart_injective : Injective (sphereChart Ψ q) := by
  intro y y' h
  have h' := (BridgeSpine.TubeFaces.polarCollar q 1 one_pos).injOn (zero_mem_source y)
    (zero_mem_source y') (Ψ.injective h)
  exact (Prod.mk.inj h').2

theorem sphereChart_regular (y : E) : Injective (fderiv ℝ (sphereChart Ψ q) y) := by
  let χ := BridgeSpine.TubeFaces.polarCollar q 1 one_pos
  have back : ∀ z : E, Ψ.symm (sphereChart Ψ q z) = χ (0,z) := fun z => Ψ.symm_apply_apply _
  have tgt : Ψ.symm (sphereChart Ψ q y) ∈ χ.target := by
    rw [back y]
    exact χ.map_source (zero_mem_source y)
  have d2 : DifferentiableAt ℝ Ψ.symm (sphereChart Ψ q y) :=
    (Ψ.symm.contMDiff.contDiff.differentiable (by simp)) _
  have d3 : DifferentiableAt ℝ χ.symm (Ψ.symm (sphereChart Ψ q y)) :=
    ((BridgeSpine.TubeFaces.contDiffOn_polarCollar_symm q one_pos).contDiffAt
      (χ.open_target.mem_nhds tgt)).differentiableAt (by simp)
  apply injective_fderiv_of_leftInverse (g := fun x => (χ.symm (Ψ.symm x)).2)
    ((contDiff_sphereChart.differentiable (by simp)) y) (d3.comp _ d2).snd
  refine Filter.Eventually.of_forall fun z => ?_
  rw [back z,χ.left_inv (zero_mem_source z)]

variable {Dm : SmoothDiskEmbedding (m+1)} (agree : EqOn Ψ Dm.ambientMap (closedBall 0 1))
include agree

theorem sphereChart_eq (y : E) :
    sphereChart Ψ q y = Dm.boundaryMap ((chartAt E q).symm y) := by
  unfold sphereChart
  rw [polarCollar_zero,one_smul,diffeo_boundary agree]

/-- Every boundary point of the cap of height `a` about `q` is a chart
point of the closed ball of the cap radius. -/
theorem sphereChart_surj_of_inner {a : ℝ} (lo : -1 < a) (hi : a < 1) {n : Sph}
    (hn : a ≤ ⟪q.val,n.val⟫_ℝ) :
    ∃ y ∈ closedBall (0:E) (BridgeSpine.TubeFaces.capRadius a),
      sphereChart Ψ q y = Dm.boundaryMap n := by
  have mem : n ∈ (chartAt E q).symm '' closedBall 0 (BridgeSpine.TubeFaces.capRadius a) := by
    rw [BridgeSpine.TubeFaces.chart_cap q lo hi]
    exact hn
  obtain ⟨y,hy,rfl⟩ := mem
  exact ⟨y,hy,sphereChart_eq agree y⟩

/-- A round cap of the parametrization is the closed chart ball of the cap
radius. -/
theorem sphereChart_mem_iff {a : ℝ} (lo : -1 < a) (hi : a < 1) {Fc : Set V}
    (hface : Dm.boundaryMap '' {n : Sph | a ≤ ⟪q.val,n.val⟫_ℝ} = Fc) (y : E) :
    y ∈ closedBall (0:E) (BridgeSpine.TubeFaces.capRadius a) ↔ sphereChart Ψ q y ∈ Fc := by
  have cap := BridgeSpine.TubeFaces.chart_cap q lo hi
  constructor
  · intro hy
    rw [← hface,sphereChart_eq agree]
    refine mem_image_of_mem _ ?_
    rw [← cap]
    exact mem_image_of_mem _ hy
  · intro h
    rw [← hface,sphereChart_eq agree] at h
    obtain ⟨n,hn,eq⟩ := h
    have same : n = (chartAt E q).symm y := Dm.boundaryMap_injective eq
    rw [← cap] at hn
    obtain ⟨y',hy',eq'⟩ := hn
    have src : ∀ z : E, z ∈ (chartAt E q).symm.source := fun z => by
      rw [OpenPartialHomeomorph.symm_source,BridgeSpine.TubeFaces.chart_target]
      exact mem_univ z
    have yy : y' = y := (chartAt E q).symm.injOn (src y') (src y) (eq'.trans same)
    rw [← yy]
    exact hy'

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.injective_fderiv_of_leftInverse,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.contDiff_sphereChart,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_regular,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_eq,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_surj_of_inner,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_mem_iff] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.sphereChart_mem_iff
