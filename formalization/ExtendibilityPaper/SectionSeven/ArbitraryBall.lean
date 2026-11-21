import ExtendibilityPaper.SectionSeven.ImmersedBallUniqueness
import ExtendibilityPaper.SectionSeven.BoundaryCoordinates
import ExtendibilityPaper.SectionSeven.ReparametrizedFiber
import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch
import ExtendibilityPaper.Geometry.ImmersedSimilarity

/-! Uniqueness from a smooth regular homotopy that ends at an embedding
whose physical image is a closed geometric ball of any positive radius. -/
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionSeven.ArbitraryBall
open _root_.ExtendibilityPaper.Geometry Geometry.TameParameterSpace Geometry.MicroRecipe TameNearbyBidirectional
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {r R micro : ℝ}

private theorem immersion_ext {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace d) X] [ChartedSpace (Ambient (d-1)) Y]
    (f g : ImmersedRegion d X Y) (hb : f.boundary = g.boundary)
    (he : ∀ x, f.map x = g.map x) : f = g := by
  have hm : f.map = g.map := ContMDiffMap.ext he
  cases f
  cases g
  cases hb
  cases hm
  rfl

universe u
/-- Ordinary smooth regular homotopy and the endpoint image suffice.
The source, its boundary coordinates, endpoint embedding, and its radius
may all differ from the standard round-ball presentation. -/
theorem existsUnique {H : AmbientSpinSystem.{0,u} (Ambient d)} (D : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (p : Point b R) (g : unitInterval → ImmersedRegion d M N)
    (h₀ : g 0 = p.f)
    (hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × M => (g x.1).map x.2))
    (hinj : Function.Injective (g 1).map) (center : Ambient d) (S : ℝ) (hS : 0 < S)
    (hround : range (g 1).map = Metric.closedBall center S) :
    ∃! ρ, ρ ∈ states D hr (MainScales.constants_working_width_lt hr hscale)
      (MainScales.constants_reference_le_data hr hscale) p := by
  let s := RoundBall.point d center S hS
  obtain ⟨A, hA, _⟩ := SectionNine.BridgeFrame.diffeomorph_of_matching_sheets
    s.f (g 1) (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ)
    (fun _ => ⟨(), mem_univ _⟩) (fun _ => ⟨(), mem_univ _⟩)
    (fun _ => (RoundBall.physicalMap_injective d center S hS).injOn) (fun _ => hinj.injOn)
    (fun _ _ => by simp only [inter_self, image_univ]; exact
      (RoundBall.physicalMap_range d center S hS).trans hround.symm)
  let e := BoundaryCoordinates.reparametrize s p A
  let k (t : unitInterval) : ℝ := 1 - t.val + t.val * (R/S)
  have hk (t : unitInterval) : 0 < k t := by
    dsimp [k]
    have hratio := div_pos p.positive hS
    rcases eq_or_lt_of_le t.property.1 with ht | ht
    · simp [← ht]
    · linarith [t.property.2, mul_pos ht hratio]
  let G (t : unitInterval) := (e.immersedRegion (g t)).similarity 0 (k t) (hk t)
    (LinearIsometryEquiv.refl ℝ _)
  have H₁ (x : RoundBall.Source d) : (g 1).map (e.source x) = center + S • x.val := hA x
  have Hsmooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : unitInterval × RoundBall.Source d => (G x.1).map x.2) := by
    have hc : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) 𝓘(ℝ, ℝ) ∞
        (fun x : unitInterval × RoundBall.Source d => x.1.val) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have hbase := hsmooth.comp (contMDiff_fst.prodMk (e.source.contMDiff.comp contMDiff_snd))
    have hpoly :=
      (((contMDiff_const.sub hc).add (hc.mul contMDiff_const)).smul hbase :
        ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞
          (fun x : unitInterval × RoundBall.Source d => k x.1 • (g x.1).map (e.source x.2)))
    apply hpoly.congr
    intro x
    change 0 + k x.1 • (g x.1).map (e.source x.2) = k x.1 • (g x.1).map (e.source x.2)
    exact zero_add _
  have H₀ : G 0 = (e.point p).f := by
    apply immersion_ext
    · rfl
    intro x
    change 0 + k 0 • (g 0).map (e.source x) = p.f.map (e.source x)
    simp [k, h₀]
  have Hend : G 1 = (RoundBall.point d ((R/S) • center) R p.positive).f := by
    apply immersion_ext
    · rfl
    intro x
    change 0 + k 1 • (g 1).map (e.source x) = (R/S) • center + R • x.val
    simp [k, H₁, smul_add, smul_smul, ne_of_gt hS]
  obtain ⟨ρ, hρ, onlyρ⟩ := ImmersedBallUniqueness.existsUnique_of_regularHomotopy
    D hr hmicro hsmall hscale hD (e.point p) ((R/S) • center) G (fun _ => rfl) Hsmooth H₀ Hend
  let E := reparametrizedFiber e p D (a := 8*r) (by positivity)
    (MainScales.constants_working_width_lt hr hscale) hr
    (MainScales.constants_reference_le_data hr hscale) (by linarith)
  refine ⟨_, E.forward_mem _ hρ, fun τ hτ => ?_⟩
  rw [← E.forward_backward τ hτ, onlyρ _ (E.backward_mem _ hτ)]

end ExtendibilityPaper.SectionSeven.ArbitraryBall
