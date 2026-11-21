import ExtendibilityPaper.SectionNine.BridgeFrameNarrowedChart
import ExtendibilityPaper.SectionNine.BridgeFrameSeparatedStandard

/-! Endpoint clearance for regularly standard bridges. Only the common
construction's radial disks and interior core coordinates are used from
the presentation. Its original regular homotopy can have overlapping
outer fillings at intermediate times. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] {N N' : Type*} [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M'] [T2Space M'] [IsManifold (𝓡∂ d) ∞ M']

/-- All disks of a radial profile contain every smaller concentric disk. -/
def MaterialTubeProfile.filledSections (P : MaterialTubeProfile) : Prop :=
  ∀ U∈({P.crossSection,P.nearFace,P.farFace}:Set (Set (ℝ × ℝ))), ∀ s r k : ℝ,
    (s,r)∈U → k∈Icc (0:ℝ) 1 → (s,k*r)∈U

theorem MaterialBridgeChart.compressionStable {a b : MarkedAnnularEnd f} (B : MaterialBridgeChart a b profile V)
    (hr : profile.filledSections) : CompressionStable B := by
  have star (U : Set (ℝ × ℝ)) (hu : U∈({profile.crossSection,profile.nearFace,profile.farFace}:Set (Set (ℝ × ℝ))))
      (k : ℝ) (hk : k∈Icc (0:ℝ) 1) : MapsTo (compress (V:=V) k) (radialMaterialSet U) (radialMaterialSet U) := by
    intro z hz
    change (z.1,‖k • z.2‖)∈U
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hk.1]
    exact hr U hu _ _ _ hz hk
  constructor
  · intro k hk; rw [B.tube_shape]; exact star _ (by simp) k hk
  · intro k hk; rw [B.near_shape]; exact star _ (by simp) k hk
  · intro k hk; rw [B.far_shape]; exact star _ (by simp) k hk

/-- Replace an unrestricted standardness presentation by one fixing both
original filled ends individually. -/
theorem RegularBridgePresentation.fix_fills {a b : MarkedAnnularEnd f} (L : RegularBridgePresentation a b profile V)
    (C : InteriorCoreChart L.chart) (radial : profile.filledSections) (hd : Disjoint a.outer.image b.outer.image) :
    ∃ P : RegularBridgePresentation a b profile V, SeparatedPresentation P := by
  obtain ⟨Q,hs,hstart,marks,A,D,am,dm,af,df,⟨B⟩⟩ := material_chart_by_source_narrowing C
    (L.chart.compressionStable radial) a b L.near_mark L.far_mark
  let P : RegularBridgePresentation a b profile V := ⟨fun t => Q t.val,
    hs.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd),hstart,
    fun t => by obtain ⟨E,F,em,fm,_,_⟩ := marks t.val; exact ⟨E,F,em,fm⟩,A,D,am,dm,B⟩
  refine ⟨P,⟨?_,?_⟩⟩
  · change Disjoint A.outer.image D.outer.image; rwa [af,df]
  · intro t; obtain ⟨E,F,em,fm,ef,ff⟩ := marks t.val
    exact ⟨E,F,em,fm,ef ▸ ff ▸ hd⟩

theorem intrinsically_standard_bridge_deformation [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : RegularBridgePresentation a b profile V) (Z : RegularBridgePresentation c e profile V)
    (radial : profile.filledSections) (lc : InteriorCoreChart L.chart) (zc : InteriorCoreChart Z.chart)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨P,hP⟩ := L.fix_fills lc radial (disjoint_left.mpr (fun x hx hy => (not_le_of_gt hδ) (by simpa using hsep x hx x hy)))
  obtain ⟨Q,hQ⟩ := Z.fix_fills zc radial (disjoint_left.mpr (fun x hx hy => (not_le_of_gt hδ) (by simpa using hsep' x hx x hy)))
  exact separated_standard_bridge_deformation hd a b c e P Q hP hQ hδ hsep hsep'

end ExtendibilityPaper.SectionNine.BridgeFrame
