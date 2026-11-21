import ExtendibilityPaper.SectionNine.BridgeFrameSolidProfile
import ExtendibilityPaper.SectionNine.BridgeFrameRecoverCore

/-! The marked bridge deformation for a common solid construction profile.
All geometric hypotheses beyond the endpoint clearance refer to the
original standardness presentations and to the single model profile. -/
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

/-- An immersion of the fixed marked material model admits a standardness
presentation that fixes both supplied physical filled ends individually.
It suffices to give a single constructed realization on its material source. -/
theorem presentation_from_solid_model {g : ImmersedRegion d M N} {A D : MarkedAnnularEnd g}
    (a b : MarkedAnnularEnd f) (B : MaterialBridgeChart A D profile V) (P : SolidProfile profile V)
    (na : A.mark=a.mark) (nb : D.mark=b.mark) :
    ∃ L : RegularBridgePresentation a b profile V, L.near.outer=a.outer ∧ L.far.outer=b.outer ∧
      ∀ t, ∃ U W : MarkedAnnularEnd (L.region t), U.mark=a.mark ∧ W.mark=b.mark ∧ U.outer=a.outer ∧ W.outer=b.outer := by
  obtain ⟨H,neck⟩ := restrict_neck_to_body B P
  obtain ⟨r,hr,body,near,far⟩ := P.core
  obtain ⟨C⟩ := recover_interior_core H neck hr body near far
  obtain ⟨Q,hs,hstart,marks,U,W,um,wm,uf,wf,⟨Z⟩⟩ := material_chart_by_source_narrowing C
    (H.compressionStable P.radial) a b na nb
  let L : RegularBridgePresentation a b profile V := ⟨fun t => Q t.val,
    hs.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd),hstart,
    fun t => by obtain ⟨X,Y,xm,ym,_,_⟩ := marks t.val; exact ⟨X,Y,xm,ym⟩,U,W,um,wm,Z⟩
  exact ⟨L,uf,wf,fun t => marks t.val⟩

theorem RegularBridgePresentation.solid_core {a b : MarkedAnnularEnd f} (L : RegularBridgePresentation a b profile V)
    (P : SolidProfile profile V) : ∃ Z : RegularBridgePresentation a b profile V, Nonempty (InteriorCoreChart Z.chart) := by
  obtain ⟨D,neck⟩ := restrict_neck_to_body L.chart P
  obtain ⟨r,hr,body,near,far⟩ := P.core
  exact ⟨{ L with chart := D },recover_interior_core D neck hr body near far⟩

/-- Lemma 9.4 for arbitrary standardness witnesses with a common solid,
rounded attachment model. The standardness homotopies of the endpoints
can cross their marked filled ends at arbitrary intermediate times. -/
theorem standard_solid_bridge_deformation [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : RegularBridgePresentation a b profile V) (Z : RegularBridgePresentation c e profile V)
    (P : SolidProfile profile V) {δ : ℝ} (hδ : 0≤δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  rcases eq_or_lt_of_le hδ with rz|rp
  · subst δ
    obtain ⟨A,ha,hb,move⟩ := regularly_standard_bridge_deformation hd a b c e L Z
    refine ⟨A,ha,hb,fun p q hp hq => ?_⟩
    obtain ⟨Γ,marks⟩ := move p q hp hq
    exact ⟨Γ,fun t => by obtain ⟨U,W,hu,hw⟩ := marks t; exact ⟨U,W,hu,hw,fun _ _ _ _ => dist_nonneg⟩⟩
  · obtain ⟨J,⟨jc⟩⟩ := L.solid_core P
    obtain ⟨K,⟨kc⟩⟩ := Z.solid_core P
    exact intrinsically_standard_bridge_deformation hd a b c e J K P.radial jc kc rp hsep hsep'

end ExtendibilityPaper.SectionNine.BridgeFrame
