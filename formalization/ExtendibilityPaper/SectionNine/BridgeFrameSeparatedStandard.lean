import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryClearance
import ExtendibilityPaper.SectionNine.BridgeFrameRegularStandard

/-! Standardness up to ordinary regular homotopy through standard marked
annuli. The original endpoints need only be regularly deformable to
realizations of one common rounded construction profile. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'}

variable [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {profile : MaterialTubeProfile}

/-- A regular standardness presentation whose two smooth filled ends remain
disjoint. No disk parametrizations or quantitative gap are prescribed. -/
structure SeparatedPresentation {a b : MarkedAnnularEnd f} (L : RegularBridgePresentation a b profile V) : Prop where
  terminal : Disjoint L.near.outer.image L.far.outer.image
  marked : ∀ t, ∃ U W : MarkedAnnularEnd (L.region t), U.mark=a.mark ∧ W.mark=b.mark ∧ Disjoint U.outer.image W.outer.image

private theorem material_outer_point (a : MarkedAnnularEnd f) (u : RoundBall.Boundary d) :
    f.map (a.mark (u,1))∈a.outer.image := a.physical _ ▸ a.contained (mem_range_self (u,1))

theorem separated_standard_bridge_deformation [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : RegularBridgePresentation a b profile V) (Z : RegularBridgePresentation c e profile V)
    (Ldis : SeparatedPresentation L) (Zdis : SeparatedPresentation Z) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨ε,hε,gap⟩ := smooth_disk_gap L.near.outer L.far.outer Ldis.terminal
  obtain ⟨η,hη,gap'⟩ := smooth_disk_gap Z.near.outer Z.far.outer Zdis.terminal
  obtain ⟨K⟩ := compare_constructed_bridges hd L.near L.far Z.near Z.far L.chart Z.chart (lt_min hε hη)
    (fun x hx y hy => (min_le_left ..).trans (gap x hx y hy)) (fun x hx y hy => (min_le_right ..).trans (gap' x hx y hy))
  obtain ⟨T,hT⟩ := K.connect
  obtain ⟨C,D,hC,hD,hC₁,hD₁⟩ := K.annular_coordinates L.near L.far Z.near Z.far
  have hmark (x : M) : K.alignment x∈c.source ↔ x∈a.source := by
    simpa only [MarkedAnnularEnd.source,L.near_mark,Z.near_mark] using K.near_mark x
  have hmark' (x : M) : K.alignment x∈e.source ↔ x∈b.source := by
    simpa only [MarkedAnnularEnd.source,L.far_mark,Z.far_mark] using K.far_mark x
  refine ⟨K.alignment,hmark,hmark',fun p q hp hq => ?_⟩
  let left (t : ℝ) := L.region (unitClock t)
  let right (t : ℝ) := materialPullback f.boundary K.alignment (Z.region (unitClock (1-t)))
  have hl : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (left z.1).map z.2) :=
    L.smooth.comp ((smooth_unitClock.comp contMDiff_fst).prodMk contMDiff_snd)
  have hr : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (right z.1).map z.2) :=
    Z.smooth.comp ((smooth_unitClock.comp ((contMDiff_const (c:=(1:ℝ))).sub contMDiff_fst)).prodMk
      (K.alignment.contMDiff.comp contMDiff_snd))
  obtain ⟨G,hG,hG₀,hG₁,hGm⟩ := join_material_paths left T.region hl T.smooth (fun x => by simpa [left] using (T.start x).symm)
  obtain ⟨P,hP,hP₀,hP₁,hPm⟩ := join_material_paths G right hG hr (fun x => by
    rw [hG₁]; simpa [right,materialPullback] using hT x)
  have beginMap (x : M) : (P 0).map x=f.map x := by rw [hP₀,hG₀]; simpa [left] using L.start x
  have finishMap (x : M) : (P 1).map x=f'.map (K.alignment x) := by rw [hP₁]; simpa [right,materialPullback] using Z.start (K.alignment x)
  have allMarks (t : unitInterval) : ∃ Y U : MarkedAnnularEnd (P t.val), Y.mark=a.mark ∧ U.mark=b.mark ∧
      Disjoint Y.outer.image U.outer.image := by
    obtain ⟨s,hs,a1|a2⟩ := hPm t.val
    · rw [a1]
      obtain ⟨u,hu,l1|l2⟩ := hGm s
      · rw [l1]; exact Ldis.marked _
      · rw [l2]
        refine ⟨carryMarkedEnd L.near (T.first u) (T.at_first u),
          carryMarkedEnd L.far (T.last u) (T.at_last u),L.near_mark,L.far_mark,?_⟩
        change Disjoint (L.near.outer.postcompose (T.first u)).image (L.far.outer.postcompose (T.last u)).image
        rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.postcompose_image]
        exact disjoint_left.mpr (fun y hy hy' => (not_le_of_gt (lt_min hε hη)) (by simpa using T.gap u hu y hy y hy'))
    · rw [a2]
      obtain ⟨Y,U,hY,hU,hdis⟩ := Zdis.marked (unitClock (1-s))
      exact ⟨pullbackMarkedEnd f.boundary K.alignment C hC₁ Y a.mark (fun z => by
          simpa only [L.near_mark,Z.near_mark,hY] using hC z),
        pullbackMarkedEnd f.boundary K.alignment D hD₁ U b.mark (fun z => by
          simpa only [L.far_mark,Z.far_mark,hU] using hD z),rfl,rfl,hdis⟩
  choose Y U hY hU hdis using allMarks
  have hp' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1.val).map z.2) :=
    hP.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  apply fixed_scale_with_marked_boundaries p q (fun t => P t.val) hp' (fun x => (beginMap x).trans (hp x))
    (fun x => (finishMap x).trans (hq x)) a.mark b.mark Y U hY hU hδ hdis
  · intro u v
    change δ≤dist ((P 0).map (a.mark (u,1))) ((P 0).map (b.mark (v,1)))
    rw [beginMap,beginMap]; exact hsep _ (material_outer_point a u) _ (material_outer_point b v)
  · intro u v
    have near (x : RoundBall.Boundary d) : K.alignment (a.mark (x,1))=c.mark ((C (x,1)).1,1) := by
      have hh := hC (x,1)
      rw [L.near_mark,Z.near_mark] at hh
      exact hh.trans (congrArg c.mark (Prod.ext rfl ((hC₁ (x,1)).2 rfl)))
    have far (x : RoundBall.Boundary d) : K.alignment (b.mark (x,1))=e.mark ((D (x,1)).1,1) := by
      have hh := hD (x,1)
      rw [L.far_mark,Z.far_mark] at hh
      exact hh.trans (congrArg e.mark (Prod.ext rfl ((hD₁ (x,1)).2 rfl)))
    change δ≤dist ((P 1).map (a.mark (u,1))) ((P 1).map (b.mark (v,1)))
    rw [finishMap,finishMap,near,far]
    exact hsep' _ (material_outer_point c _) _ (material_outer_point e _)

end ExtendibilityPaper.SectionNine.BridgeFrame
