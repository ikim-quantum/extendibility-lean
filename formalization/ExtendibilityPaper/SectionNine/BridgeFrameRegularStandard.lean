import ExtendibilityPaper.SectionNine.BridgeFrameUntrackedMarks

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

structure RegularBridgePresentation (a b : MarkedAnnularEnd f) (profile : MaterialTubeProfile)
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V] where
  region : unitInterval → ImmersedRegion d M N
  smooth : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (region z.1).map z.2)
  start : ∀ x, (region 0).map x=f.map x
  marked : ∀ t, ∃ A B : MarkedAnnularEnd (region t), A.mark=a.mark ∧ B.mark=b.mark
  near : MarkedAnnularEnd (region 1)
  far : MarkedAnnularEnd (region 1)
  near_mark : near.mark=a.mark
  far_mark : far.mark=b.mark
  chart : MaterialBridgeChart near far profile V

def unitClock (t : ℝ) : unitInterval := ⟨Real.smoothTransition t,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem smooth_unitClock : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 1) ∞ unitClock := contMDiff_iff_comp_subtypeVal_Icc.mpr
  ⟨Real.smoothTransition.continuous.subtype_mk _,Real.smoothTransition.contDiff.contMDiff⟩
@[simp] theorem unitClock_zero : unitClock 0=0 := Subtype.ext (by simp [unitClock])
@[simp] theorem unitClock_one : unitClock 1=1 := Subtype.ext (by simp [unitClock])

variable [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  {profile : MaterialTubeProfile}

/-- Two regularly standard marked bridges may begin with arbitrarily
overlapping filled ends. The given paths to the construction model are
ordinary families of immersions; no ambient cap transports or varying
filled-disk parametrizations are required of those paths. -/
theorem regularly_standard_bridge_deformation [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd f')
    (L : RegularBridgePresentation a b profile V) (Z : RegularBridgePresentation c e profile V) :
    ∃ A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, A x∈c.source ↔ x∈a.source) ∧
      (∀ x, A x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, f'.map (A x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark := by
  obtain ⟨K⟩ := compare_material_bridges hd L.near L.far Z.near Z.far L.chart Z.chart (δ:=0) le_rfl
    (fun _ _ _ _ => dist_nonneg) (fun _ _ _ _ => dist_nonneg)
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
  apply fixed_scale_without_disk_tracks p q P hP (fun x => by rw [hP₀,hG₀]; simpa [left] using (L.start x).trans (hp x))
    (fun x => by rw [hP₁]; simpa [right,materialPullback] using (Z.start (K.alignment x)).trans (hq x))
  intro t ht
  obtain ⟨s,hs,a1|a2⟩ := hPm t
  · rw [a1]
    obtain ⟨u,hu,l1|l2⟩ := hGm s
    · rw [l1]; exact L.marked _
    · rw [l2]; exact ⟨carryMarkedEnd L.near (T.first u) (T.at_first u),
        carryMarkedEnd L.far (T.last u) (T.at_last u),L.near_mark,L.far_mark⟩
  · rw [a2]
    obtain ⟨Y,U,hY,hU⟩ := Z.marked (unitClock (1-s))
    exact ⟨pullbackMarkedEnd f.boundary K.alignment C hC₁ Y a.mark (fun z => by
        simpa only [L.near_mark,Z.near_mark,hY] using hC z),
      pullbackMarkedEnd f.boundary K.alignment D hD₁ U b.mark (fun z => by
        simpa only [L.far_mark,Z.far_mark,hU] using hD z),rfl,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
