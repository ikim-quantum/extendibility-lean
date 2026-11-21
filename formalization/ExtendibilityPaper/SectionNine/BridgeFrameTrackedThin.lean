import ExtendibilityPaper.SectionNine.BridgeFrameTrackedPair
import ExtendibilityPaper.SectionNine.BridgeFrameMatchedComparison

/-! Comparison of full material bridges after aligning their occupied caps
and affine attachment germs. The interior curve, framing, and source
manifold may differ. The actual filling tracks retain the specified gap. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]


/-- The explicit ambient cap tracks produced by straightening give a
jointly smooth parametrization of both filled disks. -/
private def asTracked {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    {g : ℝ × V → Ambient d} {P : AffinePorts g} {k T δ : ℝ} {F D : Set (Ambient d)} {v : V}
    (m : StraightenedHandle f C P k F D δ) (S : HandlePieces f C)
    (J : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (hJ : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => J z.1 z.2))
    (hz : ∀ x, J 0 x=x)
    (hL : ∀ t x, m.left t x=x+(leadClock (Real.smoothTransition t)*T) • P.first (0,v))
    (hR : ∀ t x, m.right t x=J (frameClock (Real.smoothTransition t)) x) :
    TrackedMaterialPath f S.left S.right F D δ where
  region := m.path
  first := m.left
  last := m.right
  boundary := m.boundary
  smooth := m.smooth
  first_smooth := by
    simp_rw [hL]
    exact contDiff_snd.add ((((smooth_leadClock.comp Real.smoothTransition.contDiff).comp
      contDiff_fst).mul contDiff_const).smul contDiff_const)
  last_smooth := by
    simp_rw [hR]
    exact hJ.comp (((smooth_frameClock.comp Real.smoothTransition.contDiff).comp contDiff_fst).prodMk contDiff_snd)
  start := m.start
  first_start := fun x => by simp [hL]
  last_start := fun x => by simp [hR,hz]
  at_first := fun t x hx => m.left_track t x (S.in_left hx)
  at_last := fun t x hx => m.right_track t x (S.in_right hx)
  gap := fun t _ => m.clearance t

variable [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M']
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- For matched physical annuli and germs, arbitrary immersed tube cores
and full frames give tame-connected material regions, up to a derived
source diffeomorphism. The uniform width depends only on the tube maps. -/
theorem match_thin_tracked_handles {g g' : ℝ × V → Ambient d}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hrg : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hrg' : ∀ s∈Icc (0:ℝ) 1, (materialFrame g' s).IsInvertible)
    (P : AffinePorts g) (P' : AffinePorts g')
    (hp : g (0,0)=g' (0,0)) (hz : g (1,0)=g' (1,0))
    (ha : P.first=P'.first) (he : P.last=P'.last) (hw : P.width=P'.width) :
    ∃ r>0, ∀ (f : ImmersedRegion d M N) (f' : ImmersedRegion d M' N')
      (C : HandleCharts (d:=d) M V) (C' : HandleCharts (d:=d) M' V)
      (S : HandlePieces f C) (S' : HandlePieces f' C') (k : ℝ) (_ : 0<k),
      ThinHandleCharts f C P k r → ThinHandleCharts f' C' P' k r →
      f.map '' S.left=f'.map '' S'.left → f.map '' S.right=f'.map '' S'.right →
      C.chart '' S.tube=C'.chart '' S'.tube →
      C.chart '' (S.left∩S.tube)=C'.chart '' (S'.left∩S'.tube) →
      C.chart '' (S.right∩S.tube)=C'.chart '' (S'.right∩S'.tube) →
      ∀ (q c : Ambient d) (R D δ : ℝ), 0<R → 0<D → 0≤δ → Disjoint (ball q R) (ball c D) →
      (∀ x∈closedBall q R, ∀ y∈closedBall c D, δ≤dist x y) →
      Nonempty (MatchedPathPair f f' S.left S.right S'.left S'.right
        (closedBall q R) (closedBall c D) (closedBall q R) (closedBall c D) δ) := by
  obtain ⟨r,hr,hsmall,hreg⟩ := regular_neckMotion P hg (fun s hs => (hrg s hs).injective)
  obtain ⟨u,hu,husmall,hureg⟩ := regular_neckMotion P' hg' (fun s hs => (hrg' s hs).injective)
  refine ⟨min r u,lt_min hr hu,?_⟩
  intro f f' C C' S S' k hk H H' hL hR hT hLT hRT q c R D δ hr₁ hr₂ hd hdis hsep
  obtain ⟨v,T,J,K,hJ,hK,h₀,h₁,_,hj,hk',hclear⟩ :=
    common_tube_endpoint hg hg' hrg hrg' P P' hp hz ha he hw q c hr₁ hr₂ hd hdis hsep
  obtain ⟨m,hmv,hml,hmlc,hmrc⟩ := carry_matched_tube_tracked hg P f C k hk v T (min r u)
    ((min_le_left r u).trans_lt hsmall) H.material H.width H.left_collar H.right_collar
    (fun t s hs y hy => hreg v T t s hs y (hy.trans (min_le_left ..))) _ _ δ J hJ
    (fun x => (h₀ x).1) hj (fun t x hx y hy => (hclear t x hx y hy).1)
  obtain ⟨m',hmv',hml',hmlc',hmrc'⟩ := carry_matched_tube_tracked hg' P' f' C' k hk v T (min r u)
    ((min_le_right r u).trans_lt husmall) H'.material H'.width H'.left_collar H'.right_collar
    (fun t s hs y hy => hureg v T t s hs y (hy.trans (min_le_right ..))) _ _ δ K hK
    (fun x => (h₀ x).2) hk' (fun t x hx y hy => (hclear t x hx y hy).2)
  have tube : terminalTube P k m.vector m.length=terminalTube P' k m'.vector m'.length := by
    funext z
    simp only [terminalTube,hmv,hml,hmv',hml',ha,hw]
    exact congrArg (fun p : Ambient d => p+P'.first (compress k z)+
      (weight (P'.width/3) (2*P'.width/3) z.1*T) • P'.first (0,v)) hp
  have left_eq (x : Ambient d) : m.left 1 x=m'.left 1 x := by simp [hmlc,hmlc',ha]
  have right_eq (x : Ambient d) : m.right 1 x=m'.right 1 x := by simpa [hmrc,hmrc'] using h₁ x
  have inc := matched_terminal_incidence m m' S S' hL hR hT hLT hRT left_eq right_eq tube
  obtain ⟨A,hm,hmarks⟩ := diffeomorph_of_matching_sheets (m.path 1) (m'.path 1) S.piece S'.piece
    S.closed_piece S'.closed_piece S.covers S'.covers (terminal_piece_embedded m S hk.ne')
    (terminal_piece_embedded m' S' hk.ne') inc
  exact ⟨⟨asTracked m S J hJ (fun x => (h₀ x).1) hmlc hmrc,
    asTracked m' S' K hK (fun x => (h₀ x).2) hmlc' hmrc',A,fun x => (hm x).symm,
    hmarks 0,hmarks 1,EqOn.image_eq (fun x _ => left_eq x),EqOn.image_eq (fun x _ => right_eq x)⟩⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
