import ExtendibilityPaper.SectionNine.BridgeFrameMatchedSheets
import ExtendibilityPaper.SectionNine.BridgeFrameCommonTube
import ExtendibilityPaper.SectionNine.BridgeFrameTameComparison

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

/-- Bounds on the overlapping material charts of a thin physical tube. -/
structure ThinHandleCharts (f : ImmersedRegion d M N) (C : HandleCharts (d:=d) M V)
    {g : ℝ × V → Ambient d} (P : AffinePorts g) (k r : ℝ) : Prop where
  material : ∀ x∈C.neck, f.map x=g (compress k (C.chart x))
  width : ∀ x∈C.neck, (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖k • (C.chart x).2‖≤r
  left_collar : ∀ x∈C.left∩C.neck, (C.chart x).1≤P.width/3
  right_collar : ∀ x∈C.right∩C.neck, 1-P.width≤(C.chart x).1

/-- A prescribed separation of the two fillings is witnessed by actual
ambient transports of the two original occupied cap sheets. -/
def SeparatedCapSlice {X : Type*} (p : X → Ambient d) (L D : Set X)
    (A B F G : Set (Ambient d)) (δ : ℝ) : Prop :=
  ∃ H J : Ambient d ≃ₘ[ℝ] Ambient d, p '' L=H '' A ∧ p '' D=J '' B ∧
    ∀ x∈H '' F, ∀ y∈J '' G, δ≤dist x y

private theorem separated_slice {f : ImmersedRegion d M N} {C : HandleCharts (d:=d) M V}
    {g : ℝ × V → Ambient d} {P : AffinePorts g} {k δ : ℝ} {F D : Set (Ambient d)}
    (m : StraightenedHandle f C P k F D δ) (S : HandlePieces f C) (s : ℝ) :
    SeparatedCapSlice (m.path s).map S.left S.right (f.map '' S.left) (f.map '' S.right) F D δ := by
  refine ⟨m.left s,m.right s,?_,?_,m.clearance s⟩
  · rw [←image_comp]; exact EqOn.image_eq (fun x hx => m.left_track _ _ (S.in_left hx))
  · rw [←image_comp]; exact EqOn.image_eq (fun x hx => m.right_track _ _ (S.in_right hx))

variable [CompactSpace M] [CompactSpace M'] [T2Space M] [T2Space M']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- For matched physical annuli and germs, arbitrary immersed tube cores
and full frames give tame-connected material regions, up to a derived
source diffeomorphism. The uniform width depends only on the tube maps. -/
theorem tame_compare_matched_handles {g g' : ℝ × V → Ambient d}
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
      ∀ {n : f.UnitNormal} {ρ : ℝ}, f.InnerNormalCollar n ρ → 0<ρ →
      ∃ (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) (ε : ℝ) (_ : 0<ε)
        (h : I → TameParameterSpace.Point f.boundary ε),
        Continuous h ∧ (∀ i x, A x∈S'.piece i ↔ x∈S.piece i) ∧
        (∀ x, (h 0).f.map x=f.map x) ∧ (∀ x, (h 1).f.map x=f'.map (A x)) ∧
        ∀ t, SeparatedCapSlice (h t).f.map S.left S.right (f.map '' S.left) (f.map '' S.right)
          (closedBall q R) (closedBall c D) δ := by
  obtain ⟨r,hr,hsmall,hreg⟩ := regular_neckMotion P hg (fun s hs => (hrg s hs).injective)
  obtain ⟨u,hu,husmall,hureg⟩ := regular_neckMotion P' hg' (fun s hs => (hrg' s hs).injective)
  refine ⟨min r u,lt_min hr hu,?_⟩
  intro f f' C C' S S' k hk H H' hL hR hT hLT hRT q c R D δ hr₁ hr₂ hd hdis hsep n ρ collar hρ
  obtain ⟨v,T,J,K,hJ,hK,h₀,h₁,_,hj,hk',hclear⟩ :=
    common_tube_endpoint hg hg' hrg hrg' P P' hp hz ha he hw q c hr₁ hr₂ hd hdis hsep
  obtain ⟨m,hmv,hml,hmlc,hmrc⟩ := carry_matched_tube hg P f C k hk v T (min r u)
    ((min_le_left r u).trans_lt hsmall) H.material H.width H.left_collar H.right_collar
    (fun t s hs y hy => hreg v T t s hs y (hy.trans (min_le_left ..))) _ _ δ J hJ
    (fun x => (h₀ x).1) hj (fun t x hx y hy => (hclear t x hx y hy).1)
  obtain ⟨m',hmv',hml',hmlc',hmrc'⟩ := carry_matched_tube hg' P' f' C' k hk v T (min r u)
    ((min_le_right r u).trans_lt husmall) H'.material H'.width H'.left_collar H'.right_collar
    (fun t s hs y hy => hureg v T t s hs y (hy.trans (min_le_right ..))) _ _ δ K hK
    (fun x => (h₀ x).2) hk' (fun t x hx y hy => (hclear t x hx y hy).2)
  have tube : terminalTube P k m.vector m.length=terminalTube P' k m'.vector m'.length := by
    funext z
    simp only [terminalTube,hmv,hml,hmv',hml',ha,hw]
    exact congrArg (fun p : Ambient d => p+P'.first (compress k z)+
      (weight (P'.width/3) (2*P'.width/3) z.1*T) • P'.first (0,v)) hp
  have inc := matched_terminal_incidence m m' S S' hL hR hT hLT hRT
    (fun x => by rw [hmlc,hmlc',ha]) (fun x => by rw [hmrc,hmrc',h₁]) tube
  obtain ⟨A,ε,hε,h,hcont,hA,h₀',h₁',hst⟩ := tame_join_at_sheets f f' m.path m'.path
    m.smooth m'.smooth m.boundary m.start m'.start S.piece S'.piece S.closed_piece S'.closed_piece
    S.covers S'.covers (terminal_piece_embedded m S hk.ne') (terminal_piece_embedded m' S' hk.ne') inc collar hρ
  refine ⟨A,ε,hε,h,hcont,hA,h₀',h₁',?_⟩
  have hm (i : Fin 3) : A '' S.piece i=S'.piece i := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩; exact (hA i x).2 hx
    · intro hy
      obtain ⟨x,rfl⟩ := A.surjective y
      exact ⟨x,(hA i x).1 hy,rfl⟩
  intro t
  obtain ⟨s,_,hstage|hstage⟩ := hst t
  · rw [funext hstage]; exact separated_slice m S s
  · have eql : A '' S.left=S'.left := hm 0
    have eqr : A '' S.right=S'.right := hm 1
    obtain ⟨L,Z,hℓ,hz',hgap⟩ := separated_slice m' S' s
    refine ⟨L,Z,?_,?_,hgap⟩
    · rw [show (h t).f.map '' S.left=((m'.path s).map ∘ A) '' S.left from
        EqOn.image_eq (fun x _ => hstage x),image_comp,eql,hℓ,hL]
    · rw [show (h t).f.map '' S.right=((m'.path s).map ∘ A) '' S.right from
        EqOn.image_eq (fun x _ => hstage x),image_comp,eqr,hz',hR]

end ExtendibilityPaper.SectionNine.BridgeFrame
