import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryClearance
import ExtendibilityPaper.Geometry.SmoothDiskSimilarity
import ExtendibilityPaper.Geometry.ImmersedSimilarityCollar

/-! Tame deformation tracking only the two outer faces. The raw interior
annulus markings may change. The filled disks need continuous boundary
images and geometric control at a single positive intermediate scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f : ImmersedRegion d M N}

private theorem outerFace_frontier (a : MarkedAnnularEnd f) :
    range (fun n => f.map (a.mark (n,1)))=frontier a.outer.image := by
  simp_rw [a.physical]
  rw [←a.outer_face,a.outer.boundaryMap_range_eq_frontier]

/-- The slice has the original material maps and original filled disks,
both carried by the same dilation as the full immersion. -/
def TracksOuterEnds {g : ImmersedRegion d M N} (a b : MarkedAnnularEnd f)
    (u v : MarkedAnnularEnd g) (k : ℝ) : Prop :=
  (∀ x, g.map x=k • f.map x) ∧ u.mark=a.mark ∧ v.mark=b.mark ∧
    (∀ x, u.outer.map x=k • a.outer.map x) ∧ (∀ x, v.outer.map x=k • b.outer.map x)

/-- The two published geometric conventions on an embedded outer filling. -/
inductive OuterControl where
  | inwardCollar
  | twoSidedTube

def OuterControl.holds (c : OuterControl) (F : SmoothDiskEmbedding d) (s : ℝ) : Prop :=
  match c with
  | .inwardCollar => F.toImmersedRegion.IsTame s
  | .twoSidedTube => F.IsTameBoundary s

theorem OuterControl.scaled (c : OuterControl) (F : SmoothDiskEmbedding d) {s k Q : ℝ}
    (h : c.holds F s) (hk : 1≤k) (hQ : 0<Q) (hQs : Q≤k*s) :
    c.holds (F.similarity 0 k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)) Q := by
  cases c with
  | twoSidedTube => exact (SmoothDiskEmbedding.IsTameBoundary.similarity F 0 k (zero_lt_one.trans_le hk)
      (LinearIsometryEquiv.refl ℝ _) h).mono hQ hQs
  | inwardCollar =>
    obtain ⟨_,n,hc,⟨u⟩⟩ := ImmersedRegion.IsTame.similarity (show F.toImmersedRegion.IsTame s from h) 0 k
      (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)
    exact ⟨hQ,n,hc.mono hQs,⟨u.restrictScale hQs⟩⟩

variable [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  {bd : SmoothBoundary d M N} {R δ ρ : ℝ}

/-- Quantitative transfer for a geometric condition on the two outer disks.
Only their outer sphere positions must vary continuously. -/
theorem fixed_scale_with_outer_faces (p q : TameParameterSpace.Point bd R)
    (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (a b : ∀ t, MarkedAnnularEnd (G t))
    (ha : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((a z.1).mark (z.2,1))))
    (hb : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((b z.1).mark (z.2,1))))
    (P : SmoothDiskEmbedding d → ℝ → Prop)
    (scale : ∀ F {s k Q}, P F s → (hk : 1≤k) → 0<Q → Q≤k*s →
      P (F.similarity 0 k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)) Q)
    (hρ : 0<ρ) (small : ∀ t, P (a t).outer ρ ∧ P (b t).outer ρ)
    (edge : ∀ t, t=0 ∨ t=1 → P (a t).outer R ∧ P (b t).outer R)
    (hδ : 0≤δ) (dis : 0<δ → ∀ t, Disjoint (a t).outer.image (b t).outer.image)
    (left : ∀ x∈(a 0).outer.image, ∀ y∈(b 0).outer.image, δ≤dist x y)
    (right : ∀ x∈(a 1).outer.image, ∀ y∈(b 1).outer.image, δ≤dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1≤k ∧
      ∃ U W : MarkedAnnularEnd (Γ t).f, TracksOuterEnds (a s) (b s) U W k ∧
        P U.outer R ∧ P W.outer R ∧ ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨e,he,heR,γ₀,hγ⟩ := SectionSeven.RegularHomotopy.path_lift p q G hs h₀ h₁
  let ε := min e ρ
  have hε : 0<ε := lt_min he hρ
  have hεR : ε≤R := (min_le_left _ _).trans heR
  let γ : Path (p.restrictScale hε hεR) (q.restrictScale hε hεR) :=
    ((γ₀.map (TameParameterSpace.Point.continuous_restrictScale hε (min_le_left e ρ)))).cast
      (TameParameterSpace.Point.eq_of_map_eq _ _ (fun _ => rfl))
      (TameParameterSpace.Point.eq_of_map_eq _ _ (fun _ => rfl))
  let l := ContinuousMap.curry (⟨_,ha⟩ : C(unitInterval × RoundBall.Boundary d,Ambient d))
  let r := ContinuousMap.curry (⟨_,hb⟩ : C(unitInterval × RoundBall.Boundary d,Ambient d))
  let L : BridgeSeparation.Placed bd R (RoundBall.Boundary d) := (p,l 0,r 0)
  let D : BridgeSeparation.Placed bd R (RoundBall.Boundary d) := (q,l 1,r 1)
  let pair : Path (L.1.restrictScale hε hεR,L.2) (D.1.restrictScale hε hεR,D.2) :=
    ⟨⟨fun t => (γ t,l t,r t),γ.continuous.prodMk (l.continuous.prodMk r.continuous)⟩,
      Prod.ext γ.source rfl,Prod.ext γ.target rfl⟩
  have lim (t : unitInterval) : range (l t)=frontier (a t).outer.image := outerFace_frontier (a t)
  have rim (t : unitInterval) : range (r t)=frontier (b t).outer.image := outerFace_frontier (b t)
  have lm (t : unitInterval) (x : RoundBall.Boundary d) : l t x∈(a t).outer.image :=
    (a t).outer.isClosed_image.closure_eq ▸ frontier_subset_closure ((lim t) ▸ mem_range_self x)
  have rm (t : unitInterval) (x : RoundBall.Boundary d) : r t x∈(b t).outer.image :=
    (b t).outer.isClosed_image.closure_eq ▸ frontier_subset_closure ((rim t) ▸ mem_range_self x)
  letI : Nonempty (RoundBall.Boundary d) := ⟨RoundBall.boundaryBasepoint d⟩
  obtain ⟨Γ,hgap,htrack⟩ := BridgeSeparation.preserve_clearance_with_scale L D hε hεR pair
    (fun hd t x y eq => disjoint_left.mp (dis hd t) (lm t x) (eq ▸ rm t y))
    hδ (fun x y => left _ (lm _ x) _ (rm _ y)) (fun x y => right _ (lm _ x) _ (rm _ y))
  refine ⟨Γ.map continuous_fst,fun t => ?_⟩
  obtain ⟨s,k,hk,h,legs⟩ := htrack t
  let Φ := ambientSimilarity (0 : Ambient d) k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)
  have hΦ (x : Ambient d) : Φ x=k • x := zero_add _
  have hm (x : M) : (Γ t).1.f.map x=Φ ((G s).map x) :=
    (h.1 x).trans ((congrArg (k • ·) (hγ s x)).trans (hΦ _).symm)
  let U := BridgeSeparation.moveEnd (a s) Φ hm
  let W := BridgeSeparation.moveEnd (b s) Φ hm
  have Ueq : U.outer.image=Φ '' (a s).outer.image := SmoothDiskEmbedding.postcompose_image ..
  have Weq : W.outer.image=Φ '' (b s).outer.image := SmoothDiskEmbedding.postcompose_image ..
  have tame : P U.outer R ∧ P W.outer R := by
    rcases legs with h | h | h
    · exact ⟨scale _ (edge s (Or.inl h)).1 hk p.positive (le_mul_of_one_le_left p.positive.le hk),
        scale _ (edge s (Or.inl h)).2 hk p.positive (le_mul_of_one_le_left p.positive.le hk)⟩
    · exact ⟨scale _ (edge s (Or.inr h)).1 hk p.positive (le_mul_of_one_le_left p.positive.le hk),
        scale _ (edge s (Or.inr h)).2 hk p.positive (le_mul_of_one_le_left p.positive.le hk)⟩
    · have hh := h.trans (mul_le_mul_of_nonneg_left (min_le_right e ρ) (zero_le_one.trans hk))
      exact ⟨scale _ (small s).1 hk p.positive hh,scale _ (small s).2 hk p.positive hh⟩
  refine ⟨s,k,hk,U,W,⟨fun x => (hm x).trans (hΦ _),rfl,rfl,fun _ => hΦ _,fun _ => hΦ _⟩,tame.1,tame.2,?_⟩
  rcases eq_or_lt_of_le hδ with z|hd
  · subst δ; exact fun _ _ _ _ => dist_nonneg
  apply filled_clearance_of_frontiers U.outer.isClosed_image (by
    rw [Ueq,Weq]; apply disjoint_left.mpr; rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩; exact disjoint_left.mp (dis hd s) hx (Φ.injective eq ▸ hy))
  intro x hx y hy
  rw [Ueq] at hx
  change x∈frontier (Φ.toHomeomorph '' (a s).outer.image) at hx
  rw [←Φ.toHomeomorph.image_frontier,←lim] at hx
  rw [Weq] at hy
  change y∈frontier (Φ.toHomeomorph '' (b s).outer.image) at hy
  rw [←Φ.toHomeomorph.image_frontier,←rim] at hy
  obtain ⟨_,⟨u,rfl⟩,rfl⟩ := hx
  obtain ⟨_,⟨v,rfl⟩,rfl⟩ := hy
  have hp := hgap t u v
  rw [h.2.1,h.2.2] at hp
  change δ≤dist (Φ (l s u)) (Φ (r s v)); rw [hΦ,hΦ]; exact hp

/-- Apply the quantitative outer-face theorem with inward collars or full
embedded hypersurface tameness, according to the endpoint hypothesis. -/
theorem fixed_scale_with_tame_outer_boundaries (control : OuterControl)
    (p q : TameParameterSpace.Point bd R) (G : unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (a b : ∀ t, MarkedAnnularEnd (G t))
    (ha : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((a z.1).mark (z.2,1))))
    (hb : Continuous (fun z : unitInterval × RoundBall.Boundary d => (G z.1).map ((b z.1).mark (z.2,1))))
    (hρ : 0<ρ) (small : ∀ t, control.holds (a t).outer ρ ∧ control.holds (b t).outer ρ)
    (edge : ∀ t, t=0 ∨ t=1 → control.holds (a t).outer R ∧ control.holds (b t).outer R)
    (hδ : 0≤δ) (dis : 0<δ → ∀ t, Disjoint (a t).outer.image (b t).outer.image)
    (left : ∀ x∈(a 0).outer.image, ∀ y∈(b 0).outer.image, δ≤dist x y)
    (right : ∀ x∈(a 1).outer.image, ∀ y∈(b 1).outer.image, δ≤dist x y) :
    ∃ Γ : Path p q, ∀ t, ∃ s : unitInterval, ∃ k : ℝ, 1≤k ∧
      ∃ U W : MarkedAnnularEnd (Γ t).f, TracksOuterEnds (a s) (b s) U W k ∧
        control.holds U.outer R ∧ control.holds W.outer R ∧
          ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y :=
  fixed_scale_with_outer_faces p q G hs h₀ h₁ a b ha hb control.holds control.scaled hρ small edge hδ dis left right

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.fixed_scale_with_tame_outer_boundaries
