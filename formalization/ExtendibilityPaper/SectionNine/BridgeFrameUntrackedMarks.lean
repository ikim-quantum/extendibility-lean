import ExtendibilityPaper.SectionNine.BridgeFrameAnnulusCoordinates

/-! At zero clearance, standard deformations require only the actual marked
annuli in their individual slices. Their choices of filled-disk
parametrizations may vary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {g : ImmersedRegion d M' N'}

def materialPullback (b : SmoothBoundary d M N) (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (q : ImmersedRegion d M' N') : ImmersedRegion d M N where
  boundary := b
  map := ⟨q.map ∘ A,q.map.contMDiff.comp A.contMDiff⟩
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ d) (𝓡 d) (q.map ∘ A) x)
    rw [mfderiv_comp x (q.map.contMDiff.mdifferentiableAt (by simp)) (A.mdifferentiable (by simp) _)]
    exact (q.differential_injective _).comp ((A.mfderivToContinuousLinearEquiv (by simp) x).injective)

def pullbackMarkedEnd (b : SmoothBoundary d M N) (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞)
    (he : ∀ z, (E z).2=1 ↔ z.2=1) (a : MarkedAnnularEnd g) (m : C(RoundAnnulus.Source d,M))
    (hm : ∀ z, A (m z)=a.mark (E z)) : MarkedAnnularEnd (materialPullback b A g) where
  annulus := materialPullback a.annulus.boundary E a.annulus
  embedded := a.embedded.comp E.injective
  mark := m
  physical z := (congrArg g.map (hm z)).trans (a.physical _)
  outer := a.outer
  contained := fun x hx => by obtain ⟨z,rfl⟩ := hx; exact a.contained (mem_range_self (E z))
  outer_face := by
    rw [a.outer_face]
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      obtain ⟨z,hz⟩ := E.surjective (u,1)
      change E z=(u,1) at hz
      have h : z.2=1 := (he z).1 (congrArg Prod.snd hz)
      exact ⟨z.1,congrArg a.annulus.map ((congrArg E (show (z.1, (1:unitInterval))=z from Prod.ext rfl h.symm)).trans hz)⟩
    · rintro ⟨u,rfl⟩
      exact ⟨(E (u,1)).1,congrArg a.annulus.map (Prod.ext rfl ((he (u,1)).2 rfl).symm)⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}

/-- A fixed tame-radius realization of a regular marked path at zero
clearance, with no continuity assumption on the chosen outer fillings. -/
theorem fixed_scale_without_disk_tracks (p q : TameParameterSpace.Point b R) (G : ℝ → ImmersedRegion d M N)
    (hs : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (G z.1).map z.2))
    (h₀ : ∀ x, (G 0).map x=p.f.map x) (h₁ : ∀ x, (G 1).map x=q.f.map x)
    (l r : C(RoundAnnulus.Source d,M))
    (hmark : ∀ t∈Icc (0:ℝ) 1, ∃ a b : MarkedAnnularEnd (G t), a.mark=l ∧ b.mark=r) :
    ∃ Γ : Path p q, ∀ t, ∃ a b : MarkedAnnularEnd (Γ t).f, a.mark=l ∧ b.mark=r := by
  have hs' : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (G z.1.val).map z.2) :=
    hs.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨ε,hε,hεR,γ,hγ⟩ := SectionSeven.RegularHomotopy.path_lift p q (fun t => G t.val) hs' h₀ h₁
  let P : BridgeSeparation.Placed b R Unit := (p,0,0)
  let Q : BridgeSeparation.Placed b R Unit := (q,0,0)
  let pair : Path (P.1.restrictScale hε hεR,P.2) (Q.1.restrictScale hε hεR,Q.2) :=
    ⟨⟨fun t => (γ t,P.2),γ.continuous.prodMk continuous_const⟩,Prod.ext γ.source rfl,Prod.ext γ.target rfl⟩
  obtain ⟨Γ,_,hslice⟩ := BridgeSeparation.preserve_clearance (δ:=0) P Q hε hεR pair (fun h => (lt_irrefl _ h).elim)
    le_rfl (fun _ _ => dist_nonneg) (fun _ _ => dist_nonneg)
  refine ⟨Γ.map continuous_fst,fun t => ?_⟩
  obtain ⟨s,k,hk,hs⟩ := hslice t
  obtain ⟨a,b,ha,hb⟩ := hmark s.val s.property
  let Φ := ambientSimilarity (0 : Ambient d) k (zero_lt_one.trans_le hk) (LinearIsometryEquiv.refl ℝ _)
  have hm (x : M) : (Γ t).1.f.map x=Φ ((G s.val).map x) := by
    change (Γ t).1.f.map x=0+k • (G s.val).map x
    rw [zero_add,←hγ s x]
    exact hs.1 x
  exact ⟨BridgeSeparation.moveEnd a Φ hm,BridgeSeparation.moveEnd b Φ hm,ha,hb⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
