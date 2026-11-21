import ExtendibilityPaper.SectionNine.BridgeFrameWholeSourceNarrow

/-! Use the same intrinsic source narrowing with an independently given
physical immersion. The occupied cap sets and both physical outer
fillings remain exactly fixed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {f g : ImmersedRegion d M N}

def sourceComposition (g : ImmersedRegion d M N) (K : M → M) (hs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ K)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) K x)) : ImmersedRegion d M N where
  boundary := g.boundary
  map := ⟨g.map ∘ K,g.map.contMDiff.comp hs⟩
  differential_injective x := by
    change Injective (mfderiv (𝓡∂ d) (𝓡 d) (g.map ∘ K) x)
    rw [mfderiv_comp x (g.map.contMDiff.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
    exact (g.differential_injective _).comp (reg _)

theorem MarkedAnnularEnd.smooth_mark (a : MarkedAnnularEnd g) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ a.mark :=
  smooth_material_lift g a.mark.continuous (a.annulus.map.contMDiff.congr (fun x => a.physical x))

theorem MarkedAnnularEnd.regular_mark (a : MarkedAnnularEnd g) (x : RoundAnnulus.Source d) :
    Injective (mfderiv (𝓡∂ d) (𝓡∂ d) a.mark x) := by
  have h := mfderiv_comp x (g.map.contMDiff.mdifferentiableAt (by simp)) (a.smooth_mark.mdifferentiableAt (by simp))
  rw [show g.map ∘ a.mark=a.annulus.map from funext a.physical] at h
  intro u v he
  apply a.annulus.differential_injective x
  rw [h]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) g.map _) he

def precomposeEnd (a : MarkedAnnularEnd g) {K : M → M} (hs : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ K)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) K x)) (cap : BijOn K a.source a.source)
    (outer : K '' a.outerSource=a.outerSource) : MarkedAnnularEnd (sourceComposition g K hs reg) := by
  let q := sourceComposition g K hs reg
  let A : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨a.annulus.boundary,⟨q.map ∘ a.mark,q.map.contMDiff.comp a.smooth_mark⟩,fun x => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (q.map ∘ a.mark) x)
      rw [mfderiv_comp x (q.map.contMDiff.mdifferentiableAt (by simp)) (a.smooth_mark.mdifferentiableAt (by simp))]
      exact (q.differential_injective _).comp (a.regular_mark x)⟩
  have inj : InjOn g.map a.source := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
    rw [a.physical,a.physical] at he; exact congrArg a.mark (a.embedded he)
  have mi : Injective a.mark := fun x y he => a.embedded ((a.physical x).symm.trans ((congrArg g.map he).trans (a.physical y)))
  refine ⟨A,fun x y he => mi (cap.2.1 (mem_range_self _) (mem_range_self _)
    (inj (cap.1 (mem_range_self x)) (cap.1 (mem_range_self y)) he)),a.mark,fun _ => rfl,a.outer,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    have hh := cap.1 (mem_range_self x)
    obtain ⟨y,hy⟩ := hh
    change g.map (K (a.mark x))∈a.outer.image
    rw [←hy,a.physical]; exact a.contained (mem_range_self y)
  · have h : range (fun n => A.map (n,1))=g.map '' (K '' a.outerSource) := by
      change range (g.map ∘ K ∘ fun n => a.mark (n,1))=_
      rw [range_comp,range_comp]; rfl
    rw [h,outer,a.outer_face]
    change range (fun n => a.annulus.map (n,1))=g.map '' range (fun n => a.mark (n,1))
    rw [←range_comp]; exact congrArg range (funext (fun n => (a.physical (n,1)).symm))

variable {a b : MarkedAnnularEnd f} {c e : MarkedAnnularEnd g} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [CompactSpace M] [T2Space M]

/-- The physical endpoint's original filling parameters work for every
slice of the source narrowing, regardless of the representative's physical
cap shapes. -/
theorem SourceTubeNarrowing.at_immersion {B : MaterialBridgeChart a b profile V} {k : ℝ}
    (K : SourceTubeNarrowing B k) (hn : a.mark=c.mark) (hf : b.mark=e.mark) :
    ∃ Q : ℝ → ImmersedRegion d M N,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (Q z.1).map z.2) ∧
      (∀ t x, (Q t).map x=g.map (K.map t x)) ∧ (∀ x, (Q 0).map x=g.map x) ∧
      ∀ t, ∃ L R : MarkedAnnularEnd (Q t), L.mark=c.mark ∧ R.mark=e.mark ∧ L.outer=c.outer ∧ R.outer=e.outer := by
  have sm (t : ℝ) : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (K.map t) := K.smooth.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  let Q (t : ℝ) := sourceComposition g (K.map t) (sm t) (K.regular t)
  refine ⟨Q,g.map.contMDiff.comp K.smooth,fun _ _ => rfl,fun x => congrArg g.map (K.start x),fun t => ?_⟩
  exact ⟨precomposeEnd c (sm t) (K.regular t) (by simpa only [MarkedAnnularEnd.source,hn] using K.near t)
    (by simpa only [MarkedAnnularEnd.outerSource,hn] using K.near_outer t),
    precomposeEnd e (sm t) (K.regular t) (by simpa only [MarkedAnnularEnd.source,hf] using K.far t)
    (by simpa only [MarkedAnnularEnd.outerSource,hf] using K.far_outer t),rfl,rfl,rfl,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
