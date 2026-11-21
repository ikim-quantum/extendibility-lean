import ExtendibilityPaper.SectionSeven.RegularHomotopy

/-! Homotopies of regular paths at a common constructed tame radius. -/
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionSeven.RegularHomotopy
open _root_.ExtendibilityPaper.Geometry Geometry.TameParameterSpace Geometry.MicroRecipe
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace d) M] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R ε r micro : ℝ}

omit [CompactSpace M] [T2Space M] in
theorem amplify_homotopic {p₀ p₁ : Point b R} (hε : 0 < ε) (hεR : ε ≤ R)
    {α β : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR)} (h : α.Homotopic β) :
    (Point.amplifyPath hε hεR α).Homotopic (Point.amplifyPath hε hεR β) := by
  obtain ⟨H⟩ := h
  let f : C(Point b ε, Point b R) :=
    ⟨Point.amplifyTo hε R p₀.positive, Point.continuous_amplifyTo hε R p₀.positive⟩
  exact ⟨((Path.Homotopy.refl _).hcomp ((H.map f).pathCast _ _)).hcomp (Path.Homotopy.refl _)⟩

/-- A smooth square of raw immersions fixing the endpoints supplies its
own common tame radius and a homotopy between its actual boundary paths. -/
theorem square_lift (p₀ p₁ : Point b R) (f : unitInterval × unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : (unitInterval × unitInterval) × M => (f x.1).map x.2))
    (h₀ : ∀ t x, (f (t,0)).map x = p₀.f.map x) (h₁ : ∀ t x, (f (t,1)).map x = p₁.f.map x) :
    ∃ ε, ∃ hε : 0 < ε, ∃ hεR : ε ≤ R,
      ∃ α β : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR),
        (∀ t x, (α t).f.map x = (f (0,t)).map x) ∧
        (∀ t x, (β t).f.map x = (f (1,t)).map x) ∧ α.Homotopic β := by
  obtain ⟨ε, hε, hεR, q, hq, hf⟩ := compact_family p₀ f hs
  let row (s : unitInterval) : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR) :=
    { toFun := fun t => q (s,t)
      continuous_toFun := hq.comp (continuous_const.prodMk continuous_id)
      source' := Point.eq_of_map_eq _ _ (fun x => (hf _ x).trans (h₀ _ x))
      target' := Point.eq_of_map_eq _ _ (fun x => (hf _ x).trans (h₁ _ x)) }
  refine ⟨ε, hε, hεR, row 0, row 1, fun t => hf _, fun t => hf _, ⟨?_⟩⟩
  refine { toFun := q, continuous_toFun := hq, map_zero_left := fun _ => rfl
           map_one_left := fun _ => rfl, prop' := ?_ }
  intro t x hx
  rcases hx with hx | hx
  · subst x; exact (row t).source.trans (row 0).source.symm
  · rw [Set.mem_singleton_iff] at hx
    subst x; exact (row t).target.trans (row 0).target.symm

universe u
/-- The two actual CPTP comparisons of the endpoints agree on every
constrained density after amplifying the two sides of the smooth square. -/
theorem compare_square {H : AmbientSpinSystem.{0,u} (Ambient d)} (D : BallData H R)
    (hr : 0 < r) (hmicro : 0 < micro)
    (hsmall : micro ≤ (MainScales.constants d).microscopic*r)
    (hscale : r ≤ (MainScales.constants d).macroscopic*R)
    (hD : Admission.IsReferenceExtendible D (standardScheduledConfigurations d micro r))
    (p₀ p₁ : Point b R) (f : unitInterval × unitInterval → ImmersedRegion d M N)
    (hs : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ d)) (𝓡 d) ∞
      (fun x : (unitInterval × unitInterval) × M => (f x.1).map x.2))
    (h₀ : ∀ t x, (f (t,0)).map x = p₀.f.map x) (h₁ : ∀ t x, (f (t,1)).map x = p₁.f.map x) :
    ∃ ε, ∃ hε : 0 < ε, ∃ hεR : ε ≤ R,
      ∃ α β : Path (p₀.restrictScale hε hεR) (p₁.restrictScale hε hεR),
        (∀ t x, (α t).f.map x = (f (0,t)).map x) ∧
        (∀ t x, (β t).f.map x = (f (1,t)).map x) ∧
        (TameTransport.amplifiedComparison.{u,_,_,0} hr hmicro hsmall hscale D hD hε hεR α).toEquiv =
          (TameTransport.amplifiedComparison.{u,_,_,0} hr hmicro hsmall hscale D hD hε hεR β).toEquiv := by
  obtain ⟨ε, hε, hεR, α, β, ha, hb, hh⟩ := square_lift p₀ p₁ f hs h₀ h₁
  exact ⟨ε, hε, hεR, α, β, ha, hb, (TameTransport.transport.{u,_,_,0} hr hmicro hsmall hscale D hD
    ).comparison_homotopic (amplify_homotopic hε hεR hh)⟩

end ExtendibilityPaper.SectionSeven.RegularHomotopy
