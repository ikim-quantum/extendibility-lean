import ExtendibilityPaper.Geometry.RawFamilyParametricNormalTube
import ExtendibilityPaper.SectionNine.BridgeFrameComponentStrip
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.RoundBallTame

/-! The actual embedded boundary spheres in a compact smooth family of
filled disks admit a common positive two-sided normal radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {I : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold I ∞ P]
  [CompactSpace P] [T2Space P]

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
  {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

set_option maxHeartbeats 450000 in
/-- A compact family has a uniform two-sided normal tube on each labeled component whose physical images are embedded. -/
theorem uniform_component_tube {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (j : X → N) (hj : Continuous j) (hji : Function.Injective j) (c : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (inj : ∀ t, Function.Injective ((g t).boundaryMap ∘ j)) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ t, (g t).CurvatureBound (c.inducedNormal hR (g t) (hb t)) ρ ∧
      InjOn (fun z : X × ℝ => WorkingCollar.normalTube (g t) (c.inducedNormal hR (g t) (hb t)) (j z.1,z.2)) (univ ×ˢ Ioo (-ρ) ρ) := by
  let ν (t : P) := c.inducedNormal hR (g t) (hb t)
  have sn : ContMDiff (I.prod (𝓡 (d-1))) (𝓡 d) ∞ (fun z : P × N => (ν z.1).map z.2) :=
    c.contMDiff_inducedNormal_joint hR g hb hs
  obtain ⟨κ,hκ,curv⟩ := c.exists_uniform_inducedNormal_curvatureBound hR g hb hs
  have sb : ContMDiff (I.prod (𝓡 (d-1))) (𝓡 d) ∞ (fun z : P × N => (g z.1).boundaryMap z.2) :=
    by
    have h := hs.comp (contMDiff_fst.prodMk (f.boundary.inclusion.contMDiff.comp contMDiff_snd))
    exact h.congr (fun z => by change (g z.1).map ((g z.1).boundary.inclusion z.2)=(g z.1).map (f.boundary.inclusion z.2); rw [hb])
  let T (t : P) := WorkingCollar.normalTube (g t) (ν t)
  have ct : Continuous (fun z : (P × N) × ℝ => T z.1.1 (z.1.2,z.2)) :=
    (sb.continuous.comp continuous_fst).add (continuous_snd.smul (sn.continuous.comp continuous_fst))
  have base (p : P) : Function.Injective (fun x => T p (j x,0)) := by
    intro x y eq
    apply @inj p x y
    simpa only [T,WorkingCollar.normalTube,zero_smul,add_zero,Function.comp_apply] using eq
  obtain ⟨r,hr,strip⟩ := compact_component_strip T j hj hji ct base
    (fun p x => WorkingCollar.normalTube_eventually_injOn_open g ν sb sn p hκ (curv p) (j x))
  refine ⟨min κ r,lt_min hκ hr,fun t => ⟨(curv t).mono (min_le_left _ _),(strip t).mono ?_⟩⟩
  rintro ⟨n,s⟩ ⟨hn,hl,hu⟩
  exact ⟨hn,lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hl,hu.trans_le (min_le_right _ _)⟩

theorem uniform_embedded_boundary (c : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : P → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × M => (g z.1).map z.2))
    (inj : ∀ t, Function.Injective (g t).boundaryMap) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ t, ∃ n : (g t).UnitNormal, (g t).CurvatureBound n ρ ∧
      InjOn (WorkingCollar.normalTube (g t) n) (univ ×ˢ Ioo (-ρ) ρ) := by
  obtain ⟨r,hr,h⟩ := uniform_component_tube id continuous_id Function.injective_id c hR g hb hs inj
  exact ⟨r,hr,fun t => ⟨_,(h t).1,(h t).2⟩⟩

theorem uniform_outer_tube (F : P → SmoothDiskEmbedding d)
    (hs : ContMDiff (I.prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : P × RoundBall.Source d => (F z.1).map z.2)) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ t, (F t).IsTameBoundary ρ := by
  obtain ⟨ρ,hρ,h⟩ := uniform_embedded_boundary (RoundBall.collar d 0 1 zero_lt_one) zero_lt_one
    (fun t => (F t).toImmersedRegion) (fun _ => rfl) hs (fun t => (F t).boundaryMap_injective)
  exact ⟨ρ,hρ,fun t => ⟨hρ,h t⟩⟩

end ExtendibilityPaper.SectionNine.BridgeFrame

#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.uniform_outer_tube
