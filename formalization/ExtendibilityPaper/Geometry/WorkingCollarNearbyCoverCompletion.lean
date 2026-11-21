import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverSigned
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverInterior
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalCompletion

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar WorkingCollar.InwardSmooth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- Uniform physical surjectivity at every strict outer depth, including
the original boundary seam. -/
theorem completed_uniform_surjOn_outer (p : Point b R) (c : ℝ)
    (hc : 0 < c) (hcR : c < R) (n : N) (t : Icc (-c) 0) (ht : -c < t.val) :
    ∀ U ∈ 𝓝 (outer b c (n,t)), ∃ W ∈ 𝓝 (p.completedMap c (outer b c (n,t))),
      ∀ᶠ q in 𝓝 p, SurjOn (q.completedMap c) U W := by
  rcases p with ⟨f,h,normal,hR,hK,hu⟩
  cases h
  let p : Point f.boundary R := ⟨f,rfl,normal,hR,hK,hu⟩
  let u := hu.some
  have hb : 0 ≤ R/2 := by positivity
  have hbR : R/2 < R := by linarith
  have hcb : -c ≤ R/2 := by linarith
  let σ : N × ℝ → Completion f.boundary c := fun z =>
    signedChart u c (R/2) (z.1,projIcc (-c) (R/2) hcb z.2)
  have hσ : Continuous σ := (continuous_signedChart u c (R/2) hb hbR).comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hσt : σ (n,t.val) = outer f.boundary c (n,t) := by
    dsimp only [σ]
    rw [projIcc_of_mem hcb (show t.val ∈ Icc (-c) (R/2) from
      ⟨t.property.1,t.property.2.trans hb⟩),signedChart_of_nonpos u c (R/2) _ t.property.2]
  have hformula (q : Point f.boundary R) (z : N × ℝ) (hz : z.2 ∈ Ioo (-c) (R/2)) :
      q.completedMap c (σ z) = signedSourceMap p u q z := by
    dsimp only [σ]
    rw [projIcc_of_mem hcb ⟨hz.1.le,hz.2.le⟩]
    exact completedMap_reference_signedChart p q u c (R/2) _
  have htb : t.val ∈ Ioo (-c) (R/2) := ⟨ht,by linarith [t.property.2]⟩
  have htR : |t.val| < R := by rw [abs_of_nonpos t.property.2]; linarith
  intro U hU
  let U' := σ ⁻¹' U ∩ (univ ×ˢ Ioo (-c) (R/2))
  have hU' : U' ∈ 𝓝 (n,t.val) := inter_mem
    (hσ.continuousAt.preimage_mem_nhds (by rwa [hσt]))
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,htb⟩)
  obtain ⟨W,hW,hWs⟩ := signedSource_uniform_surjOn p u n t.val htR U' hU'
  have hcenter : signedSourceMap p u p (n,t.val) = p.completedMap c (outer f.boundary c (n,t)) := by
    rw [← hσt]
    exact (hformula p (n,t.val) htb).symm
  refine ⟨W,by rwa [hcenter] at hW,?_⟩
  filter_upwards [hWs] with q hq
  intro y hy
  obtain ⟨z,hz,hzy⟩ := hq hy
  exact ⟨σ z,hz.1,(hformula q z hz.2.2).trans hzy⟩

/-- Every neighborhood of an interior point of the completed source covers
one fixed physical neighborhood uniformly in nearby tame parameters. -/
theorem completed_uniform_surjOn (p : Point b R) (c : ℝ)
    (hc : 0 < c) (hcR : c < R) (z : Completion b c) (hz : -c < z.val.2) :
    ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 (p.completedMap c z),
      ∀ᶠ q in 𝓝 p, SurjOn (q.completedMap c) U W := by
  obtain ⟨z,rfl⟩ := cover_surjective b c z
  cases z with
  | inr nt =>
      exact p.completed_uniform_surjOn_outer c hc hcR nt.1 nt.2 hz
  | inl x =>
      change ∀ U ∈ 𝓝 (original b c x), ∃ W ∈ 𝓝 (p.completedMap c (original b c x)),
        ∀ᶠ q in 𝓝 p, SurjOn (q.completedMap c) U W
      by_cases hx : x ∈ range b.inclusion
      · obtain ⟨n,rfl⟩ := hx
        have h := p.completed_uniform_surjOn_outer c hc hcR n
          ⟨0,neg_nonpos.mpr hc.le,le_rfl⟩ (by linarith)
        simpa only [outer,original] using! h
      · intro U hU
        have hpre : (original b c) ⁻¹' U ∈ 𝓝 x :=
          (continuous_original b c).continuousAt.preimage_mem_nhds hU
        obtain ⟨ε,hε,hεs⟩ := p.exists_uniform_interior_surjOn x hx _ hpre
        refine ⟨Metric.ball (p.f.map x) ε,?_,?_⟩
        · rw [p.completedMap_original]
          exact Metric.ball_mem_nhds _ hε
        filter_upwards [hεs] with q hq
        intro y hy
        obtain ⟨v,hv,hvy⟩ := hq hy
        exact ⟨original b c v,hv,(q.completedMap_original c v).trans hvy⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point
