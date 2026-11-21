import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoverSupport
import ExtendibilityPaper.Geometry.WorkingCollarUniformLocalOuter

/-!
# Uniform local coverage by the actual varying normal tube

The physical normal formula is smooth at both positive and negative signed
depths. Its derivative is uniformly invertible near each reference point of
absolute depth below the curvature radius. This gives actual coverage of a
fixed physical neighborhood for all nearby tame parameters, also on every
compact signed strip away from its two artificial endpoints.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff NNReal

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The actual varying normal tube; positive depth points inward. -/
def normalPhysical (q : Point b R) (z : N × ℝ) : Ambient d :=
  q.f.map (b.inclusion z.1) - z.2 • q.normal.map z.1

/-- Restrict the genuine physical formula to a compact signed strip. -/
def normalPhysicalStrip (q : Point b R) (s T : ℝ) (z : N × Icc (-s) T) : Ambient d :=
  q.normalPhysical (z.1,z.2.val)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

/-- Joint continuity is a direct consequence of the actual tame parameter
topology, not an assumption about how inward collars were chosen. -/
theorem continuous_normalPhysical_joint :
    Continuous (fun qz : Point b R × (N × ℝ) => qz.1.normalPhysical qz.2) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  exact ((continuous_mapContinuous.comp continuous_fst).eval
    (b.inclusion.contMDiff.continuous.comp (continuous_fst.comp continuous_snd))).sub
    ((continuous_snd.comp continuous_snd).smul
      ((continuous_normalContinuous.comp continuous_fst).eval (continuous_fst.comp continuous_snd)))

theorem continuous_normalPhysicalStrip_joint (s T : ℝ) :
    Continuous (fun qz : Point b R × (N × Icc (-s) T) => qz.1.normalPhysicalStrip s T qz.2) :=
  continuous_normalPhysical_joint.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

/-- Every actual normal-coordinate neighborhood covers a fixed physical
neighborhood for all nearby parameters, at either sign of normal depth. -/
theorem normalPhysical_uniform_surjOn (p : Point b R) (n : N) (t : ℝ) (ht : |t| < R) :
    ∀ U ∈ 𝓝 (n,t), ∃ W ∈ 𝓝 (p.normalPhysical (n,t)),
      ∀ᶠ q in 𝓝 p, SurjOn q.normalPhysical U W := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨g⟩ := p.curvature.exists_uniform_boundaryGraph p.positive n
  have hr : 0 < R/8 := by have := p.positive; positivity
  let x : normalHyperplane (p.normal.map n) × ℝ := (p.f.projectedBoundary p.normal n n,t)
  let σ : normalHyperplane (p.normal.map n) × ℝ → N × ℝ := fun z => (g.map z.1,z.2)
  let S := Metric.ball (p.f.projectedBoundary p.normal n n) (R/8) ×ˢ (univ : Set ℝ)
  have hσx : σ x = (n,t) := by simp only [σ,x,g.basepoint]
  have hσ : ContinuousAt σ x :=
    (((g.smooth.continuousOn _ (Metric.mem_ball_self hr)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).comp_of_eq
        continuous_fst.continuousAt rfl).prodMk continuous_snd.continuousAt
  let e := ((p.outerGraphDerivative g (p,x)).toLinearMap.linearEquivOfInjective
    (p.outerGraphDerivative_injective g (Metric.mem_ball_self hr) ht)
    (normalFrame (p.normal.map n) (p.normal.norm_one n)).toLinearEquiv.finrank_eq).toContinuousLinearEquiv
  have he : p.outerGraphDerivative g (p,x) = e.toContinuousLinearMap := rfl
  have hG : ContinuousAt (fun q : Point b R => q.normalPhysical (σ x)) p :=
    (continuous_normalPhysical_joint.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hC : 0 < ‖e.symm.toContinuousLinearMap‖₊⁻¹ / 2 :=
    half_pos (inv_pos.mpr e.nnnorm_symm_pos)
  have hd : ∀ᶠ qz in 𝓝[univ ×ˢ S] (p,x),
      HasFDerivWithinAt (p.outerGraph g qz.1) (p.outerGraphDerivative g qz) S qz.2 := by
    filter_upwards [self_mem_nhdsWithin] with qz hqz
    exact (p.hasFDerivAt_outerGraph g qz.1 hqz.2.1).hasFDerivWithinAt
  have hL := exists_uniform_lipschitz_remainder (p.outerGraph g) (p.outerGraphDerivative g)
    ((convex_ball _ _).prod convex_univ)
    (p.continuousAt_outerGraphDerivative g (Metric.mem_ball_self hr)).continuousWithinAt
    hd e.toContinuousLinearMap he _ hC
  have hi : ∀ U ∈ 𝓝 (σ x), ∃ W ∈ 𝓝 (p.normalPhysical (σ x)),
      ∀ᶠ q in 𝓝 p, SurjOn q.normalPhysical U W := by
    apply uniform_local_surjOn_of_remainder (fun q : Point b R => q.normalPhysical) σ
      (x := x) (s := S)
      ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self hr,mem_univ _⟩)
      hσ e hG
    simpa only [normalPhysical,outerGraph,σ,p.boundary_eq] using! hL
  simpa only [hσx] using hi

/-- Restricting to a compact signed strip loses no local coverage away
from its artificial endpoints. The result applies to every neighborhood in
the strip, not only to the complete strip. -/
theorem normalPhysicalStrip_uniform_surjOn (p : Point b R) (s T : ℝ)
    (z : N × Icc (-s) T) (hz : z.2.val ∈ Ioo (-s) T) (htR : |z.2.val| < R) :
    ∀ U ∈ 𝓝 z, ∃ W ∈ 𝓝 (p.normalPhysicalStrip s T z),
      ∀ᶠ q in 𝓝 p, SurjOn (q.normalPhysicalStrip s T) U W := by
  have hsT : -s ≤ T := hz.1.le.trans hz.2.le
  let σ : N × ℝ → N × Icc (-s) T := fun v => (v.1,projIcc (-s) T hsT v.2)
  have hσ : Continuous σ := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have hσz : σ (z.1,z.2.val) = z := by
    dsimp only [σ]
    rw [projIcc_of_mem hsT z.2.property]
  have hformula (q : Point b R) (v : N × ℝ) (hv : v.2 ∈ Ioo (-s) T) :
      q.normalPhysicalStrip s T (σ v) = q.normalPhysical v := by
    simp only [normalPhysicalStrip,σ,projIcc_of_mem hsT ⟨hv.1.le,hv.2.le⟩]
  intro U hU
  let U' := σ ⁻¹' U ∩ (univ ×ˢ Ioo (-s) T)
  have hU' : U' ∈ 𝓝 (z.1,z.2.val) := inter_mem
    (hσ.continuousAt.preimage_mem_nhds (by rwa [hσz]))
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _,hz⟩)
  obtain ⟨W,hW,hcover⟩ := p.normalPhysical_uniform_surjOn z.1 z.2.val htR U' hU'
  refine ⟨W,hW,?_⟩
  filter_upwards [hcover] with q hq
  intro y hy
  obtain ⟨v,hv,hvy⟩ := hq hy
  exact ⟨σ v,hv.1,(hformula q v hv.2.2).trans hvy⟩

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_normalPhysical_joint,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_normalPhysicalStrip_joint,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normalPhysical_uniform_surjOn,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.normalPhysicalStrip_uniform_surjOn] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
