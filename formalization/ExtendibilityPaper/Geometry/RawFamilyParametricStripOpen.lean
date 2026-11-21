import ExtendibilityPaper.Geometry.RawFamilyNormalStripOpen
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse

/-! A common embedded normal strip below the actual curvature radius is
already open at every strictly smaller depth. No further width chosen
separately for each parameter is needed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry

/-- Even continuity at the base point suffices for a local section to
place an ambient source neighborhood inside its prescribed range. -/
theorem set_mem_nhds_of_local_section_at
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) (hi : IsLocallyInjective f) (x : X)
    (J : Y → X) (hJ : ContinuousAt J (f x)) (hJx : J (f x) = x)
    (hright : ∀ᶠ y in 𝓝 (f x), f (J y) = y)
    (S : Set X) (hJS : ∀ᶠ y in 𝓝 (f x), J y ∈ S) : S ∈ 𝓝 x := by
  obtain ⟨U, hU, hxU, hUi⟩ := hi x
  have hJU : ∀ᶠ y in 𝓝 (f x), J y ∈ U := by
    apply hJ.eventually
    rw [hJx]
    exact hU.mem_nhds hxU
  have hnear := hf.continuousAt (x := x) (hJU.and (hright.and hJS))
  apply mem_of_superset (inter_mem (hU.mem_nhds hxU) hnear)
  intro z hz
  have he : J (f z) = z := hUi hz.2.1 hz.1 hz.2.2.1
  exact he ▸ hz.2.2.2

namespace ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
  [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

omit [T2Space M] in
/-- The entire shorter normal strip has open image when its width is below
the actual curvature radius. All required source neighborhoods are derived. -/
theorem normalLift_isOpenEmbedding_of_curvature
    (u : f.InnerNormalCollar normal R) (hR : 0 < R)
    (g : ImmersedRegion d M N) (hb : f.boundary = g.boundary)
    {a ε κ : ℝ} (ha : 0 < a) (hε : 0 < ε) (hεa : ε < a) (hεκ : ε ≤ κ)
    (hc : g.CurvatureBound (u.inducedNormal hR g hb) κ)
    (L : N × ℝ → M)
    (hLs : ContMDiffOn ((𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Icc 0 a))
    (hE : IsEmbedding (fun p : N × Icc (0 : ℝ) a => L (p.1, p.2)))
    (hzero : ∀ n, L (n, 0) = g.boundary.inclusion n)
    (hphys : ∀ n, ∀ t ∈ Icc 0 a, L (n, t) ∈ u.chart.target ∧
      g.map (L (n, t)) = g.boundaryMap n - t • (u.inducedNormal hR g hb).map n) :
    IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)) := by
  let ν := u.inducedNormal hR g hb
  have hκ : 0 < κ := hε.trans_le hεκ
  let F : N × Icc (0 : ℝ) a → M := fun p => L (p.1, p.2)
  have hsub : (univ : Set N) ×ˢ Ico 0 a ⊆ univ ×ˢ Icc 0 a :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.le⟩
  have hneigh (n : N) (t : ℝ) (ht : t ∈ Ico 0 ε) : range F ∈ 𝓝 (L (n, t)) := by
    rcases ht.1.eq_or_lt with hzeroT | hpos
    · have ht0 : t = 0 := hzeroT.symm
      subst t
      rw [hzero]
      apply mem_of_superset (u.normalLift_image_mem_nhds_boundary hR g hb ha L (hLs.mono hsub)
        (fun p hp => (hphys p.1 p.2 ⟨hp.2.1, hp.2.2.le⟩).1) hzero
        (fun n t ht => (hphys n t ⟨ht.1, ht.2.le⟩).2) n)
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2, hp.2.1, hp.2.2.le⟩), rfl⟩
    · have hta : t < a := ht.2.trans hεa
      have htk : |t| < κ := by rw [abs_of_pos hpos]; exact ht.2.trans_le hεκ
      let z := g.boundaryMap n - t • ν.map n
      obtain ⟨k, hk, hkz, hkinv⟩ :=
        WorkingCollar.exists_signedNormalTube_smooth_inverse hc hκ n t htk
      have hstrip : (univ : Set N) ×ˢ Icc 0 a ∈ 𝓝 (n, t) :=
        mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hpos, hta⟩)
          (fun p hp => ⟨hp.1, hp.2.1.le, hp.2.2.le⟩)
      have hLAt : ContinuousAt L (n, t) :=
        (hLs.continuousOn (n, t) ⟨mem_univ _, hpos.le, hta.le⟩).continuousAt hstrip
      have hJ : ContinuousAt (L ∘ k) z := hLAt.comp_of_eq hk.continuousAt hkz
      have hJz : (L ∘ k) z = L (n, t) := congrArg L hkz
      have heq : g.map (L (n, t)) = z := (hphys n t ⟨hpos.le, hta.le⟩).2
      have hkstrip : ∀ᶠ y in 𝓝 z, k y ∈ (univ : Set N) ×ˢ Icc 0 a := by
        apply hk.continuousAt.eventually
        rw [hkz]
        exact hstrip
      have hright : ∀ᶠ y in 𝓝 z, g.map ((L ∘ k) y) = y := by
        filter_upwards [hkstrip, hkinv] with y hy hiy
        exact (hphys (k y).1 (k y).2 hy.2).2.trans hiy
      have hJS : ∀ᶠ y in 𝓝 z, (L ∘ k) y ∈ range F := by
        filter_upwards [hkstrip] with y hy
        exact ⟨((k y).1, ⟨(k y).2, hy.2⟩), rfl⟩
      apply set_mem_nhds_of_local_section_at g.map g.map.contMDiff.continuous
        g.isLocallyInjective (L (n, t)) (L ∘ k)
      · simpa only [heq] using hJ
      · simpa only [heq] using hJz
      · simpa only [heq] using hright
      · simpa only [heq] using hJS
  have hopen : IsOpenEmbedding (({p : N × Icc (0 : ℝ) a | (p.2 : ℝ) < ε}).domRestrict F) := by
    apply isOpenEmbedding_restrict_of_image_interior hE
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    rintro _ ⟨p, hp, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hneigh p.1 p.2 ⟨p.2.property.1, hp⟩)
  exact hopen.comp (normalLiftSourceClosedEquiv (N := N) hεa.le).isOpenEmbedding

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.set_mem_nhds_of_local_section_at,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLift_isOpenEmbedding_of_curvature] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
