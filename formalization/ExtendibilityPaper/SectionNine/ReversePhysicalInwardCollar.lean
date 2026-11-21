import ExtendibilityPaper.Geometry.RawFamilyParametricStripOpen
import ExtendibilityPaper.Geometry.RoundBallFixedScale

/-! A genuine inward normal collar at macroscopic width follows from the
embedded one-sided closed strip and the curvature bound. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry ImmersedRegion ImmersedRegion.InnerNormalCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]

/-- The inward physical rays may extend well beyond the available
two-sided reach. Smoothness of the inverse at the full requested width
is obtained from curvature and compact injectivity. -/
theorem exists_collar_of_inward_rays {f : ImmersedRegion d M N} {normal : f.UnitNormal}
    {R a ε κ : ℝ} (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (hf : Function.Injective f.map) (ha : 0<a) (hε : 0<ε) (hεa : ε<a) (hεκ : ε≤κ)
    (hc : f.CurvatureBound normal κ) (L : N×ℝ→M)
    (hLs : ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Icc 0 a))
    (hi : InjOn (fun p : N×ℝ => f.boundaryMap p.1-p.2 • normal.map p.1) (univ ×ˢ Icc 0 a))
    (hphys : ∀n,∀t∈Icc 0 a,f.map (L (n,t))=f.boundaryMap n-t • normal.map n) :
    Nonempty (f.InnerNormalCollar normal ε) := by
  have hκ := hε.trans_le hεκ
  let F : N × Icc (0:ℝ) a→M := fun p => L (p.1,p.2.val)
  have hsmall : (univ : Set N) ×ˢ Ico 0 ε ⊆ univ ×ˢ Icc 0 a :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.le.trans hεa.le⟩
  have hzero (n : N) : L (n,0)=f.boundary.inclusion n := by
    apply hf
    change f.map (L (n,0))=f.boundaryMap n
    simpa using hphys n 0 ⟨le_rfl,ha.le⟩
  have hE : IsEmbedding F := by
    have hcont : Continuous F :=
      hLs.continuousOn.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun p => ⟨trivial,p.2.property⟩)
    apply (hcont.isClosedEmbedding _).isEmbedding
    intro p q he
    have h := congrArg f.map he
    change f.map (L (p.1,p.2.val))=f.map (L (q.1,q.2.val)) at h
    rw [hphys _ _ p.2.property,hphys _ _ q.2.property] at h
    have h' := hi (x₁:=(p.1,p.2.val)) (x₂:=(q.1,q.2.val)) ⟨trivial,p.2.property⟩ ⟨trivial,q.2.property⟩ h
    have hang := congrArg (fun z : N×ℝ => z.1) h'
    have hd := congrArg (fun z : N×ℝ => z.2) h'
    exact Prod.ext hang (Subtype.ext hd)
  have hneigh (n : N) (t : ℝ) (ht : t ∈ Ico 0 ε) : range F ∈ 𝓝 (L (n,t)) := by
    rcases ht.1.eq_or_lt with hz | hpos
    · subst t
      let v := u.restrictScale (min_le_right a R)
      have htarget : f.boundary.inclusion n ∈v.chart.target := by
        rw [←v.boundary_eq n]
        exact v.chart.map_source (v.boundary_mem_source (lt_min ha hR) n)
      rw [hzero]
      apply mem_of_superset (v.chart.open_target.mem_nhds htarget)
      intro x hx
      let q := v.chart.symm x
      have hq : q∈v.chart.source := v.chart.map_target hx
      have hlt : collarParameter q<min a R := by simpa only [v.source_eq,mem_ofPred_eq] using hq
      have hmem : collarParameter q∈Icc 0 a := ⟨collarParameter_nonneg _,hlt.le.trans (min_le_left ..)⟩
      refine ⟨(q.1,⟨_,hmem⟩),hf ?_⟩
      rw [show f.map (F (q.1,⟨_,hmem⟩))=f.boundaryMap q.1-collarParameter q • normal.map q.1 from hphys _ _ hmem,
        ←v.normal_formula q hq]
      exact congrArg f.map (v.chart.right_inv hx)
    · have hta : t < a := ht.2.trans hεa
      have htk : |t| < κ := by rw [abs_of_pos hpos]; exact ht.2.trans_le hεκ
      let z := f.boundaryMap n - t • normal.map n
      obtain ⟨k, hk, hkz, hkinv⟩ :=
        WorkingCollar.exists_signedNormalTube_smooth_inverse hc hκ n t htk
      have hstrip : (univ : Set N) ×ˢ Icc 0 a ∈ 𝓝 (n, t) :=
        mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hpos, hta⟩)
          (fun p hp => ⟨hp.1, hp.2.1.le, hp.2.2.le⟩)
      have hLAt : ContinuousAt L (n, t) :=
        (hLs.continuousOn (n, t) ⟨mem_univ _, hpos.le, hta.le⟩).continuousAt hstrip
      have hJ : ContinuousAt (L ∘ k) z := hLAt.comp_of_eq hk.continuousAt hkz
      have hJz : (L ∘ k) z = L (n, t) := congrArg L hkz
      have heq : f.map (L (n, t)) = z := (hphys n t ⟨hpos.le, hta.le⟩)
      have hkstrip : ∀ᶠ y in 𝓝 z, k y ∈ (univ : Set N) ×ˢ Icc 0 a := by
        apply hk.continuousAt.eventually
        rw [hkz]
        exact hstrip
      have hright : ∀ᶠ y in 𝓝 z, f.map ((L ∘ k) y) = y := by
        filter_upwards [hkstrip, hkinv] with y hy hiy
        exact (hphys (k y).1 (k y).2 hy.2).trans hiy
      have hJS : ∀ᶠ y in 𝓝 z, (L ∘ k) y ∈ range F := by
        filter_upwards [hkstrip] with y hy
        exact ⟨((k y).1, ⟨(k y).2, hy.2⟩), rfl⟩
      apply set_mem_nhds_of_local_section_at f.map f.map.contMDiff.continuous
        f.isLocallyInjective (L (n, t)) (L ∘ k)
      · simpa only [heq] using hJ
      · simpa only [heq] using hJz
      · simpa only [heq] using hright
      · simpa only [heq] using hJS
  have hopen : IsOpenEmbedding (({p : N × Icc (0 : ℝ) a | (p.2 : ℝ) < ε}).domRestrict F) := by
    apply isOpenEmbedding_restrict_of_image_interior hE
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    rintro _ ⟨p, hp, rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hneigh p.1 p.2 ⟨p.2.property.1, hp⟩)
  exact ⟨u.normalCollarOfOpenLift ε L (hopen.comp (normalLiftSourceClosedEquiv (N:=N) hεa.le).isOpenEmbedding)
    f normal hc hκ hεκ (hLs.mono hsmall) hzero (fun n t ht => hphys n t ⟨ht.1,ht.2.le.trans hεa.le⟩)⟩


end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ←Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_collar_of_inward_rays do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
