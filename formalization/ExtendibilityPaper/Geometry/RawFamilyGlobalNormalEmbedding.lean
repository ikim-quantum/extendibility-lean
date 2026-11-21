import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalLift
import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLiftSmooth
import ExtendibilityPaper.Geometry.RawFamilyCurvature
import ExtendibilityPaper.Geometry.WorkingCollarLocal

/-! A genuine smooth embedded inward strip for a raw immersion. Local physical
normal estimates and compactness prove source injectivity, without requiring
the physical boundary itself to be embedded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- Compact zero-section injectivity and actual local ray injectivity yield
one injective inward half-strip for the same continuous source lift. -/
theorem exists_injective_inward_strip
    {N M Y : Type*} [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M]
    (f : M→Y) (b : N→M) (hb : Function.Injective b)
    (ray : N×ℝ→Y) {ε:ℝ} (hε:0<ε) (L:N×ℝ→M)
    (hLc : ContinuousOn L (univ ×ˢ Ico 0 ε))
    (hzero : ∀n,L (n,0)=b n)
    (hphys : ∀n,∀t∈Ico 0 ε,f (L (n,t))=ray (n,t))
    (hlocal : ∀n,∃U,IsOpen U ∧ (n,0)∈U ∧ InjOn ray U) :
    ∃δ:ℝ,0<δ ∧ δ≤ε ∧ InjOn L (univ ×ˢ Ico 0 δ) := by
  let D := N×Ici (0:ℝ)
  let j : D→N×ℝ := fun p => (p.1,p.2)
  have hj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let S : Set D := {p | (p.2:ℝ)<ε}
  have hSo : IsOpen S := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  let F : D→M := L∘j
  have hFc : ContinuousOn F S := hLc.comp hj.continuousOn
    (fun p hp => ⟨mem_univ _,p.2.property,hp⟩)
  let K : Set D := (univ:Set N) ×ˢ ({⟨0,by simp⟩}:Set (Ici (0:ℝ)))
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hKi : InjOn F K := by
    rintro ⟨n,t⟩ ⟨_,ht⟩ ⟨m,s⟩ ⟨_,hs⟩ he
    obtain rfl := mem_singleton_iff.mp ht
    obtain rfl := mem_singleton_iff.mp hs
    have heq : L (n,0)=L (m,0) := he
    rw [hzero,hzero] at heq
    exact Prod.ext (hb heq) rfl
  obtain ⟨W,hWo,hKW,hWi⟩ := hKi.exists_isOpen_superset hK
    (by
      rintro ⟨n,t⟩ ⟨_,ht⟩
      obtain rfl := mem_singleton_iff.mp ht
      exact (hFc _ hε).continuousAt (hSo.mem_nhds hε))
    (by
      rintro ⟨n,t⟩ ⟨_,ht⟩
      obtain rfl := mem_singleton_iff.mp ht
      obtain ⟨U,hU,hnU,hUi⟩ := hlocal n
      refine ⟨S ∩ j ⁻¹' U,(hSo.inter (hU.preimage hj)).mem_nhds ⟨hε,hnU⟩,?_⟩
      intro p hp q hq he
      have hep : f (F p)=ray (j p) := hphys p.1 p.2 ⟨p.2.property,hp.1⟩
      have heq : f (F q)=ray (j q) := hphys q.1 q.2 ⟨q.2.property,hq.1⟩
      have hjpq : j p=j q := hUi hp.2 hq.2 (hep.symm.trans ((congrArg f he).trans heq))
      have heq : (p.1,(p.2:ℝ))=(q.1,(q.2:ℝ)) := hjpq
      exact Prod.ext (Prod.mk.inj heq).1 (Subtype.ext (Prod.mk.inj heq).2))
  obtain ⟨B,T,_,hT,hB,hzeroT,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hWo hKW
  obtain ⟨r,hr,hrT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hzeroT (mem_singleton (⟨0,by simp⟩:Ici (0:ℝ)))))
  refine ⟨min r ε,lt_min hr hε,min_le_right _ _,?_⟩
  intro p hp q hq he
  have hpin : (p.1,(⟨p.2,hp.2.1⟩:Ici (0:ℝ)))∈W := by
    apply hBT
    refine ⟨hB (mem_univ _),hrT ?_⟩
    change dist p.2 0<r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hp.2.1]
    exact hp.2.2.trans_le (min_le_left _ _)
  have hqin : (q.1,(⟨q.2,hq.2.1⟩:Ici (0:ℝ)))∈W := by
    apply hBT
    refine ⟨hB (mem_univ _),hrT ?_⟩
    change dist q.2 0<r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hq.2.1]
    exact hq.2.2.trans_le (min_le_left _ _)
  have heq := hWi hpin hqin he
  exact Prod.ext (Prod.mk.inj heq).1 (congrArg Subtype.val (Prod.mk.inj heq).2)

namespace ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

omit [T2Space N] in
/-- Compactness supplies an actual positive curvature radius for the induced
normal of a single raw immersion. -/
theorem exists_inducedNormal_curvatureBound
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃κ:ℝ,0<κ ∧ g.CurvatureBound (u.inducedNormal hR g hb) κ := by
  obtain ⟨κ,hκ,hc⟩ := u.exists_uniform_inducedNormal_curvatureBound
    (IP:=𝓡 (d-1)) hR (fun _ : N => g) (fun _ => hb)
    (g.map.contMDiff.comp contMDiff_snd)
  exact ⟨κ,hκ,fun x v => hc x x v⟩

variable [T2Space M]

/-- Every raw immersion with the reference source boundary admits a smooth,
source-injective positive inward normal strip. The map, its smoothness and
its injectivity are all constructed from the raw immersion. -/
theorem exists_uniform_smooth_injective_normal_lift
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃(ε:ℝ)(L:N×ℝ→M), 0<ε ∧
      ContMDiffOn ((𝓡 (d-1)).prod (𝓘(ℝ,ℝ))) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε) ∧
      InjOn L (univ ×ˢ Ico 0 ε) ∧
      (∀n,L (n,0)=g.boundary.inclusion n) ∧
      ∀n,∀t∈Ico 0 ε,L (n,t)∈u.chart.target ∧
        g.map (L (n,t))=g.boundaryMap n-t • (u.inducedNormal hR g hb).map n := by
  obtain ⟨ε,L,W,hε,_,_,_,hLc,hzero,hphys⟩ := u.exists_uniform_normal_lift hR g hb
  have hLs := u.contMDiffOn_normal_lift hR g hb isOpen_univ hLc
    (fun p hp => (hphys p.1 p.2 hp.2).2.1)
    (fun p hp => (hphys p.1 p.2 hp.2).2.2)
  obtain ⟨κ,hκ,hcurv⟩ := u.exists_inducedNormal_curvatureBound hR g hb
  obtain ⟨δ,hδ,hδε,hLi⟩ := exists_injective_inward_strip g.map g.boundary.inclusion
    g.boundary.embedding.injective
    (fun p => g.boundaryMap p.1-p.2 • (u.inducedNormal hR g hb).map p.1)
    hε L hLc hzero (fun n t ht => (hphys n t ht).2.2)
    (fun n => WorkingCollar.signedNormalTube_injOn_open hcurv hκ n 0 (by simpa using hκ))
  refine ⟨δ,L,hδ,hLs.mono ?_,hLi,hzero,?_⟩
  · intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans_le hδε⟩
  · intro n t ht
    exact (hphys n t ⟨ht.1,ht.2.trans_le hδε⟩).2

/-- Restricting the constructed strip gives a genuine closed source embedding
of the compact boundary times a positive closed depth interval. -/
theorem exists_uniform_closed_normal_embedding
    (u:f.InnerNormalCollar normal R) (hR:0<R)
    (g:ImmersedRegion d M N) (hb:f.boundary=g.boundary) :
    ∃(ε:ℝ)(L:N×ℝ→M), 0<ε ∧
      ContMDiffOn ((𝓡 (d-1)).prod (𝓘(ℝ,ℝ))) (𝓡∂ d) ∞ L (univ ×ˢ Icc 0 ε) ∧
      IsClosedEmbedding (fun p:N×Icc (0:ℝ) ε => L (p.1,p.2)) ∧
      (∀n,L (n,0)=g.boundary.inclusion n) ∧
      ∀n,∀t∈Icc 0 ε,L (n,t)∈u.chart.target ∧
        g.map (L (n,t))=g.boundaryMap n-t • (u.inducedNormal hR g hb).map n := by
  obtain ⟨ε,L,hε,hLs,hLi,hzero,hphys⟩ := u.exists_uniform_smooth_injective_normal_lift hR g hb
  have hsub : (univ:Set N) ×ˢ Icc 0 (ε/2) ⊆ univ ×ˢ Ico 0 ε := by
    intro p hp
    exact ⟨hp.1,hp.2.1,hp.2.2.trans_lt (by linarith)⟩
  have hLc : Continuous (fun p:N×Icc (0:ℝ) (ε/2) => L (p.1,p.2)) :=
    hLs.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun p => hsub ⟨mem_univ _,p.2.property⟩)
  have hLin : Function.Injective (fun p:N×Icc (0:ℝ) (ε/2) => L (p.1,p.2)) := by
    intro p q he
    have hh := hLi (hsub ⟨mem_univ _,p.2.property⟩)
      (hsub ⟨mem_univ _,q.2.property⟩) he
    exact Prod.ext (Prod.mk.inj hh).1 (Subtype.ext (Prod.mk.inj hh).2)
  refine ⟨ε/2,L,by positivity,hLs.mono hsub,hLc.isClosedEmbedding hLin,hzero,?_⟩
  intro n t ht
  exact hphys n t ⟨ht.1,ht.2.trans_lt (by linarith)⟩

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.exists_injective_inward_strip,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_inducedNormal_curvatureBound,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_smooth_injective_normal_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_closed_normal_embedding] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
