import ExtendibilityPaper.Geometry.RawFamilyLocalNormalLift
import ExtendibilityPaper.Geometry.ImmersionTopology
import Mathlib.Topology.Separation.Hausdorff

/-! Continuous local inward lifts glue along a compact boundary while retaining
its source label. Different physical sheets are never identified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- Compactness and local injectivity provide one open source relation that
separates the chosen sheet over every boundary label. -/
theorem exists_open_source_relation
    {N M Y : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
    (f : M→Y) (hf : Continuous f) (hi : IsLocallyInjective f)
    (b : N→M) (hb : Continuous b) :
    ∃W : Set (N×M), IsOpen W ∧ (∀n, (n,b n)∈W) ∧
      ∀n, InjOn f {m | (n,m)∈W} := by
  let Ψ : N×M→N×Y := fun p => (p.1,f p.2)
  let K : Set (N×M) := range (fun n => (n,b n))
  have hK : IsCompact K := isCompact_range (continuous_id.prodMk hb)
  have hKi : InjOn Ψ K := by
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩ h
    have hn : n=m := congrArg Prod.fst h
    subst m
    rfl
  have hΨ : Continuous Ψ := continuous_fst.prodMk (hf.comp continuous_snd)
  obtain ⟨W,hWo,hKW,hWi⟩ := hKi.exists_isOpen_superset hK
    (fun _ _ => hΨ.continuousAt) (by
      rintro ⟨n,m⟩ _
      obtain ⟨U,hU,hmU,hUi⟩ := hi m
      refine ⟨univ ×ˢ U,(isOpen_univ.prod hU).mem_nhds ⟨mem_univ _,hmU⟩,?_⟩
      intro p hp q hq he
      have heq : (p.1,f p.2)=(q.1,f q.2) := he
      exact Prod.ext (Prod.mk.inj heq).1 (hUi hp.2 hq.2 (Prod.mk.inj heq).2))
  refine ⟨W,hWo,fun n => hKW (mem_range_self n),?_⟩
  intro n x hx y hy hxy
  exact congrArg Prod.snd (hWi hx hy (Prod.ext rfl hxy))

/-- Locally constructed continuous half-strip lifts glue into one uniform
strip. The only uniqueness input is actual local injectivity of the physical
map; retaining the boundary label preserves overlapping physical sheets. -/
theorem exists_uniform_continuous_inward_lift
    {N M Y : Type*} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
    (f : M→Y) (hf : Continuous f) (hi : IsLocallyInjective f)
    (b : N→M) (hb : Continuous b) (ray : N×ℝ→Y)
    (margin : Set M) (hmargin : IsOpen margin) (hbmargin : ∀n,b n∈margin)
    (hlocal : ∀n, ∃(U:Set N)(ε:ℝ)(L:N×ℝ→M), IsOpen U ∧ n∈U ∧ 0<ε ∧
      ContinuousOn L (U ×ˢ Ico 0 ε) ∧ (∀x∈U,L (x,0)=b x) ∧
      ∀x∈U,∀t∈Ico 0 ε,f (L (x,t))=ray (x,t)) :
    ∃(ε:ℝ)(L:N×ℝ→M)(W:Set (N×M)), 0<ε ∧ IsOpen W ∧
      (∀n,(n,b n)∈W) ∧ (∀n,InjOn f {m | (n,m)∈W}) ∧
      ContinuousOn L (univ ×ˢ Ico 0 ε) ∧ (∀n,L (n,0)=b n) ∧
      ∀n,∀t∈Ico 0 ε,(n,L (n,t))∈W ∧ L (n,t)∈margin ∧ f (L (n,t))=ray (n,t) := by
  classical
  obtain ⟨W₀,hW₀o,hW₀b,hW₀i⟩ := exists_open_source_relation f hf hi b hb
  let W : Set (N×M) := W₀ ∩ univ ×ˢ margin
  have hWo : IsOpen W := hW₀o.inter (isOpen_univ.prod hmargin)
  have hWb (n:N) : (n,b n)∈W := ⟨hW₀b n,mem_univ _,hbmargin n⟩
  have hWi (n:N) : InjOn f {m | (n,m)∈W} := fun _ hx _ hy he =>
    hW₀i n hx.1 hy.1 he
  choose U ε L hU hnU hε hLc hLzero hLphys using hlocal
  let D := N×Ici (0:ℝ)
  let S : N→Set D := fun n => {p | p.1∈U n ∧ (p.2:ℝ)<ε n}
  let Λ : N→D→M := fun n p => L n (p.1,p.2)
  have hSo (n:N) : IsOpen (S n) :=
    (hU n).preimage continuous_fst |>.inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hΛc (n:N) : ContinuousOn (Λ n) (S n) := by
    apply (hLc n).comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd)).continuousOn
    intro p hp
    exact ⟨hp.1,p.2.property,hp.2⟩
  let V : N→Set D := fun n => S n ∩ (fun p => (p.1,Λ n p)) ⁻¹' W
  have hVo (n:N) : IsOpen (V n) :=
    (continuousOn_fst.prodMk (hΛc n)).isOpen_inter_preimage (hSo n) hWo
  have hVbase (n:N) : (n,(⟨0,by simp⟩:Ici (0:ℝ)))∈V n := by
    refine ⟨⟨hnU n,hε n⟩,?_⟩
    change (n,L n (n,0))∈W
    rw [hLzero n n (hnU n)]
    exact hWb n
  have hVphys (n:N) (p:D) (hp:p∈V n) : f (Λ n p)=ray (p.1,p.2) :=
    hLphys n p.1 hp.1.1 p.2 ⟨p.2.property,hp.1.2⟩
  let O : Set D := ⋃n,V n
  have hOo : IsOpen O := isOpen_iUnion hVo
  let J : D→M := fun p => if hp:∃n,p∈V n then Λ hp.choose p else b p.1
  have hJ_eq (n:N) : EqOn J (Λ n) (V n) := by
    intro p hp
    have he : ∃m,p∈V m := ⟨n,hp⟩
    dsimp only [J]
    rw [dite_eq_left he]
    exact hWi p.1 he.choose_spec.2 hp.2
      ((hVphys _ p he.choose_spec).trans (hVphys n p hp).symm)
  have hJc : ContinuousOn J O := by
    apply (continuousOn_iUnion_iff_of_isOpen hVo).mpr
    intro n
    exact ((hΛc n).mono inter_subset_left).congr (hJ_eq n)
  have hJspec (p:D) (hp:p∈O) : (p.1,J p)∈W ∧ f (J p)=ray (p.1,p.2) := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hp
    rw [hJ_eq n hn]
    exact ⟨hn.2,hVphys n p hn⟩
  have hJzero (n:N) : J (n,(⟨0,by simp⟩:Ici (0:ℝ)))=b n := by
    rw [hJ_eq n (hVbase n)]
    exact hLzero n n (hnU n)
  have hzeroO : (univ:Set N) ×ˢ ({⟨0,by simp⟩}:Set (Ici (0:ℝ))) ⊆ O := by
    rintro ⟨n,t⟩ ⟨_,ht⟩
    obtain rfl := mem_singleton_iff.mp ht
    exact mem_iUnion.mpr ⟨n,hVbase n⟩
  obtain ⟨B,T,_,hT,hB,hzeroT,hBT⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hOo hzeroO
  obtain ⟨δ,hδ,hδT⟩ := Metric.mem_nhds_iff.mp
    (hT.mem_nhds (hzeroT (mem_singleton (⟨0,by simp⟩:Ici (0:ℝ)))))
  let clamp : N×ℝ→D := fun p => (p.1,⟨max 0 p.2,(show 0≤max 0 p.2 from le_max_left _ _)⟩)
  have hclamp : Continuous clamp := continuous_fst.prodMk
    ((continuous_const.max continuous_snd).subtype_mk _)
  have hclampO : MapsTo clamp (univ ×ˢ Ico 0 δ) O := by
    intro p hp
    apply hBT
    refine ⟨hB (mem_univ _),hδT ?_⟩
    change dist (max 0 p.2) 0<δ
    rw [max_eq_right hp.2.1,Real.dist_eq,sub_zero,abs_of_nonneg hp.2.1]
    exact hp.2.2
  refine ⟨δ,J∘clamp,W,hδ,hWo,hWb,hWi,hJc.comp hclamp.continuousOn hclampO,?_,?_⟩
  · intro n
    simpa only [Function.comp_apply,clamp,max_self] using hJzero n
  · intro n t ht
    have hh := hJspec (clamp (n,t)) (hclampO ⟨mem_univ _,ht⟩)
    have hh' : (n,(J∘clamp) (n,t))∈W ∧ f ((J∘clamp) (n,t))=ray (n,t) := by
      simpa only [Function.comp_apply,clamp,max_eq_right ht.1] using hh
    exact ⟨hh'.1,hh'.1.2.2,hh'.2⟩

namespace ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}

/-- One positive normal-ray strip exists for the raw immersion along the
whole compact source boundary. Its continuous lift remembers the original
source sheet even if the physical boundary intersects itself. -/
theorem exists_uniform_normal_lift
    (u : f.InnerNormalCollar normal R) (hR : 0<R)
    (g : ImmersedRegion d M N) (hb : f.boundary=g.boundary) :
    ∃(ε:ℝ)(L:N×ℝ→M)(W:Set (N×M)), 0<ε ∧ IsOpen W ∧
      (∀n,(n,g.boundary.inclusion n)∈W) ∧
      (∀n,InjOn g.map {m | (n,m)∈W}) ∧
      ContinuousOn L (univ ×ˢ Ico 0 ε) ∧
      (∀n,L (n,0)=g.boundary.inclusion n) ∧
      ∀n,∀t∈Ico 0 ε,(n,L (n,t))∈W ∧ L (n,t)∈u.chart.target ∧
        g.map (L (n,t))=g.boundaryMap n-t • (u.inducedNormal hR g hb).map n := by
  apply exists_uniform_continuous_inward_lift g.map g.map.contMDiff.continuous
    g.isLocallyInjective g.boundary.inclusion g.boundary.inclusion.contMDiff.continuous
    (fun p => g.boundaryMap p.1-p.2 • (u.inducedNormal hR g hb).map p.1)
    u.chart.target u.chart.open_target
  · intro n
    rw [←hb,←u.boundary_eq]
    exact u.chart.map_source (u.boundary_mem_source hR n)
  · intro n
    obtain ⟨U,ε,L,hU,hnU,hε,hLc,hzero,hphys⟩ := u.exists_local_normal_lift hR g hb n
    exact ⟨U,ε,L,hU,hnU,hε,hLc,hzero,fun x hx t ht => (hphys x hx t ht).2⟩

end ImmersedRegion.InnerNormalCollar

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.exists_open_source_relation,
      ``ExtendibilityPaper.Geometry.exists_uniform_continuous_inward_lift,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.exists_uniform_normal_lift] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
