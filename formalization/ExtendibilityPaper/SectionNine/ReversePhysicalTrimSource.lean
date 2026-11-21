import ExtendibilityPaper.Geometry.WorkingCollarInwardSmooth
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut
import ExtendibilityPaper.SectionNine.ReversePhysicalTrimDepth

/-! Trim precisely the selected boundary components of an immersed bridge
in its own material coordinates.  Other sheets may have coinciding
physical images. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
open Set Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
 [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space M]
 {f : ImmersedRegion d M N} {normal : f.UnitNormal} {R : ℝ}
 (u : f.InnerNormalCollar normal R) (Z : Set N)

private abbrev Param (N : Type*) := N × EuclideanHalfSpace 1
private abbrev depth (p : Param N) := ImmersedRegion.collarParameter p
private abbrev model (d : ℕ) := (𝓡 (d-1)).prod (𝓡∂ 1)

private theorem depth_smooth : ContMDiff (model d) 𝓘(ℝ,ℝ) ∞ (depth : Param N → ℝ) :=
  ((PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp (𝓡∂ 1).contMDiff).comp contMDiff_snd

private def trimOpen := u.chart '' {p | p.1∈Z ∧ depth p<R}

private theorem trimOpen_isOpen (hz : IsOpen Z) : IsOpen (trimOpen u Z) :=
  u.chart.isOpen_image_of_subset_source ((hz.preimage continuous_fst).inter
    (isOpen_lt (depth_smooth (d:=d)).continuous continuous_const))
    (fun p hp => u.source_eq.symm ▸ hp.2)

private theorem chart_mem_iff (p : Param N) (hp : depth p<R) :
    u.chart p∈trimOpen u Z ↔ p.1∈Z := by
  constructor
  · rintro ⟨q,hq,he⟩
    have eq : q=p := u.chart.injOn (u.source_eq.symm ▸ hq.2) (u.source_eq.symm ▸ hp) he
    exact eq ▸ hq.1
  · exact fun h => ⟨p,⟨h,hp⟩,rfl⟩

private theorem trimOpen_subset : trimOpen u Z⊆u.chart.target := by
  rintro _ ⟨p,hp,rfl⟩
  exact u.chart.map_source (u.source_eq.symm ▸ hp.2)

private def supportSlab (b : ℝ) := u.chart '' {p | p.1∈Z ∧ depth p≤b}

private theorem slab_closed (hz : IsClosed Z) {b : ℝ} (hbR : b<R) :
    IsClosed (supportSlab u Z b) := by
  let F (p : N×ℝ) : Param N := (p.1,inwardHalf p.2)
  have hF : Continuous F := continuous_fst.prodMk (continuous_inwardHalf.comp continuous_snd)
  have hK : F '' (Z ×ˢ Icc 0 b) = {p : Param N | p.1∈Z ∧ depth p≤b} := by
    ext ⟨n,t⟩
    constructor
    · rintro ⟨⟨n',s⟩,h,he⟩
      rw [←he]
      exact ⟨h.1, by change max 0 s≤b; rw [max_eq_right h.2.1]; exact h.2.2⟩
    · intro h
      exact ⟨(n,t.val 0),⟨h.1,t.property,h.2⟩,Prod.ext rfl (inwardHalf_of_half t)⟩
  have hcompact := (hz.isCompact.prod (isCompact_Icc (a:=(0:ℝ)) (b:=b))).image hF
  rw [hK] at hcompact
  exact (hcompact.image_of_continuousOn (u.chart.continuousOn.mono fun p hp =>
    u.source_eq.symm ▸ hp.2.trans_lt hbR)).isClosed

private def changeDepth (h : ℝ ≃ₘ[ℝ] ℝ) (p : Param N) : Param N := (p.1,inwardHalf (h (depth p)))

private theorem change_smooth (h : ℝ ≃ₘ[ℝ] ℝ) (m : StrictMono h) (h₀ : 0≤h 0) :
    ContMDiff (model d) (model d) ∞ (changeDepth (N:=N) h) := by
  apply contMDiff_fst.prodMk
  apply contMDiffOn_univ.mp
  apply InwardSmooth.contMDiffOn_inwardHalf.comp (h.contMDiff.comp depth_smooth).contMDiffOn
  exact fun p _ => h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg p))

private def trim (h : ℝ ≃ₘ[ℝ] ℝ) (x : M) : M := by
  classical
  exact if x∈trimOpen u Z then u.chart (changeDepth h (u.chart.symm x)) else x

private theorem trim_chart (h : ℝ ≃ₘ[ℝ] ℝ) {p : Param N} (hz : p.1∈Z) (hp : depth p<R) :
    trim u Z h (u.chart p)=u.chart (changeDepth h p) := by
  classical
  have hS : p∈u.chart.source := by rw [u.source_eq]; exact hp
  simp only [trim,if_pos ((chart_mem_iff u Z p hp).mpr hz),u.chart.left_inv hS]

private theorem trim_outside_slab (h : ℝ ≃ₘ[ℝ] ℝ) {b : ℝ} (fix : ∀ t, b≤|t| → h t=t)
    {x : M} (hx : x∉supportSlab u Z b) : trim u Z h x=x := by
  classical
  by_cases hT : x∈trimOpen u Z
  · obtain ⟨p,hp,rfl⟩ := hT
    rw [trim_chart u Z h hp.1 hp.2]
    have hdep : b<depth p := lt_of_not_ge (fun hh => hx ⟨p,⟨hp.1,hh⟩,rfl⟩)
    have eq := fix (depth p) (hdep.le.trans (le_abs_self _))
    congr 1
    apply Prod.ext
    · rfl
    change inwardHalf (h (depth p))=p.2
    rw [eq]
    exact inwardHalf_of_half p.2
  · simp [trim,hT]

private theorem trim_smooth (hz : IsClopen Z) {b : ℝ} (hbR : b<R)
    (h : ℝ ≃ₘ[ℝ] ℝ) (m : StrictMono h) (h₀ : 0≤h 0) (fix : ∀t,b≤|t| → h t=t) :
    ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (trim u Z h) := by
  have hRfix := fix R (hbR.le.trans (le_abs_self _))
  have hm {p : Param N} (hp : p∈u.chart.source) : changeDepth h p∈u.chart.source := by
    rw [u.source_eq] at hp ⊢
    change max 0 (h (depth p))<R
    rw [max_eq_right (h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg p)))]
    exact hRfix ▸ m hp
  intro x
  by_cases hT : x∈trimOpen u Z
  · have ho := trimOpen_isOpen u Z hz.isOpen
    have hs := u.smooth.comp ((change_smooth h m h₀).contMDiffOn.comp u.smooth_symm
      (fun p hp => u.chart.map_target hp)) (fun p hp => hm (u.chart.map_target hp))
    have hv := hs.contMDiffAt (u.chart.open_target.mem_nhds (trimOpen_subset u Z hT))
    apply hv.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hT] with y hy
    simp [trim,hy,Function.comp_def]
  · have hxc : x∉supportSlab u Z b := by
      rintro ⟨p,hp,rfl⟩
      exact hT ⟨p,⟨hp.1,hp.2.trans_lt hbR⟩,rfl⟩
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(slab_closed u Z hz.isClosed hbR).isOpen_compl.mem_nhds hxc] with y hy
    exact trim_outside_slab u Z h fix hy

private theorem change_source {h : ℝ ≃ₘ[ℝ] ℝ} (m : StrictMono h) (h₀ : 0≤h 0) (hR : h R=R)
    {p : Param N} (hp : depth p<R) : changeDepth h p∈u.chart.source := by
  rw [u.source_eq]
  change max 0 (h (depth p))<R
  rw [max_eq_right (h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg p)))]
  exact hR ▸ m hp

private theorem change_injective {h : ℝ ≃ₘ[ℝ] ℝ} (m : StrictMono h) (h₀ : 0≤h 0) :
    Injective (changeDepth (N:=N) h) := by
  intro p q eq
  have hs := congrArg depth eq
  change max 0 (h (depth p))=max 0 (h (depth q)) at hs
  rw [max_eq_right (h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg p))),
    max_eq_right (h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg q)))] at hs
  apply Prod.ext
  · change (changeDepth h p).1=(changeDepth h q).1
    exact congrArg Prod.fst eq
  · exact (inwardHalf_of_half p.2).symm.trans
      ((congrArg inwardHalf (h.injective hs)).trans (inwardHalf_of_half q.2))

private theorem trim_injective {h : ℝ ≃ₘ[ℝ] ℝ} (m : StrictMono h) (h₀ : 0≤h 0) (hR : h R=R) :
    Injective (trim u Z h) := by
  classical
  have mov {x : M} (hx : x∈trimOpen u Z) : trim u Z h x∈trimOpen u Z := by
    obtain ⟨p,hp,rfl⟩ := hx
    rw [trim_chart u Z h hp.1 hp.2]
    have hs := change_source u m h₀ hR hp.2
    rw [u.source_eq] at hs
    exact ⟨changeDepth h p,⟨hp.1,hs⟩,rfl⟩
  intro x y he
  by_cases hx : x∈trimOpen u Z <;> by_cases hy : y∈trimOpen u Z
  · obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    rw [trim_chart u Z h hp.1 hp.2,trim_chart u Z h hq.1 hq.2] at he
    exact congrArg u.chart (change_injective m h₀
      (u.chart.injOn (change_source u m h₀ hR hp.2) (change_source u m h₀ hR hq.2) he))
  · have k := mov hx
    rw [he,show trim u Z h y=y by simp [trim,hy]] at k
    exact (hy k).elim
  · have k := mov hy
    rw [←he,show trim u Z h x=x by simp [trim,hx]] at k
    exact (hx k).elim
  · simpa [trim,hx,hy] using he

private theorem trim_image {h : ℝ ≃ₘ[ℝ] ℝ} (m : StrictMono h) (h₀ : 0≤h 0) (hR : h R=R)
    (hd : h 0<R) :
    range (trim u Z h)=selectedDeepOriginal u Zᶜ (h 0) := by
  classical
  ext x
  constructor
  · rintro ⟨y,rfl⟩ ⟨q,hq,eq⟩
    have hqZ : q.1∈Z := not_not.mp hq.1
    have hqS : q∈u.chart.source := by rw [u.source_eq]; exact hq.2.trans hd
    by_cases hy : y∈trimOpen u Z
    · obtain ⟨p,hp,rfl⟩ := hy
      rw [trim_chart u Z h hp.1 hp.2] at eq
      have ep := u.chart.injOn hqS (change_source u m h₀ hR hp.2) eq
      have dep := congrArg depth ep
      change depth q=max 0 (h (depth p)) at dep
      apply not_le_of_gt hq.2
      change h 0≤depth q
      rw [dep]
      exact (m.monotone (ImmersedRegion.collarParameter_nonneg p)).trans (le_max_right _ _)
    · have hz := (chart_mem_iff u Z q (hq.2.trans hd)).mpr hqZ
      rw [eq,show trim u Z h y=y by simp [trim,hy]] at hz
      exact hy hz
  · intro hx
    by_cases hT : x∈trimOpen u Z
    · obtain ⟨p,hp,rfl⟩ := hT
      have lo : h 0≤depth p := le_of_not_gt (fun ht => hx ⟨p,⟨not_not.mpr hp.1,ht⟩,rfl⟩)
      let t := h.symm (depth p)
      have ht : h t=depth p := h.apply_symm_apply _
      have ht₀ : 0≤t := m.le_iff_le.mp (ht.symm ▸ lo)
      have htR : t<R := m.lt_iff_lt.mp (by rw [ht,hR]; exact hp.2)
      let q : Param N := (p.1,inwardHalf t)
      have hq : depth q=t := max_eq_right ht₀
      refine ⟨u.chart q,?_⟩
      rw [trim_chart u Z h (p:=q) hp.1 (hq.trans_lt htR)]
      apply congrArg u.chart
      apply Prod.ext
      · rfl
      · change inwardHalf (h (depth q))=p.2
        rw [hq,ht]
        exact inwardHalf_of_half p.2
    · exact ⟨x,by simp [trim,hT]⟩

private theorem change_derivative (h : ℝ ≃ₘ[ℝ] ℝ) (m : StrictMono h) (h₀ : 0≤h 0) (p : Param N) :
    Injective (mfderiv (model d) (model d) (changeDepth h) p) := by
  let J := (𝓡 (d-1)).prod (𝓡 1)
  let probe : Param N → N × Ambient 1 := Prod.map id (𝓡∂ 1)
  let undo (q : Param N) : N × Ambient 1 := (q.1,InwardSmooth.realAxis (h.symm (depth q)))
  have su : ContMDiff (model d) J ∞ undo := contMDiff_fst.prodMk
    (InwardSmooth.realAxis.contDiff.contMDiff.comp (h.symm.contMDiff.comp depth_smooth))
  have inv : undo ∘ changeDepth h=probe := by
    funext q
    apply Prod.ext
    · rfl
    · change InwardSmooth.realAxis (h.symm (max 0 (h (depth q))))=(q.2.val : Ambient 1)
      rw [max_eq_right (h₀.trans (m.monotone (ImmersedRegion.collarParameter_nonneg q))),h.symm_apply_apply]
      ext i
      obtain rfl : i=0 := Subsingleton.elim _ _
      rfl
  have hh : Injective (mfderiv (model d) J probe p) := by
    dsimp only [J,probe,model]
    rw [mfderiv_prodMap (mdifferentiableAt_id (I:=𝓡 (d-1))) (𝓡∂ 1).mdifferentiableAt,
      mfderiv_id,(𝓡∂ 1).hasMFDerivAt.mfderiv]
    exact fun _ _ eq => eq
  rw [←inv,mfderiv_comp p (su.mdifferentiableAt (by simp)) ((change_smooth h m h₀).mdifferentiableAt (by simp))] at hh
  exact fun _ _ eq => hh (congrArg (mfderiv (model d) J undo (changeDepth h p)) eq)

private theorem trim_derivative (hz : IsClopen Z) {b : ℝ} (hbR : b<R)
    (h : ℝ ≃ₘ[ℝ] ℝ) (m : StrictMono h) (h₀ : 0≤h 0) (fix : ∀ t,b≤|t| → h t=t) (x : M) :
    Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (trim u Z h) x) := by
  classical
  let c : PartialDiffeomorph (model d) (𝓡∂ d) (Param N) M ∞ := {
    toPartialEquiv := u.chart.toPartialEquiv
    open_source := u.chart.open_source, open_target := u.chart.open_target
    contMDiffOn_toFun := u.smooth, contMDiffOn_invFun := u.smooth_symm }
  by_cases hT : x∈trimOpen u Z
  · have hx : x∈u.chart.target := trimOpen_subset u Z hT
    have hpS := u.chart.map_target hx
    have hp : depth (u.chart.symm x)<R := by rw [u.source_eq] at hpS; exact hpS
    have hs := change_source u m h₀ (fix R (hbR.le.trans (le_abs_self _))) hp
    have he : trim u Z h =ᶠ[𝓝 x] u.chart ∘ (changeDepth h ∘ u.chart.symm) := by
      filter_upwards [(trimOpen_isOpen u Z hz.isOpen).mem_nhds hT] with y hy
      simp [trim,hy,Function.comp_def]
    have dc := u.smooth.contMDiffAt (u.chart.open_source.mem_nhds hs)
    have di := u.smooth_symm.contMDiffAt (u.chart.open_target.mem_nhds hx)
    have dh := (change_smooth (d:=d) h m h₀).mdifferentiableAt (by simp) (x:=u.chart.symm x)
    rw [he.mfderiv_eq,mfderiv_comp x (dc.mdifferentiableAt (by simp)) (dh.comp x (di.mdifferentiableAt (by simp))),
      mfderiv_comp x dh (di.mdifferentiableAt (by simp))]
    have l₁ : IsLocalDiffeomorphAt (model d) (𝓡∂ d) ∞ u.chart (changeDepth h (u.chart.symm x)) :=
      ⟨c,hs,fun _ _ => rfl⟩
    have l₂ : IsLocalDiffeomorphAt (𝓡∂ d) (model d) ∞ u.chart.symm x :=
      ⟨c.symm,hx,fun _ _ => rfl⟩
    exact (l₁.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((change_derivative (d:=d) h m h₀ _).comp
        (l₂.mfderivToContinuousLinearEquiv (by simp)).injective)
  · have hxc : x∉supportSlab u Z b := fun ⟨p,hp,he⟩ => hT ⟨p,⟨hp.1,hp.2.trans_lt hbR⟩,he⟩
    have he : trim u Z h =ᶠ[𝓝 x] id := by
      filter_upwards [(slab_closed u Z hz.isClosed hbR).isOpen_compl.mem_nhds hxc] with y hy
      exact trim_outside_slab u Z h fix hy
    rw [he.mfderiv_eq,mfderiv_id]
    exact injective_id

/-- The original smooth source parametrizes its trimmed material by a
smooth embedding. Its complete selected near-boundary normal segments
are translated rigidly in the old collar. -/
theorem exists_marked_source_trim [CompactSpace M] (hz : IsClopen Z) {δ w b : ℝ}
    (hδ : 0<δ) (hw : 0<w) (hb : δ+w<b) (hbR : b<R) :
    ∃ F : M → M, ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ F ∧ IsClosedEmbedding F ∧
      (∀ x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) F x)) ∧
      range F=selectedDeepOriginal u Zᶜ δ ∧
      (∀ p : N×EuclideanHalfSpace 1, p.1∈Z → ImmersedRegion.collarParameter p≤w →
        F (u.chart p)=u.chart (p.1,inwardHalf (ImmersedRegion.collarParameter p+δ))) ∧
      ∀ y, y∉u.chart '' {p | p.1∈Z ∧ ImmersedRegion.collarParameter p≤b} → F y=y := by
  obtain ⟨h,m,shift,fix,_⟩ := exists_trim_depth hδ hw hb
  have h₀ : h 0=δ := by
    simpa using shift 0 (show (0:ℝ)∈Icc (-w) w from ⟨by linarith,hw.le⟩)
  have hR := fix R (hbR.le.trans (le_abs_self _))
  refine ⟨trim u Z h,trim_smooth u Z hz hbR h m (h₀.symm ▸ hδ.le) fix,
    ((trim_smooth u Z hz hbR h m (h₀.symm ▸ hδ.le) fix).continuous.isClosedEmbedding
      (trim_injective u Z m (h₀.symm ▸ hδ.le) hR)),trim_derivative u Z hz hbR h m (h₀.symm ▸ hδ.le) fix,?_,?_,fun y hy => trim_outside_slab u Z h fix hy⟩
  · simpa only [h₀] using trim_image u Z m (h₀.symm ▸ hδ.le) hR (show h 0<R by rw [h₀]; linarith)
  · intro p hp ht
    rw [trim_chart u Z h hp (ht.trans_lt (by linarith))]
    have hf := shift (depth p) ⟨by linarith [ImmersedRegion.collarParameter_nonneg p],ht⟩
    change u.chart (p.1,inwardHalf (h (depth p)))=_
    rw [hf]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_marked_source_trim do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
