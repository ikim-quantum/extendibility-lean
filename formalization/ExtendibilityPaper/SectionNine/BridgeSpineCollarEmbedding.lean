import ExtendibilityPaper.SectionNine.BridgeSpineCollarInterpolation
import ExtendibilityPaper.Geometry.ImmersionTopology
import ExtendibilityPaper.SectionNine.BridgeFrameEndNormalMatch

/-! A single embedded collar for the full boundary interpolation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry ImmersedRegion InnerNormalCollar

private theorem injective_near_compact_face {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (F : X → Y) (hc : Continuous F)
    {K : Set X} (compact : IsCompact K) (inj : InjOn F K)
    (localInj : ∀ x ∈ K, ∃ V ∈ 𝓝 x, InjOn F V) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ InjOn F U := by
  let S := {z : X × X | F z.1 = F z.2 → z.1 = z.2}
  have sub : K ×ˢ K ⊆ interior S := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases he : x=y
    · subst y
      obtain ⟨V,hV,hi⟩ := localInj x hx
      exact mem_of_superset (prod_mem_nhds hV hV) (fun z hz => hi hz.1 hz.2)
    · have hne : F x ≠ F y := fun h => he (inj hx hy h)
      have ho : IsOpen {z : X × X | F z.1 ≠ F z.2} :=
        (isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)).isOpen_compl
      exact mem_of_superset (ho.mem_nhds hne) (fun _ hz h => (hz h).elim)
  obtain ⟨U,V,hu,hv,hU,hV,cover⟩ := generalized_tube_lemma compact compact isOpen_interior sub
  exact ⟨U ∩ V,hu.inter hv,subset_inter hU hV,fun x hx y hy =>
    interior_subset (cover (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩))⟩

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

private theorem local_injective_spacetime (H : ℝ → M → Ambient d)
    (smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H))
    (p : ℝ × M) (reg : Injective (mfderiv (𝓡∂ d) (𝓡 d) (H p.1) p.2)) :
    ∃ V ∈ 𝓝 p, InjOn (fun z : ℝ × M => (z.1,H z.1 z.2)) V := by
  let I := 𝓘(ℝ,ℝ).prod (𝓡∂ d)
  let J := 𝓘(ℝ,ℝ).prod (𝓡 d)
  let F (z : ℝ × M) := (z.1,H z.1 z.2)
  have hs : ContMDiff I J ∞ F := contMDiff_fst.prodMk smooth
  have hi : Injective (mfderiv I J F p) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,v⟩ he
    change mfderiv _ _ (fun z : ℝ × M => (z.1,uncurry H z)) p (a,v) = 0 at he
    rw [mfderiv_prodMk mdifferentiableAt_fst (smooth.mdifferentiableAt (by simp)), mfderiv_fst] at he
    obtain rfl : a=0 := congrArg Prod.fst he
    have hv := congrArg Prod.snd he
    change mfderiv _ _ (uncurry H) p (0,v) = 0 at hv
    rw [mfderiv_prod_eq_add_apply (smooth.mdifferentiableAt (by simp)),map_zero,zero_add] at hv
    exact Prod.ext rfl (reg (hv.trans (map_zero _).symm))
  let G := writtenInExtChartAt I J p F
  let x := extChartAt I p p
  let A := fderivWithin ℝ G (range I) x
  have hd := hs.mdifferentiableAt (x := p) (by simp)
  have inj : Injective A := by
    intro v w h
    apply (tangentSpaceCastModel I p).symm.injective
    apply hi
    rw [hd.mfderiv]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using congrArg (tangentSpaceCastModel J (F p)).symm h
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap inj).toContinuousLinearEquiv
  have hA : A = e.toContinuousLinearMap := ContinuousLinearMap.ext (fun _ => rfl)
  have hg : ContDiffWithinAt ℝ 1 G (range I) x := (contMDiffAt_iff.mp (hs p)).2.of_le (by simp)
  obtain ⟨T,hT,hTi⟩ := exists_injOn_nhdsWithin_of_contDiff hg I.convex_range I.uniqueDiffOn
    (show x ∈ range I from ⟨_,rfl⟩) e hA
  refine ⟨(extChartAt I p) ⁻¹' T ∩ (extChartAt I p).source,
    inter_mem (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source p) hT)
      (extChartAt_source_mem_nhds p), ?_⟩
  intro y hy z hz he
  apply (extChartAt I p).injOn hy.2 hz.2
  apply hTi hy.1 hz.1
  change F y = F z at he
  simp only [G,writtenInExtChartAt,comp_apply,(extChartAt I p).left_inv hy.2,
    (extChartAt I p).left_inv hz.2,he]

variable [IsManifold (𝓡∂ d) ∞ M]
variable {f g : ImmersedRegion d M N} {ν : f.UnitNormal} {μ : g.UnitNormal} {R S : ℝ}

/-- If the common marked face is embedded, all straight interpolation slices
are injective and regular on the same open neighborhood of that face. -/
theorem embedded_interpolation_near_face (u : f.InnerNormalCollar ν R) (hR : 0 < R)
    (w : g.InnerNormalCollar μ S) (hS : 0 < S) (bd : f.boundary = g.boundary)
    {K : Set N} (compact : IsCompact K) (embedded : InjOn f.boundaryMap K)
    (agree : ∀ x ∈ K, (f.boundaryMap : N → Ambient d) =ᶠ[𝓝 x] g.boundaryMap)
    (normal : ∀ x ∈ K, ν.map x = μ.map x) :
    ∃ U : Set M, IsOpen U ∧ f.boundary.inclusion '' K ⊆ U ∧
      ∀ t ∈ Icc (0:ℝ) 1, let H := fun y => (1-t) • f.map y + t • g.map y
        InjOn H U ∧ ∀ y ∈ U, Injective (mfderiv (𝓡∂ d) (𝓡 d) H y) := by
  let H (t : ℝ) (x : M) := (1-t) • f.map x + t • g.map x
  have smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H) := by
    have weight : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := by fun_prop
    exact (((weight.contMDiff.comp contMDiff_fst).smul (f.map.contMDiff.comp contMDiff_snd)).add
      (contMDiff_fst.smul (g.map.contMDiff.comp contMDiff_snd)))
  obtain ⟨V,hV,hKV,reg⟩ := regular_interpolation_near_face u hR w hS bd compact agree normal
  let F (z : ℝ × M) := (z.1,H z.1 z.2)
  let B := f.boundary.inclusion '' K
  have hB : IsCompact B := compact.image f.boundary.inclusion.contMDiff.continuous
  have fixed (t : ℝ) (x : N) (hx : x∈K) : H t (f.boundary.inclusion x)=f.boundaryMap x := by
    have eq := (agree x hx).eq_of_nhds
    change f.map (f.boundary.inclusion x) = g.map (g.boundary.inclusion x) at eq
    rw [← bd] at eq
    change (1-t) • f.map _ + t • g.map _ = f.map _
    rw [← eq,← add_smul,sub_add_cancel,one_smul]
  obtain ⟨Z,ho,hsub,inj⟩ := injective_near_compact_face F (continuous_fst.prodMk smooth.continuous)
    (isCompact_Icc.prod hB : IsCompact (Icc (0:ℝ) 1 ×ˢ B))
    (by
      rintro ⟨t,_⟩ ⟨_,x,hx,rfl⟩ ⟨s,_⟩ ⟨_,y,hy,rfl⟩ he
      obtain rfl : t=s := congrArg Prod.fst he
      have eq : H t (f.boundary.inclusion x) = H t (f.boundary.inclusion y) := congrArg Prod.snd he
      rw [fixed t x hx,fixed t y hy] at eq
      exact congrArg (fun n => (t,f.boundary.inclusion n)) (embedded hx hy eq))
    (fun p hp => local_injective_spacetime H smooth p (reg p.1 hp.1 p.2 (hKV hp.2)))
  obtain ⟨T,U,_,hU,hT,hK,sub⟩ := generalized_tube_lemma isCompact_Icc hB ho hsub
  refine ⟨U ∩ V,hU.inter hV,subset_inter hK hKV,fun t ht => ⟨?_,fun y hy => reg t ht y hy.2⟩⟩
  intro x hx y hy eq
  exact congrArg Prod.snd (inj (sub (show (t,x) ∈ T ×ˢ U from ⟨hT ht,hx.1⟩))
    (sub (show (t,y) ∈ T ×ˢ U from ⟨hT ht,hy.1⟩)) (Prod.ext rfl eq))

/-- For standard outer faces bounding the same physical ball, the two inward
conditions determine the normal. No agreement of derivatives is required. -/
theorem embedded_interpolation_standard_face (u : f.InnerNormalCollar ν R) (hR : 0 < R)
    (w : g.InnerNormalCollar μ S) (hS : 0 < S) (bd : f.boundary = g.boundary)
    (j : RoundBall.Boundary d → N) (jc : Continuous j) (jo : IsOpen (range j))
    (F : SmoothDiskEmbedding d) (face : range (f.boundaryMap ∘ j) = frontier F.image)
    (emb : Injective (f.boundaryMap ∘ j))
    (agree : EqOn f.boundaryMap g.boundaryMap (range j))
    (left : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), f.boundaryMap (j n)-s • ν.map (j n) ∈ F.image)
    (right : ∀ n, ∀ᶠ s in 𝓝[>] (0:ℝ), g.boundaryMap (j n)-s • μ.map (j n) ∈ F.image) :
    ∃ U : Set M, IsOpen U ∧ f.boundary.inclusion '' range j ⊆ U ∧
      ∀ t ∈ Icc (0:ℝ) 1, let H := fun y => (1-t) • f.map y + t • g.map y
        InjOn H U ∧ ∀ y ∈ U, Injective (mfderiv (𝓡∂ d) (𝓡 d) H y) := by
  have eq : f.boundaryMap ∘ j = g.boundaryMap ∘ j := funext fun x => agree (mem_range_self x)
  apply embedded_interpolation_near_face u hR w hS bd (isCompact_range jc)
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg j (emb e)
  · exact fun _ hx => agree.eventuallyEq_of_mem (jo.mem_nhds hx)
  · obtain ⟨a,ha,ht⟩ := BridgeFrame.uniform_outer_tube (I:=𝓡∂ 1) (fun _ : unitInterval => F)
      (F.map.contMDiff.comp contMDiff_snd)
    obtain ⟨_,nF,_,tube⟩ := ht 0
    rintro _ ⟨k,rfl⟩
    have feet := F.boundaryMap_range_eq_frontier.trans face.symm
    obtain ⟨n,hn⟩ := feet.symm ▸ (mem_range_self (f:=f.boundaryMap ∘ j) k)
    exact (BridgeFrame.matched_outer_normal F j jo face ν left nF ha tube n k hn).symm.trans
      (BridgeFrame.matched_outer_normal F j jo (eq ▸ face) μ right nF ha tube n k
        (hn.trans (agree (mem_range_self k))))

end ExtendibilityPaper.SectionNine.BridgeSpine
