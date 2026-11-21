import ExtendibilityPaper.SectionNine.BridgeFrameCollarLevel

/-! Interior level graphs for a one-sided collar. Smoothness is only used
inside the collar; its outer edge needs continuity and an increasing
inward coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem compact_extension_on_open {U S : Set E} (uo : IsOpen U) (hc : IsCompact S) (sub : S⊆U)
    {D : E → V} (hd : ContDiffOn ℝ ∞ D U) : ∃ F : E → V, ContDiff ℝ ∞ F ∧ F=ᶠ[𝓝ˢ S] D := by
  obtain ⟨e,he,hsub⟩ := hc.exists_cthickening_subset_open uo sub
  let B := cthickening e S
  have inside : S⊆interior B := (self_subset_thickening he S).trans
    (interior_maximal (thickening_subset_cthickening e S) isOpen_thickening)
  obtain ⟨χ,one,out,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,E) (n:=⊤) hc.isClosed inside
  refine ⟨fun x => χ x • D x,contDiff_iff_contDiffAt.mpr (fun x => ?_),?_⟩
  · by_cases hx : x∈U
    · exact χ.contMDiff.contDiff.contDiffAt.smul ((hd x hx).contDiffAt (uo.mem_nhds hx))
    · apply (contDiffAt_const (c:=(0:V))).congr_of_eventuallyEq
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds (show x∉B from fun h => hx (hsub h))] with z hz
      simp [out _ hz]
  · filter_upwards [one] with x hx; simp [hx]

theorem one_sided_collar_level_graph {K O : Set E} (hc : IsCompact K) (hn : K.Nonempty)
    (ho : IsOpen O) (hKO : K⊆O) {w : ℝ} (hw : 0<w) (D : E × ℝ → ℝ)
    (cont : ContinuousOn D (K ×ˢ Icc 0 w)) (smooth : ContDiffOn ℝ ∞ D (O ×ˢ Ioo 0 w))
    (wall : ∀ x∈K, D (x,0)=0)
    (slope : ∀ x∈K, ∀ s∈Ioo 0 w, 0<fderiv ℝ D (x,s) (0,1)) :
    ∃ b : ℝ, 0<b ∧ ∀ h, 0<h → h<b → ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧
      ∀ x∈K, 0<H x ∧ H x<w ∧ D (x,H x)=h ∧ ∀ s∈Icc 0 w, D (x,s)≤h ↔ s≤H x := by
  let B := K ×ˢ Icc (0:ℝ) w
  let U := O ×ˢ Ioo (0:ℝ) w
  have uo : IsOpen U := ho.prod isOpen_Ioo
  have dc (x : E) (hx : x∈K) : ContinuousOn (fun s => D (x,s)) (Icc 0 w) :=
    cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hx,hs⟩)
  have mono (x : E) (hx : x∈K) : StrictMonoOn (fun s => D (x,s)) (Icc 0 w) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (dc x hx)
    intro s hs
    rw [interior_Icc] at hs
    have deriv := (((smooth (x,s) ⟨hKO hx,hs⟩).contDiffAt (uo.mem_nhds ⟨hKO hx,hs⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)
    exact deriv.hasDerivAt.deriv ▸ slope x hx s hs
  obtain ⟨p,hp,low⟩ := hc.exists_isMinOn hn (cont.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun x hx => ⟨hx,right_mem_Icc.mpr hw.le⟩))
  have pos : 0<D (p,w) := (wall p hp) ▸ mono p hp (left_mem_Icc.mpr hw.le) (right_mem_Icc.mpr hw.le) hw
  refine ⟨D (p,w),pos,fun h hh hlow => ?_⟩
  let S := B ∩ D ⁻¹' {h}
  have compactB : IsCompact B := hc.prod isCompact_Icc
  have compactS : IsCompact S := by
    letI : CompactSpace B := isCompact_iff_compactSpace.mp compactB
    let C := {z : B | D z.val=h}
    have cC : IsCompact C := (isClosed_eq cont.domRestrict continuous_const).isCompact
    convert cC.image (continuous_subtype_val : Continuous (Subtype.val : B → E × ℝ)) using 1
    ext z
    exact ⟨fun ⟨hb,he⟩ => ⟨⟨z,hb⟩,he,rfl⟩,fun ⟨q,he,eq⟩ => eq ▸ ⟨q.property,he⟩⟩
  have top (x : E) (hx : x∈K) : h<D (x,w) := hlow.trans_le (isMinOn_iff.mp low x hx)
  have subs : S⊆U := by
    rintro ⟨x,s⟩ ⟨⟨hx,hs⟩,hit⟩
    change D (x,s)=h at hit
    change s∈Icc 0 w at hs
    change x∈O ∧ 0<s ∧ s<w
    refine ⟨hKO hx,lt_of_le_of_ne hs.1 (fun e => ?_),lt_of_le_of_ne hs.2 (fun e => ?_)⟩
    · rw [←e,wall x hx] at hit; exact hh.ne hit
    · rw [e] at hit; exact (top x hx).ne hit.symm
  let F (z : E × ℝ) := (z.1,D z)
  obtain ⟨G,sg,eq⟩ := compact_extension_on_open uo compactS subs (contDiffOn_fst.prodMk smooth :
    ContDiffOn ℝ ∞ F U)
  have inj : InjOn G S := by
    rintro ⟨x,s⟩ hx ⟨y,t⟩ hy e
    rw [eq.self_of_nhdsSet hx,eq.self_of_nhdsSet hy] at e
    have xy : x=y := congrArg Prod.fst e
    subst y
    exact Prod.ext rfl ((mono x hx.1.1).injOn hx.1.2 hy.1.2 (congrArg Prod.snd e))
  have reg (z : E × ℝ) (hz : z∈S) : (fderiv ℝ G z).IsInvertible := by
    have e : G=ᶠ[𝓝 z] F := eq.filter_mono (nhds_le_nhdsSet hz)
    have sd := (smooth z (subs hz)).contDiffAt (uo.mem_nhds (subs hz))
    have deriv := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk (sd.differentiableAt (by simp)).hasFDerivAt
    have co : fderiv ℝ G z=(ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ D z) := e.fderiv_eq.trans deriv.fderiv
    have hi : Injective (fderiv ℝ G z) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      rintro ⟨u,s⟩ hzero
      rw [co] at hzero
      have uh : u=0 := congrArg Prod.fst hzero
      subst u
      have ds : fderiv ℝ D z ((0:E),s)=0 := congrArg Prod.snd hzero
      rw [show ((0:E),s)=s • (0,1) by simp,map_smul,smul_eq_mul] at ds
      have sh := (mul_eq_zero.mp ds).resolve_right (slope z.1 hz.1.1 z.2 (subs hz).2).ne'
      simp [sh]
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ G z).toLinearMap hi).toContinuousLinearEquiv,rfl⟩
  obtain ⟨J,sJ,inv⟩ := compact_sheet_inverse sg compactS inj reg
  refine ⟨fun x => (J (x,h)).2,contDiff_snd.comp (sJ.comp (contDiff_id.prodMk contDiff_const)),fun x hx => ?_⟩
  obtain ⟨s,hs,hit⟩ := intermediate_value_Icc hw.le (dc x hx) (show h∈Icc (D (x,0)) (D (x,w)) from
    ⟨by rw [wall x hx]; exact hh.le,(top x hx).le⟩)
  have hz : (x,s)∈S := ⟨⟨hx,hs⟩,hit⟩
  have hi := inv (x,s) hz
  rw [eq.self_of_nhdsSet hz] at hi
  change J (x,D (x,s))=(x,s) at hi
  change D (x,s)=h at hit
  rw [hit] at hi
  dsimp only; rw [show (J (x,h)).2=s from congrArg Prod.snd hi]
  exact ⟨(subs hz).2.1,(subs hz).2.2,hit,fun r hr => hit ▸ (mono x hx).le_iff_le hr hs⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.one_sided_collar_level_graph
