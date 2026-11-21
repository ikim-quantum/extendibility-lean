import ExtendibilityPaper.SectionNine.BridgeFrameInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A transverse boundary-depth coordinate has smooth positive level
graphs of every sufficiently small height over the entire compact face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem collar_depth_level_graph (D : E × ℝ → ℝ) (hs : ContDiff ℝ ∞ D) {K : Set E}
    (hc : IsCompact K) (hn : K.Nonempty) (wall : ∀ x∈K, D (x,0)=0)
    (transverse : ∀ x∈K, 0<fderiv ℝ D (x,0) (0,1)) {w : ℝ} (hw : 0<w) :
    ∃ a b : ℝ, 0<a ∧ a<w ∧ 0<b ∧ ∀ h, 0<h → h<b →
      ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ ∀ x∈K, 0<H x ∧ H x<a ∧ D (x,H x)=h ∧
        ∀ s∈Icc 0 a, D (x,s)≤h ↔ s≤H x := by
  let V := {z : E × ℝ | 0<fderiv ℝ D z (0,1)}
  have hV : IsOpen V := isOpen_lt continuous_const
    ((hs.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨v,hv,hgood⟩ := (hc.prod (isCompact_singleton (x:=(0:ℝ)))).exists_cthickening_subset_open hV
    (fun z hz => by obtain ⟨x,s⟩ := z; obtain ⟨hx,rfl⟩ := hz; exact transverse x hx)
  let a := min v (w/2)
  have ha : 0<a := lt_min hv (half_pos hw)
  have aw : a<w := (min_le_right _ _).trans_lt (half_lt_self hw)
  have pos (x : E) (hx : x∈K) (s : ℝ) (hz : s∈Icc 0 a) : 0<fderiv ℝ D (x,s) (0,1) :=
    hgood (mem_cthickening_of_dist_le (x,s) (x,0) _ _ ⟨hx,rfl⟩ (by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hz.1] using And.intro hv.le (hz.2.trans (min_le_left v (w/2)))))
  have dder (x : E) (s : ℝ) : HasDerivAt (fun r => D (x,r)) (fderiv ℝ D (x,s) (0,1)) s := by
    exact ((hs.differentiable (by simp) (x,s)).hasFDerivAt.comp s (hasFDerivAt_prodMk_right x s)).hasDerivAt
  have mono (x : E) (hx : x∈K) : StrictMonoOn (fun s => D (x,s)) (Icc 0 a) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun z hz => (dder x z).deriv ▸ pos x hx z (interior_subset hz))
  obtain ⟨p,hp,low⟩ := hc.exists_isMinOn hn (hs.continuous.comp (continuous_id.prodMk (continuous_const (y:=a)))).continuousOn
  have lowpos : 0<D (p,a) := (wall p hp) ▸ mono p hp (left_mem_Icc.mpr ha.le) (right_mem_Icc.mpr ha.le) ha
  let F (z : E × ℝ) := (z.1,D z)
  have smoothF : ContDiff ℝ ∞ F := contDiff_fst.prodMk hs
  let B := K ×ˢ Icc 0 a
  have inject : InjOn F B := by
    rintro ⟨x,s⟩ ⟨hx,hs'⟩ ⟨y,t⟩ ⟨_,ht⟩ e
    have eq : x=y := congrArg Prod.fst e
    subst y
    exact Prod.ext rfl ((mono x hx).injOn hs' ht (congrArg Prod.snd e))
  have full (z : E × ℝ) (hz : z∈B) : (fderiv ℝ F z).IsInvertible := by
    have hd := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).prodMk (hs.differentiable (by simp) z).hasFDerivAt
    have eq : fderiv ℝ F z=(ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ D z) := hd.fderiv
    have hi : Injective (fderiv ℝ F z) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      rintro ⟨u,s⟩ h
      rw [eq] at h
      have u0 : u=0 := congrArg Prod.fst h
      subst u
      have h0 : fderiv ℝ D z ((0:E),s)=0 := congrArg Prod.snd h
      have hsm : (0,s) = s • ((0:E),(1:ℝ)) := by simp
      rw [hsm,map_smul,smul_eq_mul] at h0
      have sv := (mul_eq_zero.mp h0).resolve_right (pos z.1 hz.1 z.2 hz.2).ne'
      simp [sv]
    exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ F z).toLinearMap hi).toContinuousLinearEquiv,rfl⟩
  obtain ⟨J,hJ,inv⟩ := compact_sheet_inverse smoothF (hc.prod isCompact_Icc) inject full
  refine ⟨a,D (p,a),ha,aw,lowpos,fun h hh hlow => ⟨fun x => (J (x,h)).2,
    contDiff_snd.comp (hJ.comp (contDiff_id.prodMk contDiff_const)),fun x hx => ?_⟩⟩
  have top : h<D (x,a) := hlow.trans_le (isMinOn_iff.mp low x hx)
  obtain ⟨s,hs',es⟩ := intermediate_value_Icc ha.le (hs.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    (show h∈Icc (D (x,0)) (D (x,a)) from ⟨by rw [wall]; exacts [hh.le,hx],top.le⟩)
  change D (x,s)=h at es
  have exactDepth : (J (x,h)).2=s := by
    have he := inv (x,s) ⟨hx,hs'⟩
    change J (x,D (x,s))=(x,s) at he
    rw [es] at he
    exact congrArg Prod.snd he
  dsimp only
  rw [exactDepth]
  refine ⟨lt_of_le_of_ne hs'.1 (fun h0 => by rw [←h0,wall x hx] at es; exact hh.ne es),lt_of_le_of_ne hs'.2 (fun e => ?_),es,?_⟩
  · rw [e] at es; exact top.ne es.symm
  · intro t ht; rw [←es]; exact (mono x hx).le_iff_le ht hs'

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.collar_depth_level_graph
