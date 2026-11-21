import ExtendibilityPaper.SectionNine.BridgeFrameMiddleChart
import ExtendibilityPaper.SectionNine.BridgeFrameMiddlePinch

/-! An explicit regular deformation moves a whole compact cap away from
the other. A middle-only compression leaves the original two collars intact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

structure SplitTubeMotion (g : ℝ × V → Ambient d) (bound : ℝ) (F D : Set (Ambient d)) where
  tube : ℝ → ℝ × V → Ambient d
  cap : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  smooth : ContDiff ℝ ∞ (uncurry tube)
  cap_smooth : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => cap z.1 z.2)
  start : ∀ z, tube 0 z=g z
  cap_start : ∀ x, cap 0 x=x
  regular : ∀ t (x : ℝ × V), ‖x.2‖≤bound →
    (∀ k∈Icc (0:ℝ) 1, 0<k → Injective (fderiv ℝ g (compress k x))) →
    Injective (fderiv ℝ (tube t) x)
  near : ∀ t z, z.1≤1/8 → tube t z=cap t (g z)
  far : ∀ t z, 7/8 ≤ z.1 → tube t z=g z
  separated : Disjoint (cap 1 '' F) D

theorem split_middle {g : ℝ × V → Ambient d} (hg : ContDiff ℝ ∞ g)
    (hi : (materialFrame g (1/2)).IsInvertible) (bound : ℝ) {F D : Set (Ambient d)}
    (hF : IsCompact F) (hD : IsCompact D) : Nonempty (SplitTubeMotion g bound F D) := by
  obtain ⟨A,B,p,r,hr,ha⟩ := middle_chart hg hi
  obtain ⟨v,T,ht⟩ := travel_far A B hF hD
  let l := min (1/8) (r/2)
  have hl : 0<l := lt_min (by norm_num) (half_pos hr)
  have hl' : l≤1/8 := min_le_left ..
  have hlr : l<r := (min_le_right ..).trans_lt (half_lt_self hr)
  let a := 1/2-l
  let b := 1/2+l
  have hab : a<b := by dsimp [a,b]; linarith
  let bound' := max 1 bound
  have hpos : 0<bound' := one_pos.trans_le (le_max_left ..)
  let k := min 1 (l/bound')
  have hk : 0<k := lt_min one_pos (div_pos hl hpos)
  have hk' : k≤1 := min_le_left ..
  have hkb : k*bound'≤l := (le_div_iff₀ hpos).mp (min_le_right ..)
  let w := B (0,v)
  let G := A ∘ g
  let Vt (t : ℝ) := frameClock t*T
  let cap (t : ℝ) := conjugateShift A (Vt t • w)
  let tube (t : ℝ) := A.symm ∘ lead G w a b (Vt t) ∘ midPinch k t
  have hG : ContDiff ℝ ∞ G := A.contDiff.comp hg
  have hVt : ContDiff ℝ ∞ Vt := smooth_frameClock.mul contDiff_const
  have hs : ContDiff ℝ ∞ (uncurry tube) := A.symm.contDiff.comp ((smooth_lead hG w a b).comp
    ((hVt.comp contDiff_fst).prodMk (smooth_midPinch k)))
  have hc : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => cap z.1 z.2) :=
    A.symm.contDiff.comp ((A.contDiff.comp contDiff_snd).add ((hVt.comp contDiff_fst).smul contDiff_const))
  refine ⟨⟨tube,cap,hs,hc,?_,?_,?_,?_,?_,?_⟩⟩
  · intro z; simp [tube,G,Vt,lead,midPinch,compress]
  · intro x; change A.symm (A x+(frameClock 0*T) • w)=_; simp
  · intro t x hx hreg
    let z := midPinch k t x
    have hf := midFactor_bounds hk hk' t x.1
    have hreg' : Injective (fderiv ℝ G z) := by
      rw [fderiv_comp _ (A.contDiff.differentiable (by simp) _) (hg.differentiable (by simp) _)]
      have hA : (A.mfderivToContinuousLinearEquiv (by simp) (g z)).toContinuousLinearMap=fderiv ℝ A (g z) := by
        change mfderiv (𝓡 d) (𝓡 d) A (g z)=_; rw [mfderiv_eq_fderiv]; rfl
      rw [←hA]; exact (A.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hreg _ ⟨hf.1.le,hf.2⟩ hf.1)
    have hlead : Injective (fderiv ℝ (lead G w a b (Vt t)) z) := by
      by_cases et : t<1/2
      · have he : Vt t=0 := by simp [Vt,frameClock,Real.smoothTransition.zero_of_nonpos (by linarith : 2*t-1≤0)]
        rw [he,show lead G w a b 0=G from funext (fun x => lead_zero G w a b x)]
        exact hreg'
      apply lead_regular hG hab p B.toContinuousLinearMap B.injective v _ z hreg'
      intro hz
      have hh : x.1∈Icc a b := hz
      have hsm : x.1∈Icc (1/4:ℝ) (3/4) := ⟨by linarith [show 1/2-l≤x.1 from hh.1],by linarith [show x.1≤1/2+l from hh.2]⟩
      have hzball : z∈ball ((1/2,0) : ℝ × V) r := by
        rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,dist_zero_right]
        constructor
        · change |x.1-1/2|<r
          exact abs_lt.mpr ⟨by linarith [show 1/2-l≤x.1 from hh.1],by linarith [show x.1≤1/2+l from hh.2]⟩
        · change ‖midFactor k t x.1 • x.2‖<r
          rw [midFactor_middle (le_of_not_gt et) hsm,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
          exact ((mul_le_mul_of_nonneg_left (hx.trans (le_max_right ..)) hk.le).trans hkb).trans_lt hlr
      filter_upwards [isOpen_ball.mem_nhds hzball] with y hy using ha y hy
    have mid := (smooth_midPinch k).comp ((contDiff_const (c:=t)).prodMk (contDiff_id (E:=ℝ × V)))
    have led := (smooth_lead hG w a b).comp ((contDiff_const (c:=Vt t)).prodMk (contDiff_id (E:=ℝ × V)))
    change ContDiff ℝ ∞ (midPinch k t) at mid
    change ContDiff ℝ ∞ (lead G w a b (Vt t)) at led
    change Injective (fderiv ℝ (A.symm ∘ lead G w a b (Vt t) ∘ midPinch k t) x)
    rw [fderiv_comp _ (A.symm.contDiff.differentiable (by simp) _) ((led.comp mid).differentiable (by simp) _),
      fderiv_comp _ (led.differentiable (by simp) _) (mid.differentiable (by simp) _)]
    let y := lead G w a b (Vt t) z
    have hA : (A.symm.mfderivToContinuousLinearEquiv (by simp) y).toContinuousLinearMap=fderiv ℝ A.symm y := by
      change mfderiv (𝓡 d) (𝓡 d) A.symm y=_; rw [mfderiv_eq_fderiv]; rfl
    exact (show Injective (fderiv ℝ A.symm y) from hA ▸ (A.symm.mfderivToContinuousLinearEquiv (by simp) y).injective).comp
      (hlead.comp (regular_midPinch hk hk' t x))
  · intro t z hz
    change A.symm (lead G w a b (Vt t) (midPinch k t z))=A.symm (G z+Vt t • w)
    have h : midPinch k t z=z := by simp [midPinch,midFactor_near k t hz,compress]
    rw [h,lead_near _ _ hab _ _ (by dsimp [a]; linarith)]
  · intro t z hz
    change A.symm (lead G w a b (Vt t) (midPinch k t z))=g z
    have h : midPinch k t z=z := by simp [midPinch,midFactor_far k t hz,compress]
    rw [h,lead_far _ _ hab _ _ (by dsimp [b]; linarith),show A.symm (G z)=g z from A.symm_apply_apply _]
  · simpa [cap,Vt,w] using ht

end ExtendibilityPaper.SectionNine.BridgeFrame
