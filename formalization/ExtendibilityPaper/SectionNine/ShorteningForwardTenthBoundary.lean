import ExtendibilityPaper.SectionNine.ShorteningForwardTenthCollar
import ExtendibilityPaper.SectionNine.ShorteningBentChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # The parametrized surface is the whole forward boundary of `T_L`

`ShorteningForwardTenthCollar` shows that the parametrized lateral surface
consists of frontier points of the physical tube. Conversely every frontier
point of `T_L` in the open half-space `x₁ > 0` lies on that surface: a point
of the tube strictly inside its normal disk is an interior point (on the
arms by the explicit graph description, on the bend by the inverse function
theorem for the normal chart of the hairpin). -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction.ForwardTenth
open Hairpin Set Metric Real Filter
open scoped RealInnerProductSpace ContDiff Topology
variable {d : ℕ}

/-- The normal chart of the unit hairpin is regular on the scaled tube. -/
def Regular (d : ℕ) (r w : ℝ) : Prop :=
  ∀ m : Hairpin.Ambient d, m 0 ∈ Icc (-2:ℝ) 2 → ‖transverse d m‖*r ≤ w/2 →
    Function.Injective (fderiv ℝ (bendChart d 0 1) m)

theorem exists_regular (d : ℕ) : ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ w r : ℝ, 0 < w → K₁*w ≤ r →
    Regular d r w := by
  obtain ⟨s,hs,hreg⟩ := bendChart_uniform_regular d (-2) 2
  refine ⟨1/(2*s),by positivity,?_⟩
  intro w r hw hr m hm ht
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  apply hreg m hm
  have h1 : w ≤ 2*s*r := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 2*s)
    have he : 2*s*(1/(2*s)*w) = w := by field_simp
    linarith
  by_contra! hlt
  nlinarith [mul_lt_mul_of_pos_right hlt hr0]

theorem isClosed_tube (r w p c L : ℝ) : IsClosed (tube d r w p c L) := by
  apply IsClosed.union
  · have he : arms d r w p c L = {x : Hairpin.Ambient d | x 0 ∈ Icc 0 L} ∩
        ({x | ‖x-plane d (x 0) r‖ ≤ arm w p c L (x 0)} ∪
          {x | ‖x-plane d (x 0) (-r)‖ ≤ arm w p c L (x 0)}) := by
      ext x
      simp only [arms,mem_ofPred_eq,mem_inter_iff,mem_union,mem_insert_iff,mem_singleton_iff,
        exists_eq_or_imp,exists_eq_left]
    rw [he]
    have hcont (y : ℝ) : Continuous fun x : Hairpin.Ambient d => ‖x-plane d (x 0) y‖ := by
      unfold plane; fun_prop
    have harm : Continuous fun x : Hairpin.Ambient d => arm w p c L (x 0) :=
      (smooth w p c L).continuous.comp (by fun_prop)
    exact (isClosed_Icc.preimage (by fun_prop)).inter
      ((isClosed_le (hcont r) harm).union (isClosed_le (hcont (-r)) harm))
  · let K := normalDisk d 0 r (-√2) (√2) (w/2-c)
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp (normalDisk_compact ..)
    let f := fun z : K => Hairpin.core d 0 r z.val.1 + z.val.2
    have hf : Continuous f := ((core_smooth d 0 r).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).add (continuous_snd.comp continuous_subtype_val)
    have hb : IsCompact (bend d r w c) :=
      (isCompact_univ.image hf).inter_right (isClosed_le continuous_const (by fun_prop))
    have hs : Continuous (shift d L) := by unfold shift; fun_prop
    exact (hb.image hs).isClosed

theorem rotate_involutive {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : Hairpin.Ambient d) :
    rotatePlane (-σ) 0 (rotatePlane (-σ) 0 x) = x := by
  have hadd (a b e f : ℝ) : plane d a b + plane d e f = plane d (a+e) (b+f) := by
    unfold plane; module
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h1 : rotatePlane (-σ) 0 (rotatePlane (-σ) 0 x) =
      (x + plane d ((-σ-1)*x 0-0*x 1) (0*x 0+(-σ-1)*x 1)) +
        plane d ((-σ-1)*(rotatePlane (-σ) 0 x 0)-0*(rotatePlane (-σ) 0 x 1))
          (0*(rotatePlane (-σ) 0 x 0)+(-σ-1)*(rotatePlane (-σ) 0 x 1)) := rfl
  rw [h1,rotate_zero,rotate_one,add_assoc,hadd]
  have e0 : (-σ-1)*x 0-0*x 1+((-σ-1)*(-σ*x 0-0*x 1)-0*(0*x 0+-σ*x 1)) = 0 := by
    nlinarith [congrArg (fun z : ℝ => z*x 0) hσ2]
  have e1 : 0*x 0+(-σ-1)*x 1+(0*(-σ*x 0-0*x 1)+(-σ-1)*(0*x 0+-σ*x 1)) = 0 := by
    nlinarith [congrArg (fun z : ℝ => z*x 1) hσ2]
  rw [e0,e1]
  simp [plane]

/-- A point strictly inside the profile over a straight arm is interior. -/
theorem arm_interior {r w p c : ℝ} (h : Scale d r w p c) {L σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {x : Hairpin.Ambient d} (hx : x 0 < L+r)
    (hlt : ‖x-plane d (x 0) (σ*r)‖ < arm w p c L (x 0)) : normalSweep d r w p c L ∈ 𝓝 x := by
  have hr : 0 < r := h.wpos.trans_le h.wr
  let O := {y : Hairpin.Ambient d | y 0 < L+r ∧ ‖y-plane d (y 0) (σ*r)‖ < arm w p c L (y 0)}
  have hO : IsOpen O := by
    have hcont : Continuous fun y : Hairpin.Ambient d => ‖y-plane d (y 0) (σ*r)‖ := by
      unfold plane; fun_prop
    have harm : Continuous fun y : Hairpin.Ambient d => arm w p c L (y 0) :=
      (smooth w p c L).continuous.comp (by fun_prop)
    have h0 : Continuous fun y : Hairpin.Ambient d => y 0 := by fun_prop
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt hcont harm)
  apply Filter.mem_of_superset (hO.mem_nhds ⟨hx,hlt⟩)
  rintro y ⟨hy1,hy2⟩
  let ny := y-plane d (y 0) (σ*r)
  have hny0 : ny 0 = 0 := by simp [ny]
  obtain ⟨vy,hvy,hax,hpt⟩ := arm_point_core hr hσ hy1 (rotatePlane (-σ) 0 ny)
  rw [rotate_involutive hσ] at hpt
  have hye : y = Hairpin.core d L r vy + normalFrame vy (rotatePlane (-σ) 0 ny) := by
    rw [←hpt]; simp [ny]
  refine ⟨vy,normalFrame vy (rotatePlane (-σ) 0 ny),?_,?_,hye⟩
  · rw [normalFrame_norm,rotate_arm_norm hσ,sweepRadius,hax]
    exact hy2.le
  · rw [normalFrame_coordinates,rotate_arm_zero hny0,mul_zero]

/-- A point strictly inside the normal disk over the bend is interior. -/
theorem bend_interior {r w p c : ℝ} (h : Scale d r w p c) (hreg : Regular d r w) {L : ℝ}
    (hL : 3*w ≤ L) {v : ℝ} (hv : |v| ≤ 1) {z : Hairpin.Ambient d} (hz0 : z 0 = 0)
    (hz : ‖z‖ < w/2-c) :
    normalSweep d r w p c L ∈ 𝓝 (Hairpin.core d L r v + normalFrame v z) := by
  have hw := h.wpos
  have hr : 0 < r := hw.trans_le h.wr
  let m₁ : Hairpin.Ambient d := plane d v 0 + r⁻¹ • z
  have hm0 : m₁ 0 = v := by simp [m₁,hz0]
  have hzt : transverse d z = z := by simp [transverse,hz0,plane]
  have hmt : transverse d m₁ = r⁻¹ • z := by
    simp only [m₁,transverse,plane,PiLp.add_apply,PiLp.smul_apply,hz0]
    simp
  let A : Hairpin.Ambient d ≃ₜ Hairpin.Ambient d :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft (plane d L 0))
  have hA (y : Hairpin.Ambient d) : A y = plane d L 0 + r • y := rfl
  have hAm (m : Hairpin.Ambient d) : A (bendChart d 0 1 m) =
      Hairpin.core d L r (m 0) + normalFrame (m 0) (r • transverse d m) := by
    rw [hA,bendChart,core_rescale d L r,smul_add,normalFrame_smul,add_assoc]
  let U := {m : Hairpin.Ambient d | |m 0| < 7/5 ∧ ‖transverse d m‖*r < w/2-c}
  have hU : IsOpen U := by
    have hcont : Continuous fun m : Hairpin.Ambient d => ‖transverse d m‖*r := by
      unfold transverse plane; fun_prop
    have h0 : Continuous fun m : Hairpin.Ambient d => |m 0| := by fun_prop
    exact (isOpen_lt h0 continuous_const).inter (isOpen_lt hcont continuous_const)
  have hmU : m₁ ∈ U := by
    refine ⟨by rw [hm0]; linarith,?_⟩
    rw [hmt,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hr,mul_comm,←mul_assoc,
      mul_inv_cancel₀ hr.ne',one_mul]
    exact hz
  have hstrict := (smooth_bendChart d 0 1).hasStrictFDerivAt (x := m₁) (by simp)
  have hinj : Function.Injective (fderiv ℝ (bendChart d 0 1) m₁) := by
    apply hreg m₁
    · rw [hm0]
      obtain ⟨hl,hu⟩ := abs_le.mp hv
      exact ⟨by linarith,by linarith⟩
    · have := hmU.2
      linarith [h.hc]
  have hsurj : (fderiv ℝ (bendChart d 0 1) m₁ : Hairpin.Ambient d →ₗ[ℝ] Hairpin.Ambient d).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective hinj)
  have hmap := hstrict.map_nhds_eq_of_surj hsurj
  have himg : bendChart d 0 1 '' U ∈ 𝓝 (bendChart d 0 1 m₁) := by
    rw [←hmap]
    exact Filter.image_mem_map (hU.mem_nhds hmU)
  have himg2 : A '' (bendChart d 0 1 '' U) ∈ 𝓝 (A (bendChart d 0 1 m₁)) :=
    A.isOpenMap.image_mem_nhds himg
  have hpt : A (bendChart d 0 1 m₁) = Hairpin.core d L r v + normalFrame v z := by
    rw [hAm,hm0,hmt,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  rw [←hpt]
  apply Filter.mem_of_superset himg2
  rintro _ ⟨_,⟨m,⟨hm1,hm2⟩,rfl⟩,rfl⟩
  rw [hAm]
  have hflat : L-w/16 < L+r*(2-(m 0)^2) := by
    have hsq : (m 0)^2 < 2 := by
      obtain ⟨hl,hu⟩ := abs_lt.mp hm1
      nlinarith
    nlinarith
  refine ⟨m 0,normalFrame (m 0) (r • transverse d m),?_,?_,rfl⟩
  · rw [normalFrame_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sweepRadius,
      (arm_flat h hL hflat).1,mul_comm]
    exact hm2.le
  · rw [normalFrame_coordinates]
    simp [transverse]

/-- **The forward boundary is the parametrized surface.** Every frontier
point of the physical tube `T_L` in the open half-space `x₁ > 0` is a point
`surface v u` of the lateral surface, with foot at most `w/2` behind it. -/
theorem frontier_subset_surface {r w p c : ℝ} (h : Scale d r w p c) (hreg : Regular d r w)
    {L : ℝ} (hL : 3*w ≤ L) {x : Hairpin.Ambient d} (hx : x ∈ frontier (tube d r w p c L))
    (hx0 : 0 < x 0) :
    ∃ (v : ℝ) (u : Hairpin.Ambient d), u ∈ Direction d ∧ x = surface d r w p c L v u ∧
      x 0-w/2 ≤ L+r*(2-v^2) := by
  have hw := h.wpos
  have hr : 0 < r := hw.trans_le h.wr
  have hT : x ∈ tube d r w p c L := (isClosed_tube r w p c L).frontier_subset hx
  obtain ⟨v,n,hn,hper,hxe⟩ := (normalSweep_iff_tube hw h.wr h.hc.le h.hp hL x hx0.le).mpr hT
  have hRpos : 0 < sweepRadius r w p c L v := by
    have := (bounds (w := w) (p := p) (len := L) (x := L+r*(2-v^2)) h.hc.le).1
    unfold sweepRadius
    linarith [h.wc,h.hc]
  have hRle : sweepRadius r w p c L v ≤ w/2 :=
    (bounds (w := w) (p := p) (len := L) (x := L+r*(2-v^2)) h.hc.le).2
  have hmem : n ∈ {m : Hairpin.Ambient d | ‖m‖ ≤ ‖n‖ ∧ ⟪m,deriv (Hairpin.core d 0 1) v⟫ = 0} :=
    ⟨le_rfl,hper⟩
  rw [←normalFrame_disk d 0 zero_lt_one v ‖n‖] at hmem
  obtain ⟨z,⟨hz0,_⟩,hzn⟩ := hmem
  have hzn' : ‖z‖ = ‖n‖ := by rw [←hzn,normalFrame_norm]
  have heq : ‖n‖ = sweepRadius r w p c L v := by
    by_contra hne
    have hlt : ‖n‖ < sweepRadius r w p c L v := lt_of_le_of_ne hn hne
    have hnhds : normalSweep d r w p c L ∈ 𝓝 x := by
      rcases foot_cases v with hb | ⟨σ,hσ,ha⟩
      · rw [hxe,←hzn]
        apply bend_interior h hreg hL hb hz0
        rw [hzn']
        rwa [sweepRadius,(arm_flat h hL (flat_of_bend h hb)).1] at hlt
      · have hcore := core_arm (d := d) L r hσ ha
        have hn0 : n 0 = 0 := by
          rw [←hzn,normalFrame_arm hσ ha]
          exact rotate_arm_zero hz0
        have hx0' : x 0 = L+r*(2-v^2) := by
          rw [hxe,hcore]
          simp [hn0]
        have hv2 : 1 < v^2 := by
          have := abs_of_arm hσ ha
          nlinarith [abs_nonneg v,sq_abs v]
        apply arm_interior h hσ (by rw [hx0']; nlinarith)
        have hdiff : x-plane d (x 0) (σ*r) = n := by
          rw [hx0',hxe,hcore,add_sub_cancel_left]
        rw [hdiff,hx0']
        exact hlt
    have hpos : {y : Hairpin.Ambient d | 0 < y 0} ∈ 𝓝 x :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx0
    have htube : tube d r w p c L ∈ 𝓝 x := by
      apply Filter.mem_of_superset (Filter.inter_mem hnhds hpos)
      rintro y ⟨hy,hy0⟩
      exact (normalSweep_iff_tube hw h.wr h.hc.le h.hp hL y (le_of_lt hy0)).mp hy
    exact hx.2 (mem_interior_iff_mem_nhds.mpr htube)
  refine ⟨v,(sweepRadius r w p c L v)⁻¹ • z,⟨by simp [hz0],?_⟩,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hRpos,hzn',heq,inv_mul_cancel₀ hRpos.ne']
  · rw [surface,smul_smul,mul_inv_cancel₀ hRpos.ne',one_smul,hzn]
    exact hxe
  · have hc0 : (Hairpin.core d L r v) 0 = L+r*(2-v^2) := by simp [Hairpin.core]
    have hn0 := PiLp.norm_apply_le n 0
    rw [Real.norm_eq_abs] at hn0
    have := (abs_le.mp hn0).2
    rw [hxe]
    simp only [PiLp.add_apply,hc0]
    linarith

end ExtendibilityPaper.SectionNine.Retraction.ForwardTenth

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.frontier_subset_surface,
      ``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.exists_regular] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
