import ExtendibilityPaper.SectionNine.ShorteningForwardTenthCollar
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The explicit normal is the normal, and it turns at rate at most `10/w`

Along every differentiable curve of feet on the lateral boundary of `T_L`
the velocity of the surface point is orthogonal to the explicit unit normal
of `ShorteningForwardTenthCollar`, and the normal turns at most `10/w` times
as fast as the surface point moves. Since every tangent vector of the
parametrized hypersurface is such a velocity, this is the statement that the
principal curvatures are at most `10/w`. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction.ForwardTenth
open Hairpin Set Metric Real
open scoped RealInnerProductSpace ContDiff Topology
variable {d : ℕ}

local notation "e₀" => (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)
local notation "e₁" => (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)

theorem inner_axis (x : Hairpin.Ambient d) : ⟪x,e₀⟫ = x 0 := by
  simp [EuclideanSpace.inner_single_right]

theorem axis_self : ⟪(e₀ : Hairpin.Ambient d),e₀⟫ = 1 := by
  simp

/-- Removing the component along `m` does not lengthen a vector. -/
theorem norm_sub_proj_le (m m' : Hairpin.Ambient d) {k : ℝ} (hk : k*‖m‖^2 = ⟪m',m⟫) :
    ‖m' - k • m‖ ≤ ‖m'‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,←hk]
  nlinarith [mul_nonneg (sq_nonneg k) (sq_nonneg ‖m‖)]

theorem norm_tilt' {a : Hairpin.Ambient d} (h0 : a 0 = 0) (g : ℝ) :
    ‖a - g • e₀‖^2 = ‖a‖^2+g^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,inner_axis,h0,norm_smul]
  simp

/-- Vector algebra on a straight arm. `X` is the axial speed of the foot,
`R, G, H` the profile radius and its first two derivatives there. -/
theorem arm_estimate {w : ℝ} (hw : 0 < w) {nu nu' : Hairpin.Ambient d} (h0 : nu 0 = 0)
    (h1 : ‖nu‖ = 1) (h0' : nu' 0 = 0) (hperp : ⟪nu',nu⟫ = 0) {X R G H : ℝ}
    (hR : 4*w/10 ≤ R) (hH : |H| ≤ 1/w) :
    ⟪X • e₀ + (G*X) • nu + R • nu',(√(1+G^2))⁻¹ • (nu - G • e₀)⟫ = 0 ∧
      w/10*‖(√(1+G^2))⁻¹ • ((nu' - (H*X) • e₀) - (G*(H*X)/(√(1+G^2))^2) • (nu - G • e₀))‖ ≤
        ‖X • e₀ + (G*X) • nu + R • nu'‖ := by
  have hne : ⟪nu,e₀⟫ = 0 := by rw [inner_axis,h0]
  have hne' : ⟪nu',e₀⟫ = 0 := by rw [inner_axis,h0']
  have hen : ⟪(e₀ : Hairpin.Ambient d),nu⟫ = 0 := by rw [real_inner_comm,hne]
  have hen' : ⟪(e₀ : Hairpin.Ambient d),nu'⟫ = 0 := by rw [real_inner_comm,hne']
  have hnn : ⟪nu,nu⟫ = 1 := by rw [real_inner_self_eq_norm_sq,h1]; norm_num
  have hperp' : ⟪nu,nu'⟫ = 0 := by rw [real_inner_comm,hperp]
  have hee := axis_self (d := d)
  set S := √(1+G^2) with hS
  have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg G])
  have hS2 : S^2 = 1+G^2 := Real.sq_sqrt (by positivity)
  have hSpos : 0 < S := by linarith
  have hm : ‖nu - G • e₀‖^2 = S^2 := by rw [norm_tilt h0 h1,hS2]
  have hmm : ⟪nu' - (H*X) • e₀,nu - G • e₀⟫ = G*(H*X) := by
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hne',hen,hperp,hee]
    ring
  have hproj := norm_sub_proj_le (nu - G • e₀) (nu' - (H*X) • e₀) (k := G*(H*X)/S^2)
    (by rw [hm,hmm]; exact div_mul_cancel₀ _ (by positivity))
  have hm' : ‖nu' - (H*X) • e₀‖^2 = ‖nu'‖^2+(H*X)^2 := norm_tilt' h0' _
  have hσ : ‖X • e₀ + (G*X) • nu + R • nu'‖^2 = X^2+(G*X)^2+R^2*‖nu'‖^2 := by
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq nu']
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hne,hne',hen,hen',hnn,hperp,hperp',hee]
    ring
  constructor
  · simp only [inner_add_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hne,hne',hen,hnn,hperp,hee]
    ring
  · have hH2 : H^2 ≤ (1/w)^2 := by
      rw [←sq_abs H]
      exact pow_le_pow_left₀ (abs_nonneg _) hH 2
    have hwH : w^2*H^2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hH2 (sq_nonneg w)
      have he : w^2*(1/w)^2 = 1 := by field_simp
      linarith
    have hstep : w/10*‖nu' - (H*X) • e₀‖ ≤ ‖X • e₀ + (G*X) • nu + R • nu'‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rw [mul_pow,hm',hσ]
      have h4 : (w/10)^2*‖nu'‖^2 ≤ R^2*‖nu'‖^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h5 : (w/10)^2*(H*X)^2 ≤ X^2 := by
        have : (w/10)^2*(H*X)^2 = (w^2*H^2)*X^2/100 := by ring
        rw [this]
        nlinarith [sq_nonneg X,mul_le_mul_of_nonneg_right hwH (sq_nonneg X)]
      nlinarith [sq_nonneg (G*X)]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hSpos]
    have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
    calc
      _ ≤ w/10*(1*‖nu' - (H*X) • e₀‖) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hinv hproj (norm_nonneg _) zero_le_one
      _ = w/10*‖nu' - (H*X) • e₀‖ := by rw [one_mul]
      _ ≤ _ := hstep

/-- Vector algebra over the flat part of the profile, in particular along the bend. -/
theorem flat_estimate {w R₀ : ℝ} (hw : 0 < w) (hR : 4*w/10 ≤ R₀) (hR' : R₀ ≤ w/2)
    {c' c'' n n' : Hairpin.Ambient d} {V : ℝ} (hc : c' ≠ 0) (hcurv : w/2*‖c''‖ ≤ ‖c'‖^2/2)
    (hn : ‖n‖ = 1) (hnn : ⟪n',n⟫ = 0) (hnc : ⟪n,c'⟫ = 0) (hd : ⟪n,V • c''⟫ + ⟪n',c'⟫ = 0) :
    ⟪V • c' + R₀ • n',n⟫ = 0 ∧ w/10*‖n'‖ ≤ ‖V • c' + R₀ • n'‖ := by
  have hR0 : 0 < R₀ := by linarith
  constructor
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_comm n c',hnc,hnn]
    ring
  · set A := V • c' + R₀ • n' with hA
    have hc'pos : 0 < ‖c'‖ := norm_pos_iff.mpr hc
    have hinner : |⟪n,c''⟫| ≤ ‖c''‖ := by
      have := abs_real_inner_le_norm n c''
      rwa [hn,one_mul] at this
    have hAc : ⟪A,c'⟫ = V*(‖c'‖^2-R₀*⟪n,c''⟫) := by
      rw [hA,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      rw [real_inner_smul_right] at hd
      have h2 : ⟪n',c'⟫ = -(V*⟪n,c''⟫) := by linarith
      rw [h2]
      ring
    have hsmall : |R₀*⟪n,c''⟫| ≤ ‖c'‖^2/2 := by
      rw [abs_mul,abs_of_pos hR0]
      calc
        _ ≤ w/2*‖c''‖ := mul_le_mul hR' hinner (abs_nonneg _) (by positivity)
        _ ≤ _ := hcurv
    have hlow : |V| * (‖c'‖^2/2) ≤ ‖A‖*‖c'‖ := by
      have h1 : |V| * (‖c'‖^2/2) ≤ |⟪A,c'⟫| := by
        rw [hAc,abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        have := abs_le.mp hsmall
        exact le_trans (by linarith) (le_abs_self _)
      exact h1.trans (abs_real_inner_le_norm _ _)
    have hV : |V| * ‖c'‖ ≤ 2*‖A‖ := by
      have : |V| * ‖c'‖*‖c'‖ ≤ 2*‖A‖*‖c'‖ := by nlinarith
      exact le_of_mul_le_mul_right this hc'pos
    have hB : R₀ • n' = A - V • c' := by rw [hA]; abel
    have hBn : R₀*‖n'‖ ≤ 3*‖A‖ := by
      have : ‖R₀ • n'‖ ≤ ‖A‖ + ‖V • c'‖ := by rw [hB]; exact norm_sub_le _ _
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hR0] at this
      linarith
    nlinarith [norm_nonneg n',norm_nonneg A,mul_le_mul_of_nonneg_right hR (norm_nonneg n')]

/-! ### Curves of feet -/

section Curve
variable {r w p c L : ℝ} {v : ℝ → ℝ} {u : ℝ → Hairpin.Ambient d} {t v' : ℝ}
  {u' : Hairpin.Ambient d}

theorem unit_deriv_perp {n : ℝ → Hairpin.Ambient d} {n' : Hairpin.Ambient d}
    (hn : HasDerivAt n n' t) (h1 : ∀ τ, ‖n τ‖ = 1) : ⟪n',n t⟫ = 0 := by
  have hi := hn.inner ℝ hn
  have hc : (fun τ => ⟪n τ,n τ⟫) = fun _ => (1:ℝ) := funext fun τ => by
    rw [real_inner_self_eq_norm_sq,h1 τ]; norm_num
  rw [hc] at hi
  have h0 := hi.unique (hasDerivAt_const t (1:ℝ))
  linarith [real_inner_comm (n t) n']

theorem coordinate_deriv (hu : HasDerivAt u u' t) (i : Fin (d+2)) :
    HasDerivAt (fun τ => u τ i) (u' i) t := by
  let ax : Hairpin.Ambient d →L[ℝ] ℝ := EuclideanSpace.proj i
  exact ax.hasFDerivAt.comp_hasDerivAt t hu

theorem direction_deriv (hu : HasDerivAt u u' t) (hdir : ∀ τ, u τ ∈ Direction d) :
    u' 0 = 0 := by
  have h0 := coordinate_deriv hu 0
  have hc : (fun τ => u τ 0) = fun _ => (0:ℝ) := funext fun τ => (hdir τ).1
  rw [hc] at h0
  exact h0.unique (hasDerivAt_const t (0:ℝ))

theorem rotate_deriv (a b : ℝ) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun τ => rotatePlane a b (u τ)) (rotatePlane a b u') t := by
  have h0 := coordinate_deriv hu 0
  have h1 := coordinate_deriv hu 1
  have hA := ((h0.const_mul (a-1)).sub (h1.const_mul b)).smul_const
    (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)
  have hB := ((h0.const_mul b).add (h1.const_mul (a-1))).smul_const
    (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)
  exact hu.add (hA.add hB)

/-- Over the flat part of the profile, in particular along the whole bend. -/
theorem curve_flat (h : Scale d r w p c) (hL : 3*w ≤ L)
    (hflat : L-w/16 < L+r*(2-(v t)^2)) (hv : HasDerivAt v v' t) (hu : HasDerivAt u u' t)
    (hdir : ∀ τ, u τ ∈ Direction d) :
    ∃ σ' ν' : Hairpin.Ambient d,
      HasDerivAt (fun τ => surface d r w p c L (v τ) (u τ)) σ' t ∧
      HasDerivAt (fun τ => normal d r w p c L (v τ) (u τ)) ν' t ∧
      ⟪σ',normal d r w p c L (v t) (u t)⟫ = 0 ∧ w/10*‖ν'‖ ≤ ‖σ'‖ := by
  have hw := h.wpos
  have hr : 0 < r := hw.trans_le h.wr
  have hcont : ContinuousAt (fun τ => L+r*(2-(v τ)^2)) t := by
    have := hv.continuousAt
    fun_prop
  have hev : ∀ᶠ τ in 𝓝 t, L-w/16 < L+r*(2-(v τ)^2) := hcont.eventually (lt_mem_nhds hflat)
  let n := fun τ => normalFrame (v τ) (u τ)
  have hNF := ((smooth_normalFrame (d := d)).differentiable (by simp) (v t,u t)).hasFDerivAt.comp_hasDerivAt
    t (HasDerivAt.prodMk hv hu)
  set n' := (fderiv ℝ (fun q : ℝ × Hairpin.Ambient d => normalFrame q.1 q.2) (v t,u t)) (v',u')
    with hn'
  have hNF' : HasDerivAt n n' t := hNF
  have hsm : ContDiff ℝ ∞ (deriv (Hairpin.core d L r)) :=
    (contDiff_infty_iff_deriv.mp (core_smooth d L r)).2
  have hc₀ : HasDerivAt (fun τ => Hairpin.core d L r (v τ))
      (v' • deriv (Hairpin.core d L r) (v t)) t :=
    ((core_smooth d L r).differentiable (by simp) (v t)).hasDerivAt.scomp t hv
  have hc₁ : HasDerivAt (fun τ => deriv (Hairpin.core d L r) (v τ))
      (v' • deriv (deriv (Hairpin.core d L r)) (v t)) t :=
    (hsm.differentiable (by simp) (v t)).hasDerivAt.scomp t hv
  have hsurf : (fun τ => surface d r w p c L (v τ) (u τ)) =ᶠ[𝓝 t]
      fun τ => Hairpin.core d L r (v τ) + (w/2-c) • n τ := by
    filter_upwards [hev] with τ hτ
    have := collar_flat h hL hτ (u τ) 0
    rwa [collar_zero,add_zero] at this
  have hnorm (τ : ℝ) (hτ : L-w/16 < L+r*(2-(v τ)^2)) :
      normal d r w p c L (v τ) (u τ) = n τ := by
    unfold normal
    rw [slope_bend h hL hτ]
    simp [n]
  have hnormev : (fun τ => normal d r w p c L (v τ) (u τ)) =ᶠ[𝓝 t] n := by
    filter_upwards [hev] with τ hτ using hnorm τ hτ
  have hn1 (τ : ℝ) : ‖n τ‖ = 1 := by simp only [n]; rw [normalFrame_norm,(hdir τ).2]
  have hnn : ⟪n',n t⟫ = 0 := unit_deriv_perp hNF' hn1
  have hperp : (fun τ => ⟪n τ,deriv (Hairpin.core d L r) (v τ)⟫) = fun _ => (0:ℝ) :=
    funext fun τ => core_perp L r (v τ) (hdir τ).1
  have hi := hNF'.inner ℝ hc₁
  rw [hperp] at hi
  have hd := hi.unique (hasDerivAt_const t (0:ℝ))
  have hv2 : v t ∈ Icc (-2:ℝ) 2 := by
    have h1 : -(w/16) < r*(2-(v t)^2) := by linarith
    have h2 : (v t)^2 < 4 := by nlinarith [h.wr]
    exact ⟨by nlinarith,by nlinarith⟩
  obtain ⟨ho,hb⟩ := flat_estimate (d := d) hw (R₀ := w/2-c) (by linarith [h.wc]) (by linarith [h.hc])
    (V := v') (core_regular d L hr (v t)) (h.bendCurv L (v t) hv2) (hn1 t) hnn
    (core_perp L r (v t) (hdir t).1) hd
  refine ⟨_,n',(hc₀.add (hNF'.const_smul (w/2-c))).congr_of_eventuallyEq hsurf,
    hNF'.congr_of_eventuallyEq hnormev,?_,hb⟩
  rw [hnorm t hflat]
  exact ho

/-- On a straight arm. -/
theorem curve_arm (h : Scale d r w p c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (harm : 1 < σ*v t) (hv : HasDerivAt v v' t) (hu : HasDerivAt u u' t)
    (hdir : ∀ τ, u τ ∈ Direction d) :
    ∃ σ' ν' : Hairpin.Ambient d,
      HasDerivAt (fun τ => surface d r w p c L (v τ) (u τ)) σ' t ∧
      HasDerivAt (fun τ => normal d r w p c L (v τ) (u τ)) ν' t ∧
      ⟪σ',normal d r w p c L (v t) (u t)⟫ = 0 ∧ w/10*‖ν'‖ ≤ ‖σ'‖ := by
  have hw := h.wpos
  have hcont : ContinuousAt (fun τ => σ*v τ) t := by
    have := hv.continuousAt
    fun_prop
  have hev : ∀ᶠ τ in 𝓝 t, 1 < σ*v τ := hcont.eventually (lt_mem_nhds harm)
  let R := arm w p c L
  have hRs : ContDiff ℝ ∞ R := smooth w p c L
  have ⟨dR,hR'⟩ := contDiff_infty_iff_deriv.mp hRs
  have d2 := (contDiff_infty_iff_deriv.mp hR').1
  let x := fun τ => L+r*(2-(v τ)^2)
  have hxd : DifferentiableAt ℝ x t := by
    have := hv.differentiableAt
    fun_prop
  set X := deriv x t with hX
  have hx : HasDerivAt x X t := hxd.hasDerivAt
  set G := deriv R (x t) with hG
  set H := deriv (deriv R) (x t) with hH
  have hRx : HasDerivAt (fun τ => R (x τ)) (G*X) t := (dR (x t)).hasDerivAt.comp t hx
  have hgx : HasDerivAt (fun τ => deriv R (x τ)) (H*X) t := (d2 (x t)).hasDerivAt.comp t hx
  let nu := fun τ => rotatePlane (-σ) 0 (u τ)
  set nu' := rotatePlane (-σ) 0 u' with hnu'
  have hnu : HasDerivAt nu nu' t := rotate_deriv (-σ) 0 hu
  have hnu0 (τ : ℝ) : nu τ 0 = 0 := rotate_arm_zero (hdir τ).1
  have hnu1 (τ : ℝ) : ‖nu τ‖ = 1 := (rotate_arm_norm hσ (u τ)).trans (hdir τ).2
  have hnu0' : nu' 0 = 0 := rotate_arm_zero (direction_deriv hu hdir)
  have hperp : ⟪nu',nu t⟫ = 0 := unit_deriv_perp hnu hnu1
  -- the surface
  have hsurf : (fun τ => surface d r w p c L (v τ) (u τ)) =ᶠ[𝓝 t]
      fun τ => (x τ) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d) +
        (σ*r) • (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d) +
        R (x τ) • nu τ := by
    filter_upwards [hev] with τ hτ
    simp only [surface,sweepRadius]
    rw [core_arm L r hσ hτ,normalFrame_arm hσ hτ,rotate_smul]
    rfl
  have hσd : HasDerivAt (fun τ => (x τ) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d) +
        (σ*r) • (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d) +
        R (x τ) • nu τ)
      (X • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d) + (G*X) • nu t +
        R (x t) • nu') t := by
    have h1 := ((hx.smul_const (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)).add_const
      ((σ*r) • (EuclideanSpace.single (1 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d))).add (hRx.smul hnu)
    exact h1.congr_deriv (by abel)
  -- the normal
  have hnormeq (τ : ℝ) (hτ : 1 < σ*v τ) : normal d r w p c L (v τ) (u τ) =
      (√(1+(deriv R (x τ))^2))⁻¹ •
        (nu τ - deriv R (x τ) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)) := by
    simp only [normal,slope]
    rw [normalFrame_arm hσ hτ]
  have hnormev : (fun τ => normal d r w p c L (v τ) (u τ)) =ᶠ[𝓝 t] fun τ =>
      (√(1+(deriv R (x τ))^2))⁻¹ •
        (nu τ - deriv R (x τ) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)) := by
    filter_upwards [hev] with τ hτ using hnormeq τ hτ
  have hpos : 0 < 1+G^2 := by positivity
  have hSpos : 0 < √(1+G^2) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun τ => 1+(deriv R (x τ))^2) (2*G*(H*X)) t := by
    have := (hgx.pow 2).const_add 1
    simpa using this
  have hS : HasDerivAt (fun τ => √(1+(deriv R (x τ))^2)) (G*(H*X)/√(1+G^2)) t := by
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    change 2*G*(H*X)/(2*√(1+G^2)) = G*(H*X)/√(1+G^2)
    field_simp
  have hSinv := hS.inv hSpos.ne'
  have hm : HasDerivAt (fun τ => nu τ - deriv R (x τ) •
        (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d))
      (nu' - (H*X) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)) t :=
    hnu.sub (hgx.smul_const _)
  have hνd : HasDerivAt (fun τ => (√(1+(deriv R (x τ))^2))⁻¹ •
        (nu τ - deriv R (x τ) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)))
      ((√(1+G^2))⁻¹ • ((nu' - (H*X) • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)) -
        (G*(H*X)/(√(1+G^2))^2) •
          (nu t - G • (EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ) : Hairpin.Ambient d)))) t := by
    refine (hSinv.smul hm).congr_deriv ?_
    have hk : -(G*(H*X)/√(1+G^2))/(√(1+G^2))^2 = -((√(1+G^2))⁻¹*(G*(H*X)/(√(1+G^2))^2)) := by
      field_simp
    rw [hk]
    module
  have hRlow : 4*w/10 ≤ R (x t) := by
    have := (bounds (w := w) (p := p) (len := L) (x := x t) h.hc.le).1
    linarith [h.wc]
  obtain ⟨ho,hb⟩ := arm_estimate (d := d) hw (hnu0 t) (hnu1 t) hnu0' hperp (X := X) (G := G)
    hRlow (h.bend2 L (x t))
  refine ⟨_,_,hσd.congr_of_eventuallyEq hsurf,hνd.congr_of_eventuallyEq hnormev,?_,hb⟩
  rw [hnormeq t harm]
  exact ho

/-- **The explicit normal is the normal, with turning rate at most `10/w`.**
Along every differentiable curve of feet on the lateral boundary of `T_L`
(any real `L ≥ 3w`), the velocity of the surface point is orthogonal to the
explicit unit normal, and `w/10` times the speed of the normal is at most the
speed of the surface point. -/
theorem normal_along_curve (h : Scale d r w p c) (hL : 3*w ≤ L) (hv : HasDerivAt v v' t)
    (hu : HasDerivAt u u' t) (hdir : ∀ τ, u τ ∈ Direction d) :
    ∃ σ' ν' : Hairpin.Ambient d,
      HasDerivAt (fun τ => surface d r w p c L (v τ) (u τ)) σ' t ∧
      HasDerivAt (fun τ => normal d r w p c L (v τ) (u τ)) ν' t ∧
      ⟪σ',normal d r w p c L (v t) (u t)⟫ = 0 ∧ w/10*‖ν'‖ ≤ ‖σ'‖ := by
  rcases foot_cases (v t) with hb | ⟨σ,hσ,ha⟩
  · exact curve_flat h hL (flat_of_bend h hb) hv hu hdir
  · exact curve_arm h hσ ha hv hu hdir

end Curve

end ExtendibilityPaper.SectionNine.Retraction.ForwardTenth

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.normal_along_curve] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
