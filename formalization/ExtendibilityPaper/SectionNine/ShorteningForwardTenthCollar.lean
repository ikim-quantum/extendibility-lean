import ExtendibilityPaper.SectionNine.ShorteningNormalSweep

/-! # The `w/10` normal collar of the actual lateral boundary of `T_λ`

No auxiliary capped disk occurs here. The lateral boundary of the physical
tube of Lemma 9.9 is parametrized by the hairpin parameter `v` and a unit
transverse direction `u`; its outward unit normal is written down explicitly
(tilted by the profile slope on the arms, radial along the bend), and the
displacement map `collar v u s = surface v u + s • normal v u` is studied for
`|s| ≤ w/10`, for every real arm length `L ≥ 3w`.

* On a straight arm the displaced point is the planar normal offset of the
  profile graph (`RetractionCollar.offset`), carried rigidly.
* Along the bend the displaced point lies in the normal disk of the core of
  radius `w/2 - c + s`.
* Both descriptions are normal coordinates about the core within its
  injectivity radius, which gives global injectivity across the seams. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction.ForwardTenth
open Hairpin Set Metric Real
open scoped RealInnerProductSpace ContDiff Topology
variable {d : ℕ}

/-- Unit transverse directions. -/
def Direction (d : ℕ) : Set (Hairpin.Ambient d) := {u | u 0 = 0 ∧ ‖u‖ = 1}

/-- Slope of the arm profile at the foot with hairpin parameter `v`. -/
def slope (r w p c L v : ℝ) : ℝ := deriv (arm w p c L) (L+r*(2-v^2))

/-- The lateral boundary of the tube. -/
def surface (d : ℕ) (r w p c L v : ℝ) (u : Hairpin.Ambient d) : Hairpin.Ambient d :=
  core d L r v + normalFrame v (sweepRadius r w p c L v • u)

/-- The outward unit normal of the lateral boundary. -/
def normal (d : ℕ) (r w p c L v : ℝ) (u : Hairpin.Ambient d) : Hairpin.Ambient d :=
  (√(1+(slope r w p c L v)^2))⁻¹ •
    (normalFrame v u - slope r w p c L v • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ))

/-- Displacement by `s` along the outward normal. -/
def collar (d : ℕ) (r w p c L v : ℝ) (u : Hairpin.Ambient d) (s : ℝ) : Hairpin.Ambient d :=
  surface d r w p c L v u + s • normal d r w p c L v u

/-- The quantitative regime: wide tube, wide bend. -/
structure Scale (d : ℕ) (r w p c : ℝ) : Prop where
  wpos : 0 < w
  hp : 8 ≤ p
  hc : 0 < c
  wc : 10*c ≤ w
  wr : w ≤ r
  core : ∀ (L t s : ℝ) (q : Hairpin.Ambient d), dist q (core d L r t) ≤ 3/5*w →
    dist q (core d L r s) ≤ 3/5*w → ⟪core d L r t-q,deriv (core d L r) t⟫ = 0 →
    ⟪core d L r s-q,deriv (core d L r) s⟫ = 0 → t = s
  slope : ∀ L x, |deriv (arm w p c L) x| ≤ 1
  bend2 : ∀ L x, |deriv (deriv (arm w p c L)) x| ≤ 1/w
  armCollar : ∀ L x s, |s| ≤ w/10 → 0 < (offset (arm w p c L) x s).2 ∧
    ∀ y t, offset (arm w p c L) x s = offset (arm w p c L) y t → x = y ∧ s = t
  bendCurv : ∀ L v, v ∈ Icc (-2:ℝ) 2 →
    w/2*‖deriv (deriv (Hairpin.core d L r)) v‖ ≤ ‖deriv (Hairpin.core d L r) v‖^2/2

theorem core_deriv (d : ℕ) (L r : ℝ) :
    deriv (Hairpin.core d L r) = fun v => r • deriv (Hairpin.core d 0 1) v := by
  funext v
  have he : Hairpin.core d L r = fun t => plane d L 0 + r • Hairpin.core d 0 1 t :=
    funext (core_rescale d L r)
  rw [he]
  exact ((((core_smooth d 0 1).differentiable (by norm_num) v).hasDerivAt.const_smul r).const_add
    (plane d L 0)).deriv

theorem core_deriv2 (d : ℕ) (L r : ℝ) :
    deriv (deriv (Hairpin.core d L r)) = fun v => r • deriv (deriv (Hairpin.core d 0 1)) v := by
  funext v
  rw [core_deriv]
  have hsm : ContDiff ℝ ∞ (deriv (Hairpin.core d 0 1)) :=
    (contDiff_infty_iff_deriv.mp (core_smooth d 0 1)).2
  exact ((hsm.differentiable (by simp) v).hasDerivAt.const_smul r).deriv

/-- The regime is reached for every bend-to-width ratio beyond a dimensional
constant and every sufficiently large width. -/
theorem exists_scale (d : ℕ) : ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ p c : ℝ, 8 ≤ p → 0 < c →
    ∃ w₀ : ℝ, ∀ w : ℝ, w₀ ≤ w → ∀ r : ℝ, K₀*w ≤ r → Scale d r w p c := by
  obtain ⟨δ,hδ,hcore⟩ := scaled_normal_radius d
  have hsm : ContDiff ℝ ∞ (deriv (Hairpin.core d 0 1)) :=
    (contDiff_infty_iff_deriv.mp (core_smooth d 0 1)).2
  have hsm2 : ContDiff ℝ ∞ (deriv (deriv (Hairpin.core d 0 1))) :=
    (contDiff_infty_iff_deriv.mp hsm).2
  obtain ⟨v₀,_,hmin⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_isMinOn
    ⟨0,by norm_num⟩ hsm.continuous.norm.continuousOn
  have hm₀ : 0 < ‖deriv (Hairpin.core d 0 1) v₀‖ :=
    norm_pos_iff.mpr (core_regular d 0 (by norm_num) v₀)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hsm2.continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  let m₁ := ‖deriv (Hairpin.core d 0 1) v₀‖^2
  have hm₁ : 0 < m₁ := by positivity
  refine ⟨max 1 (max (3/(5*δ)) (C/m₁)),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro p c hp hc
  obtain ⟨w₁,hw₁⟩ := uniform_derivative_bounds (by linarith : 0 < p) hc
  obtain ⟨w₂,hw₂⟩ := arm_normal_collar (by linarith : 0 < p) hc
  refine ⟨max (max w₁ w₂) (10*c),?_⟩
  intro w hw r hr
  have hwa : w₁ ≤ w := ((le_max_left _ _).trans (le_max_left _ _)).trans hw
  have hwb : w₂ ≤ w := ((le_max_right _ _).trans (le_max_left _ _)).trans hw
  have hwc : 10*c ≤ w := (le_max_right _ _).trans hw
  have hw0 : 0 < w := by linarith
  have hK1 : w ≤ r := by
    have := mul_le_mul_of_nonneg_right (le_max_left 1 (max (3/(5*δ)) (C/m₁))) hw0.le
    linarith
  have hK2 : 3/(5*δ)*w ≤ r :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hw0.le).trans hr
  have hK3 : C/m₁*w ≤ r :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hw0.le).trans hr
  have hr0 : 0 < r := hw0.trans_le hK1
  refine ⟨hw0,hp,hc,hwc,hK1,?_,?_,?_,?_,?_⟩
  · intro L t s q ht hs hnt hns
    have hle : 3/5*w ≤ δ*r := by
      have h := mul_le_mul_of_nonneg_left hK2 hδ.le
      have he : δ*(3/(5*δ)*w) = 3/5*w := by field_simp
      linarith
    exact hcore L r hr0 t s q (ht.trans hle) (hs.trans hle) hnt hns
  · intro L x
    refine (hw₁ w hwa L x).1.trans (Real.sqrt_le_one.mpr ?_ |>.trans (le_refl 1))
    rw [div_le_one hw0]
    linarith
  · exact fun L x => (hw₁ w hwa L x).2
  · exact fun L x s hs => hw₂ w hwb L x s hs
  · intro L v hv
    rw [core_deriv2 d L r,core_deriv d L r]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hr0]
    have hlow : m₁ ≤ ‖deriv (Hairpin.core d 0 1) v‖^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (isMinOn_iff.mp hmin v hv) 2
    have hup : ‖deriv (deriv (Hairpin.core d 0 1)) v‖ ≤ C := hC v hv
    have h3 : C*w ≤ r*m₁ := by
      have h5 : C*w/m₁ ≤ r := by rw [show C*w/m₁ = C/m₁*w by ring]; exact hK3
      exact (div_le_iff₀ hm₁).mp h5
    have h4 : w*‖deriv (deriv (Hairpin.core d 0 1)) v‖ ≤ r*‖deriv (Hairpin.core d 0 1) v‖^2 :=
      calc
        _ ≤ w*C := mul_le_mul_of_nonneg_left hup hw0.le
        _ ≤ r*m₁ := by rw [mul_comm]; exact h3
        _ ≤ _ := mul_le_mul_of_nonneg_left hlow hr0.le
    nlinarith [mul_le_mul_of_nonneg_left h4 hr0.le]

/-! ### The normal frame on the straight arms -/

theorem height_deriv_arm {v : ℝ} (hv : 1 < |v|) : deriv Hairpin.height v = 0 := by
  have h := Hairpin.straight_tangent 0 hv
  rw [Hairpin.core_velocity] at h
  have h1 := congrArg (fun z : Hairpin.Ambient 0 => z 1) h
  simpa [Hairpin.plane] using h1

theorem abs_of_arm {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) : 1 < |v| := by
  rcases hσ with rfl | rfl
  · exact lt_abs.mpr (Or.inl (by linarith))
  · exact lt_abs.mpr (Or.inr (by linarith))

/-- On either straight arm the normal frame is a constant half-turn or the identity. -/
theorem normalFrame_arm {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) (x : Hairpin.Ambient d) :
    normalFrame v x = rotatePlane (-σ) 0 x := by
  have hd := height_deriv_arm (abs_of_arm hσ hv)
  have hs : Hairpin.speed v = 2*|v| := by
    unfold Hairpin.speed
    rw [hd,show (-2*v)^2+(0:ℝ)^2 = (2*|v|)^2 by nlinarith [sq_abs v]]
    exact Real.sqrt_sq (by positivity)
  have hc : Hairpin.axisCos v = -σ := by
    unfold Hairpin.axisCos
    rw [hs]
    rcases hσ with rfl | rfl
    · have hv' : 0 < v := by linarith
      rw [abs_of_pos hv',div_eq_iff (by linarith : (2*v) ≠ 0)]
      ring
    · have hv' : v < 0 := by linarith
      rw [abs_of_neg hv',div_eq_iff (by linarith : (2*(-v)) ≠ 0)]
      ring
  have hsn : Hairpin.axisSin v = 0 := by
    unfold Hairpin.axisSin
    rw [hd,zero_div]
  unfold normalFrame
  rw [hc,hsn]

theorem rotate_smul (a b k : ℝ) (x : Hairpin.Ambient d) :
    rotatePlane a b (k • x) = k • rotatePlane a b x := by
  unfold rotatePlane plane
  simp only [PiLp.smul_apply,smul_eq_mul,smul_add,smul_smul]
  module

theorem rotate_arm_zero {σ : ℝ} {u : Hairpin.Ambient d} (hu : u 0 = 0) :
    rotatePlane (-σ) 0 u 0 = 0 := by
  rw [rotate_zero,hu]; ring

theorem rotate_arm_norm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (u : Hairpin.Ambient d) :
    ‖rotatePlane (-σ) 0 u‖ = ‖u‖ :=
  rotate_norm (by rcases hσ with rfl | rfl <;> norm_num) u

theorem height_arm {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) : Hairpin.height v = σ := by
  rcases hσ with rfl | rfl
  · exact Hairpin.height_upper (by linarith)
  · exact Hairpin.height_lower (by linarith)

theorem core_arm (L r : ℝ) {v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v) :
    Hairpin.core d L r v = plane d (L+r*(2-v^2)) (σ*r) := by
  rw [Hairpin.core,height_arm hσ hv,mul_comm r σ]

theorem offset_eq (R : ℝ → ℝ) (x s : ℝ) :
    offset R x s = (x-(s/√(1+(deriv R x)^2))*deriv R x,R x+s/√(1+(deriv R x)^2)) := rfl

/-! ### The two local forms of the displacement -/

/-- On a straight arm the displaced point is the planar normal offset of the
profile graph, carried by the rigid arm frame. -/
theorem collar_arm {r w p c L v σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hv : 1 < σ*v)
    (u : Hairpin.Ambient d) (s : ℝ) :
    collar d r w p c L v u s =
      plane d (offset (arm w p c L) (L+r*(2-v^2)) s).1 (σ*r) +
        (offset (arm w p c L) (L+r*(2-v^2)) s).2 • rotatePlane (-σ) 0 u := by
  rw [offset_eq]
  simp only [collar,surface,normal,slope,sweepRadius]
  rw [core_arm L r hσ hv,normalFrame_arm hσ hv,normalFrame_arm hσ hv,rotate_smul]
  simp only [plane]
  module

/-- The profile is flat near the bend. -/
theorem arm_flat {r w p c : ℝ} (h : Scale d r w p c) {L x : ℝ} (hL : 3*w ≤ L)
    (hx : L-w/16 < x) : arm w p c L x = w/2-c ∧ deriv (arm w p c L) x = 0 := by
  refine ⟨radius_at_joint h.wpos h.hp hL hx.le,?_⟩
  have he : arm w p c L =ᶠ[𝓝 x] fun _ => w/2-c := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact radius_at_joint h.wpos h.hp hL (le_of_lt hy)
  exact ((hasDerivAt_const x (w/2-c)).congr_of_eventuallyEq he).deriv

/-- Over the flat part of the profile, in particular along the whole bend,
the displaced point lies in the normal disk of the core. -/
theorem collar_flat {r w p c : ℝ} (h : Scale d r w p c) {L v : ℝ} (hL : 3*w ≤ L)
    (hv : L-w/16 < L+r*(2-v^2)) (u : Hairpin.Ambient d) (s : ℝ) :
    collar d r w p c L v u s = Hairpin.core d L r v + (w/2-c+s) • normalFrame v u := by
  obtain ⟨hR,hg⟩ := arm_flat h hL hv
  simp only [collar,surface,normal,slope,sweepRadius]
  rw [hR,hg,normalFrame_smul]
  simp
  module

theorem flat_of_bend {r w p c : ℝ} (h : Scale d r w p c) {L v : ℝ} (hv : |v| ≤ 1) :
    L-w/16 < L+r*(2-v^2) := by
  have hv2 : v^2 ≤ 1 := by
    have := abs_le.mp hv
    nlinarith
  have hr : 0 < r := h.wpos.trans_le h.wr
  nlinarith [h.wpos]

theorem foot_cases (v : ℝ) : |v| ≤ 1 ∨ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 < σ*v := by
  by_cases hv : |v| ≤ 1
  · exact Or.inl hv
  · right
    rcases lt_abs.mp (lt_of_not_ge hv) with h | h
    · exact ⟨1,Or.inl rfl,by linarith⟩
    · exact ⟨-1,Or.inr rfl,by linarith⟩

/-! ### Normal coordinates about the core -/

theorem core_perp (L r v : ℝ) {y : Hairpin.Ambient d} (hy : y 0 = 0) :
    ⟪normalFrame v y,deriv (Hairpin.core d L r) v⟫ = 0 := by
  rw [normalFrame_coordinates,hy,mul_zero]

/-- Uniqueness of normal coordinates within the injectivity radius of the core. -/
theorem core_normal_unique {r w p c : ℝ} (h : Scale d r w p c) (L : ℝ) {v₁ v₂ ρ₁ ρ₂ : ℝ}
    {u₁ u₂ : Hairpin.Ambient d} (hu₁ : u₁ ∈ Direction d) (hu₂ : u₂ ∈ Direction d)
    (h₁ : 0 < ρ₁) (h₁' : ρ₁ ≤ 3/5*w) (h₂ : 0 < ρ₂) (h₂' : ρ₂ ≤ 3/5*w)
    (he : Hairpin.core d L r v₁ + normalFrame v₁ (ρ₁ • u₁) =
      Hairpin.core d L r v₂ + normalFrame v₂ (ρ₂ • u₂)) : v₁ = v₂ ∧ ρ₁ = ρ₂ ∧ u₁ = u₂ := by
  let q := Hairpin.core d L r v₁ + normalFrame v₁ (ρ₁ • u₁)
  have hz (ρ : ℝ) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) : (ρ • u) 0 = 0 := by
    simp [hu.1]
  have hd (v ρ : ℝ) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) (hρ : 0 < ρ) :
      dist (Hairpin.core d L r v + normalFrame v (ρ • u)) (Hairpin.core d L r v) = ρ := by
    rw [dist_eq_norm,add_sub_cancel_left,normalFrame_norm,norm_smul,hu.2,mul_one,
      Real.norm_eq_abs,abs_of_pos hρ]
  have hp (v ρ : ℝ) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) :
      ⟪Hairpin.core d L r v - (Hairpin.core d L r v + normalFrame v (ρ • u)),
        deriv (Hairpin.core d L r) v⟫ = 0 := by
    rw [sub_add_cancel_left,inner_neg_left,core_perp L r v (hz ρ hu),neg_zero]
  have hv : v₁ = v₂ := h.core L v₁ v₂ q ((hd v₁ ρ₁ hu₁ h₁).le.trans h₁')
    (by change dist (Hairpin.core d L r v₁ + normalFrame v₁ (ρ₁ • u₁)) _ ≤ _
        rw [he]; exact (hd v₂ ρ₂ hu₂ h₂).le.trans h₂')
    (hp v₁ ρ₁ hu₁)
    (by change ⟪_ - (Hairpin.core d L r v₁ + normalFrame v₁ (ρ₁ • u₁)),_⟫ = 0
        rw [he]; exact hp v₂ ρ₂ hu₂)
  subst hv
  have hn := normalFrame_injective v₁ (add_left_cancel he)
  have hnorm := congrArg norm hn
  rw [norm_smul,norm_smul,hu₁.2,hu₂.2,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos h₁,abs_of_pos h₂] at hnorm
  subst hnorm
  exact ⟨rfl,rfl,smul_right_injective _ h₁.ne' hn⟩

/-- A point over a straight arm is in normal coordinates about the core. -/
theorem arm_point_core {r L σ x' : ℝ} (hr : 0 < r) (hσ : σ = 1 ∨ σ = -1) (hx : x' < L+r)
    (y : Hairpin.Ambient d) :
    ∃ v : ℝ, 1 < σ*v ∧ L+r*(2-v^2) = x' ∧
      plane d x' (σ*r) + rotatePlane (-σ) 0 y = Hairpin.core d L r v + normalFrame v y := by
  have hpos : 1 < 2-(x'-L)/r := by
    have : (x'-L)/r < 1 := (div_lt_one hr).mpr (by linarith)
    linarith
  have hsq : 1 < √(2-(x'-L)/r) := by
    rw [show (1:ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hpos
  have hσ2 : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hv : 1 < σ*(σ*√(2-(x'-L)/r)) := by rw [←mul_assoc,hσ2,one_mul]; exact hsq
  have hx' : L+r*(2-(σ*√(2-(x'-L)/r))^2) = x' := by
    rw [mul_pow,Real.sq_sqrt (by linarith),show σ^2 = 1 by rw [sq]; exact hσ2]
    field_simp
    ring
  refine ⟨σ*√(2-(x'-L)/r),hv,hx',?_⟩
  rw [core_arm L r hσ hv,normalFrame_arm hσ hv,hx']

/-- Planar offsets stay near the foot. -/
theorem offset_bounds {r w p c : ℝ} (h : Scale d r w p c) (L x : ℝ) {s : ℝ} (hs : |s| ≤ w/10) :
    |(offset (arm w p c L) x s).1 - x| ≤ |s| * |deriv (arm w p c L) x| ∧
      (offset (arm w p c L) x s).2 ≤ 3/5*w := by
  rw [offset_eq]
  have hS : 1 ≤ √(1+(deriv (arm w p c L) x)^2) :=
    Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (deriv (arm w p c L) x)])
  have hSpos : 0 < √(1+(deriv (arm w p c L) x)^2) := by linarith
  have hfrac : |s/√(1+(deriv (arm w p c L) x)^2)| ≤ |s| := by
    rw [abs_div,abs_of_pos hSpos]
    exact div_le_self (abs_nonneg _) hS
  constructor
  · simp only
    rw [show x-s/√(1+(deriv (arm w p c L) x)^2)*deriv (arm w p c L) x-x =
      -(s/√(1+(deriv (arm w p c L) x)^2)*deriv (arm w p c L) x) by ring,abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
  · simp only
    have hup := (bounds (w := w) (p := p) (len := L) (x := x) h.hc.le).2
    have := (abs_le.mp hfrac).2
    linarith

/-- Every displaced point is in normal coordinates about the core, within
its injectivity radius; the coordinates are read off from the two local forms. -/
theorem collar_core_form {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) (v : ℝ)
    (u : Hairpin.Ambient d) {s : ℝ} (hs : |s| ≤ w/10) :
    ∃ v' ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ 3/5*w ∧
      collar d r w p c L v u s = Hairpin.core d L r v' + normalFrame v' (ρ' • u) ∧
      ((|v| ≤ 1 ∧ v' = v ∧ ρ' = w/2-c+s) ∨
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 1 < σ*v ∧ 1 < σ*v' ∧
          L+r*(2-v'^2) = (offset (arm w p c L) (L+r*(2-v^2)) s).1 ∧
          ρ' = (offset (arm w p c L) (L+r*(2-v^2)) s).2) := by
  have hr : 0 < r := h.wpos.trans_le h.wr
  obtain ⟨hsl,hsu⟩ := abs_le.mp hs
  rcases foot_cases v with hv | ⟨σ,hσ,hv⟩
  · refine ⟨v,w/2-c+s,by linarith [h.wc,h.hc],by linarith [h.hc],?_,Or.inl ⟨hv,rfl,rfl⟩⟩
    rw [collar_flat h hL (flat_of_bend h hv),normalFrame_smul]
  · let x := L+r*(2-v^2)
    obtain ⟨hpos,_⟩ := h.armCollar L x s hs
    obtain ⟨hdx,hρ⟩ := offset_bounds h L x hs
    have hxlt : x < L+r := by
      have hv2 : 1 < v^2 := by
        have := abs_of_arm hσ hv
        nlinarith [abs_nonneg v,sq_abs v]
      dsimp only [x]; nlinarith
    have hx' : (offset (arm w p c L) x s).1 < L+r := by
      by_cases hflat : L-w/16 < x
      · rw [(arm_flat h hL hflat).2,abs_zero,mul_zero] at hdx
        have := abs_nonpos_iff.mp hdx
        linarith
      · have h1 := (abs_le.mp hdx).2
        have h2 : |s| * |deriv (arm w p c L) x| ≤ w/10 :=
          (mul_le_mul hs (h.slope L x) (abs_nonneg _) (by linarith [h.wpos])).trans (by linarith)
        linarith [h.wr,h.wpos,not_lt.mp hflat]
    obtain ⟨v',hv',hax,hpt⟩ := arm_point_core hr hσ hx'
      ((offset (arm w p c L) x s).2 • u)
    refine ⟨v',(offset (arm w p c L) x s).2,hpos,hρ,?_,Or.inr ⟨σ,hσ,hv,hv',hax,rfl⟩⟩
    rw [collar_arm hσ hv,←rotate_smul]
    exact hpt

/-- **Embedded collar.** For every real arm length `L ≥ 3w`, displacement of
the whole lateral boundary along its unit normal is injective up to depth
`w/10` on both sides, including across the seams between arms and bend and
between the two arms. -/
theorem collar_injective {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L)
    {v₁ v₂ s₁ s₂ : ℝ} {u₁ u₂ : Hairpin.Ambient d} (hu₁ : u₁ ∈ Direction d)
    (hu₂ : u₂ ∈ Direction d) (hs₁ : |s₁| ≤ w/10) (hs₂ : |s₂| ≤ w/10)
    (he : collar d r w p c L v₁ u₁ s₁ = collar d r w p c L v₂ u₂ s₂) :
    v₁ = v₂ ∧ u₁ = u₂ ∧ s₁ = s₂ := by
  have hr : 0 < r := h.wpos.trans_le h.wr
  obtain ⟨a₁,ρ₁,hρ₁,hρ₁',hf₁,hc₁⟩ := collar_core_form h hL v₁ u₁ hs₁
  obtain ⟨a₂,ρ₂,hρ₂,hρ₂',hf₂,hc₂⟩ := collar_core_form h hL v₂ u₂ hs₂
  rw [hf₁,hf₂] at he
  obtain ⟨ha,hρ,hu⟩ := core_normal_unique h L hu₁ hu₂ hρ₁ hρ₁' hρ₂ hρ₂' he
  subst ha hρ hu
  rcases hc₁ with ⟨hv₁,rfl,hρa⟩ | ⟨σ,hσ,hv₁,ha₁,hx₁,hρa⟩
  · rcases hc₂ with ⟨_,rfl,hρb⟩ | ⟨τ,hτ,_,ha₂,_,_⟩
    · exact ⟨rfl,rfl,by linarith⟩
    · exfalso
      have := abs_of_arm hτ ha₂
      linarith
  · rcases hc₂ with ⟨hv₂,rfl,_⟩ | ⟨τ,hτ,hv₂,ha₂,hx₂,hρb⟩
    · exfalso
      have := abs_of_arm hσ ha₁
      linarith
    · have hστ : σ = τ := by
        rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
        · rfl
        · exfalso; linarith
        · exfalso; linarith
        · rfl
      subst hστ
      have hoff : offset (arm w p c L) (L+r*(2-v₁^2)) s₁ =
          offset (arm w p c L) (L+r*(2-v₂^2)) s₂ :=
        Prod.ext (hx₁.symm.trans hx₂) (hρa.symm.trans hρb)
      obtain ⟨hx,hs⟩ := (h.armCollar L _ s₁ hs₁).2 _ _ hoff
      have hsq : v₁^2 = v₂^2 := by
        have := mul_left_cancel₀ hr.ne' (by linarith : r*(2-v₁^2) = r*(2-v₂^2))
        linarith
      have hv : v₁ = v₂ := by
        have hmul : (v₁-v₂)*(v₁+v₂) = 0 := by nlinarith
        rcases mul_eq_zero.mp hmul with e | e
        · linarith
        · exfalso
          rcases hσ with rfl | rfl <;> nlinarith
      exact ⟨hv,rfl,hs⟩

/-! ### The normal is a unit vector -/

theorem norm_tilt {nu : Hairpin.Ambient d} (h0 : nu 0 = 0) (h1 : ‖nu‖ = 1) (g : ℝ) :
    ‖nu - g • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)‖^2 = 1+g^2 := by
  rw [norm_sub_sq_real,h1,real_inner_smul_right,EuclideanSpace.inner_single_right,h0,norm_smul]
  simp
  
theorem slope_bend {r w p c : ℝ} (h : Scale d r w p c) {L v : ℝ} (hL : 3*w ≤ L)
    (hv : L-w/16 < L+r*(2-v^2)) : slope r w p c L v = 0 :=
  (arm_flat h hL hv).2

theorem normal_norm {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) (v : ℝ)
    {u : Hairpin.Ambient d} (hu : u ∈ Direction d) : ‖normal d r w p c L v u‖ = 1 := by
  have key (nu : Hairpin.Ambient d) (h0 : nu 0 = 0) (h1 : ‖nu‖ = 1) (g : ℝ) :
      ‖(√(1+g^2))⁻¹ • (nu - g • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ))‖ = 1 := by
    have hpos : 0 < 1+g^2 := by positivity
    have hn : ‖nu - g • EuclideanSpace.single (0 : Fin (d+2)) (1:ℝ)‖ = √(1+g^2) := by
      rw [←norm_tilt h0 h1 g,Real.sqrt_sq (norm_nonneg _)]
    rw [norm_smul,hn,norm_inv,Real.norm_eq_abs,abs_of_pos (Real.sqrt_pos.mpr hpos),
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne']
  rcases foot_cases v with hv | ⟨σ,hσ,hv⟩
  · unfold normal
    rw [slope_bend h hL (flat_of_bend h hv)]
    simp [normalFrame_norm,hu.2]
  · unfold normal
    rw [normalFrame_arm hσ hv]
    exact key _ (rotate_arm_zero hu.1) ((rotate_arm_norm hσ u).trans hu.2) _

theorem dist_collar_surface {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) (v : ℝ)
    {u : Hairpin.Ambient d} (hu : u ∈ Direction d) (s : ℝ) :
    dist (collar d r w p c L v u s) (surface d r w p c L v u) = |s| := by
  rw [collar,dist_eq_norm,add_sub_cancel_left,norm_smul,normal_norm h hL v hu,mul_one,
    Real.norm_eq_abs]

/-! ### Sides of the collar -/

/-- Second-order Taylor bound for the arm profile. -/
theorem arm_taylor {r w p c : ℝ} (h : Scale d r w p c) (L x y : ℝ) :
    |arm w p c L y - arm w p c L x - deriv (arm w p c L) x*(y-x)| ≤ 1/w*(y-x)^2 := by
  let R := arm w p c L
  have hR : ContDiff ℝ ∞ R := smooth w p c L
  have ⟨dR,hR'⟩ := contDiff_infty_iff_deriv.mp hR
  have d2 := (contDiff_infty_iff_deriv.mp hR').1
  have hlip (a b : ℝ) : |deriv R a - deriv R b| ≤ 1/w*|a-b| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv R) (C := 1/w) (s := univ)
      (fun z _ => d2 z) (fun z _ => by simpa using h.bend2 L z) convex_univ (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  let f := fun z : ℝ => R z - deriv R x*z
  have hf (z : ℝ) : HasDerivAt f (deriv R z - deriv R x) z := by
    have h1 : HasDerivAt (fun z : ℝ => deriv R x*z) (deriv R x) z := by
      simpa using (hasDerivAt_id z).const_mul (deriv R x)
    exact (dR z).hasDerivAt.sub h1
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1/w*|y-x|) (s := uIcc x y)
    (fun z _ => (hf z).differentiableAt) (fun z hz => by
      rw [(hf z).deriv,Real.norm_eq_abs]
      exact (hlip z x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz)
        (by have := h.wpos; positivity)))
    (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  have he : f y - f x = R y - R x - deriv R x*(y-x) := by simp only [f]; ring
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs] at hb
  calc
    _ ≤ 1/w*|y-x| *|y-x| := hb
    _ = 1/w*(y-x)^2 := by rw [mul_assoc,←sq,sq_abs]

/-- A planar offset lies on or below the profile graph exactly when the
displacement is inward. -/
theorem offset_side {r w p c : ℝ} (h : Scale d r w p c) (L x : ℝ) {s : ℝ} (hs : |s| ≤ w/10) :
    (offset (arm w p c L) x s).2 ≤ arm w p c L (offset (arm w p c L) x s).1 ↔ s ≤ 0 := by
  rw [offset_eq]
  simp only
  set g := deriv (arm w p c L) x with hg
  set S := √(1+g^2) with hS
  have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg g])
  have hS2 : S^2 = 1+g^2 := Real.sq_sqrt (by positivity)
  set a := s/S with ha
  have haS : a*S = s := div_mul_cancel₀ s (by linarith : S ≠ 0)
  have ht := arm_taylor h L x (x-a*g)
  rw [show x-a*g-x = -(a*g) by ring,neg_sq] at ht
  obtain ⟨htl,htu⟩ := abs_le.mp ht
  have hw := h.wpos
  have hrem : 1/w*(a*g)^2 ≤ |s|/10 := by
    have h1 : (a*g)^2 ≤ s^2 := by
      have : (a*g)^2 ≤ (a*S)^2 := by nlinarith [sq_nonneg a,sq_nonneg (a*g)]
      rwa [haS] at this
    have h2 : s^2 ≤ |s| *(w/10) := by
      rw [←sq_abs s,sq]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg s)
    rw [one_div,inv_mul_le_iff₀ hw]
    nlinarith
  have hid : a+a*g^2 = s*S := by
    have : a*S^2 = s*S := by rw [sq,←mul_assoc,haS]
    rw [←this,hS2]; ring
  constructor
  · intro hle
    by_contra hpos
    replace hpos := not_le.mp hpos
    have habs : |s| = s := abs_of_pos hpos
    nlinarith
  · intro hle
    have habs : |s| = -s := abs_of_nonpos hle
    nlinarith

/-- **Two sides.** A displaced point lies in the swept tube exactly when the
displacement is inward. -/
theorem collar_mem_sweep_iff {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) (v : ℝ)
    {u : Hairpin.Ambient d} (hu : u ∈ Direction d) {s : ℝ} (hs : |s| ≤ w/10) :
    collar d r w p c L v u s ∈ normalSweep d r w p c L ↔ s ≤ 0 := by
  obtain ⟨a,ρ,hρ,hρ',hf,hc⟩ := collar_core_form h hL v u hs
  have hr : 0 < r := h.wpos.trans_le h.wr
  have hside : ρ ≤ sweepRadius r w p c L a ↔ s ≤ 0 := by
    rcases hc with ⟨hv,rfl,rfl⟩ | ⟨σ,hσ,hv,ha,hx,rfl⟩
    · rw [sweepRadius,(arm_flat h hL (flat_of_bend h hv)).1]
      constructor <;> intro hh <;> linarith
    · rw [sweepRadius,hx]
      exact offset_side h L _ hs
  have hz : (ρ • u) 0 = 0 := by simp [hu.1]
  have hnorm : ‖normalFrame a (ρ • u)‖ = ρ := by
    rw [normalFrame_norm,norm_smul,hu.2,mul_one,Real.norm_eq_abs,abs_of_pos hρ]
  rw [hf,←hside]
  constructor
  · rintro ⟨v₂,n,hn,hper,hP⟩
    have hup : ‖n‖ ≤ 3/5*w := by
      have := (bounds (w := w) (p := p) (len := L) (x := L+r*(2-v₂^2)) h.hc.le).2
      unfold sweepRadius at hn
      linarith [h.wpos]
    have hper' : ⟪n,deriv (Hairpin.core d L r) v₂⟫ = 0 := by
      rw [core_deriv d L r,real_inner_smul_right,hper,mul_zero]
    have hav : a = v₂ := h.core L a v₂ (Hairpin.core d L r a + normalFrame a (ρ • u))
      (by rw [dist_eq_norm,add_sub_cancel_left,hnorm]; exact hρ')
      (by rw [hP,dist_eq_norm,add_sub_cancel_left]; exact hup)
      (by rw [sub_add_cancel_left,inner_neg_left,core_perp L r a hz,neg_zero])
      (by rw [hP,sub_add_cancel_left,inner_neg_left,hper',neg_zero])
    subst hav
    have hn' : normalFrame a (ρ • u) = n := add_left_cancel hP
    rw [←hnorm,hn']
    exact hn
  · intro hle
    exact ⟨a,normalFrame a (ρ • u),by rw [hnorm]; exact hle,
      by rw [normalFrame_coordinates,hz,mul_zero],rfl⟩

/-- Displaced points over feet beyond `w/10` stay in the half-space of the tube. -/
theorem collar_axial_nonneg {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) {v : ℝ}
    (hv : w/10 ≤ L+r*(2-v^2)) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) {s : ℝ}
    (hs : |s| ≤ w/10) : 0 ≤ collar d r w p c L v u s 0 := by
  have hw := h.wpos
  obtain ⟨hsl,hsu⟩ := abs_le.mp hs
  rcases foot_cases v with hb | ⟨σ,hσ,ha⟩
  · rw [collar_flat h hL (flat_of_bend h hb)]
    have hN := PiLp.norm_apply_le (normalFrame (d := d) v u) 0
    rw [normalFrame_norm,hu.2,Real.norm_eq_abs] at hN
    obtain ⟨hl,hu'⟩ := abs_le.mp hN
    have hv2 : v^2 ≤ 1 := by have := abs_le.mp hb; nlinarith
    have hr : w ≤ r*(2-v^2) := by nlinarith [h.wr]
    simp only [Hairpin.core,PiLp.add_apply,PiLp.smul_apply,plane_zero,smul_eq_mul]
    have hfac : 0 ≤ w/2-c+s := by linarith [h.wc,h.hc]
    have hfac' : w/2-c+s ≤ 3/5*w := by linarith [h.hc]
    nlinarith [mul_le_mul_of_nonneg_left hl hfac]
  · rw [collar_arm hσ ha]
    simp only [PiLp.add_apply,PiLp.smul_apply,plane_zero,smul_eq_mul,rotate_arm_zero hu.1,
      mul_zero,add_zero]
    obtain ⟨hdx,_⟩ := offset_bounds h L (L+r*(2-v^2)) hs
    have h2 : |s| * |deriv (arm w p c L) (L+r*(2-v^2))| ≤ w/10 :=
      (mul_le_mul hs (h.slope L _) (abs_nonneg _) (by linarith)).trans (by linarith)
    linarith [(abs_le.mp hdx).1]

/-- **Two sides of the actual tube.** Over the whole lateral boundary beyond
the proximal end, the displaced point belongs to `T_L` exactly when the
displacement is inward. -/
theorem collar_mem_tube_iff {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) {v : ℝ}
    (hv : w/10 ≤ L+r*(2-v^2)) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) {s : ℝ}
    (hs : |s| ≤ w/10) : collar d r w p c L v u s ∈ tube d r w p c L ↔ s ≤ 0 := by
  rw [←normalSweep_iff_tube h.wpos h.wr h.hc.le h.hp hL _ (collar_axial_nonneg h hL hv hu hs)]
  exact collar_mem_sweep_iff h hL v hu hs

theorem collar_zero (r w p c L v : ℝ) (u : Hairpin.Ambient d) :
    collar d r w p c L v u 0 = surface d r w p c L v u := by
  simp [collar]

/-- The parametrized lateral surface consists of boundary points of `T_L`. -/
theorem surface_mem_frontier {r w p c : ℝ} (h : Scale d r w p c) {L : ℝ} (hL : 3*w ≤ L) {v : ℝ}
    (hv : w/10 ≤ L+r*(2-v^2)) {u : Hairpin.Ambient d} (hu : u ∈ Direction d) :
    surface d r w p c L v u ∈ frontier (tube d r w p c L) := by
  have hw := h.wpos
  rw [frontier_eq_closure_inter_closure]
  constructor
  · apply subset_closure
    rw [←collar_zero]
    exact (collar_mem_tube_iff h hL hv hu (by rw [abs_zero]; positivity)).mpr le_rfl
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let s := min (w/10) (ε/2)
    have hs0 : 0 < s := lt_min (by positivity) (by positivity)
    have hs : |s| ≤ w/10 := by rw [abs_of_pos hs0]; exact min_le_left _ _
    refine ⟨collar d r w p c L v u s,?_,?_⟩
    · intro hmem
      exact absurd ((collar_mem_tube_iff h hL hv hu hs).mp hmem) (not_le.mpr hs0)
    · rw [dist_comm,dist_collar_surface h hL v hu,abs_of_pos hs0]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

end ExtendibilityPaper.SectionNine.Retraction.ForwardTenth

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.collar_injective,
      ``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.collar_mem_tube_iff,
      ``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.surface_mem_frontier,
      ``ExtendibilityPaper.SectionNine.Retraction.ForwardTenth.exists_scale] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
