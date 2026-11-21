import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutSides

/-! The transverse corner of the asymmetric readout region of Theorem 9.16.
Above the band, a point at height between the band clearance `m` and the
mean of `m` and the cap height `h`, slightly farther than `h` from a sphere
point, moves by a comparable amount to a point within `h` of that sphere
point and still at distance at least `m` from the whole sphere. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "nt" => WorkingCollar.normalTube F.toImmersedRegion ν

omit [NeZero d] in
private theorem shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖=1) :
    ‖w+t • N‖^2=‖w‖^2+2*t*⟪w,N⟫_ℝ+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
  ring

/-- A sphere point barely farther than the height has a short chord. -/
private theorem chord_small {a t k W D : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht : t ≤ 9*a/8)
    (chord : 2*(3*a)*|k| ≤ W) (W0 : 0 ≤ W) (length : D^2=W+2*t*k+t^2) (far : D < t+a/65536)
    (D0 : 0 ≤ D) : W ≤ (a/100)^2 ∧ |k| ≤ a/1000 := by
  have sqlt : D^2 < (t+a/65536)^2 := pow_lt_pow_left₀ far D0 two_ne_zero
  have tk : t*|k| ≤ 3/16*W := by
    have h1 : a*(6*(t*|k|)) ≤ a*(9/8*W) := by
      linarith [mul_le_mul_of_nonneg_left chord ht0,mul_le_mul_of_nonneg_right ht W0]
    have := (mul_le_mul_iff_of_pos_left ha).mp h1
    linarith
  have lower : -(t*|k|) ≤ t*k := by
    have := mul_le_mul_of_nonneg_left (neg_abs_le k) ht0
    linarith
  have expand : (t+a/65536)^2=t^2+2*t*(a/65536)+(a/65536)^2 := by ring
  have e1 : 2*t*(a/65536) ≤ 2*(9*a/8)*(a/65536) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have l1 : 2*(9*a/8)*(a/65536)+(a/65536)^2=(9/262144+1/4294967296)*a^2 := by ring
  have r1 : 5/8*(a/100)^2=1/16000*a^2 := by ring
  have e4 : 2*(9*a/8)*(a/65536)+(a/65536)^2 ≤ 5/8*(a/100)^2 := by
    rw [l1,r1]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg a)
  have Wsmall : W ≤ (a/100)^2 := by linarith
  refine ⟨Wsmall,?_⟩
  have r2 : (a/100)^2=a*(a/10000) := by ring
  have : 6*a*|k| ≤ 6*a*(a/1000) := by
    have : a*(a/10000) ≤ 6*a*(a/1000) := by nlinarith [mul_pos ha ha]
    linarith
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 6*a)).mp this

include tube in
/-- **Correction at the lip edge.** -/
theorem corner_correction {a h m : ℝ} (ha : 0 < a) (has : a ≤ s/4) (hm : 3*a/8 ≤ m)
    (hmh : m+a/4 ≤ h) (hh : h ≤ 5*a/4) (p : Boundary d) {t d₀ : ℝ} (ht1 : m ≤ t)
    (ht2 : t ≤ (m+h)/2) {c : Ambient d} (hc : c∈range F.boundaryMap)
    (hd : dist (nt (p,t)) c=d₀) (hd1 : h < d₀) (hd2 : d₀ ≤ h+a/1048576) :
    ∃ y' : Ambient d, dist (nt (p,t)) y' ≤ 14*(d₀-h) ∧ dist y' c ≤ h ∧
      ∀ q : Boundary d, m ≤ dist y' (F.boundaryMap q) := by
  have ht0 : 0 ≤ t := by linarith
  have hts : t < s := by linarith
  have hd0 : 0 < d₀ := by linarith
  obtain ⟨-,comp⟩ := lip_edge_normal_component F ν tube p hc ht0 hts
    (show 0 < 3*a by positivity) (by linarith) hd
  set y := nt (p,t) with hy
  set N := ν.map p with hN
  have unit : ‖N‖=1 := ν.norm_one p
  set J := ⟪y-c,N⟫_ℝ with hJ
  have normYC : ‖y-c‖=d₀ := by rw [←dist_eq_norm]; exact hd
  have Jle : J ≤ d₀-3*a/40 := by
    have step : (d₀^2-t^2)/(2*(3*a)) ≤ 2/5*(d₀-t) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ d₀-t by linarith) (show 0 ≤ 12*a/5-(d₀+t) by linarith)]
    linarith
  let u : Ambient d := (1/d₀) • (y-c)
  have unitU : ‖u‖=1 := by
    simp only [u,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr hd0.le),normYC]
    exact one_div_mul_cancel hd0.ne'
  have innerYU : ⟪y-c,u⟫_ℝ=d₀ := by
    simp only [u,real_inner_smul_right,real_inner_self_eq_norm_sq,normYC]
    field_simp
  have innerNU : ⟪N,u⟫_ℝ=J/d₀ := by
    simp only [u,real_inner_smul_right,hJ,real_inner_comm (y-c) N]
    ring
  have NUle : ⟪N,u⟫_ℝ ≤ 19/20 := by
    rw [innerNU,div_le_iff₀ hd0]
    linarith
  set b := ‖N-u‖ with hb
  have bsq : b^2=2-2*(J/d₀) := by
    rw [hb,norm_sub_sq_real,unit,unitU,innerNU]
    ring
  have b0 : 0 ≤ b := norm_nonneg _
  have blow : 3/10 ≤ b := by
    apply (sq_le_sq₀ (by norm_num) b0).mp
    rw [bsq]
    have : J/d₀ ≤ 19/20 := innerNU ▸ NUle
    nlinarith
  have bpos : 0 < b := by linarith
  let e : Ambient d := (1/b) • (N-u)
  have unitE : ‖e‖=1 := by
    simp only [e,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr b0),←hb]
    exact one_div_mul_cancel bpos.ne'
  have gap : d₀-J=d₀*b^2/2 := by
    rw [bsq]
    field_simp
  have coneC : ⟪y-c,e⟫_ℝ ≤ -(3/20*dist y c) := by
    have value : ⟪y-c,e⟫_ℝ=-(d₀*b/2) := by
      simp only [e,real_inner_smul_right,inner_sub_right,innerYU,←hJ]
      rw [show J-d₀=-(d₀*b^2/2) by linarith]
      field_simp
    rw [value,hd]
    nlinarith
  let τ : ℝ := 40/3*(d₀-h)
  have hτ0 : 0 ≤ τ := by simp only [τ]; linarith
  have hτsmall : τ ≤ a/65536 := by simp only [τ]; linarith
  have move : dist y (y+τ • e)=τ := by
    rw [dist_self_add_right,norm_smul,unitE,mul_one,Real.norm_of_nonneg hτ0]
  refine ⟨y+τ • e,by rw [move]; simp only [τ]; linarith,?_,?_⟩
  · have step := dist_add_smul_le (y:=y) (c:=c) (e:=e) (μ:=3/20) (τ:=τ) unitE (by norm_num)
      (by norm_num) hτ0 (by rw [hd]; linarith) coneC
    rw [hd] at step
    simp only [τ] at step ⊢
    linarith
  · intro q
    set g := F.boundaryMap q with hg
    have near := F.toImmersedRegion.normalTube_isNearest ν tube p t (by rwa [abs_of_nonneg ht0]) q
    rw [F.toImmersedRegion.normalTube_dist,abs_of_nonneg ht0] at near
    change t ≤ dist y g at near
    by_cases far : t+a/65536 ≤ dist y g
    · have tri := dist_triangle y (y+τ • e) g
      rw [move] at tri
      linarith
    rw [not_le] at far
    let w : Ambient d := F.boundaryMap p-g
    have disp : y-g=w+t • N := by
      change F.boundaryMap p+t • ν.map p-g=(F.boundaryMap p-g)+t • ν.map p
      abel
    have chord := chord_normal_le F ν tube p (y:=g) ⟨q,rfl⟩ (show 0 < 3*a by positivity)
      (by linarith)
    change 2*(3*a)*|⟪w,N⟫_ℝ| ≤ ‖w‖^2 at chord
    set k := ⟪w,N⟫_ℝ with hk
    have W0 : 0 ≤ ‖w‖^2 := sq_nonneg _
    have length : dist y g^2=‖w‖^2+2*t*k+t^2 := by
      rw [dist_eq_norm,disp,shift_sq _ _ _ unit]
    obtain ⟨Wsmall,kle⟩ := chord_small ha ht0 (show t ≤ 9*a/8 by linarith) chord W0 length far
      dist_nonneg
    have wsmall : ‖w‖ ≤ a/100 := (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp Wsmall
    have innerGN : ⟪y-g,N⟫_ℝ=k+t := by
      rw [disp,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit]
      ring
    have innerGU : ⟪y-g,u⟫_ℝ ≤ ‖w‖+t*(19/20) := by
      rw [disp,inner_add_left,real_inner_smul_left]
      have first := real_inner_le_norm w u
      rw [unitU,mul_one] at first
      linarith [mul_le_mul_of_nonneg_left NUle ht0]
    have coneG : (0:ℝ)*dist y g ≤ ⟪y-g,e⟫_ℝ := by
      rw [zero_mul]
      simp only [e,real_inner_smul_right,inner_sub_right]
      apply mul_nonneg (one_div_nonneg.mpr b0)
      rw [innerGN]
      linarith [neg_abs_le k,kle,wsmall,innerGU]
    have step := dist_add_smul_ge (y:=y) (g:=g) (e:=e) (μ:=0) (τ:=τ) unitE le_rfl zero_le_one
      hτ0 coneG
    linarith

end ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.corner_correction
