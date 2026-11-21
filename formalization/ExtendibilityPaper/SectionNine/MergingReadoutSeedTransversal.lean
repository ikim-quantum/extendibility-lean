import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutMidpoint

/-! Reach of a transverse intersection. For compact sets `K` and `G` of
reach `R`, the set of points within `h` of `K` and at distance at least `m`
from `G` has positive reach, provided that wherever both constraints are
nearly active the unit directions away from the nearest points of `K` and
of `G` are not equal, with a quantitative margin. No scale other than the
reach, the two radii, the margin and the width of the active band enters. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry
open _root_.ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A unit direction that leaves `g` and approaches `k`, when the two
displacements are not parallel with the same sense. -/
theorem exists_separating_direction {y k g : E} {μ : ℝ} (hμ : 0 < μ) (hk : 0 < dist y k)
    (hg : 0 < dist y g) (angle : ⟪y-k,y-g⟫_ℝ ≤ (1-2*μ^2)*(dist y k*dist y g)) :
    ∃ e : E, ‖e‖=1 ∧ ⟪y-k,e⟫_ℝ ≤ -(μ*dist y k) ∧ μ*dist y g ≤ ⟪y-g,e⟫_ℝ := by
  set dK := dist y k
  set dG := dist y g
  let nK : E := (1/dK) • (y-k)
  let nG : E := (1/dG) • (y-g)
  have normK : ‖y-k‖=dK := (dist_eq_norm y k).symm
  have normG : ‖y-g‖=dG := (dist_eq_norm y g).symm
  have unitK : ‖nK‖=1 := by
    simp only [nK,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr hk.le),normK]
    exact one_div_mul_cancel hk.ne'
  have unitG : ‖nG‖=1 := by
    simp only [nG,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr hg.le),normG]
    exact one_div_mul_cancel hg.ne'
  set c := ⟪y-k,y-g⟫_ℝ/(dK*dG) with hc
  have cle : c ≤ 1-2*μ^2 := by
    rw [hc,div_le_iff₀ (mul_pos hk hg)]
    exact angle
  have innerKG : ⟪nK,nG⟫_ℝ=c := by
    simp only [nK,nG,real_inner_smul_left,real_inner_smul_right,hc]
    field_simp
  have innerKK : ⟪y-k,nK⟫_ℝ=dK := by
    simp only [nK,real_inner_smul_right,real_inner_self_eq_norm_sq,normK]
    field_simp
  have innerGG : ⟪y-g,nG⟫_ℝ=dG := by
    simp only [nG,real_inner_smul_right,real_inner_self_eq_norm_sq,normG]
    field_simp
  have innerKnG : ⟪y-k,nG⟫_ℝ=dK*c := by
    simp only [nG,real_inner_smul_right,hc]
    field_simp
  have innerGnK : ⟪y-g,nK⟫_ℝ=dG*c := by
    simp only [nK,real_inner_smul_right,hc,real_inner_comm (y-k) (y-g)]
    field_simp
  set b := ‖nG-nK‖ with hb
  have bsq : b^2=2-2*c := by
    rw [hb,norm_sub_sq_real,unitG,unitK,real_inner_comm,innerKG]
    ring
  have b0 : 0 ≤ b := norm_nonneg _
  have blow : 2*μ ≤ b := by
    apply (sq_le_sq₀ (by positivity) b0).mp
    nlinarith
  have bpos : 0 < b := by linarith
  refine ⟨(1/b) • (nG-nK),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr b0),←hb]
    exact one_div_mul_cancel bpos.ne'
  · rw [real_inner_smul_right,inner_sub_right,innerKnG,innerKK,
      show dK*c-dK=-(dK*(b^2/2)) by rw [bsq]; ring]
    rw [show 1/b*-(dK*(b^2/2))=-(dK*b/2) by field_simp]
    nlinarith
  · rw [real_inner_smul_right,inner_sub_right,innerGG,innerGnK,
      show dG-dG*c=dG*(b^2/2) by rw [bsq]; ring]
    rw [show 1/b*(dG*(b^2/2))=dG*b/2 by field_simp]
    nlinarith

variable [ProperSpace E]

/-- Distance from a set of reach `R` after a displacement `v`, from a point
at distance at most `R/2`. -/
theorem infDist_sq_add_ge_of_reach {G : Set E} (hG : IsCompact G) {R : ℝ} (hR : 0 < R)
    (reach : HasReach G R) {y g : E} (hg : g∈G) (near : dist y g=infDist y G)
    (hd : dist y g ≤ R/2) (v : E) :
    infDist y G^2+2*⟪y-g,v⟫_ℝ-‖v‖^2 ≤ infDist (y+v) G^2 := by
  have hne : G.Nonempty := ⟨g,hg⟩
  obtain ⟨g',hg',e⟩ := hG.exists_infDist_eq_dist hne (y+v)
  have hy : y∈thickening R G := mem_thickening_iff.mpr ⟨g,hg,by linarith⟩
  have prox := NearestPoint.proximal_inequality_of_reach hG R hR reach hy hg near hg'
  have cs := real_inner_le_norm v (g'-g)
  have d0 : 0 ≤ dist y g := dist_nonneg
  have ratio : dist y g/(2*R) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have expand : dist (y+v) g'^2=‖y-g‖^2+2*⟪y-g,v⟫_ℝ+‖v‖^2-2*(⟪y-g,g'-g⟫_ℝ+⟪v,g'-g⟫_ℝ)+‖g'-g‖^2 := by
    rw [dist_eq_norm,show y+v-g'=((y-g)+v)-(g'-g) by abel,norm_sub_sq_real,norm_add_sq_real,
      inner_add_left]
  rw [e,expand,←near,dist_eq_norm]
  have p1 : ⟪y-g,g'-g⟫_ℝ ≤ 1/4*‖g'-g‖^2 :=
    prox.trans (mul_le_mul_of_nonneg_right ratio (sq_nonneg _))
  nlinarith [sq_nonneg (‖v‖-‖g'-g‖/2),norm_nonneg v,norm_nonneg (g'-g)]

/-- The standing data of a transverse pair. -/
structure TransversePair (K G : Set E) (R h m ε μ : ℝ) : Prop where
  compactK : IsCompact K
  compactG : IsCompact G
  neK : K.Nonempty
  neG : G.Nonempty
  hR : 0 < R
  reachK : HasReach K R
  reachG : HasReach G R
  hh : 0 < h
  hhR : h ≤ R/2
  hm : 0 < m
  hmR : m ≤ R/4
  hε : 0 < ε
  hεh : ε ≤ h/2
  hεm : ε ≤ m/2
  hμ : 0 < μ
  hμ1 : μ ≤ 1
  angle : ∀ y k g, k∈K → g∈G → dist y k=infDist y K → dist y g=infDist y G →
    |infDist y K-h| ≤ ε → |infDist y G-m| ≤ ε →
    ⟪y-k,y-g⟫_ℝ ≤ (1-2*μ^2)*(dist y k*dist y g)

variable {K G : Set E} {R h m ε μ : ℝ} (T : TransversePair K G R h m ε μ)
include T

/-- A point violating either constraint by at most `δ` is within `4δ/μ`
of the intersection. -/
theorem TransversePair.exists_near {y : E} {δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ ≤ ε/2)
    (hδh : δ ≤ μ^2*h/32) (hδm : δ ≤ μ^2*m/8) (hK : infDist y K ≤ h+δ)
    (hG : m-δ ≤ infDist y G) :
    ∃ y', (infDist y' K ≤ h ∧ m ≤ infDist y' G) ∧ dist y y' ≤ 4*δ/μ := by
  have hμ := T.hμ
  have hm := T.hm
  have hh := T.hh
  have far : δ ≤ 4*δ/μ := by
    rw [le_div_iff₀ hμ]
    nlinarith [T.hμ1]
  obtain ⟨k,hk,ek⟩ := T.compactK.exists_infDist_eq_dist T.neK y
  obtain ⟨g,hg,eg⟩ := T.compactG.exists_infDist_eq_dist T.neG y
  by_cases slackK : infDist y K ≤ h-ε/2
  · by_cases okG : m ≤ infDist y G
    · exact ⟨y,⟨by linarith [T.hε],okG⟩,by rw [dist_self]; positivity⟩
    rw [not_le] at okG
    have dpos : 0 < dist y g := by rw [←eg]; linarith [T.hεm,T.hε]
    let u : E := (1/dist y g) • (y-g)
    have unit : ‖u‖=1 := by
      simp only [u,norm_smul,Real.norm_of_nonneg (one_div_nonneg.mpr dpos.le)]
      rw [←dist_eq_norm]
      exact one_div_mul_cancel dpos.ne'
    have back : g+dist y g • u=y := by
      simp only [u]
      rw [smul_smul,mul_one_div_cancel dpos.ne',one_smul]
      abel
    have ray := NearestPoint.infDist_unit_ray T.compactG R T.reachG hg unit dpos
      (by rw [←eg]; linarith [T.hmR,T.hR]) (by rw [back]; exact eg)
    have atm : infDist (g+m • u) G=m := ray m ⟨hm,by linarith [T.hmR,T.hR]⟩
    have move : dist y (g+m • u)=m-dist y g := by
      rw [←back,dist_add_left,dist_eq_norm,←sub_smul,norm_smul,unit,mul_one,Real.norm_eq_abs,
        abs_of_nonpos (by rw [←eg]; linarith)]
      rw [back]
      ring
    refine ⟨g+m • u,⟨?_,atm.ge⟩,by rw [move,←eg]; linarith⟩
    have := infDist_le_infDist_add_dist (s:=K) (x:=g+m • u) (y:=y)
    rw [dist_comm,move,←eg] at this
    linarith
  rw [not_le] at slackK
  by_cases slackG : m+ε/2 ≤ infDist y G
  · by_cases okK : infDist y K ≤ h
    · exact ⟨y,⟨okK,by linarith [T.hε]⟩,by rw [dist_self]; positivity⟩
    rw [not_le] at okK
    have dpos : 0 < dist y k := by rw [←ek]; linarith
    let y' : E := k+(h/dist y k) • (y-k)
    have toK : dist y' k=h := by
      simp only [y']
      rw [dist_comm,dist_self_add_right,norm_smul,Real.norm_of_nonneg (by positivity),
        ←dist_eq_norm,div_mul_cancel₀ _ dpos.ne']
    have move : dist y y'=dist y k-h := by
      have eq : y-y'=(1-h/dist y k) • (y-k) := by
        simp only [y']
        module
      rw [dist_eq_norm y y',eq,norm_smul,Real.norm_of_nonneg
        (sub_nonneg.mpr ((div_le_one dpos).mpr (by rw [←ek]; linarith))),←dist_eq_norm,sub_mul,
        one_mul,div_mul_cancel₀ _ dpos.ne']
    refine ⟨y',⟨(infDist_le_dist_of_mem hk).trans toK.le,?_⟩,by rw [move,←ek]; linarith⟩
    have := infDist_le_infDist_add_dist (s:=G) (x:=y) (y:=y')
    rw [move,←ek] at this
    linarith
  rw [not_le] at slackG
  have kpos : 0 < dist y k := by rw [←ek]; linarith [T.hεh,T.hε]
  have gpos : 0 < dist y g := by rw [←eg]; linarith [T.hεm,T.hε]
  have angle := T.angle y k g hk hg ek.symm eg.symm
    (abs_le.mpr ⟨by linarith [T.hε],by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith [T.hε]⟩)
  obtain ⟨e,unit,toward,away⟩ := exists_separating_direction hμ kpos gpos angle
  have τ0 : 0 ≤ 4*δ/μ := by positivity
  have stepK := dist_add_smul_le (y:=y) (c:=k) (e:=e) (μ:=μ) (τ:=4*δ/μ) unit hμ.le T.hμ1 τ0
    (by
      rw [div_le_iff₀ hμ,←ek]
      nlinarith [mul_pos hμ hμ,T.hεh,T.hε]) toward
  have τμ : μ*(4*δ/μ)=4*δ := by field_simp
  have stepG := infDist_sq_add_ge_of_reach T.compactG T.hR T.reachG hg eg.symm
    (by rw [←eg]; linarith [T.hmR,T.hεm]) ((4*δ/μ) • e)
  rw [real_inner_smul_right,norm_smul,unit,mul_one,Real.norm_of_nonneg τ0] at stepG
  refine ⟨y+(4*δ/μ) • e,⟨?_,?_⟩,by
    rw [dist_self_add_right,norm_smul,unit,mul_one,Real.norm_of_nonneg τ0]⟩
  · have := infDist_le_dist_of_mem (x:=y+(4*δ/μ) • e) hk
    rw [τμ] at stepK
    rw [←ek] at stepK
    linarith
  · apply (sq_le_sq₀ hm.le infDist_nonneg).mp
    have gain : 4*δ*infDist y G ≤ (4*δ/μ)*⟪y-g,e⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left away τ0
      rw [←eg] at this
      calc 4*δ*infDist y G = (4*δ/μ)*(μ*infDist y G) := by field_simp
        _ ≤ _ := this
    have sq : (4*δ/μ)^2 ≤ 2*m*δ := by
      rw [div_pow,div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hδ (sub_nonneg.mpr hδm),mul_pos hμ hμ]
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hG),mul_nonneg hδ hδ,T.hεm,T.hε]

/-- **Reach of the transverse intersection.** -/
theorem TransversePair.hasReach {ρ : ℝ} (hρ : 0 < ρ) (hρμ : ρ ≤ μ*m/16) (hρR : ρ ≤ R/4)
    (hρε : 4*ρ^2 ≤ m*ε) (hρh : 64*ρ^2 ≤ μ^2*m*h) (hρm : 16*ρ^2 ≤ μ^2*m^2) :
    HasReach {x | infDist x K ≤ h ∧ m ≤ infDist x G} ρ := by
  have hμ := T.hμ
  have hm := T.hm
  have closed : IsClosed {x : E | infDist x K ≤ h ∧ m ≤ infDist x G} :=
    (isClosed_le (continuous_infDist_pt K) continuous_const).inter
      (isClosed_le continuous_const (continuous_infDist_pt G))
  apply hasReach_of_midpoint closed (C:=2/(μ*m)) (by positivity) (by
    rw [show 8*(2/(μ*m))*ρ=16*ρ/(μ*m) by ring,div_le_one (by positivity)]
    linarith)
  rintro y₁ ⟨k₁,g₁⟩ y₂ ⟨k₂,g₂⟩ close
  set D := dist y₁ y₂ with hD
  have D0 : 0 ≤ D := dist_nonneg
  have Dsq : D^2 ≤ 4*ρ^2 := by nlinarith
  have lowG := infDist_midpoint_ge hm g₁ g₂
  have ratio : R/(R-h) ≤ 2 := by
    rw [div_le_iff₀ (by linarith [T.hhR,T.hR])]
    linarith [T.hhR]
  have ratio0 : 0 ≤ R/(R-h) := div_nonneg T.hR.le (by linarith [T.hhR,T.hR])
  have upK := infDist_midpoint_le_of_reach T.compactK T.neK T.hR T.reachK
    (by linarith [T.hhR,T.hR] : h < R) k₁ k₂
    (by nlinarith [mul_le_mul_of_nonneg_right ratio D0,T.hR])
  have termK : (R/(R-h)*D)^2/(4*R) ≤ D^2/(2*m) := by
    have sq : (R/(R-h)*D)^2 ≤ (2*D)^2 :=
      pow_le_pow_left₀ (mul_nonneg ratio0 D0) (mul_le_mul_of_nonneg_right ratio D0) 2
    rw [div_le_div_iff₀ (by linarith [T.hR]) (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg D) (show 0 ≤ R-4*m by linarith [T.hmR]),
      mul_le_mul_of_nonneg_right sq (show 0 ≤ 2*m by positivity)]
  have termG : D^2/(4*m) ≤ D^2/(2*m) :=
    div_le_div_of_nonneg_left (sq_nonneg D) (by positivity) (by linarith)
  have δle (bound : ℝ) (hb : 4*ρ^2 ≤ 2*m*bound) : D^2/(2*m) ≤ bound := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨y',hy',near⟩ := T.exists_near (δ:=D^2/(2*m)) (by positivity)
    (δle _ (by nlinarith)) (δle _ (by nlinarith)) (δle _ (by nlinarith)) (by linarith)
    (by linarith)
  refine ⟨y',hy',near.trans (le_of_eq ?_)⟩
  field_simp
  ring

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.TransversePair.hasReach
