import ExtendibilityPaper.Geometry.NearestPointReach
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! Metric criteria for reach used for the asymmetric readout region of
Theorem 9.16. A closed set whose midpoints are quadratically close to it has
positive reach. Distance from any set is quadratically concave at midpoints.
Distance from a set of positive reach is quadratically convex there. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
open _root_.ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The median identity for the distance to a midpoint. -/
theorem dist_midpoint_sq (x y₁ y₂ : E) :
    dist x ((1/2:ℝ) • (y₁+y₂))^2=(dist x y₁^2+dist x y₂^2)/2-dist y₁ y₂^2/4 := by
  have key := parallelogram_law_with_norm ℝ (x-y₁) (x-y₂)
  have e1 : x-(1/2:ℝ) • (y₁+y₂)=(1/2:ℝ) • ((x-y₁)+(x-y₂)) := by module
  have e2 : (x-y₁)-(x-y₂)=y₂-y₁ := by abel
  have hx : dist x ((1/2:ℝ) • (y₁+y₂))=1/2*‖(x-y₁)+(x-y₂)‖ := by
    rw [dist_eq_norm,e1,norm_smul,Real.norm_of_nonneg (by norm_num)]
  have hy : dist y₁ y₂=‖(x-y₁)-(x-y₂)‖ := by rw [e2,dist_eq_norm,←norm_neg,neg_sub]
  rw [hx,hy,dist_eq_norm,dist_eq_norm]
  linear_combination (1/4:ℝ)*key

/-- Distance from an arbitrary set drops at a midpoint by at most the
square of the separation over four times the common lower bound. -/
theorem infDist_midpoint_ge {Λ : Set E} {y₁ y₂ : E} {m : ℝ} (hm : 0 < m)
    (h₁ : m ≤ infDist y₁ Λ) (h₂ : m ≤ infDist y₂ Λ) :
    m-dist y₁ y₂^2/(4*m) ≤ infDist ((1/2:ℝ) • (y₁+y₂)) Λ := by
  rcases Λ.eq_empty_or_nonempty with rfl | hne
  · rw [infDist_empty] at h₁
    linarith
  rw [le_infDist hne]
  intro g hg
  by_contra hlt
  rw [not_le] at hlt
  have pos : 0 < m-dist y₁ y₂^2/(4*m) := lt_of_le_of_lt dist_nonneg hlt
  have key := dist_midpoint_sq g y₁ y₂
  have d1 : m ≤ dist g y₁ := by rw [dist_comm]; exact h₁.trans (infDist_le_dist_of_mem hg)
  have d2 : m ≤ dist g y₂ := by rw [dist_comm]; exact h₂.trans (infDist_le_dist_of_mem hg)
  have sq := pow_lt_pow_left₀ hlt dist_nonneg (two_ne_zero)
  rw [dist_comm,key] at sq
  set q := dist y₁ y₂^2/(4*m) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqm : q*(4*m)=dist y₁ y₂^2 := div_mul_cancel₀ _ (by positivity)
  have s1 := pow_le_pow_left₀ hm.le d1 2
  have s2 := pow_le_pow_left₀ hm.le d2 2
  nlinarith [mul_nonneg hq0 pos.le]

/-- Moving along a unit direction that makes a positive angle with the
displacement from `g` increases the distance to `g` linearly. -/
theorem dist_add_smul_ge {y g e : E} {μ τ : ℝ} (he : ‖e‖=1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hτ : 0 ≤ τ) (cone : μ*dist y g ≤ ⟪y-g,e⟫_ℝ) : dist y g+μ*τ ≤ dist (y+τ • e) g := by
  have expand : dist (y+τ • e) g^2=dist y g^2+2*τ*⟪y-g,e⟫_ℝ+τ^2 := by
    rw [dist_eq_norm,dist_eq_norm,show y+τ • e-g=(y-g)+τ • e by abel,norm_add_sq_real,
      real_inner_smul_right,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
  rw [expand]
  nlinarith [mul_nonneg hτ (sub_nonneg.mpr cone),mul_nonneg (mul_nonneg hτ hτ)
    (mul_nonneg (sub_nonneg.mpr hμ1) (add_nonneg hμ0 zero_le_one)),dist_nonneg (x:=y) (y:=g)]

/-- Moving along a unit direction against the displacement from `c`
decreases the distance to `c` linearly, for steps below the distance. -/
theorem dist_add_smul_le {y c e : E} {μ τ : ℝ} (he : ‖e‖=1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ μ*dist y c) (cone : ⟪y-c,e⟫_ℝ ≤ -(μ*dist y c)) :
    dist (y+τ • e) c ≤ dist y c-μ*τ/2 := by
  have expand : dist (y+τ • e) c^2=dist y c^2+2*τ*⟪y-c,e⟫_ℝ+τ^2 := by
    rw [dist_eq_norm,dist_eq_norm,show y+τ • e-c=(y-c)+τ • e by abel,norm_add_sq_real,
      real_inner_smul_right,norm_smul,he,Real.norm_eq_abs,mul_one,sq_abs]
    ring
  have hd : 0 ≤ dist y c := dist_nonneg
  have room : 0 ≤ dist y c-μ*τ/2 := by nlinarith [mul_nonneg hμ0 hτ0,mul_nonneg hμ0 hd]
  apply (sq_le_sq₀ dist_nonneg room).mp
  rw [expand]
  nlinarith [mul_nonneg hτ0 (sub_nonneg.mpr (neg_le_neg_iff.mp (by linarith : -(-(μ*dist y c)) ≤ -⟪y-c,e⟫_ℝ))),
    mul_nonneg hτ0 (sub_nonneg.mpr hτ),sq_nonneg (μ*τ)]

variable [ProperSpace E]

/-- A closed set has reach `ρ` when every two of its points closer than
`2ρ` have a point of the set within `C` times their squared distance of
their midpoint, and `8Cρ ≤ 1`. -/
theorem hasReach_of_midpoint {S : Set E} (closed : IsClosed S) {ρ C : ℝ} (hC0 : 0 ≤ C)
    (hC : 8*C*ρ ≤ 1)
    (mid : ∀ y₁∈S, ∀ y₂∈S, dist y₁ y₂ < 2*ρ →
      ∃ y'∈S, dist ((1/2:ℝ) • (y₁+y₂)) y' ≤ C*dist y₁ y₂^2) : HasReach S ρ := by
  intro x hx
  obtain ⟨z,hz,-⟩ := mem_thickening_iff.mp hx
  have hne : S.Nonempty := ⟨z,hz⟩
  obtain ⟨y,hy,hd⟩ := closed.exists_infDist_eq_dist hne x
  have hδ : infDist x S < ρ := (mem_thickening_iff_infDist_lt hne).mp hx
  refine ⟨y,⟨hy,hd.symm⟩,?_⟩
  rintro y₂ ⟨hy₂,hd₂⟩
  by_contra hne'
  have hDpos : 0 < dist y₂ y := dist_pos.mpr hne'
  have hD : dist y₂ y ≤ 2*infDist x S := by
    have := dist_triangle_left y₂ y x
    linarith [hd.symm]
  obtain ⟨y',hy',hM⟩ := mid y₂ hy₂ y hy (by linarith)
  have mids := dist_midpoint_sq x y₂ y
  have low : infDist x S ≤ dist x y' := infDist_le_dist_of_mem hy'
  have tri := dist_triangle x ((1/2:ℝ) • (y₂+y)) y'
  rw [hd₂,←hd] at mids
  set δ := infDist x S
  set D := dist y₂ y
  set M := dist x ((1/2:ℝ) • (y₂+y))
  have hδ0 : 0 ≤ δ := infDist_nonneg
  have hM0 : 0 ≤ M := dist_nonneg
  have hD2 : D^2 ≤ (2*δ)^2 := pow_le_pow_left₀ hDpos.le hD 2
  have hCδ : 8*C*δ ≤ 1 := by nlinarith
  have nonneg : 0 ≤ δ-C*D^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hD2 hC0,mul_le_mul_of_nonneg_right hCδ hδ0]
  have sq := pow_le_pow_left₀ nonneg (by linarith : δ-C*D^2 ≤ M) 2
  rw [mids] at sq
  rcases hC0.eq_or_lt with h0 | hpos
  · rw [←h0] at sq
    nlinarith [pow_pos hDpos 2]
  · have strict : 8*C*δ < 1 := by nlinarith
    nlinarith [mul_pos (pow_pos hDpos 2) (by linarith : 0 < 1/4-2*δ*C),sq_nonneg (C*D^2)]

/-- The midpoint of two points of a set of reach `R` closer than `2R` is
within their squared distance over `4R` of the set. -/
theorem infDist_midpoint_le_sq_of_reach {K : Set E} (hK : IsCompact K) {R : ℝ} (hR : 0 < R)
    (reach : HasReach K R) {p₁ p₂ : E} (h₁ : p₁∈K) (h₂ : p₂∈K) (close : dist p₁ p₂ < 2*R) :
    infDist ((1/2:ℝ) • (p₁+p₂)) K ≤ dist p₁ p₂^2/(4*R) := by
  have hne : K.Nonempty := ⟨p₁,h₁⟩
  obtain ⟨q,hq,hPq⟩ := hK.exists_infDist_eq_dist hne ((1/2:ℝ) • (p₁+p₂))
  have par := dist_midpoint_sq q p₁ p₂
  have par₁ := dist_midpoint_sq p₁ p₁ p₂
  rw [dist_self] at par₁
  have half : dist ((1/2:ℝ) • (p₁+p₂)) p₁ ≤ dist p₁ p₂/2 := by
    rw [dist_comm]
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    rw [par₁]
    nlinarith [sq_nonneg (dist p₁ p₂)]
  have hδR : dist ((1/2:ℝ) • (p₁+p₂)) q < R := by
    rw [←hPq]
    exact (infDist_le_dist_of_mem h₁).trans_lt (by linarith)
  have hP : (1/2:ℝ) • (p₁+p₂)∈thickening R K := mem_thickening_iff.mpr ⟨q,hq,hδR⟩
  have i1 := NearestPoint.proximal_inequality_of_reach hK R hR reach hP hq hPq.symm h₁
  have i2 := NearestPoint.proximal_inequality_of_reach hK R hR reach hP hq hPq.symm h₂
  have sum : inner ℝ ((1/2:ℝ) • (p₁+p₂)-q) (p₁-q)+inner ℝ ((1/2:ℝ) • (p₁+p₂)-q) (p₂-q)=
      2*dist ((1/2:ℝ) • (p₁+p₂)) q^2 := by
    rw [←inner_add_right,show (p₁-q)+(p₂-q)=(2:ℝ) • ((1/2:ℝ) • (p₁+p₂)-q) by module,
      inner_smul_right,real_inner_self_eq_norm_sq,dist_eq_norm]
  rw [hPq,le_div_iff₀ (by positivity)]
  rw [←dist_eq_norm,dist_comm p₁ q] at i1
  rw [←dist_eq_norm,dist_comm p₂ q] at i2
  rw [dist_comm q] at par
  set δ := dist ((1/2:ℝ) • (p₁+p₂)) q
  have hδ0 : 0 ≤ δ := dist_nonneg
  have total : 2*δ^2 ≤ δ/(2*R)*(2*δ^2+dist p₁ p₂^2/2) := by
    have : dist q p₁^2+dist q p₂^2=2*δ^2+dist p₁ p₂^2/2 := by linarith
    rw [←this,mul_add]
    linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at total
  rcases hδ0.eq_or_lt with h0 | hpos
  · rw [←h0]
    nlinarith [sq_nonneg (dist p₁ p₂)]
  · have cancel : 2*δ*(2*R) ≤ 2*δ^2+dist p₁ p₂^2/2 := by
      have := (mul_le_mul_iff_of_pos_left hpos).mp (by linarith : δ*(2*δ*(2*R)) ≤ δ*(2*δ^2+dist p₁ p₂^2/2))
      exact this
    nlinarith

/-- Distance from a set of reach `R` is quadratically convex at midpoints
inside the tube of radius `r < R`. -/
theorem infDist_midpoint_le_of_reach {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) {R r : ℝ}
    (hR : 0 < R) (reach : HasReach K R) (hrR : r < R) {y₁ y₂ : E} (h₁ : infDist y₁ K ≤ r)
    (h₂ : infDist y₂ K ≤ r) (close : R/(R-r)*dist y₁ y₂ < 2*R) :
    infDist ((1/2:ℝ) • (y₁+y₂)) K ≤
      (infDist y₁ K+infDist y₂ K)/2+(R/(R-r)*dist y₁ y₂)^2/(4*R) := by
  obtain ⟨p₁,hp₁,e₁⟩ := hK.exists_infDist_eq_dist hne y₁
  obtain ⟨p₂,hp₂,e₂⟩ := hK.exists_infDist_eq_dist hne y₂
  have lip := NearestPoint.dist_nearest_le_of_reach hK R hR reach hrR hp₁ hp₂ e₁.symm e₂.symm
    (e₁ ▸ h₁) (e₂ ▸ h₂)
  have midK := infDist_midpoint_le_sq_of_reach hK hR reach hp₁ hp₂ (lip.trans_lt close)
  have shift : dist ((1/2:ℝ) • (y₁+y₂)) ((1/2:ℝ) • (p₁+p₂)) ≤ (dist y₁ p₁+dist y₂ p₂)/2 := by
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,
      show (1/2:ℝ) • (y₁+y₂)-(1/2:ℝ) • (p₁+p₂)=(1/2:ℝ) • ((y₁-p₁)+(y₂-p₂)) by module,norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith [norm_add_le (y₁-p₁) (y₂-p₂)]
  have step := infDist_le_infDist_add_dist (s:=K) (x:=(1/2:ℝ) • (y₁+y₂)) (y:=(1/2:ℝ) • (p₁+p₂))
  have mono : dist p₁ p₂^2/(4*R) ≤ (R/(R-r)*dist y₁ y₂)^2/(4*R) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg lip 2) (by positivity)
  rw [e₁,e₂]
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.hasReach_of_midpoint
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.AsymmetricReadout.infDist_midpoint_le_of_reach
