import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Combination

/-! The separated-ball path used in Lemma 9.4, for arbitrary ordered round
balls with independent endpoint radii. The path preserves the same clearance
and minimum radius throughout, including when the centers exchange places. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open Geometry Metric Set
open scoped unitInterval

def roundPairs (d : ℕ) (gap minRadius : ℝ) : Set ((Ambient d × ℝ) × (Ambient d × ℝ)) :=
  {p | minRadius ≤ p.1.2 ∧ minRadius ≤ p.2.2 ∧ p.1.2 + p.2.2 + gap ≤ dist p.1.1 p.2.1}

theorem joined_roundPairs {d : ℕ} (hd : 2 ≤ d) {gap r : ℝ} (hgap : 0 ≤ gap) (hr : 0 < r)
    {p q : (Ambient d × ℝ) × (Ambient d × ℝ)}
    (hp : p ∈ roundPairs d gap r) (hq : q ∈ roundPairs d gap r) :
    JoinedIn (roundPairs d gap r) p q := by
  obtain ⟨⟨x,a⟩,⟨y,b⟩⟩ := p
  obtain ⟨⟨z,c⟩,⟨w,e⟩⟩ := q
  rcases hp with ⟨ha,hb,hxy⟩
  rcases hq with ⟨hc,he,hzw⟩
  let L := ‖y-x‖
  let L' := ‖w-z‖
  change a+b+gap ≤ dist x y at hxy
  change c+e+gap ≤ dist z w at hzw
  rw [dist_comm, dist_eq_norm] at hxy hzw
  have hL : 0 < L := by dsimp [L]; dsimp at ha hb; linarith
  have hL' : 0 < L' := by dsimp [L']; dsimp at hc he; linarith
  let u := L⁻¹ • (y-x)
  let v := L'⁻¹ • (w-z)
  have hu : u ∈ sphere (0 : Ambient d) 1 := by
    simp only [mem_sphere, dist_zero_right, u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL]
    exact inv_mul_cancel₀ hL.ne'
  have hv : v ∈ sphere (0 : Ambient d) 1 := by
    simp only [mem_sphere, dist_zero_right, v, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL']
    exact inv_mul_cancel₀ hL'.ne'
  have hdim : 1 < Module.rank ℝ (Ambient d) := Module.one_lt_rank_of_one_lt_finrank (by simpa [Ambient] using (show 1 < d by omega))
  obtain ⟨g,hg⟩ := (isPathConnected_sphere hdim 0 (by norm_num : (0:ℝ) ≤ 1)).joinedIn u hu v hv
  let mix (s t : ℝ) (i : I) := (1-(i:ℝ))*s + (i:ℝ)*t
  let x' (i : I) := (1-(i:ℝ)) • x + (i:ℝ) • z
  let y' (i : I) := x' i + mix L L' i • g i
  let path (i : I) := ((x' i,mix a c i),(y' i,mix b e i))
  have lo : path 0 = ((x,a),(y,b)) := by
    simp [path,x',y',mix,u,smul_smul,hL.ne',add_sub_cancel]
  have hi : path 1 = ((z,c),(w,e)) := by
    simp [path,x',y',mix,v,smul_smul,hL'.ne',add_sub_cancel]
  refine ⟨⟨⟨path,?_⟩,lo,hi⟩,?_⟩
  · dsimp [path,x',y',mix]
    fun_prop
  · intro i
    change r ≤ mix a c i ∧ r ≤ mix b e i ∧ mix a c i + mix b e i + gap ≤ dist (x' i) (y' i)
    have ht : 0 ≤ (i:ℝ) := i.property.1
    have hs : 0 ≤ 1-(i:ℝ) := sub_nonneg.mpr i.property.2
    have hm (s t : ℝ) (hsr : r ≤ s) (htr : r ≤ t) : r ≤ mix s t i := by
      dsimp [mix]; nlinarith [mul_nonneg hs (sub_nonneg.mpr hsr), mul_nonneg ht (sub_nonneg.mpr htr)]
    have hlen : 0 ≤ mix L L' i := add_nonneg (mul_nonneg hs hL.le) (mul_nonneg ht hL'.le)
    have hdist : dist (x' i) (y' i) = mix L L' i := by
      rw [dist_comm, dist_eq_norm]
      simp only [y',add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hlen,
        show ‖g i‖ = 1 from by simpa using hg i,mul_one]
    refine ⟨hm _ _ ha hc,hm _ _ hb he,?_⟩
    rw [hdist]
    dsimp only [mix]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hxy), mul_nonneg ht (sub_nonneg.mpr hzw)]

/-- The center inequality really bounds the distance of every pair of
points in the two closed balls, including points on their boundary. -/
theorem point_clearance {d : ℕ} {gap r : ℝ} {p : (Ambient d × ℝ) × (Ambient d × ℝ)}
    (hp : p ∈ roundPairs d gap r) {x y : Ambient d}
    (hx : x ∈ closedBall p.1.1 p.1.2) (hy : y ∈ closedBall p.2.1 p.2.2) : gap ≤ dist x y := by
  have h₁ := dist_triangle p.1.1 x p.2.1
  have h₂ := dist_triangle x y p.2.1
  rw [dist_comm p.1.1 x] at h₁
  linarith [hp.2.2, mem_closedBall.mp hx, mem_closedBall.mp hy]
end ExtendibilityPaper.SectionNine
