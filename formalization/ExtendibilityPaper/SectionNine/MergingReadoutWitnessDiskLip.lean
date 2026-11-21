import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDisk

/-! The edge of the readout region of Theorem 9.16. Above the middle band
the region is bounded below by the parallel face at the band clearance `m`
and sideways by the sphere of radius `τ` around a cap point. The two
outward unit normals there are never opposite. Their angle is controlled
by `m/τ` alone, with no derivative of the curvature of the sphere. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {s : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

omit [NeZero d] in
private theorem shift_sq (w N : Ambient d) (t : ℝ) (hN : ‖N‖=1) :
    ‖w+t • N‖^2=‖w‖^2+2*t*⟪w,N⟫_ℝ+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
  ring

include tube in
/-- A chord of the tame sphere leaves the tangent plane at most quadratically. -/
theorem chord_normal_le (p : Boundary d) {y : Ambient d} (hy : y∈range F.boundaryMap)
    {t : ℝ} (ht : 0 < t) (hts : t < s) :
    2*t*|⟪F.boundaryMap p-y,ν.map p⟫_ℝ| ≤ ‖F.boundaryMap p-y‖^2 := by
  obtain ⟨q,rfl⟩ := hy
  have side (u : ℝ) (hu : |u| < s) :
      0 ≤ ‖F.boundaryMap p-F.boundaryMap q‖^2+2*u*⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ := by
    have near := F.toImmersedRegion.normalTube_isNearest ν tube p u hu q
    rw [F.toImmersedRegion.normalTube_dist,dist_eq_norm] at near
    change |u| ≤ ‖F.boundaryMap p+u • ν.map p-F.boundaryMap q‖ at near
    rw [add_sub_right_comm] at near
    have nn := norm_nonneg (F.boundaryMap p-F.boundaryMap q+u • ν.map p)
    have sq := sq_le_sq' (by linarith [abs_nonneg u]) near
    rw [sq_abs,shift_sq _ _ _ (ν.norm_one p)] at sq
    linarith
  have pos := side t (by rwa [abs_of_pos ht])
  have neg := side (-t) (by rwa [abs_neg,abs_of_pos ht])
  rcases le_total 0 ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

include tube in
/-- At the point of height `m` over a boundary point `p`, the displacement
from any sphere point at distance `τ` has normal component at most
`m+(τ²-m²)/(2t)` for every `t` below the tame radius. -/
theorem lip_edge_normal_component (p : Boundary d) {y : Ambient d} (hy : y∈range F.boundaryMap)
    {m t τ : ℝ} (hm : 0 ≤ m) (hms : m < s) (ht : 0 < t) (hts : t < s)
    (hτ : dist (WorkingCollar.normalTube F.toImmersedRegion ν (p,m)) y=τ) :
    m ≤ τ ∧ ⟪WorkingCollar.normalTube F.toImmersedRegion ν (p,m)-y,ν.map p⟫_ℝ ≤ m+(τ^2-m^2)/(2*t) := by
  have chord := chord_normal_le F ν tube p hy ht hts
  obtain ⟨q,rfl⟩ := hy
  have near := F.toImmersedRegion.normalTube_isNearest ν tube p m (by rwa [abs_of_nonneg hm]) q
  rw [F.toImmersedRegion.normalTube_dist,abs_of_nonneg hm] at near
  change m ≤ dist (WorkingCollar.normalTube F.toImmersedRegion ν (p,m)) (F.boundaryMap q) at near
  rw [hτ] at near
  have point : WorkingCollar.normalTube F.toImmersedRegion ν (p,m)-F.boundaryMap q=
      F.boundaryMap p-F.boundaryMap q+m • ν.map p := by
    change F.boundaryMap p+m • ν.map p-F.boundaryMap q=_
    abel
  have length : τ^2=‖F.boundaryMap p-F.boundaryMap q‖^2+
      2*m*⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ+m^2 := by
    rw [←hτ,dist_eq_norm,point,shift_sq _ _ _ (ν.norm_one p)]
  have comp : ⟪WorkingCollar.normalTube F.toImmersedRegion ν (p,m)-F.boundaryMap q,ν.map p⟫_ℝ=
      ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ+m := by
    rw [point,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,ν.norm_one p]
    ring
  refine ⟨near,?_⟩
  rw [comp]
  have gap : 0 ≤ τ^2-m^2 := by nlinarith
  rcases le_total 0 ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ with h|h
  · rw [abs_of_nonneg h] at chord
    have bound : ⟪F.boundaryMap p-F.boundaryMap q,ν.map p⟫_ℝ ≤ (τ^2-m^2)/(2*t) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg hm h]
    linarith
  · have : 0 ≤ (τ^2-m^2)/(2*t) := div_nonneg gap (by positivity)
    linarith

include tube in
/-- **Transversality at the edge of the readout region.** For a sphere tame
at `s`, thickness `a ≤ s/4` and clearance `m ≤ τ ≤ a`, the side normal
`(x-y)/τ` and the band normal have inner product at most
`1-(2/3)(1-m/τ)`. In particular they are opposite to the two inward
directions of the region only when `m=τ`. -/
theorem lip_edge_transversal (p : Boundary d) {y : Ambient d} (hy : y∈range F.boundaryMap)
    {a m τ : ℝ} (ha : 0 < a) (has : a ≤ s/4) (hm : 0 ≤ m) (hma : m ≤ a) (hτa : τ ≤ a)
    (hτ : dist (WorkingCollar.normalTube F.toImmersedRegion ν (p,m)) y=τ) :
    ⟪WorkingCollar.normalTube F.toImmersedRegion ν (p,m)-y,ν.map p⟫_ℝ ≤ τ-2/3*(τ-m) := by
  have hms : m < s := by linarith
  obtain ⟨hmτ,bound⟩ := lip_edge_normal_component F ν tube p hy hm hms
    (show 0 < 3*a by positivity) (by linarith) hτ
  have step : (τ^2-m^2)/(2*(3*a)) ≤ (τ-m)/3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hmτ) (show 0 ≤ 2*a-(τ+m) by linarith)]
  linarith

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.chord_normal_le
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.lip_edge_transversal
