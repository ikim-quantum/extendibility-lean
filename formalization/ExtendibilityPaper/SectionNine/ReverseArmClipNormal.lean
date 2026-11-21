import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskLip
import ExtendibilityPaper.Geometry.NearestPointReach

/-! A single ascent direction for clipping a cap tube at either face of the
physical slab in Theorem 9.13. The tangent ball on the side of the test
point gives the estimate even as the slab moves across the cap tube. -/
noncomputable section
open Set Metric
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmClip
open _root_.ExtendibilityPaper.Geometry RoundBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open ball of radius `6a` tangent at `p` in direction `v` misses
`q`. In the clipping zone the displacement from `q` thus has a positive
component in direction `v`, regardless of which point of the patch `q` is. -/
theorem normal_component_of_tangent_ball {p q v : E} (unit : ‖v‖=1)
    {a n : ℝ} (ha : 0<a) (low : 3*a/4≤n) (high : n≤2*a)
    (tangent : 6*a ≤ dist (p+(6*a) • v) q)
    (near : dist (p+n • v) q ≤ 2*a) :
    a/4 ≤ ⟪p+n • v-q,v⟫_ℝ := by
  let z := p+n • v-q
  have bound : ‖z‖ ≤ 2*a := by simpa [z,dist_eq_norm] using near
  have sq : ‖z‖^2≤(2*a)^2 := (sq_le_sq₀ (norm_nonneg z) (by positivity)).mpr bound
  have shift : z+(6*a-n) • v=p+(6*a) • v-q := by dsimp [z]; module
  have far : (6*a)^2 ≤ ‖z+(6*a-n) • v‖^2 := by
    rw [shift,← dist_eq_norm]
    exact (sq_le_sq₀ (by positivity) dist_nonneg).mpr tangent
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,unit,Real.norm_eq_abs,mul_one,sq_abs] at far
  change a/4 ≤ ⟪z,v⟫_ℝ
  by_contra! short
  have hn : 0≤n := by linarith
  have prod := mul_lt_mul_of_pos_left short (by linarith : 0<2*(6*a-n))
  nlinarith [mul_nonneg hn (sub_nonneg.mpr high),mul_nonneg ha.le (sub_nonneg.mpr low)]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (ν : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
local notation "pt" => WorkingCollar.normalTube F.toImmersedRegion ν

include tube in
/-- Positive motion is outward from the slab on either side of the
boundary. The estimate uses only the original two-sided tube of the sphere. -/
theorem cap_clip_normal_component (p : Boundary d) {q : Ambient d} (hq : q∈range F.boundaryMap)
    {a n : ℝ} (ha : 0<a) (hR : 8*a≤R) (low : 3*a/4≤|n|) (high : |n|≤2*a)
    (near : dist (pt (p,n)) q≤2*a) :
    a/4 ≤ ⟪pt (p,n)-q, (if 0≤n then ν.map p else -ν.map p)⟫_ℝ := by
  obtain ⟨j,rfl⟩ := hq
  have sep (t : ℝ) (ht : |t|<R) : |t| ≤ dist (pt (p,t)) (F.boundaryMap j) := by
    have h := F.toImmersedRegion.normalTube_isNearest ν tube p t ht j
    rwa [F.toImmersedRegion.normalTube_dist] at h
  by_cases pos : 0≤n
  · rw [if_pos pos]
    rw [abs_of_nonneg pos] at low high
    have h6 : 0≤6*a := by positivity
    have tangent := sep (6*a) (by rw [abs_of_nonneg h6]; linarith)
    rw [abs_of_nonneg h6] at tangent
    exact normal_component_of_tangent_ball (ν.norm_one p) ha low high tangent near
  · rw [if_neg pos]
    have neg : n ≤ 0 := (lt_of_not_ge pos).le
    rw [abs_of_nonpos neg] at low high
    have h6 : -(6*a) ≤ 0 := by linarith
    have tangent := sep (-(6*a)) (by rw [abs_of_nonpos h6]; linarith)
    rw [abs_of_nonpos h6,neg_neg] at tangent
    change 6*a ≤ dist (F.boundaryMap p+(-(6*a)) • ν.map p) _ at tangent
    change dist (F.boundaryMap p+n • ν.map p) _ ≤ 2*a at near
    have tan' : 6*a ≤ dist (F.boundaryMap p+(6*a) • (-ν.map p)) (F.boundaryMap j) := by
      simpa only [smul_neg,neg_smul] using tangent
    have near' : dist (F.boundaryMap p+(-n) • (-ν.map p)) (F.boundaryMap j) ≤ 2*a := by
      simpa only [neg_smul,smul_neg,neg_neg] using near
    change a/4 ≤ ⟪F.boundaryMap p+n • ν.map p-F.boundaryMap j,-ν.map p⟫_ℝ
    simpa only [neg_smul,smul_neg,neg_neg] using
      (normal_component_of_tangent_ball (by rw [norm_neg,ν.norm_one] : ‖-ν.map p‖=1)
        ha low high tan' near')

end ExtendibilityPaper.SectionNine.ReverseArmClip
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReverseArmClip.cap_clip_normal_component do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax} in the cap clipping estimate"
