import ExtendibilityPaper.SectionNine.MergingAsymmetricReadoutSides

/-! Metric control of the collar coordinates of a rim. For a point of the
normal tube at height `t` over a boundary point, the squared distance to
any compact part of the sphere is the squared height plus the squared
distance from the foot, up to the factor `1 ± |t|/(3a)`. Over a cap the
caps are nearer than the band, and over the band the band is nearer. A
profile in the height and the rim distance of the foot is therefore
controlled in the physical metric on either side of the rim. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ}
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "nt" => WorkingCollar.normalTube F.toImmersedRegion ν
local notation "Γ" => F.boundaryMap '' band i

omit [NeZero d] in
private theorem shift_sq (v N : Ambient d) (t : ℝ) (hN : ‖N‖=1) :
    ‖v+t • N‖^2=‖v‖^2+2*t*⟪v,N⟫_ℝ+t^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,hN,Real.norm_eq_abs,mul_one,sq_abs]
  ring

include tube in
/-- The squared distance from a tube point to a sphere point, in terms of
the squared distance from the foot. -/
theorem dist_sq_bounds {a : ℝ} (ha : 0 < a) (has : a ≤ s/4) (p : Boundary d) (t : ℝ)
    {y : Ambient d} (hy : y∈range F.boundaryMap) :
    (1-|t|/(3*a))*dist (F.boundaryMap p) y^2+t^2 ≤ dist (nt (p,t)) y^2 ∧
      dist (nt (p,t)) y^2 ≤ (1+|t|/(3*a))*dist (F.boundaryMap p) y^2+t^2 := by
  have chord := chord_normal_le F ν tube p hy (show 0 < 3*a by positivity) (by linarith)
  have length : dist (nt (p,t)) y^2=‖F.boundaryMap p-y‖^2+2*t*⟪F.boundaryMap p-y,ν.map p⟫_ℝ+t^2 := by
    rw [dist_eq_norm,show nt (p,t)-y=(F.boundaryMap p-y)+t • ν.map p by
      change F.boundaryMap p+t • ν.map p-y=_; abel,shift_sq _ _ _ (ν.norm_one p)]
  rw [length,dist_eq_norm]
  set k := ⟪F.boundaryMap p-y,ν.map p⟫_ℝ
  set W := ‖F.boundaryMap p-y‖^2
  have cross : |t*k| ≤ |t|/(3*a)*W/2 := by
    rw [abs_mul,div_mul_eq_mul_div,div_div,le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left chord (abs_nonneg t)]
  obtain ⟨lo,hi⟩ := abs_le.mp cross
  constructor <;> nlinarith

include tube in
/-- **Rim distance in collar coordinates.** For a compact part `K` of the
sphere and height `|t| ≤ 3a`, the squared distance from the tube point to
`K` lies between `(1-|t|/(3a))σ²+t²` and `(1+|t|/(3a))σ²+t²`, where `σ` is
the distance from the foot to `K`. -/
theorem infDist_sq_bounds {a : ℝ} (ha : 0 < a) (has : a ≤ s/4) (p : Boundary d) {t : ℝ}
    (ht : |t| ≤ 3*a) {K : Set (Ambient d)} (hK : IsCompact K) (hne : K.Nonempty)
    (sub : K ⊆ range F.boundaryMap) :
    (1-|t|/(3*a))*infDist (F.boundaryMap p) K^2+t^2 ≤ infDist (nt (p,t)) K^2 ∧
      infDist (nt (p,t)) K^2 ≤ (1+|t|/(3*a))*infDist (F.boundaryMap p) K^2+t^2 := by
  have coef : 0 ≤ 1-|t|/(3*a) := by
    rw [sub_nonneg,div_le_one (by positivity)]
    exact ht
  constructor
  · obtain ⟨y,hy,e⟩ := hK.exists_infDist_eq_dist hne (nt (p,t))
    have low := (dist_sq_bounds F ν tube ha has p t (sub hy)).1
    have foot : infDist (F.boundaryMap p) K^2 ≤ dist (F.boundaryMap p) y^2 :=
      pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hy) 2
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left foot coef]
  · obtain ⟨y,hy,e⟩ := hK.exists_infDist_eq_dist hne (F.boundaryMap p)
    have high := (dist_sq_bounds F ν tube ha has p t (sub hy)).2
    have near : infDist (nt (p,t)) K^2 ≤ dist (nt (p,t)) y^2 :=
      pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem hy) 2
    rw [e]
    linarith

include tube in
/-- **The side of the rim from the two distances.** Over a cap the caps
are at most as far as the band, and over the closed band the band is at
most as far as the caps. -/
theorem side_of_foot (hd : 2 ≤ d) {p : Boundary d} {t : ℝ} (ht : |t| < s) :
    ((∃ j, 1/2 ≤ lat i j p) → infDist (nt (p,t)) (capPair F i) ≤ infDist (nt (p,t)) Γ) ∧
    ((∀ j, lat i j p ≤ 1/2) → infDist (nt (p,t)) Γ ≤ infDist (nt (p,t)) (capPair F i)) := by
  have sphere := F.toImmersedRegion.normalTube_infDist ν tube p t ht
  have bandNe : (Γ).Nonempty := by
    obtain ⟨_,n,hn,-⟩ := physical_rim_nonempty F i hd true
    exact (closure_nonempty_iff.mp ⟨n,rim_subset_closure_band i true hn⟩).image _
  have capSub : capPair F i ⊆ range F.boundaryMap := by
    rintro x (⟨n,-,rfl⟩|⟨n,-,rfl⟩) <;> exact ⟨n,rfl⟩
  constructor
  · rintro ⟨j,hj⟩
    rw [infDist_capPair_of_foot F i ν tube hj ht]
    exact sphere.symm.trans_le (infDist_le_infDist_of_subset (image_subset_range _ _) bandNe)
  · intro hp
    rw [infDist_band_of_foot F i ν tube hd hp ht]
    exact sphere.symm.trans_le (infDist_le_infDist_of_subset capSub (capPair_nonempty F i))

end ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.infDist_sq_bounds
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.side_of_foot
