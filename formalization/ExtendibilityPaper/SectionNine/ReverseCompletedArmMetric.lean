import ExtendibilityPaper.SectionNine.ReverseCompletedArmTube
import ExtendibilityPaper.SectionNine.ReverseCompletedArmConfiguration

/-! # Metric control of a rounded normal tube over a stereographic cap

A point of the collar is a normal offset of a boundary point. The reach of
the boundary compares the distance from the offset point to a boundary
point with the distance between the two feet. This turns two conditions on
a stereographic cap into the hypotheses of the two-hole configuration. If
the boundary outside the flat part of the cap is far from the near patch,
the collar outside the rounded tube lies on the far side of the bisector of
the two patches with a definite margin. If the cap stays close to the near
patch, the rounded tube stays inside the doubled neighborhood of it. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.Geometry RoundBall

section Stereo
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Away from the opposite pole every unit vector is recovered from its
stereographic coordinate, and the coordinate has the standard norm. -/
theorem inverseStereo_hemisphereStereo_of_pos (n : E) (hn : ‖n‖ = 1) {x : E}
    (hx : ‖x‖ = 1) (hd : 0 < 1+⟪n,x⟫_ℝ) :
    inverseStereo n (hemisphereStereo n hn x) = x ∧
      ‖hemisphereStereo n hn x‖^2 = (1-⟪n,x⟫_ℝ)/(1+⟪n,x⟫_ℝ) := by
  let v := projectionToHyperplane n hn x
  let h := ⟪n,x⟫_ℝ
  have hd' : 0 < 1+h := hd
  have horth : ⟪(v:E),n⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hdecomp : (v:E) + h • n = x := (normalFrame n hn).apply_symm_apply x
  have hnorm := congrArg (fun z => ‖z‖^2) hdecomp
  simp only [norm_add_sq_real,inner_smul_right,horth,mul_zero,add_zero,
    norm_smul,hn,mul_one,Real.norm_eq_abs,sq_abs,Submodule.norm_coe,hx] at hnorm
  have hq : ‖hemisphereStereo n hn x‖^2 = (1-h)/(1+h) := by
    simp only [hemisphereStereo,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    change ((1+h)⁻¹)^2 * ‖v‖^2 = (1-h)/(1+h)
    field_simp
    nlinarith
  refine ⟨?_,hq⟩
  have hc₁ : (1+‖hemisphereStereo n hn x‖^2)⁻¹ * 2 * (1+h)⁻¹ = 1 := by
    rw [hq]
    field_simp
    ring
  have hc₂ : (1+‖hemisphereStereo n hn x‖^2)⁻¹ *
      (1-‖hemisphereStereo n hn x‖^2) = h := by
    rw [hq]
    field_simp
    ring
  rw [inverseStereo]
  change (1+‖hemisphereStereo n hn x‖^2)⁻¹ •
    ((2:ℝ) • ((1+h)⁻¹ • (v:E)) + (1-‖hemisphereStereo n hn x‖^2) • n) = x
  simp only [smul_add,smul_smul,← mul_assoc,hc₁,hc₂,one_smul]
  exact hdecomp

end Stereo

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

local notation "Tube" => WorkingCollar.normalTube F.toImmersedRegion normal

theorem collar_eq_tube (a : ℝ) : collar F a = Tube '' (univ ×ˢ Ioo (-a) a) :=
  (F.toImmersedRegion.image_normalTube_eq_thickening normal a).symm

theorem tube_dist_foot (p : Boundary d) (t : ℝ) : dist (Tube (p,t)) (F.boundaryMap p) = |t| :=
  F.toImmersedRegion.normalTube_dist normal p t

include hTube in
theorem tube_infDist (p : Boundary d) (t : ℝ) (ht : |t| < R) :
    infDist (Tube (p,t)) (range F.boundaryMap) = |t| :=
  F.toImmersedRegion.normalTube_infDist normal hTube p t ht

section Reach

include hTube in
/-- The reach inequality at the foot of a normal. -/
theorem reach_inner (hR : 0 < R) (p : Boundary d) {z : Ambient d}
    (hz : z ∈ range F.boundaryMap) :
    R * |⟪F.boundaryMap p - z, normal.map p⟫_ℝ| ≤ ‖F.boundaryMap p - z‖^2 := by
  have key (s : ℝ) (hs : |s| < R) :
      0 ≤ ‖F.boundaryMap p - z‖^2 + 2*s*⟪F.boundaryMap p - z, normal.map p⟫_ℝ := by
    have h := tube_infDist F normal hTube p s hs
    have hle : |s| ≤ dist (Tube (p,s)) z := by
      rw [← h]
      exact infDist_le_dist_of_mem hz
    have hsq : s^2 ≤ dist (Tube (p,s)) z^2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) hle 2
    have hexp : dist (Tube (p,s)) z^2 = ‖F.boundaryMap p - z‖^2 +
        2*s*⟪F.boundaryMap p - z, normal.map p⟫_ℝ + s^2 := by
      rw [dist_eq_norm]
      change ‖F.boundaryMap p + s • normal.map p - z‖^2 = _
      rw [show F.boundaryMap p + s • normal.map p - z =
        (F.boundaryMap p - z) + s • normal.map p by abel, norm_add_sq_real,
        inner_smul_right, norm_smul, normal.norm_one, Real.norm_eq_abs, mul_one, sq_abs]
      ring
    linarith
  have h1 := key (R/2) (by rw [abs_of_pos (half_pos hR)]; linarith)
  have h2 := key (-(R/2)) (by rw [abs_neg, abs_of_pos (half_pos hR)]; linarith)
  rcases abs_cases ⟪F.boundaryMap p - z, normal.map p⟫_ℝ with ⟨he,_⟩ | ⟨he,_⟩ <;>
    rw [he] <;> linarith

include hTube in
/-- The squared distance from a normal offset to a boundary point, compared
with the squared height plus the squared distance between the feet. -/
theorem tube_dist_sq (hR : 0 < R) {a t : ℝ} (h8 : 8*a ≤ R) (ht : |t| ≤ a) (p : Boundary d)
    {z : Ambient d} (hz : z ∈ range F.boundaryMap) :
    t^2 + 3/4*dist (F.boundaryMap p) z^2 ≤ dist (Tube (p,t)) z^2 ∧
      dist (Tube (p,t)) z^2 ≤ t^2 + 5/4*dist (F.boundaryMap p) z^2 := by
  have hr := reach_inner F normal hTube hR p hz
  set c := ⟪F.boundaryMap p - z, normal.map p⟫_ℝ with hc
  have hu : 0 ≤ ‖F.boundaryMap p - z‖^2 := sq_nonneg _
  have hexp : dist (Tube (p,t)) z^2 = ‖F.boundaryMap p - z‖^2 + 2*t*c + t^2 := by
    rw [dist_eq_norm]
    change ‖F.boundaryMap p + t • normal.map p - z‖^2 = _
    rw [show F.boundaryMap p + t • normal.map p - z =
      (F.boundaryMap p - z) + t • normal.map p by abel, norm_add_sq_real,
      inner_smul_right, norm_smul, normal.norm_one, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have ha : 0 ≤ a := (abs_nonneg t).trans ht
  have hcross : |2*t*c| ≤ ‖F.boundaryMap p - z‖^2/4 := by
    have h1 : |2*t*c| = 2 * |t| * |c| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h2 : 2 * |t| * |c| ≤ 2 * a * |c| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
    have h3 : R*(2 * a * |c|) ≤ R*(‖F.boundaryMap p - z‖^2/4) := by
      have h4 : 2*a*(R * |c|) ≤ 2*a*‖F.boundaryMap p - z‖^2 :=
        mul_le_mul_of_nonneg_left hr (by linarith)
      have h5 : 2*a*‖F.boundaryMap p - z‖^2 ≤ R/4*‖F.boundaryMap p - z‖^2 :=
        mul_le_mul_of_nonneg_right (by linarith) hu
      nlinarith
    rw [h1]
    exact h2.trans (le_of_mul_le_mul_left h3 hR)
  obtain ⟨hl,hr'⟩ := abs_le.mp hcross
  rw [hexp, dist_eq_norm]
  constructor <;> linarith

variable {A B : Set (Ambient d)}

include hTube in
/-- A normal offset of a boundary point far from one compact part of the
boundary is closer to any part containing its foot, with a margin. -/
theorem tube_gap (hR : 0 < R) {a δ s t : ℝ} (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (hs : 2*a*δ+δ^2 ≤ 3/4*s^2) (hs0 : 0 ≤ s) (ht : |t| < a)
    (hA : A ⊆ range F.boundaryMap) (hAc : IsCompact A) (hAne : A.Nonempty)
    (p : Boundary d) (hp : F.boundaryMap p ∈ B) (far : s ≤ infDist (F.boundaryMap p) A) :
    infDist (Tube (p,t)) B + δ < infDist (Tube (p,t)) A := by
  have hB : infDist (Tube (p,t)) B ≤ |t| := by
    rw [← tube_dist_foot F normal p t]
    exact infDist_le_dist_of_mem hp
  obtain ⟨z,hz,hzd⟩ := hAc.exists_infDist_eq_dist hAne (Tube (p,t))
  have hfoot : s ≤ dist (F.boundaryMap p) z := far.trans (infDist_le_dist_of_mem hz)
  have hfoot2 : s^2 ≤ dist (F.boundaryMap p) z^2 := pow_le_pow_left₀ hs0 hfoot 2
  have hlow := (tube_dist_sq F normal hTube hR h8 ht.le p (hA hz)).1
  have hsq : (|t|+δ)^2 < dist (Tube (p,t)) z^2 := by
    have h1 : (|t|+δ)^2 = t^2 + 2 * |t| * δ + δ^2 := by rw [add_sq, sq_abs]
    have h2 : 2 * |t| * δ < 2*a*δ := by nlinarith
    linarith
  have hlt : |t|+δ < dist (Tube (p,t)) z :=
    lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq
  rw [hzd]
  linarith

include hTube in
/-- A normal offset of a boundary point close to a compact part of the
boundary lies in the doubled neighborhood of that part. -/
theorem tube_near (hR : 0 < R) {a t : ℝ} (ha : 0 < a) (h8 : 8*a ≤ R) (ht : |t| < a)
    (hA : A ⊆ range F.boundaryMap) (hAc : IsCompact A) (hAne : A.Nonempty)
    (p : Boundary d) (near : infDist (F.boundaryMap p) A ≤ 3/2*a) :
    Tube (p,t) ∈ thickening (2*a) A := by
  obtain ⟨z,hz,hzd⟩ := hAc.exists_infDist_eq_dist hAne (F.boundaryMap p)
  have hup := (tube_dist_sq F normal hTube hR h8 ht.le p (hA hz)).2
  have hfoot : dist (F.boundaryMap p) z^2 ≤ (3/2*a)^2 :=
    pow_le_pow_left₀ dist_nonneg (hzd ▸ near) 2
  have ht2 : t^2 < a^2 := by
    rw [← sq_abs t]
    exact pow_lt_pow_left₀ ht (abs_nonneg t) (by norm_num)
  have hsq : dist (Tube (p,t)) z^2 < (2*a)^2 := by nlinarith
  exact mem_thickening_iff.mpr ⟨z,hz,lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq⟩

end Reach

section Cap
variable (n : Ambient d) (hn : ‖n‖ = 1)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)

/-- The part of the boundary on the side of the pole `n`. -/
def nearPatch : Set (Ambient d) := F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}

/-- The part of the boundary on the opposite side. -/
def farPatch : Set (Ambient d) := F.boundaryMap '' {x : Boundary d | ⟪n,x.val⟫_ℝ ≤ 0}

theorem nearPatch_subset : nearPatch F n ⊆ range F.boundaryMap := image_subset_range _ _

theorem isCompact_nearPatch : IsCompact (nearPatch F n) := by
  have hcl : IsClosed {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ} :=
    isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)
  exact hcl.isCompact.image F.boundaryMap.contMDiff.continuous

include hn in
theorem nearPatch_nonempty : (nearPatch F n).Nonempty := by
  refine ⟨F.stereographicBoundaryParam n hn 0,?_⟩
  change _ ∈ F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}
  rw [← F.image_stereographicBoundaryParam_closedBall n hn]
  exact mem_image_of_mem _ (mem_closedBall_self zero_le_one)

/-- The two conditions on a stereographic cap. Boundary points outside the
flat part of the cap are at distance at least `s` from the near patch, and
the whole cap stays within `3a/2` of it. -/
structure CapControl (a δ s ρ η : ℝ) : Prop where
  eta_pos : 0 < η
  eta_small : η ≤ 1/8
  radius_pos : 0 < ρ
  flat : 1 ≤ ρ^2*(1-η)
  margin : 2*a*δ+δ^2 ≤ 3/4*s^2
  s_nonneg : 0 ≤ s
  far : ∀ p : Boundary d, (∀ v : normalHyperplane n, ‖v‖^2 ≤ ρ^2*(1-η) →
    inverseStereoSphere n hn v ≠ p) → s ≤ infDist (F.boundaryMap p) (nearPatch F n)
  near : ∀ v : normalHyperplane n, ‖v‖ ≤ ρ →
    infDist (F.stereographicBoundaryParam n hn v) (nearPatch F n) ≤ 3/2*a

variable {a δ s ρ η : ℝ}

/-- The hole of thickness `a` over the cap. -/
abbrev hole (a ρ η : ℝ) : Set (Ambient d) := roundedTube F normal n hn η 1 ρ a

include hTube in
/-- Outside the hole, the collar is closer to the far patch by the margin. -/
theorem hole_gap (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (K : CapControl F n hn a δ s ρ η) :
    ∀ x ∈ collar F a \ hole F normal n hn a ρ η,
      infDist x (farPatch F n) + δ < infDist x (nearPatch F n) := by
  rintro x ⟨hx,hxH⟩
  rw [collar_eq_tube F normal a] at hx
  obtain ⟨⟨p,t⟩,⟨_,ht⟩,rfl⟩ := hx
  have hout : ∀ v : normalHyperplane n, ‖v‖^2 ≤ ρ^2*(1-η) → inverseStereoSphere n hn v ≠ p := by
    intro v hv hvp
    apply hxH
    apply subset_roundedTube F normal n hn K.eta_pos (by linarith [K.eta_small]) K.radius_pos ha
    refine ⟨(v,t),⟨hv,?_⟩,?_⟩
    · rw [mul_one]
      exact ⟨ht.1.le,ht.2.le⟩
    · rw [SmoothDiskEmbedding.stereographicNormalMap_eq_normalTube, hvp]
  have hside : F.boundaryMap p ∈ farPatch F n := by
    refine ⟨p,?_,rfl⟩
    by_contra hpos
    have hpos' : 0 ≤ ⟪n,p.val⟫_ℝ := (not_le.mp hpos).le
    have hp1 : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    apply hout (hemisphereStereo n hn p.val)
    · have h1 := norm_hemisphereStereo_le_one n hn hp1 hpos'
      have h2 : ‖hemisphereStereo n hn p.val‖^2 ≤ 1 := by nlinarith [norm_nonneg (hemisphereStereo n hn p.val)]
      exact h2.trans K.flat
    · exact Subtype.ext (inverseStereo_hemisphereStereo n hn hp1 hpos')
  exact tube_gap F normal hTube hR h8 hδ K.margin K.s_nonneg (abs_lt.mpr ht)
    (nearPatch_subset F n) (isCompact_nearPatch F n) (nearPatch_nonempty F n hn) p hside
    (K.far p hout)

include hTube in
/-- Inside the collar, the hole stays in the doubled neighborhood of the
near patch. -/
theorem hole_near (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R)
    (K : CapControl F n hn a δ s ρ η) :
    collar F a ∩ hole F normal n hn a ρ η ⊆ thickening (2*a) (nearPatch F n) := by
  rintro x ⟨hx,hxH⟩
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := roundedTube_subset F normal n hn K.eta_pos K.radius_pos ha hxH
  rw [mul_one] at ht
  have habs : |t| ≤ a := abs_le.mpr ht
  have hd := tube_infDist F normal hTube (inverseStereoSphere n hn v) t (by linarith)
  change Tube (inverseStereoSphere n hn v,t) ∈ collar F a at hx
  change Tube (inverseStereoSphere n hn v,t) ∈ _
  have hlt : |t| < a := by
    rw [← hd]
    exact (mem_thickening_iff_infDist_lt ⟨_,mem_range_self (inverseStereoSphere n hn v)⟩).mp hx
  exact tube_near F normal hTube hR ha h8 hlt (nearPatch_subset F n) (isCompact_nearPatch F n)
    (nearPatch_nonempty F n hn) _ (K.near v (mem_closedBall_zero_iff.mp hv))

/-- The hole lies in the closed collar. -/
theorem hole_subset_cthickening (ha : 0 < a) (hη : 0 < η) (hρ : 0 < ρ) :
    hole F normal n hn a ρ η ⊆ cthickening a (range F.boundaryMap) := by
  intro x hxH
  obtain ⟨⟨v,t⟩,⟨_,ht⟩,rfl⟩ := roundedTube_subset F normal n hn hη hρ ha hxH
  rw [mul_one] at ht
  change Tube (inverseStereoSphere n hn v,t) ∈ _
  apply mem_cthickening_of_dist_le _ (F.boundaryMap (inverseStereoSphere n hn v)) _ _
    (mem_range_self _)
  rw [tube_dist_foot F normal]
  exact abs_le.mpr ht

include hTube in
/-- The interior of the hole lies in the open collar. Its two flat faces on
the parallel hypersurfaces are not interior. -/
theorem interior_hole_subset_collar (ha : 0 < a) (haR : a < R) (hη : 0 < η) (hρ : 0 < ρ) :
    interior (hole F normal n hn a ρ η) ⊆ collar F a := by
  intro x hx
  have hsub := roundedTube_subset F normal n hn hη hρ ha (b := 1)
  obtain ⟨⟨v,t⟩,⟨_,ht⟩,rfl⟩ := hsub (interior_subset hx)
  rw [mul_one] at ht
  set p := inverseStereoSphere n hn v with hp
  change Tube (p,t) ∈ interior (hole F normal n hn a ρ η) at hx
  change Tube (p,t) ∈ collar F a
  have hbound : ∀ y ∈ hole F normal n hn a ρ η, infDist y (range F.boundaryMap) ≤ a := by
    intro y hy
    obtain ⟨⟨w,u⟩,⟨_,hu⟩,rfl⟩ := hsub hy
    rw [mul_one] at hu
    change infDist (Tube (inverseStereoSphere n hn w,u)) (range F.boundaryMap) ≤ a
    rw [tube_infDist F normal hTube _ u (lt_of_le_of_lt (abs_le.mpr hu) haR)]
    exact abs_le.mpr hu
  by_cases hlt : |t| < a
  · rw [collar_eq_tube F normal a]
    exact ⟨(p,t),⟨mem_univ _,abs_lt.mp hlt⟩,rfl⟩
  · exfalso
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    set m := min (ε/2) ((R-a)/2) with hm
    have hm0 : 0 < m := lt_min (half_pos hε) (by linarith)
    have hmε : m < ε := (min_le_left _ _).trans_lt (by linarith)
    have hmR : a + m < R := by
      have := min_le_right (ε/2) ((R-a)/2)
      linarith
    have hta : |t| = a := le_antisymm (abs_le.mpr ht) (not_lt.mp hlt)
    have step (t' : ℝ) (habs : |t'| = a + m) (hdist : |t' - t| = m) : False := by
      have hy : Tube (p,t') ∈ hole F normal n hn a ρ η := by
        apply hball
        rw [mem_ball, dist_eq_norm]
        change ‖F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p)‖ < ε
        rw [show F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p) =
          (t' - t) • normal.map p by rw [sub_smul]; abel, norm_smul, normal.norm_one,
          Real.norm_eq_abs, mul_one, hdist]
        exact hmε
      have h1 := hbound _ hy
      rw [tube_infDist F normal hTube p t' (by rw [habs]; exact hmR), habs] at h1
      linarith
    rcases abs_eq (by linarith : (0:ℝ) ≤ a) |>.mp hta with h | h
    · refine step (a + m) (abs_of_pos (by linarith)) ?_
      rw [h, add_sub_cancel_left, abs_of_pos hm0]
    · refine step (-(a + m)) (by rw [abs_neg, abs_of_pos (by linarith)]) ?_
      rw [h, show -(a + m) - -a = -m by ring, abs_neg, abs_of_pos hm0]

end Cap

end ExtendibilityPaper.SectionNine.ReverseCompletedArm

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.inverseStereo_hemisphereStereo_of_pos,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.reach_inner,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.tube_dist_sq,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.tube_gap,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.tube_near,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.hole_gap,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.hole_near,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.hole_subset_cthickening,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.interior_hole_subset_collar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
