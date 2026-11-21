import ExtendibilityPaper.SectionNine.HairpinFixedTube

/-! Metric room around the core of the shortened bend, including the
two joints with the straight cylindrical arms. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin Retraction Set Metric Real Filter
open scoped RealInnerProductSpace Topology ContDiff
variable {d : ℕ}

/-- On the forward side of the joining plane, a point sufficiently close
to the infinite hairpin has a normal foot on its compact central arc. -/
theorem bend_of_core_distance {r w c : ℝ} (hr : 0<r) (hsmall : w/2-c<r)
    {x : Hairpin.Ambient d} (hx : 0≤x 0) {v : ℝ} (h : dist x (core d 0 r v)≤w/2-c) :
    x∈Retraction.bend d r w c := by
  let C := core d 0 r
  have ax (t : ℝ) : C t 0=r*(2-t^2) := by simp [C,core]
  have far (t : ℝ) (ht : 2≤|t|) : w/2-c < dist x (C t) := by
    have hsq : 4≤t^2 := by nlinarith [sq_abs t,sq_le_sq₀ (by norm_num : (0:ℝ)≤2) (abs_nonneg t) |>.mpr ht]
    have hh := (abs_le.mp (coordinate_clearance d x (C t) 0)).2
    rw [ax] at hh
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hsq)]
  have hab : |v|<2 := lt_of_not_ge fun hh => (far v hh).not_ge h
  have hv : v∈Icc (-2:ℝ) 2 := abs_le.mp hab.le
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨v,hv⟩
    (continuous_const.dist (core_smooth d 0 r).continuous).continuousOn
  have hd : dist x (C t)≤w/2-c := (hmin hv).trans h
  have ht' : t∈Ioo (-2:ℝ) 2 := abs_lt.mp (lt_of_not_ge (fun hh => (far t hh).not_ge hd))
  have localmin : IsLocalMin (fun u => ‖x-C u‖^2) t := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin (Icc_subset_Icc le_rfl le_rfl ⟨hu.1.le,hu.2.le⟩))
  have derivC := ((core_smooth d 0 r).differentiable (by norm_num) t).hasDerivAt
  have dd := ((hasDerivAt_const t x).sub derivC).norm_sq
  have station := dd.deriv.symm.trans localmin.deriv_eq_zero
  have normal : ⟪x-C t,deriv C t⟫=0 := by
    simp only [Pi.sub_apply,zero_sub,inner_neg_right] at station
    linarith
  have bound : |t|≤√2 := by
    by_contra! ht
    have ht1 : 1 < |t| := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]
    have hc : core d 0 r=fun u => plane d 0 0+r • core d 0 1 u := funext (core_rescale d 0 r)
    have slope : deriv C t=r • deriv (core d 0 1) t := by
      change deriv (core d 0 r) t=_
      rw [hc]
      exact ((((core_smooth d 0 1).differentiable (by norm_num) t).hasDerivAt.const_smul r).const_add _).deriv
    rw [slope,real_inner_smul_right,straight_tangent d ht1,real_inner_smul_right,EuclideanSpace.inner_single_right] at normal
    have htn : t≠0 := by rintro rfl; norm_num at ht1
    have heq : x 0=C t 0 := by simpa [hr.ne',htn,sub_eq_zero] using normal
    rw [ax] at heq
    have hgt := (sq_lt_sq₀ (Real.sqrt_nonneg 2) (abs_nonneg t)).mpr ht
    rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq_abs] at hgt
    nlinarith [mul_neg_of_pos_of_neg hr (sub_neg.mpr hgt)]
  refine ⟨⟨⟨(t,x-C t),abs_le.mp bound,?_,normal⟩,trivial,?_⟩,hx⟩
  · exact hd
  · change C t+(x-C t)=x
    abel

theorem radial_le_plane_dist (x : Hairpin.Ambient d) (a y : ℝ) :
    ‖x-plane d (x 0) y‖≤dist x (plane d a y) := by
  let q := x-plane d a y
  have eq : transverse d q=x-plane d (x 0) y := by
    change x-plane d a y-plane d ((x-plane d a y) 0) 0=_
    simp only [PiLp.sub_apply,plane_zero]
    simp only [plane,zero_smul,add_zero,sub_smul]
    abel
  rw [←eq,dist_eq_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg q)).mp (by nlinarith [norm_axial_split d q,sq_nonneg (q 0)])

/-- The physical tube, with its nonconstant terminal radius, contains a
metric neighborhood of the full core on the nonnegative side of its mouth. -/
theorem finalTube_of_core_distance {r w c : ℝ} (hr : 0<r) (hc : 0≤c) (hsmall : w/2-c<r)
    {x : Hairpin.Ambient d} (hx : 0≤x 0) {v : ℝ} (h : dist x (core d (3*w) r v)≤w/2-c) :
    x∈finalTube d r w c := by
  by_cases hcut : x 0≤3*w
  · have hv : 1≤|v| := by
      by_contra! hv
      have sq' := (sq_lt_sq₀ (abs_nonneg v) (by norm_num : (0:ℝ)≤1)).mpr hv
      rw [sq_abs] at sq'
      have dx := (abs_le.mp ((coordinate_clearance d x (core d (3*w) r v) 0).trans h)).1
      simp only [core,plane_zero] at dx
      nlinarith [mul_pos hr (show 0<1-v^2 by linarith)]
    refine Or.inl ⟨⟨hx,hcut⟩,r*height v,?_,?_⟩
    · rcases le_abs.mp hv with hv|hv
      · simp [height_upper hv]
      · simp [height_lower (by linarith : v≤ -1)]
    · apply (radial_le_plane_dist x (3*w+r*(2-v^2)) (r*height v)).trans (h.trans _)
      unfold finalRadius
      linarith [mul_le_mul_of_nonneg_left (smoothTransition.le_one ((8/w)*x 0-10)) hc]
  · let z := x-plane d (3*w) 0
    have hz : 0≤z 0 := by
      change 0≤x 0-(plane d (3*w) 0) 0
      rw [plane_zero]; linarith
    have addcore : plane d (3*w) 0+core d 0 r v=core d (3*w) r v := by
      simp only [core,plane,zero_add,add_smul,zero_smul,add_zero,add_assoc]
    have dist_eq : dist z (core d 0 r v)=dist x (core d (3*w) r v) := by
      rw [←addcore,dist_eq_norm,dist_eq_norm]
      congr 1
      change x-plane d (3*w) 0-core d 0 r v=_
      abel
    refine Or.inr ⟨z,bend_of_core_distance hr hsmall hz (dist_eq ▸ h),?_⟩
    change plane d (3*w) 0+(x-plane d (3*w) 0)=x
    abel

/-- A thinner metric tube about any part of the core supplies its own
closed ball buffer inside the fixed distal parent, including at the bend. -/
theorem closedBall_subset_distal {r w c a ρ η : ℝ} (hr : 0<r) (hc : 0≤c) (hsmall : w/2-c<r)
    (ha : 0≤a) {x : Hairpin.Ambient d} (hx : a+ρ≤x 0)
    {v : ℝ} (h : dist x (core d (3*w) r v)≤η) (hsize : η+ρ≤w/2-c) :
    closedBall x ρ ⊆ finalTube d r w c ∩ {y | a≤y 0} := by
  intro y hy
  have hd := mem_closedBall.mp hy
  have hax := (abs_le.mp ((coordinate_clearance d y x 0).trans hd)).1
  have hy' : a≤y 0 := by linarith
  exact ⟨finalTube_of_core_distance (v:=v) hr hc hsmall (ha.trans hy')
    (by linarith [dist_triangle y x (core d (3*w) r v)]),hy'⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
