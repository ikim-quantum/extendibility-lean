import ExtendibilityPaper.SectionNine.BridgeFrameStraightening

/-! Insert an arbitrarily long transverse lead inside an affine material
collar. The axial coordinate is unchanged, so even an arbitrarily large
displacement preserves immersion. The sign of one transverse vector makes
the distance between the two round cap centers nondecreasing. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeFrame

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translate the near attachment and leave the far chart stationary. -/
def lead (g : ℝ × V → E) (w : E) (a b t : ℝ) (x : ℝ × V) :=
  g x + (weight a b x.1 * t) • w

theorem smooth_lead {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (w : E) (a b : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (lead g w a b)) := by
  unfold Function.uncurry lead weight
  fun_prop

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem lead_zero (g : ℝ × V → E) (w : E) (a b : ℝ) (x : ℝ × V) : lead g w a b 0 x=g x := by
  simp [lead]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem lead_near (g : ℝ × V → E) (w : E) {a b : ℝ} (hab : a<b) (t : ℝ) (x : ℝ × V)
    (hx : x.1≤a) : lead g w a b t x=g x + t • w := by
  simp [lead,weight_inner hab hx]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem lead_far (g : ℝ × V → E) (w : E) {a b : ℝ} (hab : a<b) (t : ℝ) (x : ℝ × V)
    (hx : b≤x.1) : lead g w a b t x=g x := by simp [lead,weight_outer hab hx]

private def shear (v : V) (a b t : ℝ) (x : ℝ × V) : ℝ × V :=
  (x.1,x.2+(weight a b x.1*t) • v)

private theorem smooth_shear (v : V) (a b t : ℝ) : ContDiff ℝ ∞ (shear v a b t) := by
  unfold shear weight
  fun_prop

private theorem shear_regular (v : V) (a b t : ℝ) (x : ℝ × V) :
    Function.Injective (fderiv ℝ (shear v a b t) x) := by
  have hs := ((smooth_shear (-v) a b t).differentiable (by simp) (shear v a b t x)).hasFDerivAt.comp x
    ((smooth_shear v a b t).differentiable (by simp) x).hasFDerivAt
  have hid : (shear (-v) a b t ∘ shear v a b t)=id := by
    funext z
    simp [shear]
  rw [hid] at hs
  have he := hs.unique (hasFDerivAt_id (𝕜 := ℝ) x)
  intro u z hz
  simpa only [ContinuousLinearMap.id_apply] using
    (show (ContinuousLinearMap.id ℝ (ℝ × V)) u = (ContinuousLinearMap.id ℝ (ℝ × V)) z by
      rw [←he]
      exact congrArg (fderiv ℝ (shear (-v) a b t) (shear v a b t x)) hz)

/-- The only straight chart required is the band on which the cutoff varies.
Outside it the modification is locally a translation or the identity. -/
theorem lead_regular {g : ℝ × V → E} (hg : ContDiff ℝ ∞ g) {a b : ℝ} (hab : a<b)
    (p : E) (B : ℝ × V →L[ℝ] E) (hB : Function.Injective B) (v : V) (t : ℝ) (x : ℝ × V)
    (hreg : Function.Injective (fderiv ℝ g x))
    (hchart : x.1∈Icc a b → g =ᶠ[𝓝 x] fun z => p+B z) :
    Function.Injective (fderiv ℝ (lead g (B (0,v)) a b t) x) := by
  by_cases hlo : x.1<a
  · have he : lead g (B (0,v)) a b t =ᶠ[𝓝 x] fun z => g z + t • B (0,v) := by
      filter_upwards [continuous_fst.continuousAt (gt_mem_nhds hlo)] with z hz
      exact lead_near g _ hab _ _ hz.le
    rw [he.fderiv_eq,((hg.differentiable (by simp) x).hasFDerivAt.add_const _).fderiv]
    exact hreg
  by_cases hhi : b<x.1
  · have he : lead g (B (0,v)) a b t =ᶠ[𝓝 x] g := by
      filter_upwards [continuous_fst.continuousAt (lt_mem_nhds hhi)] with z hz
      exact lead_far g _ hab _ _ hz.le
    rwa [he.fderiv_eq]
  have he : lead g (B (0,v)) a b t =ᶠ[𝓝 x] fun z => p+B (shear v a b t z) := by
    filter_upwards [hchart ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩] with z hz
    have hs : shear v a b t z = z + (weight a b z.1*t) • ((0:ℝ),v) := by
      ext <;> simp [shear]
    simp only [lead,hz,hs,map_add,map_smul,add_assoc]
  have hd := (B.hasFDerivAt.comp x ((smooth_shear v a b t).differentiable (by simp) x).hasFDerivAt).const_add p
  change HasFDerivAt (fun z => p+B (shear v a b t z)) _ x at hd
  rw [he.fderiv_eq,hd.fderiv]
  exact hB.comp (shear_regular v a b t x)

section Separation
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A transverse displacement in one of the two signs moves the translated
round end ball away from the stationary one, from the initial time onwards. -/
theorem translation_distance (q c w : F) (hw : 0≤⟪q-c,w⟫) (t : ℝ) (ht : 0≤t) :
    dist q c≤dist (q+t • w) c := by
  rw [dist_eq_norm,dist_eq_norm,show q+t • w-c=(q-c)+t • w by abel]
  have hh := norm_add_sq_real (q-c) (t • w)
  rw [real_inner_smul_right] at hh
  nlinarith [mul_nonneg ht hw,sq_nonneg ‖t • w‖,norm_nonneg (q-c),norm_nonneg ((q-c)+t • w)]

/-- The same signed transverse direction supplies any prescribed distance
from a second base point, while keeping the original pair clearance. -/
theorem exists_transverse_lead [Nontrivial V] (B : ℝ × V →L[ℝ] F) (hB : Function.Injective B)
    (q c p : F) (K : ℝ) :
    ∃ v : V, ∃ T : ℝ, 0≤T ∧ (∀ t : ℝ, 0≤t → dist q c ≤ dist (q+t • B (0,v)) c) ∧
      K≤dist (q+T • B (0,v)) p := by
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  let v := if 0≤⟪q-c,B (0,u)⟫ then u else -u
  have hv : v≠0 := by dsimp [v]; split_ifs <;> simp_all
  have hnonneg : 0≤⟪q-c,B (0,v)⟫ := by
    dsimp [v]
    split_ifs with h
    · exact h
    · rw [show ((0:ℝ),-u)=-((0:ℝ),u) by simp,map_neg,inner_neg_right]
      linarith
  let w := B (0,v)
  have hw : 0<‖w‖ := norm_pos_iff.mpr (by
    intro h
    have he := hB (h.trans (map_zero B).symm)
    exact hv (congrArg Prod.snd he))
  let T := (max K 0+dist q p)/‖w‖
  have hT : 0≤T := div_nonneg (add_nonneg (le_max_right _ _) dist_nonneg) hw.le
  refine ⟨v,T,hT,fun t ht => translation_distance q c w hnonneg t ht,?_⟩
  have h := dist_triangle (q+T • w) p q
  have he : dist (q+T • w) q=max K 0+dist q p := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hT]
    exact div_mul_cancel₀ _ hw.ne'
  rw [he,dist_comm p q] at h
  exact (le_max_left K 0).trans (by linarith)

end Separation
end ExtendibilityPaper.SectionNine.BridgeFrame
