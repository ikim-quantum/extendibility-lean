import ExtendibilityPaper.SectionNine.FilledDiskMaterial

/-! Slide a material product annulus to a concentric shell while holding its
round outer face pointwise fixed. Adjoin radial copies of the outer face,
slide the unit parameter window, and rescale about the common center. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry Set Metric Topology
open scoped unitInterval
variable {d : ℕ} {S : Type*} [TopologicalSpace S] [CompactSpace S]

def radial (c : Ambient d) (k : ℝ) (x : Ambient d) := c + k • (x-c)

@[simp] theorem radial_one (c x : Ambient d) : radial c 1 x = x := by simp [radial]
theorem radial_dist (c x : Ambient d) {k : ℝ} (hk : 0 ≤ k) :
    dist (radial c k x) c = k * dist x c := by
  simp only [radial,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hk]

theorem radial_comp (c x : Ambient d) (k l : ℝ) :
    radial c k (radial c l x) = radial c (k*l) x := by simp [radial,smul_smul]
theorem radial_injective (c : Ambient d) {k : ℝ} (hk : k ≠ 0) : Function.Injective (radial c k) := by
  intro x y h
  have e := congrArg (radial c k⁻¹) h
  simpa [radial_comp,hk] using e

def shellParameter (s : ℝ) : I := projIcc 0 1 (by norm_num) s

private theorem cap_of_mem (s : I) : shellParameter s = s := by
  exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem (show (0:ℝ) ≤ 1 by norm_num) s.property))

private theorem cap_of_ge {s : ℝ} (hs : 1 ≤ s) : shellParameter s = 1 := by
  apply Subtype.ext
  simp [shellParameter,projIcc,hs]

def extendedShell (a : I × S → Ambient d) (c : Ambient d) (s : ℝ) (x : S) :=
  radial c (max 1 s) (a (shellParameter s,x))

omit [CompactSpace S] in
private theorem extended_low (a : I × S → Ambient d) (c : Ambient d) (s : I) (x : S) :
    extendedShell a c s x = a (s,x) := by rw [extendedShell,max_eq_left s.2.2,cap_of_mem,radial_one]

omit [CompactSpace S] in
private theorem extended_high (a : I × S → Ambient d) (c : Ambient d) {s : ℝ} (hs : 1 ≤ s) (x : S) :
    extendedShell a c s x = radial c s (a (1,x)) := by rw [extendedShell,max_eq_right hs,cap_of_ge hs]

def slide (a : I × S → Ambient d) (c : Ambient d) (t : I) (p : I × S) :=
  radial c (1+(t:ℝ))⁻¹ (extendedShell a c ((t:ℝ)+p.1) p.2)

omit [CompactSpace S] in
theorem continuous_slide (a : I × S → Ambient d) (c : Ambient d) (ha : Continuous a) :
    Continuous (fun z : I × (I × S) => slide a c z.1 z.2) := by
  have ht : ∀ t : I, 1+(t:ℝ) ≠ 0 := fun t => (by linarith [t.2.1] : 0 < 1+(t:ℝ)).ne'
  unfold slide extendedShell radial shellParameter
  fun_prop (disch := intro z; exact ht z.1)

@[simp] theorem slide_zero (a : I × S → Ambient d) (c : Ambient d) (p : I × S) :
    slide a c 0 p = a p := by
  simp [slide,extended_low]

theorem slide_outer (a : I × S → Ambient d) (c : Ambient d) (t : I) (x : S) :
    slide a c t (1,x) = a (1,x) := by
  have h : 0 < 1+(t:ℝ) := by linarith [t.2.1]
  change radial c _ (extendedShell a c ((t:ℝ)+1) x) = _
  rw [extended_high a c (by linarith [t.2.1]),add_comm (t:ℝ) 1,radial_comp,inv_mul_cancel₀ h.ne',radial_one]

theorem slide_end (a : I × S → Ambient d) (c : Ambient d) (s : I) (x : S) :
    slide a c 1 (s,x) = radial c ((1+(s:ℝ))/2) (a (1,x)) := by
  change radial c (1+(1:ℝ))⁻¹ (extendedShell a c (1+(s:ℝ)) x) = _
  rw [extended_high a c (by linarith [s.2.1]),radial_comp]
  congr 1
  ring

private theorem extended_injective (a : I × S → Ambient d) (c : Ambient d) {R : ℝ} (hR : 0<R)
    (hi : Function.Injective a) (bound : ∀ p, dist (a p) c ≤ R) (outer : ∀ x, dist (a (1,x)) c = R)
    {u v : ℝ} (hu : 0≤u) (hv : 0≤v) (x y : S)
    (he : extendedShell a c u x = extendedShell a c v y) : u = v ∧ x = y := by
  have lo (w : ℝ) (hw : w ∈ Icc 0 1) (z : S) :
      extendedShell a c w z = a (⟨w,hw⟩,z) := extended_low a c ⟨w,hw⟩ z
  have far (w : ℝ) (hw : 1<w) (z : S) : R < dist (extendedShell a c w z) c := by
    rw [extended_high a c hw.le,radial_dist _ _ (by linarith),outer]
    nlinarith
  by_cases hu' : u ≤ 1 <;> by_cases hv' : v ≤ 1
  · rw [lo _ ⟨hu,hu'⟩,lo _ ⟨hv,hv'⟩] at he
    have h := hi he
    exact ⟨congrArg (fun p : I × S => p.1.val) h,congrArg Prod.snd h⟩
  · exact False.elim ((not_lt_of_ge (bound (⟨u,hu,hu'⟩,x)))
      ((lo _ ⟨hu,hu'⟩ x) ▸ he.symm ▸ far v (lt_of_not_ge hv') y))
  · have h := far u (lt_of_not_ge hu') x
    rw [he,lo _ ⟨hv,hv'⟩] at h
    exact False.elim ((bound _).not_gt h)
  · rw [extended_high a c (le_of_not_ge hu'),extended_high a c (le_of_not_ge hv')] at he
    have h := congrArg (dist · c) he
    simp only [radial_dist _ _ hu,radial_dist _ _ hv,outer] at h
    have huv : u = v := (mul_left_inj' hR.ne').mp h
    subst v
    exact ⟨rfl,congrArg Prod.snd (hi (radial_injective c (by linarith) he))⟩

theorem slide_embedding (a : I × S → Ambient d) (c : Ambient d) {R : ℝ} (hR : 0<R)
    (ha : Continuous a) (hi : Function.Injective a) (bound : ∀ p, dist (a p) c ≤ R)
    (outer : ∀ x, dist (a (1,x)) c = R) (t : I) : IsClosedEmbedding (slide a c t) := by
  have h := (continuous_slide a c ha).comp (continuous_const.prodMk continuous_id : Continuous (fun x : I × S => (t,x)))
  apply h.isClosedEmbedding
  rintro ⟨u,x⟩ ⟨v,y⟩ he
  have hpos : 0 < 1+(t:ℝ) := by linarith [t.2.1]
  have hh := extended_injective a c hR hi bound outer (add_nonneg t.2.1 u.2.1)
    (add_nonneg t.2.1 v.2.1) x y (radial_injective c (inv_ne_zero hpos.ne') he)
  exact Prod.ext (Subtype.ext (add_left_cancel hh.1)) hh.2

omit [CompactSpace S] in
theorem slide_confined (a : I × S → Ambient d) (c : Ambient d) {R : ℝ}
    (hR : 0 ≤ R) (bound : ∀ p, dist (a p) c ≤ R) (t : I) (p : I × S) :
    slide a c t p ∈ closedBall c R := by
  have ht : 0 < 1+(t:ℝ) := by linarith [t.2.1]
  have hm : 0 ≤ max 1 ((t:ℝ)+p.1) := le_trans zero_le_one (le_max_left _ _)
  have hb : max 1 ((t:ℝ)+p.1) ≤ 1+(t:ℝ) := max_le (by linarith [t.2.1]) (by linarith [p.1.2.2])
  rw [mem_closedBall,slide,extendedShell,radial_dist _ _ (inv_nonneg.mpr ht.le),radial_dist _ _ hm,
    ← div_eq_inv_mul,div_le_iff₀ ht]
  exact (mul_le_mul_of_nonneg_left (bound _) hm).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hb hR)

/-- The physical endpoint consists of every point of the round shell,
including both boundary faces. -/
theorem slide_end_range (a : I × S → Ambient d) (c : Ambient d) {R : ℝ} (hR : 0<R)
    (surj : range (fun x => a (1,x)) = sphere c R) :
    range (slide a c 1) = closedBall c R \ ball c (R/2) := by
  ext y
  constructor
  · rintro ⟨⟨s,x⟩,rfl⟩
    have hx : a (1,x) ∈ sphere c R := surj ▸ mem_range_self x
    have hdist := mem_sphere.mp hx
    rw [slide_end]
    change dist _ c ≤ R ∧ ¬dist _ c < R/2
    rw [radial_dist _ _ (by linarith [s.2.1]),hdist]
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr s.2.2) hR.le]
    · nlinarith [mul_nonneg s.2.1 hR.le]
  · rintro ⟨hfar,hclose⟩
    change dist y c ≤ R at hfar
    change ¬ dist y c < R/2 at hclose
    have hD : 0 < dist y c := by linarith
    let s : I := ⟨2*dist y c/R - 1,by
      constructor
      · apply sub_nonneg.mpr
        apply (le_div_iff₀ hR).mpr
        linarith
      · apply (sub_le_iff_le_add).mpr
        apply (div_le_iff₀ hR).mpr
        linarith⟩
    have hx : radial c (R/dist y c) y ∈ sphere c R := by
      rw [mem_sphere,radial_dist _ _ (by positivity)]
      field_simp
    obtain ⟨x,hx'⟩ := surj ▸ hx
    refine ⟨(s,x),?_⟩
    change a (1,x) = _ at hx'
    rw [slide_end,hx',radial_comp]
    have hs : (1+(s:ℝ))/2*(R/dist y c) = 1 := by
      dsimp [s]; field_simp; ring
    rw [hs,radial_one]

end ExtendibilityPaper.SectionNine.BridgeDisk
