import ExtendibilityPaper.SectionNine.BridgeFrameRotation
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! Remove any prescribed smooth transverse frame mismatch on a material tube.
During the first half of the deformation the loop parameter acquires constant
end collars. During the second half its terminal frame retraces the loop while
the initial collar stays fixed. -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def flatten (t : ℝ) := Real.smoothTransition (2*t)
def endTime (t : ℝ) := 1-Real.smoothTransition (2*t-1)
private def axial (s : ℝ) := Real.smoothTransition (3*s-1)

/-- Smooth contraction of the frame parameter, from the identity in the
axial variable to the constant zero. -/
def frameParameter (t s : ℝ) := endTime t * ((1-flatten t)*s + flatten t*axial s)

@[simp] theorem frameParameter_zero (s : ℝ) : frameParameter 0 s=s := by
  norm_num [frameParameter,endTime,flatten,Real.smoothTransition.zero_of_nonpos]

@[simp] theorem frameParameter_one (s : ℝ) : frameParameter 1 s=0 := by
  norm_num [frameParameter,endTime]

theorem smooth_parameter : ContDiff ℝ ∞ (Function.uncurry frameParameter) := by
  unfold Function.uncurry frameParameter endTime flatten axial
  fun_prop

variable (Q : ℝ → V ≃ₗᵢ[ℝ] V)

def cylinderMap (t : ℝ) (x : ℝ × V) : ℝ × V := (x.1,Q (frameParameter t x.1) x.2)

theorem smooth_cylinderMap (hQ : ContDiff ℝ ∞ (fun u => (Q u : V →L[ℝ] V))) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => cylinderMap Q z.1 z.2) := by
  have ha : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => frameParameter z.1 z.2.1) :=
    smooth_parameter.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (contDiff_fst.comp contDiff_snd).prodMk
    ((hQ.comp ha).clm_apply (contDiff_snd.comp contDiff_snd))

/-- Every time slice is a diffeomorphism of the full material coordinate
space and preserves each transverse disk of each radius. -/
def cylinderDiffeomorph [CompleteSpace V] (hQ : ContDiff ℝ ∞ (fun u => (Q u : V →L[ℝ] V))) (t : ℝ) :
    (ℝ × V) ≃ₘ[ℝ] (ℝ × V) where
  toFun := cylinderMap Q t
  invFun := cylinderMap (fun u => (Q u).symm) t
  left_inv x := by simp [cylinderMap]
  right_inv x := by simp [cylinderMap]
  contMDiff_toFun := ((smooth_cylinderMap Q hQ).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((smooth_cylinderMap _ (contDiff_inverseFrame Q hQ)).comp
    (contDiff_const.prodMk contDiff_id)).contMDiff

@[simp] theorem cylinderMap_start (s : ℝ) (y : V) : cylinderMap Q 0 (s,y)=(s,Q s y) := by
  simp [cylinderMap]

theorem cylinderMap_end (hQ₀ : Q 0=LinearIsometryEquiv.refl ℝ V) (x : ℝ × V) :
    cylinderMap Q 1 x=x := by simp [cylinderMap,hQ₀]

theorem frameParameter_left {X : Type*} (A : ℝ → X) (hleft : ∀ u≤1/3, A u=A 0)
    (t s : ℝ) (hs : 0≤s) (hs' : s≤1/3) : A (frameParameter t s)=A 0 := by
  have ha : axial s=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hf : 0≤1-flatten t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hf' : 1-flatten t≤1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hu : endTime t≤1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have h : frameParameter t s≤1/3 := by
    rw [frameParameter,ha,mul_zero,add_zero]
    calc
      _ ≤ 1*((1-flatten t)*s) := mul_le_mul_of_nonneg_right hu (mul_nonneg hf hs)
      _ ≤ s := by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hf' hs)
      _ ≤ _ := hs'
  exact hleft _ h

theorem frameParameter_right {X : Type*} (A : ℝ → X) (hright : ∀ u, 2/3≤u → A u=A 1)
    (t s : ℝ) (hs : 2/3≤s) : A (frameParameter t s)=A (endTime t) := by
  have ha : axial s=1 := Real.smoothTransition.one_of_one_le (by linarith)
  by_cases ht : t≤1/2
  · have hu : endTime t=1 := by
      rw [endTime,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
    have hf : 0≤1-flatten t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    have h : 2/3≤frameParameter t s := by
      rw [frameParameter,hu,ha,one_mul,mul_one]
      nlinarith [mul_nonneg hf (sub_nonneg.mpr hs),Real.smoothTransition.nonneg (2*t),
        show 0≤flatten t from Real.smoothTransition.nonneg _]
    rw [hright _ h,hu]
  · have hf : flatten t=1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [frameParameter,hf,ha]

theorem cylinderMap_left (hleft : ∀ u≤1/3, Q u=LinearIsometryEquiv.refl ℝ V)
    (t s : ℝ) (hs : 0≤s) (hs' : s≤1/3) (y : V) : cylinderMap Q t (s,y)=(s,y) := by
  have h₀ := hleft 0 (by norm_num)
  simp [cylinderMap,frameParameter_left Q (fun u hu => (hleft u hu).trans h₀.symm) t s hs hs',h₀]

theorem cylinderMap_right (hright : ∀ u, 2/3≤u → Q u=Q 1)
    (t s : ℝ) (hs : 2/3≤s) (y : V) : cylinderMap Q t (s,y)=(s,Q (endTime t) y) := by
  simp [cylinderMap,frameParameter_right Q hright t s hs]

theorem frameParameter_mem (t : ℝ) {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    frameParameter t s∈Icc (0:ℝ) 1 := by
  have hf : 0≤flatten t := Real.smoothTransition.nonneg _
  have hf' : flatten t≤1 := Real.smoothTransition.le_one _
  have ha : 0≤axial s := Real.smoothTransition.nonneg _
  have ha' : axial s≤1 := Real.smoothTransition.le_one _
  have hu : 0≤endTime t := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hu' : endTime t≤1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have h := mul_nonneg (sub_nonneg.mpr hf') hs.1
  have hsum : (1-flatten t)*s+flatten t*axial s≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr hs.2),
      mul_nonneg hf (sub_nonneg.mpr ha')]
  exact ⟨mul_nonneg hu (add_nonneg h (mul_nonneg hf ha)),
    (mul_le_mul_of_nonneg_left hsum hu).trans (by simpa using hu')⟩

/-- On an arbitrarily short initial collar the frame argument only
moves towards zero. -/
theorem frameParameter_left_interval {a s : ℝ} (ha : a≤1/3) (hs : s∈Icc (0:ℝ) a)
    (t : ℝ) : frameParameter t s∈Icc (0:ℝ) a := by
  have h := (frameParameter_mem t ⟨hs.1,by linarith [hs.2]⟩).1
  refine ⟨h,?_⟩
  have hax : axial s=0 := Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])
  rw [frameParameter,hax,mul_zero,add_zero]
  exact ((mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _)) hs.1)
    (show endTime t≤1 from sub_le_self _ (Real.smoothTransition.nonneg _))).trans
    (mul_le_of_le_one_left hs.1 (sub_le_self _ (Real.smoothTransition.nonneg _)))).trans hs.2

/-- On an arbitrarily short terminal collar the first half of the clock
stays in that collar and the second half carries it as one complete frame. -/
theorem frameParameter_right_interval {X : Type*} (A : ℝ → X) {b s : ℝ} (hb : 2/3≤b)
    (hs : s∈Icc b 1) (h : ∀ u∈Icc b 1, A u=A 1) (t : ℝ) :
    A (frameParameter t s)=A (endTime t) := by
  have hax : axial s=1 := Real.smoothTransition.one_of_one_le (by linarith [hs.1])
  by_cases ht : t≤1/2
  · have he : endTime t=1 := by
      rw [endTime,Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
    rw [he]
    apply h
    refine ⟨?_,(frameParameter_mem t ⟨by linarith [hs.1],hs.2⟩).2⟩
    rw [frameParameter,he,hax,one_mul,mul_one]
    nlinarith [hs.1,mul_nonneg (sub_nonneg.mpr hs.2)
      (show 0≤flatten t from Real.smoothTransition.nonneg _)]
  · have hf : flatten t=1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [frameParameter,hf,hax]

/-- A physical collar shared by a tube and a rotationally parametrized
annulus remains a literally shared collar during cancellation. The original
agreement is needed only on the specified disk radius. -/
theorem right_collar_agreement {g ann : ℝ × V → F} {r : ℝ}
    (hag : ∀ s∈Icc (2/3:ℝ) 1, ∀ y : V, ‖y‖≤r → g (s,y)=ann (s,y))
    (hright : ∀ u, 2/3≤u → Q u=Q 1) (t s : ℝ) (hs : s∈Icc (2/3:ℝ) 1)
    (y : V) (hy : ‖y‖≤r) :
    g (cylinderMap Q t (s,y)) = ann (s,Q (endTime t) y) := by
  rw [cylinderMap_right Q hright t s hs.1]
  exact hag s hs _ (by simpa only [LinearIsometryEquiv.norm_map] using hy)

/-- Rigid rotation about the axis preserves every axially symmetric
material ball and annulus, including the outer ball defining clearance. -/
theorem axial_rotation_image (t : ℝ) (S : Set (ℝ × ℝ)) :
    (fun x : ℝ × V => (x.1,Q (endTime t) x.2)) '' {x | (x.1,‖x.2‖)∈S} =
      {x : ℝ × V | (x.1,‖x.2‖)∈S} := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [Set.mem_ofPred_eq,LinearIsometryEquiv.norm_map] using hy
  · intro hx
    refine ⟨(x.1,(Q (endTime t)).symm x.2),?_,?_⟩
    · simpa only [Set.mem_ofPred_eq,LinearIsometryEquiv.norm_map] using hx
    · simp

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Remove the transverse mismatch of any immersed tube in its actual
coordinates. Every intermediate derivative stays injective on the original
radius, including both end disks. -/
theorem regular_cylinder [CompleteSpace V] [FiniteDimensional ℝ V] {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g)
    (hQ : ContDiff ℝ ∞ (fun u => (Q u : V →L[ℝ] V))) {r : ℝ}
    (hreg : ∀ s∈Icc (0:ℝ) 1, ∀ z : V, ‖z‖≤r → Function.Injective (fderiv ℝ g (s,z)))
    (t s : ℝ) (hs : s∈Icc (0:ℝ) 1) (y : V) (hy : ‖y‖≤r) :
    Function.Injective (fderiv ℝ (g ∘ cylinderMap Q t) (s,y)) := by
  let e := cylinderDiffeomorph Q hQ t
  change Function.Injective (fderiv ℝ (g ∘ e) (s,y))
  rw [fderiv_comp _ (hg.differentiable (by simp) _) (e.contDiff.differentiable (by simp) _)]
  exact (hreg s hs _ (by simpa only [LinearIsometryEquiv.norm_map] using hy :
    ‖Q (frameParameter t s) y‖ ≤ r)).comp
    (Geometry.SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective e _).1

end ExtendibilityPaper.SectionNine.BridgeFrame
