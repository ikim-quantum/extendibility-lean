import ExtendibilityPaper.SectionNine.HairpinSeedGeometryHost
import ExtendibilityPaper.Geometry.ImmersedSimilarity
import ExtendibilityPaper.Geometry.TameFamilyAmplification

/-! Two copies of the immersed shell in the actual width and separation
coordinates. The initial and terminal protected/arm subsystems are material
subregions of those same two copies. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Metric Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Hairpin TameParameterSpace
variable {d : ℕ} {W len : ℝ}

def extension (W len t : ℝ) := lengthAt W (len+15*W) t

theorem extension_pos (hW : 0<W) (hl : 0≤len) (t : ℝ) : 0≤extension W len t := by
  unfold extension lengthAt
  exact mul_nonneg (Real.smoothTransition.nonneg t) (by positivity)

def placement (d : ℕ) (W r : ℝ) (i : Bool) (x : Hairpin.Ambient d) :=
  plane d (-16*W) (ordinate r i) + W • x

def physicalHost (d : ℕ) (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ) :=
  (host d (extension_pos hW hl t)).similarity (plane d (-16*W) (ordinate r i)) W hW (LinearIsometryEquiv.refl ℝ _)

def physicalRing (d : ℕ) (W r : ℝ) (hW : 0<W) (i : Bool) :=
  (ring d).similarity (plane d (-16*W) (ordinate r i)) W hW (LinearIsometryEquiv.refl ℝ _)

def physicalArm (d : ℕ) (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ) :=
  (finger d (extension_pos hW hl t)).similarity (plane d (-16*W) (ordinate r i)) W hW (LinearIsometryEquiv.refl ℝ _)

theorem physical_ring_occurrence (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ)
    (x : RoundAnnulus.Source (d+2)) :
    (physicalHost d r hW hl i t).map (ringOccurrence d x)=(physicalRing d W r hW i).map x :=
  congrArg (placement d W r i) (host_ring (extension_pos hW hl t) x)

theorem physical_arm_occurrence (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (t : ℝ)
    (x : RoundBall.Source (d+2)) :
    (physicalHost d r hW hl i t).map (armOccurrence d x)=(physicalArm d r hW hl i t).map x :=
  congrArg (placement d W r i) (host_arm (extension_pos hW hl t) x)

theorem smooth_physical_host (d : ℕ) (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundAnnulus.Source (d+2) => (physicalHost d r hW hl i z.1).map z.2) := by
  have h := smooth_host (d:=d) (Real.smoothTransition.contDiff.mul contDiff_const) (extension_pos hW hl)
  exact (ambientSimilarity _ W hW (LinearIsometryEquiv.refl ℝ _)).contMDiff.comp h

theorem smooth_physical_arm (d : ℕ) (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) :
    ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ (d+2))) (𝓡 (d+2)) ∞
      (fun z : ℝ×RoundBall.Source (d+2) => (physicalArm d r hW hl i z.1).map z.2) := by
  have h := smooth_finger (d:=d) (Real.smoothTransition.contDiff.mul contDiff_const) (extension_pos hW hl)
  exact (ambientSimilarity _ W hW (LinearIsometryEquiv.refl ℝ _)).contMDiff.comp h

private theorem abs_second {x : Hairpin.Ambient d} (h : dist x (shellCenter d)≤9) : |x 1|≤9 := by
  have hh := PiLp.norm_apply_le (x-shellCenter d) 1
  rw [dist_eq_norm] at h
  exact (by simpa [shellCenter,Real.norm_eq_abs] using hh : |x 1|≤‖x-shellCenter d‖).trans h

private theorem band (W r : ℝ) (i : Bool) (hW : 0≤W) (x : Hairpin.Ambient d) (k : ℝ) (h : |x 1|≤k) :
    |placement d W r i x 1-ordinate r i|≤W*k := by
  simpa [placement,abs_of_nonneg hW] using mul_le_mul_of_nonneg_left h hW

private theorem apart {x y : Hairpin.Ambient d} {r k : ℝ}
    (hx : |x 1-r|≤k) (hy : |y 1- -r|≤k) : 2*r-2*k≤dist x y := by
  have hd : x 1-y 1≤dist x y := by
    rw [dist_eq_norm]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) 1)
  linarith [(abs_le.mp hx).1,(abs_le.mp hy).2]

theorem ring_gap (r : ℝ) (hW : 0<W) (x y : RoundAnnulus.Source (d+2)) :
    2*r-18*W≤dist ((physicalRing d W r hW false).map x) ((physicalRing d W r hW true).map y) := by
  have hh := apart (band W r false hW.le _ 9 (abs_second (ring_bound x).2))
    (band W r true hW.le _ 9 (abs_second (ring_bound y).2))
  change 2*r-2*(W*9)≤dist ((physicalRing d W r hW false).map x) ((physicalRing d W r hW true).map y) at hh
  linarith

private theorem physical_zero (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) (x : RoundAnnulus.Source (d+2)) :
    (physicalHost d r hW hl i 0).map x=placement d W r i ((initialShell d).map x) := by
  change placement d W r i ((host d (extension_pos hW hl 0)).map x)=_
  have he : extension W len 0=0 := by simp [extension,lengthAt]
  simpa only [he] using congrArg (placement d W r i) (host_zero x)

theorem initial_gap (r : ℝ) (hW : 0<W) (hl : 0≤len) (x y : RoundAnnulus.Source (d+2)) :
    2*r-18*W≤dist ((physicalHost d r hW hl false 0).map x) ((physicalHost d r hW hl true 0).map y) := by
  rw [physical_zero,physical_zero]
  have hh := apart (band W r false hW.le _ 9 (abs_second (base_mem x).2))
    (band W r true hW.le _ 9 (abs_second (base_mem y).2))
  change 2*r-2*(W*9)≤_ at hh
  linarith

theorem physical_initial_injective (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool) :
    Function.Injective (physicalHost d r hW hl i 0).map := by
  intro x y h
  rw [physical_zero,physical_zero] at h
  have he : (initialShell d).map x=(initialShell d).map y :=
    (smul_right_injective _ hW.ne') (add_left_cancel h)
  exact RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 5 (by norm_num) (by norm_num) he

theorem physical_ring_injective (r : ℝ) (hW : 0<W) (i : Bool) :
    Function.Injective (physicalRing d W r hW i).map := by
  intro x y h
  have he : (ring d).map x=(ring d).map y :=
    (smul_right_injective _ hW.ne') (add_left_cancel h)
  exact RoundAnnulus.physicalMap_injective (d+2) (shellCenter d) 9 (5/2) (by norm_num) (by norm_num) he

theorem physical_arm_gap (r : ℝ) (hW : 0<W) (hl : 0≤len) (t : ℝ) (x y : RoundBall.Source (d+2)) :
    2*r-W≤dist ((physicalArm d r hW hl false t).map x) ((physicalArm d r hW hl true t).map y) := by
  have hb (i : Bool) (x : RoundBall.Source (d+2)) := band W r i hW.le _ (1/2)
    ((second_transverse_le d _).trans (finger_bounds (extension_pos hW hl t) (mem_range_self x)).2.2)
  have hh := apart (hb false x) (hb true y)
  change 2*r-2*(W*(1/2))≤dist ((physicalArm d r hW hl false t).map x) ((physicalArm d r hW hl true t).map y) at hh
  linarith

theorem ring_behind (r : ℝ) (hW : 0<W) (i : Bool) (x : RoundAnnulus.Source (d+2)) :
    (physicalRing d W r hW i).map x 0≤ -W := by
  let z := (ring d).map x
  have hb : dist z (shellCenter d)≤9 := (ring_bound x).2
  have hc := PiLp.norm_apply_le (z-shellCenter d) 0
  have hc' : z 0-6≤9 := (le_abs_self _).trans ((by simpa [shellCenter,Real.norm_eq_abs] using hc : |z 0-6|≤‖z-shellCenter d‖).trans hb)
  change (plane d (-16*W) (ordinate r i)+W • z) 0≤ -W
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,plane_zero]
  nlinarith [mul_le_mul_of_nonneg_left hc' hW.le]

/-- Every point in the physical straight arm up to one width beyond the
terminal cut is covered by the true moving arm occurrence. -/
theorem physical_terminal_contains (r : ℝ) (hW : 0<W) (hl : 0≤len) (i : Bool)
    (x : Hairpin.Ambient d) (hx₀ : 0≤x 0) (hxl : x 0≤len+W)
    (hrad : ‖x-plane d (x 0) (ordinate r i)‖≤W/2) :
    x∈(physicalArm d r hW hl i 1).image := by
  let x' := x+plane d (15*W) 0
  have hx' : x' 0=x 0+15*W := by simp [x']
  have hrad' : ‖x'-plane d (x' 0) (ordinate r i)‖≤W/2 := by
    rw [hx']
    change ‖x+plane d (15*W) 0-plane d (x 0+15*W) (ordinate r i)‖≤W/2
    simpa [plane,add_smul,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hrad
  have h := terminal_contains d (len:=len+15*W) r hW (by positivity) i x'
    (by rw [hx']; linarith) (by rw [hx']; linarith) hrad'
  obtain ⟨y,hy⟩ := h
  refine ⟨y,?_⟩
  change plane d (-W) (ordinate r i)+W • (finger d _).map y = x+plane d (15*W) 0 at hy
  change plane d (-16*W) (ordinate r i)+W • (finger d _).map y=x
  have hcc : plane d (-16*W) (ordinate r i)=plane d (-W) (ordinate r i)-plane d (15*W) 0 := by
    simp [plane,show -16*W= -W-15*W by ring,sub_smul]; abel
  rw [hcc,sub_add_eq_add_sub,hy,add_sub_cancel_right]

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
