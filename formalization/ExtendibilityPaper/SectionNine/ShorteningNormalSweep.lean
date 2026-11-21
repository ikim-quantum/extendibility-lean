import ExtendibilityPaper.SectionNine.ShorteningNormalFrame
import ExtendibilityPaper.SectionNine.RetractionTube

/-! Identify the two arms and the translated bend with a single physical
normal sweep. This is the exact physical forward profile required by the
shortening circuit, including the two junction faces. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Hairpin Set Metric Real
open scoped RealInnerProductSpace
variable {d : ℕ}

def sweepRadius (r w p c L v : ℝ) := arm w p c L (L+r*(2-v^2))

def normalSweep (d : ℕ) (r w p c L : ℝ) : Set (Hairpin.Ambient d) :=
  {x | ∃ v n, ‖n‖ ≤ sweepRadius r w p c L v ∧
    ⟪n,deriv (core d 0 1) v⟫=0 ∧ x=core d L r v+n}

private theorem same_normal (d : ℕ) (L : ℝ) {r : ℝ} (hr : 0 < r) (v : ℝ) (n : Hairpin.Ambient d) :
    ⟪n,deriv (core d L r) v⟫=0 ↔ ⟪n,deriv (core d 0 1) v⟫=0 := by
  have he : core d L r = fun t => plane d L 0 + r • core d 0 1 t := funext (core_rescale d L r)
  have hd := (((core_smooth d 0 1).differentiable (by simp) v).hasDerivAt.const_smul r).const_add (plane d L 0)
  have hder : deriv (core d L r) v = r • deriv (core d 0 1) v := by
    rw [he]
    exact hd.deriv
  rw [hder,real_inner_smul_right]
  simp [hr.ne']

private theorem axial_normal {v : ℝ} (hv : 1 < |v|) (n : Hairpin.Ambient d) :
    ⟪n,deriv (core d 0 1) v⟫=0 ↔ n 0=0 := by
  have hn : v ≠ 0 := by rintro rfl; norm_num at hv
  rw [straight_tangent d hv,real_inner_smul_right,EuclideanSpace.inner_single_right]
  simp [hn]

private theorem bend_radius {r w p c L v : ℝ} (hr : 0 ≤ r) (hw : 0 < w) (hp : 8 ≤ p)
    (hL : 3*w ≤ L) (hv : v^2 ≤ 2) : sweepRadius r w p c L v = w/2-c :=
  radius_at_joint hw hp hL (by nlinarith [mul_nonneg hr (sub_nonneg.mpr hv : 0 ≤ 2-v^2)])

private theorem bend_at_physical_center (d : ℕ) (L r v : ℝ) (n : Hairpin.Ambient d) :
    shift d L (core d 0 r v+n) = core d L r v+n := by
  simp [shift,core,plane,add_smul,add_assoc]

theorem normalSweep_iff_tube {r w p c L : ℝ} (hw : 0 < w) (hr : w ≤ r)
    (hc : 0 ≤ c) (hp : 8 ≤ p) (hL : 3*w ≤ L) (x : Hairpin.Ambient d) (hx : 0 ≤ x 0) :
    x ∈ normalSweep d r w p c L ↔ x ∈ tube d r w p c L := by
  have hr' := hw.trans_le hr
  constructor
  · rintro ⟨v,n,hn,hper,hx'⟩
    by_cases hv : v^2 ≤ 2
    · right
      have ht : v ∈ Icc (-√2) (√2) := by
        have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
        exact ⟨by nlinarith [Real.sqrt_nonneg (2:ℝ)],by nlinarith [Real.sqrt_nonneg (2:ℝ)]⟩
      have hw' := bend_radius (c:=c) hr'.le hw hp hL hv
      rw [hw'] at hn
      refine ⟨core d 0 r v+n,⟨⟨⟨(v,n),ht,hn,(same_normal d 0 hr' v n).mpr hper⟩,trivial,rfl⟩,?_⟩,
        (bend_at_physical_center _ _ _ _ _).trans hx'.symm⟩
      by_cases vsmall : |v| ≤ 1
      · change 0 ≤ (core d 0 r v+n) 0
        have hbound := bend_ball_clearance d 0 hr'.le vsmall (z:=core d 0 r v+n)
          (w:=w/2-c) (by simpa [dist_eq_norm] using hn)
        linarith
      · have hzero := (axial_normal (lt_of_not_ge vsmall) n).mp hper
        change 0 ≤ core d 0 r v 0+n 0
        simp only [core,plane_zero,zero_add,hzero,add_zero]
        exact mul_nonneg hr'.le (sub_nonneg.mpr hv)
    · left
      have ht : 1 < |v| := by by_contra! h; obtain ⟨hl,hh⟩ := abs_le.mp h; nlinarith [mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0≤1+v)]
      have hz := (axial_normal ht n).mp hper
      have hax : x 0 = L+r*(2-v^2) := by simp [hx',core,hz]
      have hlen : x 0 ≤ L := by rw [hax]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hr'.le (by linarith : 2-v^2≤0)]
      have hside : r*height v ∈ ({r,-r} : Set ℝ) := by
        rcases lt_or_ge v 0 with h|h
        · rw [height_lower (by rw [abs_of_neg h] at ht; linarith)]
          simp
        · rw [height_upper (by rw [abs_of_nonneg h] at ht; linarith)]
          simp
      refine ⟨⟨hx,hlen⟩,_,hside,?_⟩
      rw [hax,hx']
      simpa [core,sweepRadius] using hn
  · rintro (⟨hax,y,hy,hn⟩|⟨z,⟨⟨⟨⟨v,n⟩,hv,hn,hper⟩,_,rfl⟩,_⟩,rfl⟩)
    · obtain ⟨u,hu,hp₁,hp₂⟩ := both_arms d L hr' (hax.2.trans (by linarith))
      have hvax := congrArg (fun z : Hairpin.Ambient d => z 0) hp₁
      simp only [core,plane_zero] at hvax
      have hu' : 1 < u := by
        by_contra! hb
        have hu1 : u=1 := le_antisymm hb hu
        subst u
        nlinarith [hax.2]
      have ex : ∃ v : ℝ, 1 < |v| ∧ core d L r v=plane d (x 0) y := by
        rcases hy with h|h
        · exact ⟨u,by rwa [abs_of_pos (by linarith)],h ▸ hp₁⟩
        · have hy' : y = -r := h
          exact ⟨-u,by simpa [abs_of_pos (by linarith : 0<u)] using hu',hy' ▸ hp₂⟩
      obtain ⟨v,hv,he⟩ := ex
      have hcoord := congrArg (fun z : Hairpin.Ambient d => z 0) he
      simp only [core,plane_zero] at hcoord
      refine ⟨v,x-plane d (x 0) y,?_,(axial_normal hv _).mpr (by simp),?_⟩
      · simpa [sweepRadius,hcoord] using hn
      · rw [he]; abel
    · have hv' : v^2 ≤ 2 := by
        have hc := sq_le_sq' hv.1 hv.2
        simpa using hc
      exact ⟨v,n,(bend_radius hr'.le hw hp hL hv').symm ▸ hn,(same_normal d 0 hr' v n).mp hper,
        bend_at_physical_center _ _ _ _ _⟩

end ExtendibilityPaper.SectionNine.Retraction
