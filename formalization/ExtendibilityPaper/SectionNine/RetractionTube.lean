import ExtendibilityPaper.SectionNine.RetractionCollar
import ExtendibilityPaper.SectionNine.NormalHairpin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The actual finite target tube in Lemma 9.9. Points outside the initial
tube have a shortest segment of length at most τ to its frontier, and every
point of that segment stays strictly beyond the possible removal strips. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.Retraction
open Set Metric Hairpin Real
open scoped Topology ContDiff RealInnerProductSpace

def shift (d : ℕ) (t : ℝ) (x : Hairpin.Ambient d) := plane d t 0 + x

private theorem shift_add (d : ℕ) (s t : ℝ) (x : Hairpin.Ambient d) :
    shift d s (shift d t x) = shift d (s+t) x := by simp [shift,plane,add_smul,add_assoc]

private theorem dist_shift (d : ℕ) (s : ℝ) (x : Hairpin.Ambient d) :
    dist (shift d s x) x = |s| := by simp [shift,plane,dist_eq_norm,norm_smul,Real.norm_eq_abs]

/-- Constant-radius normal disks on the compact central segment of the bend.
The endpoints at ±√2 are the zero-axial-coordinate joints to the straight arms. -/
def bend (d : ℕ) (r w c : ℝ) : Set (Hairpin.Ambient d) :=
  (fun q : normalDisk d 0 r (-√2) (√2) (w/2-c) => core d 0 r q.val.1 + q.val.2) '' univ ∩
    {x | 0 ≤ x 0}

def arms (d : ℕ) (r w p c len : ℝ) : Set (Hairpin.Ambient d) :=
  {x | (x 0 ∈ Icc 0 len) ∧ ∃ y ∈ ({r,-r} : Set ℝ),
    ‖x-plane d (x 0) y‖ ≤ arm w p c len (x 0)}

def tube (d : ℕ) (r w p c len : ℝ) : Set (Hairpin.Ambient d) :=
  arms d r w p c len ∪ shift d len '' bend d r w c

theorem radius_at_joint {w p c len x : ℝ} (hw : 0 < w) (hp : 8 ≤ p)
    (hl : 3*w ≤ len) (hx : len-w/16 ≤ x) :
    arm w p c len x = w/2-c := by
  have hχ : 1 ≤ 8/w*x-10 := by
    rw [show 8/w*x=8*x/w by ring]
    linarith [(le_div_iff₀ hw).mpr (show 11*w ≤ 8*x by linarith)]
  have hstep : 1 ≤ (2*p/w)*(x-stripStart w len)-1/2 := by
    have hq : w/8 ≤ x-stripStart w len := by unfold stripStart; linarith
    have hp' : 0 < p := by linarith
    have hbig : 3/2*w ≤ 2*p*(x-stripStart w len) := by
      nlinarith [mul_nonneg hp'.le (sub_nonneg.mpr hq),mul_nonneg (sub_nonneg.mpr hp) hw.le]
    rw [show 2*p/w*(x-stripStart w len) = (2*p*(x-stripStart w len))/w by ring]
    linarith [(le_div_iff₀ hw).mpr hbig]
  simp only [arm,smoothTransition.one_of_one_le hχ,smoothTransition.one_of_one_le hstep,mul_one]
  ring

/-- Any new point arises from the bend, and translation by the shortening
distance returns it to the old bend. This holds for either sign of the arm. -/
theorem outside_target_translates {d : ℕ} {r w p c len : ℝ} (hw : 0 < w) (hp : 0 < p)
    (hc : 0 ≤ c) {x : Hairpin.Ambient d} (hx : x ∈ tube d r w p c (len-w/p))
    (ho : x ∉ tube d r w p c len) :
    len-w/p ≤ x 0 ∧ shift d (w/p) x ∈ tube d r w p c len := by
  rcases hx with ⟨hax,y,hy,hd⟩ | ⟨z,hz,rfl⟩
  · exact False.elim (ho (Or.inl ⟨⟨hax.1,by linarith [hax.2,div_pos hw hp]⟩,
      y,hy,hd.trans (shrink hw hp hc)⟩))
  · constructor
    · change len-w/p ≤ (plane d (len-w/p) 0) 0 + z 0
      rw [plane_zero]; exact le_add_of_nonneg_right (show 0 ≤ z 0 from hz.2)
    · right
      refine ⟨z,hz,?_⟩
      rw [shift_add,add_sub_cancel]

/-- The lower axial bound holds on the entire nearest segment, including
its foot. The ceiling in the schedule is accounted for in the last bound. -/
theorem nearest_segment_clearance {d : ℕ} {r w p c len : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hp : 256 ≤ p*c) (hw : 1024 ≤ w) {x : Hairpin.Ambient d}
    (hx : x ∈ tube d r w p c (len-w/p)) (ho : x ∉ tube d r w p c len) :
    ∃ y ∈ frontier (tube d r w p c len),
      dist x y = infDist x (tube d r w p c len) ∧ dist x y ≤ w/p ∧
      ∀ z ∈ segment ℝ x y, len-2*(w/p) ≤ z 0 ∧
        stripStart w len + 8*(layerCount w p c : ℝ) + 7 + c/3 < z 0 := by
  have hw' : 0 < w := by linarith
  have hp' : 0 < p := lt_of_not_ge fun hn => by nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hc.le]
  have hτ := div_pos hw' hp'
  obtain ⟨hax,hshift⟩ := outside_target_translates hw' hp' hc.le hx ho
  have hproper : (tube d r w p c len)ᶜ ≠ univ :=
    (nonempty_compl.mp ⟨shift d (w/p) x,by simpa using hshift⟩)
  obtain ⟨y,hy,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist
    (s := (tube d r w p c len)ᶜ) ho hproper
  rw [compl_compl] at hd
  rw [frontier_compl] at hy
  have hle := infDist_le_dist_of_mem hshift (x := x)
  rw [dist_comm,dist_shift,abs_of_pos hτ] at hle
  refine ⟨y,hy,hd.symm,hd ▸ hle,?_⟩
  intro z hz
  have hyball : y ∈ closedBall x (w/p) := by rw [mem_closedBall,dist_comm,← hd]; exact hle
  have hzball := (convex_closedBall x (w/p)).segment_subset
    (mem_closedBall_self hτ.le) hyball hz
  have hcoord := (abs_le.mp ((coordinate_clearance d z x 0).trans hzball)).1
  have hstrip := (layer_separation hc hc' hp hw len).2.2
  constructor <;> linarith

/-- The fixed final radius after the last partial trace. -/
def finalRadius (w c x : ℝ) := w/2-c*smoothTransition ((8/w)*x-10)

theorem finalRadius_full {w c x : ℝ} (hw : 0 < w) (hx : x ≤ 5*w/4) :
    finalRadius w c x = w/2 := by
  have ht : 8/w*x - 10 ≤ 0 := by
    rw [show 8/w*x=8*x/w by ring]
    linarith [(div_le_iff₀ hw).mpr (show 8*x ≤ 10*w by linarith)]
  simp [finalRadius,smoothTransition.zero_of_nonpos ht]

theorem finalRadius_le_terminal {w p c : ℝ} (hw : 0 < w) (hp : 0 < p) (hc : 0 ≤ c) (x : ℝ) :
    finalRadius w c x ≤ arm w p c (3*w) x := by
  let a := (8/w)*x-10
  let z := (2*p/w)*(x-stripStart w (3*w))-1/2
  have hc₁ := smoothTransition.nonneg a
  change w/2-c*smoothTransition a ≤ w/2-c/2*smoothTransition a-c/2*smoothTransition z
  rcases le_or_gt z 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h]
    nlinarith [mul_nonneg hc hc₁]
  · have hx : stripStart w (3*w) < x := by
      by_contra! hn
      have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*p/w by positivity) (sub_nonpos.mpr hn)
      dsimp only [z] at h
      linarith
    have hχ : 1 ≤ a := by
      dsimp only [a]
      rw [show 8/w*x = 8*x/w by ring]
      unfold stripStart at hx
      linarith [(le_div_iff₀ hw).mpr (show 11*w ≤ 8*x by linarith)]
    rw [smoothTransition.one_of_one_le hχ]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr (smoothTransition.le_one z))]

/-- The erosion left by elongation cannot intersect the initial shortened
profile at a point lying far enough down either of the two straight arms. -/
theorem initial_erasure_disjoint {w p c len x y : ℝ} (hw : 0 < w) (hc : 0 ≤ c)
    (hx : 11*w/8 ≤ x) (herase : w/2-c/2 < y) : arm w p c len x < y := by
  have hχ : 1 ≤ (8/w)*x-10 := by
    rw [show 8/w*x = 8*x/w by ring]
    linarith [(le_div_iff₀ hw).mpr (show 11*w ≤ 8*x by linarith)]
  unfold arm
  rw [smoothTransition.one_of_one_le hχ,mul_one]
  linarith [mul_nonneg (show 0 ≤ c/2 by positivity)
    (smoothTransition.nonneg ((2*p/w)*(x-stripStart w len)-1/2))]

end ExtendibilityPaper.SectionNine.Retraction
