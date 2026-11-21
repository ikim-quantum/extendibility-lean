import ExtendibilityPaper.SectionNine.ElongationCaps
import ExtendibilityPaper.Geometry.RoundBallTame
import ExtendibilityPaper.Geometry.TameGrowthLocalCircuit
import ExtendibilityPaper.Geometry.TameGrowthDistanceLower

/-! # Spherical cap circuits for the elongation geometry -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.ImmersedRegion Set Real

abbrev depth (d : ℕ) := packingBound (d+2) 32
def advance (d : ℕ) := localGrowth (depth d) 1

theorem advance_bounds (d : ℕ) : 0 < advance d ∧ advance d ≤ 1 := by
  have hh := one_le_packingBound_thirtyTwo (d+2)
  have hm : 1 ≤ (depth d : ℝ) := by exact_mod_cast hh
  rw [advance,localGrowth,scheduleGrowth_macroNetScale_eq]
  push_cast
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith

def directions (d : ℕ) (W : ℝ) (m : ℕ) : Set (RoundBall.Boundary (d+2)) :=
  {n | sin (8*(m+1)/W) ≤ n.val 0}

private theorem sin_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b-a)/2 ≤ sin b - sin a := by
  let f := fun x : ℝ => sin x-x/2
  have hd (x : ℝ) : HasDerivAt f (cos x-1/2) x := (hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 2)
  have hdf : Differentiable ℝ f := fun x => (hd x).differentiableAt
  have hmono : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hdf.continuous.continuousOn hdf.differentiableOn
    intro x hx
    rw [(hd x).deriv]
    obtain ⟨hx₁,hx₂⟩ := interior_subset hx
    nlinarith [one_sub_sq_div_two_le_cos (x := x),
      mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have h := hmono ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  dsimp [f] at h
  linarith

/-- Every cap carries an actual constant-depth circuit of realized standard
gates. Its output contains all offsets up to the prescribed radial advance
over the retained directions. -/
theorem cap_circuit (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) (m : ℕ) :
    let R := u+advance d*m
    ∃ (hR : 0 < R) (C : Circuit (RoundBall.Boundary (d+2) × ℝ)) (Y : Set (RoundBall.Boundary (d+2) × ℝ)),
      C.length = depth d ∧ C.Transforms {z | z.2 ≤ 0} Y ∧
      {z | z.1 ∈ directions d W m ∧ z.2 ≤ advance d} ⊆ Y ∧
      (∀ L ∈ C, ∀ j,
        (RoundBall.immersion (d+2) 0 R hR).StandardBallRealization
          (RoundBall.normal (d+2) 0 R hR) micro 1 (L.gate j)) ∧
      (∀ L ∈ C, ∀ j, ∀ z ∈ (L.gate j).support, -2*advance d ≤ z.2 ∧ z.2 ≤ 2*advance d) ∧
      (∀ z ∈ Y, z.2 ≤ 7/6*advance d) ∧
      (m < ⌊advance d*W/2048⌋₊ → ∀ L ∈ C, ∀ j, ∀ z ∈ (L.gate j).support,
        sin (8*m/W) ≤ z.1.val 0) ∧
      ∀ z, z.2 ≤ -(advance d)/6 → z ∈ Y := by
  let R := u+advance d*m
  have had := advance_bounds d
  have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos had.1.le h]
  have hlarge : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr had.2) hw.le]
  have hR : 0 < R := by dsimp [R]; positivity [show 0 < u by linarith, had.1]
  have hRlarge : 256*(1:ℝ) ≤ R := by
    dsimp [R]
    nlinarith [mul_nonneg had.1.le (Nat.cast_nonneg (α := ℝ) m)]
  have hcurv := RoundBall.curvature (d+2) (0 : Ambient d) R hR
  obtain ⟨C,Y,hlen,htr,hadd,hbound,_,herase,hgate,hsupp,_⟩ := hcurv.exists_local_growth_circuit hR
    (r₁ := 1) (by norm_num) hRlarge hμ hμ' (start := 0) (by norm_num) (directions d W m)
  refine ⟨hR,C,Y,hlen,htr,by simpa [advance] using hadd,hgate,?_,?_,?_,?_⟩
  · intro L hL j z hz
    simpa [advance] using ((hsupp L hL j hz).2)
  · intro z hz
    simpa [advance] using hbound hz
  · intro hm L hL j z hz
    obtain ⟨n,hn,hd⟩ := (hsupp L hL j hz).1
    have hdist := ((RoundBall.immersion (d+2) 0 R hR).ambient_norm_sub_le_boundaryEDist n z.1).trans_lt hd
    have hnorm : ‖R • n.val - R • z.1.val‖ < 1 := by
      have hh := (ENNReal.ofReal_lt_ofReal_iff'.mp hdist).1
      change ‖(0+R • n.val)-(0+R • z.1.val)‖ < 1 at hh
      simpa using hh
    have hcoord := coordinate_clearance d (R • n.val) (R • z.1.val) 0
    rw [dist_eq_norm] at hcoord
    have hclose := (abs_lt.mp (hcoord.trans_lt hnorm)).2
    change R*n.val 0-R*z.1.val 0 < 1 at hclose
    have hstep : (m:ℝ) ≤ advance d*W/2048 := (Nat.cast_le.mpr hm.le).trans (Nat.floor_le (by positivity [had.1]))
    have ham := mul_nonneg (sub_nonneg.mpr had.2) hw.le
    have hgap := sin_gap (a := 8*m/W) (b := 8*(m+1)/W) (by positivity)
      (by gcongr; linarith) ((div_le_iff₀ hw).mpr (by linarith))
    have hl : 4/W ≤ n.val 0 - sin (8*m/W) := by
      change sin (8*(m+1)/W) ≤ n.val 0 at hn
      linarith [show (8*((m:ℝ)+1)/W-8*m/W)/2 = 4/W by ring]
    have hRad : W/2 ≤ R := by dsimp [R]; nlinarith [mul_nonneg had.1.le (Nat.cast_nonneg (α := ℝ) m)]
    have hfour := (div_le_iff₀ hw).mp (show 4/W ≤ n.val 0 - sin (8*m/W) from hl)
    by_contra! hcontra
    have h1 := mul_lt_mul_of_pos_left hcontra hR
    have h2 := mul_nonneg (show 0 ≤ R-W/2 by linarith)
      (show 0 ≤ n.val 0 - sin (8*m/W) by linarith [show (0:ℝ) ≤ 4/W by positivity])
    nlinarith
  · intro z hz
    by_contra hn
    have hd : z.2 ≤ 0 := by linarith [had.1]
    have hh := (herase (show z ∈ {y | y.2 ≤ (0:ℝ)} \ Y from ⟨hd,hn⟩)).2
    change 0-(advance d)/6 < z.2 at hh
    linarith

/-- A retained physical point of the capsule has a concrete shell circuit and
an output collar coordinate mapping to that very point under radial offset. -/
theorem capsule_point_circuit (d : ℕ) {W u micro : ℝ}
    (hW : 65536 ≤ advance d*W) (hu : W/2 ≤ u)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (p : Ambient d) (hx : 0 ≤ p 0)
    (hcap : ∃ a : ℝ, 0 ≤ a ∧ a ≤ (advance d)^2*W/4096 ∧
      dist p (plane d a 0) ≤ W/2+advance d/2)
    (hρ : u < ‖p‖) (hkeep : 10 ≤ p 0 ∨ ‖transverse d p‖ ≤ u-advance d/2) :
    ∃ m : ℕ, m < ⌊advance d*W/2048⌋₊ ∧
      ∃ (n : RoundBall.Boundary (d+2)) (t : ℝ),
      let R := u+advance d*m
      0 < t ∧ t ≤ advance d ∧ p = (R+t) • n.val ∧
      ∃ (hR : 0 < R) (C : Circuit (RoundBall.Boundary (d+2) × ℝ)) (Y : Set (RoundBall.Boundary (d+2) × ℝ)),
      C.length = depth d ∧ C.Transforms {z | z.2 ≤ 0} Y ∧ (n,t) ∈ Y ∧
      ∀ L ∈ C, ∀ j, (RoundBall.immersion (d+2) 0 R hR).StandardBallRealization
        (RoundBall.normal (d+2) 0 R hR) micro 1 (L.gate j) := by
  have hc := advance_bounds d
  obtain ⟨m,hm,hlo,hhi,hang⟩ := capsule_shell_cover d hc.1 hc.2 hW hu p hx hcap hρ hkeep
  obtain ⟨hR,C,Y,hlen,htr,hadd,hgate,_⟩ := cap_circuit d hu hW hμ hμ' m
  have hpn : 0 < ‖p‖ := hR.trans hlo
  let n : RoundBall.Boundary (d+2) := ⟨‖p‖⁻¹ • p, by simp [norm_smul,hpn.ne']⟩
  have hn : n ∈ directions d W m := by
    change sin _ ≤ (‖p‖⁻¹ • p) 0
    simpa [div_eq_inv_mul] using (le_div_iff₀ hpn).mpr (by linarith : sin (8*(m+1)/W)*‖p‖ ≤ p 0)
  let R := u+advance d*m
  have ht : ‖p‖-R ≤ advance d := by dsimp [R]; linarith
  refine ⟨m,hm,n,‖p‖-R,sub_pos.mpr hlo,ht,?_,hR,C,Y,hlen,htr,hadd ⟨hn,ht⟩,hgate⟩
  simp [R,n,smul_smul,hpn.ne']

end ExtendibilityPaper.SectionNine.Hairpin
