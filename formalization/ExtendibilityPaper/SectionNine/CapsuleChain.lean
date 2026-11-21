import ExtendibilityPaper.SectionNine.ConeChain

/-! # Elongating the microscopic half-ball to the retained capsule -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.TameGrowth
open ExtendibilityPaper.Geometry.MicroRecipe Set Metric Real

/-- The retained part of the target capsule. The base strip is the region
where Lemma 9.8 permits the first layer to erase material. -/
def retainedCapsule (d : ℕ) (W u : ℝ) : Set (Ambient d) :=
  {p | 0 ≤ p 0 ∧ (∃ a : ℝ, 0 ≤ a ∧ a ≤ (advance d)^2*W/4096 ∧
    dist p (plane d a 0) ≤ W/2+advance d/2) ∧
    (10 ≤ p 0 ∨ ‖transverse d p‖ ≤ u-advance d/2)}

theorem capsule_bounds (d : ℕ) {W u : ℝ} {p : Ambient d} (hp : p ∈ retainedCapsule d W u) :
    ‖p‖ ≤ (advance d)^2*W/4096 + (W/2+advance d/2) ∧ ‖transverse d p‖ ≤ W/2+advance d/2 := by
  obtain ⟨_,⟨a,ha,ham,hap⟩,_⟩ := hp
  have ha0 : ‖plane d a 0‖ = a := by simp [plane,norm_smul,Real.norm_of_nonneg ha]
  have htop := dist_triangle p (plane d a 0) 0
  simp only [dist_zero_right,ha0] at htop
  have hdiff : transverse d (p-plane d a 0) = transverse d p := by simp [transverse,plane,sub_smul]
  have hh := norm_axial_split d (p-plane d a 0)
  rw [hdiff] at hh
  rw [dist_eq_norm] at hap htop
  have hperp : ‖transverse d p‖ ≤ ‖p-plane d a 0‖ := by
    nlinarith [sq_nonneg ((p-plane d a 0) 0),norm_nonneg (p-plane d a 0),norm_nonneg (transverse d p)]
  exact ⟨by linarith,hperp.trans hap⟩

/-- A retained capsule point within the possible erosion depth of the current
sphere lies in the directions where the pass grows. This also covers all
points of the next shell. -/
theorem near_boundary_in_next_cone (d : ℕ) {W u : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    {m : ℕ} (hm : m < ⌊advance d*W/2048⌋₊) {p : Ambient d} (hp : p ∈ retainedCapsule d W u)
    (hnear : u+advance d*m-advance d/6 < ‖p‖) : p ∈ cone d W (m+1) := by
  let c := advance d
  let ρ := ‖p‖
  let x := p 0
  let y := ‖transverse d p‖
  let U := W/2+c/2
  obtain ⟨hc,hc'⟩ := advance_bounds d
  change 0 < c at hc
  change c ≤ 1 at hc'
  change 65536 ≤ c*W at hW
  have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  have hw' : 65536 ≤ W := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') hw.le]
  have hmw : (m:ℝ) ≤ c*W/2048 := (Nat.cast_le.mpr hm.le).trans (Nat.floor_le (by positivity))
  obtain ⟨hρ,hY⟩ := capsule_bounds d hp
  change ρ ≤ c^2*W/4096+U at hρ
  change y ≤ U at hY
  change u+c*m-c/6 < ρ at hnear
  have h0 : 0 ≤ ρ := norm_nonneg _
  have h0y : 0 ≤ y := norm_nonneg _
  have hx : 0 ≤ x := hp.1
  have hS : ρ^2=x^2+y^2 := norm_axial_split d p
  have hsw : c^2*W ≤ W := by nlinarith [mul_nonneg (show 0 ≤ 1-c^2 by nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hc')]) hw.le]
  have hρW : ρ ≤ W := by dsimp [U] at hρ; linarith
  have hax : 8*((m:ℝ)+1) ≤ x := by
    by_cases hm0 : m=0
    · subst m
      norm_num at hnear ⊢
      have hkeep : 10 ≤ x ∨ y ≤ u-c/2 := hp.2.2
      rcases hkeep with h | h
      · linarith
      by_contra! hs
      have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u-c/2+y by linarith)
      have h2 := mul_pos (sub_pos.mpr hnear) (show 0 < ρ+(u-c/6) by linarith)
      nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 8+x by linarith),
        mul_nonneg hc.le (show 0 ≤ u-W/2 by linarith),mul_nonneg hc.le (sub_nonneg.mpr hc')]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
    have hcm := mul_nonneg hc.le (sub_nonneg.mpr hm1)
    have hrU : c*m/3 ≤ ρ-U := by dsimp [U]; nlinarith
    have hpU : W ≤ ρ+U := by dsimp [U]; linarith
    have hrad := mul_le_mul hrU hpU hw.le ((by positivity : (0:ℝ) ≤ c*m/3).trans hrU)
    have hlat := mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ U+y by linarith)
    have hlarge := mul_nonneg (show 0 ≤ c*W-2048*m by linarith) (show 0 ≤ (m:ℝ) by positivity)
    have hm2 := mul_nonneg (sub_nonneg.mpr hm1) (show 0 ≤ (m:ℝ)+1 by positivity)
    nlinarith [sq_nonneg (x-8*(m+1:ℝ)),mul_nonneg hx (show 0 ≤ 8*((m:ℝ)+1) by positivity)]
  change ρ*sin (8*(m+1:ℕ)/W) ≤ x
  push_cast
  have hθ : 0 ≤ 8*((m:ℝ)+1)/W := by positivity
  calc
    _ ≤ ρ*(8*(m+1)/W) := mul_le_mul_of_nonneg_left (sin_le hθ) h0
    _ ≤ W*(8*(m+1)/W) := mul_le_mul_of_nonneg_right hρW hθ
    _ = 8*(m+1) := by field_simp
    _ ≤ x := hax

/-- The invariant of the cap construction retains previously filled capsule
points at every stage together with the entire input sector for the next pass. -/
def accumulated (d : ℕ) (W u : ℝ) (m : ℕ) : Set (Ambient d) :=
  sector d W u m ∪ (retainedCapsule d W u ∩ closedBall 0 (u+advance d*m))

theorem accumulated_zero (d : ℕ) (W u : ℝ) : accumulated d W u 0 = sector d W u 0 := by
  apply union_eq_left.mpr
  intro x hx
  rw [sector_zero]
  exact ⟨by simpa using hx.2,hx.1.1⟩

theorem accumulated_pass (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {m : ℕ} (hm : m < ⌊advance d*W/2048⌋₊) :
    ∃ C : Circuit (Ambient d), C.length = depth d ∧
      C.Transforms (accumulated d W u m) (accumulated d W u (m+1)) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ u+advance d*m+2 ∧ cfg.support ⊆ cone d W m := by
  obtain ⟨C,Y,hlen,htr,hadd,_,hdeep,hg⟩ := ambient_cap_pass d hu hW hμ hμ' m
  let X := accumulated d W u m
  let V := cone d W m
  have hne : C ≠ [] := by
    have hd : 0 < depth d := one_le_packingBound_thirtyTwo (d+2)
    intro h; rw [h] at hlen; simp at hlen; omega
  have hgate : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ V := by
    intro L hL j
    obtain ⟨cfg,_,he,z,_,_,_,hs⟩ := hg L hL j
    rw [he]; exact hs hm
  have hcone := restrict_run htr V hgate
  have hfar : ∀ L ∈ C, ∀ j, Disjoint (X \ V) (L.gate j).support := by
    intro L hL j
    exact disjoint_left.mpr (fun _ hx hg => hx.2 (hgate L hL j hg))
  have hrun := hcone.union_untouched hfar
  have hold : sector d W u m ∪ (X \ V) ⊆ X :=
    union_subset (fun _ => Or.inl) (fun _ hx => hx.1)
  have hsucc := sector_succ_subset d hu hW hm Y hadd
  refine ⟨C,hlen,(hrun.mono_source hne hold).mono_target hne ?_,?_⟩
  · rintro x (hs | ⟨hcap,hrad⟩)
    · exact Or.inl (hsucc hs)
    by_cases hc : u+advance d*m-advance d/6 < ‖x‖
    · exact Or.inl (hsucc ⟨hrad,near_boundary_in_next_cone d hu hW hm hcap hc⟩)
    have hprev : ‖x‖ ≤ u+advance d*m := by linarith [advance_bounds d |>.1]
    by_cases hv : x ∈ V
    · exact Or.inl ⟨hdeep (by simpa [mem_closedBall] using le_of_not_gt hc),hv⟩
    · exact Or.inr ⟨Or.inr ⟨hcap,by simpa [mem_closedBall] using hprev⟩,hv⟩
  · intro L hL j
    obtain ⟨cfg,hcfg,he,z,hz,hs,hb,hcone⟩ := hg L hL j
    exact ⟨cfg,hcfg,he,z,hz,hs,hb,hcone hm⟩

/-- The complete sequence of spherical cap passes, with all protected capsule
points carried through each intermediate radius. -/
theorem accumulated_chain (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (k : ℕ) (hk : k ≤ ⌊advance d*W/2048⌋₊) :
    ∃ C : Circuit (Ambient d), C.length = k*depth d ∧
      C.Transforms (sector d W u 0) (accumulated d W u k) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ u+advance d*k+2 ∧ ∀ p ∈ cfg.support, 0 ≤ p 0 := by
  induction k with
  | zero => exact ⟨[],by simp,by rw [accumulated_zero]; exact .nil _,by simp⟩
  | succ k ih =>
    obtain ⟨A,ha,hA,hAg⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨B,hb,hB,hBg⟩ := accumulated_pass d hu hW hμ hμ' (lt_of_lt_of_le (Nat.lt_succ_self _) hk)
    refine ⟨A++B,by simp [ha,hb,Nat.succ_mul],hA.append hB,?_⟩
    intro L hL j
    have hnew : u+advance d*k+2 ≤ u+advance d*(k+1:ℕ)+2 := by
      push_cast; linarith [(advance_bounds d).1]
    rcases List.mem_append.mp hL with hL | hL
    · obtain ⟨cfg,hcfg,he,z,hz,hs,hz',hside⟩ := hAg L hL j
      exact ⟨cfg,hcfg,he,z,hz,hs,hz'.trans hnew,hside⟩
    · obtain ⟨cfg,hcfg,he,z,hz,hs,hz',hdir⟩ := hBg L hL j
      refine ⟨cfg,hcfg,he,z,hz,hs,hz'.trans hnew,?_⟩
      intro p hp
      have ha := advance_bounds d
      have hw : 0 < W := by by_contra! hn; linarith [mul_nonpos_of_nonneg_of_nonpos ha.1.le hn]
      have hkW : (k:ℝ) ≤ advance d*W/2048 := (Nat.cast_le.mpr (Nat.le_of_succ_le hk)).trans (Nat.floor_le (by positivity [ha.1]))
      have hθ : 8*(k:ℝ)/W ≤ 1 := (div_le_iff₀ hw).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) hw.le])
      exact (mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (hθ.trans (by linarith [Real.pi_gt_three])))).trans (hdir hp)

/-- A microscopic circuit from the half-ball to the whole elongated capsule
outside the allowed base erasure. This specializes the region in Lemma 9.8
to its half-ball input. -/
theorem half_ball_elongation (d : ℕ) {W u micro : ℝ} (hu : W/2 ≤ u) (hW : 65536 ≤ advance d*W)
    (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) :
    let k := ⌊advance d*W/2048⌋₊
    ∃ C : Circuit (Ambient d), C.length = k*depth d ∧
      C.Transforms (closedBall 0 u ∩ {x | 0 ≤ x 0}) (retainedCapsule d W u) ∧
      ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        L.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ u+advance d*k+2 ∧ ∀ p ∈ cfg.support, 0 ≤ p 0 := by
  let c := advance d
  let k := ⌊c*W/2048⌋₊
  have hc : 0 < c := (advance_bounds d).1
  have hf : c*W/2048 < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hcw : 65536 ≤ c*W := hW
  have hk : 0 < k := by
    by_contra! hn
    have hk0 : k = 0 := by omega
    rw [hk0] at hf
    norm_num at hf
    linarith
  obtain ⟨C,hlen,hrun,hgate⟩ := accumulated_chain d hu hW hμ hμ' k le_rfl
  have hne : C ≠ [] := by
    have hd : 0 < depth d := one_le_packingBound_thirtyTwo (d+2)
    rintro rfl
    have hh := Nat.mul_pos hk hd
    simp at hlen
    omega
  refine ⟨C,hlen,?_,hgate⟩
  rw [← sector_zero d W u]
  apply hrun.mono_target hne
  intro p hp
  refine Or.inr ⟨hp,?_⟩
  rw [mem_closedBall,dist_zero_right]
  have hh := (capsule_bounds d hp).1
  change ‖p‖ ≤ c^2*W/4096+(W/2+c/2) at hh
  change ‖p‖ ≤ u+c*k
  nlinarith [mul_pos hc (sub_pos.mpr hf),mul_nonneg hc.le (show 0 ≤ c*W-65536 by linarith)]

end ExtendibilityPaper.SectionNine.Hairpin
