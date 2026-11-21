import ExtendibilityPaper.SectionNine.ShorteningStep
import ExtendibilityPaper.SectionNine.ArmIteration

/-! Every stage of the retraction has the same forward geometry up to
translation. One smooth capped template and one reference circuit suffice
for all arm lengths. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Retraction
open Geometry Geometry.TameGrowth Geometry.MicroRecipe Hairpin Set Metric Real

private theorem shift_plane (d : ℕ) (u x y : ℝ) :
    plane d (u+x) y = plane d u 0+plane d x y := by simp [plane,add_smul,add_assoc]

private theorem shift_flow (d : ℕ) (u s : ℝ) (x : Hairpin.Ambient d) :
    shift d u (shift d s x) = shift d (s+u) x := by simp [shift,plane,add_smul,add_assoc,add_comm,add_left_comm]

private theorem shift_inj (d : ℕ) (u : ℝ) : Function.Injective (shift d u) := add_right_injective _

private theorem shift_surj (d : ℕ) (u : ℝ) : Function.Surjective (shift d u) :=
  fun y => ⟨y-plane d u 0,by simp [shift]⟩

private theorem shifted_profile {w p c len x u : ℝ} (hw : 0<w) (hu : 0≤u) (hx : 11*w/8 ≤ x) :
    arm w p c (len+u) (u+x) = arm w p c len x := by
  have hflat (y : ℝ) (hy : 11*w/8 ≤ y) : 1 ≤ 8/w*y-10 := by
    rw [show 8/w*y=8*y/w by ring]
    linarith [(le_div_iff₀ hw).mpr (show 11*w ≤ 8*y by linarith)]
  have he : u+x-stripStart w (len+u) = x-stripStart w len := by unfold stripStart; ring
  simp only [arm,he,smoothTransition.one_of_one_le (hflat x hx),smoothTransition.one_of_one_le (hflat (u+x) (by linarith))]

theorem tube_shift_on_end {d : ℕ} {w p c r len u : ℝ} (hw : 0<w) (hu : 0≤u)
    {x : Hairpin.Ambient d} (hx : 11*w/8 ≤ x 0) :
    shift d u x ∈ tube d r w p c (len+u) ↔ x ∈ tube d r w p c len := by
  have hax : shift d u x 0 = u+x 0 := by simp [shift]
  have ha : shift d u x ∈ arms d r w p c (len+u) ↔ x ∈ arms d r w p c len := by
    unfold arms
    have he (y : ℝ) : shift d u x-plane d (u+x 0) y = x-plane d (x 0) y := by rw [shift_plane]; simp [shift]
    simp only [mem_setOf_eq,hax,he,shifted_profile hw hu hx,mem_Icc]
    constructor
    · rintro ⟨⟨_,hh⟩,h⟩
      exact ⟨⟨by linarith,by linarith⟩,h⟩
    · rintro ⟨⟨hl,hh⟩,h⟩
      exact ⟨⟨by linarith,by linarith⟩,h⟩
  apply or_congr ha
  constructor
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,shift_inj d u ((shift_flow d u len z).trans he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(shift_flow d u len z).symm⟩

private theorem shift_window {d : ℕ} {w p c r len u cut : ℝ} (hw : 0<w) (hu : 0≤u)
    (hcut : 11*w/8 ≤ cut) :
    shift d u '' (tube d r w p c len ∩ {x | cut ≤ x 0}) =
      tube d r w p c (len+u) ∩ {x | cut+u ≤ x 0} := by
  ext x
  obtain ⟨y,rfl⟩ := shift_surj d u x
  have hax : shift d u y 0 = u+y 0 := by simp [shift]
  constructor
  · rintro ⟨z,⟨hz,hzz⟩,he⟩
    obtain rfl := shift_inj d u he
    have hzy : cut ≤ z 0 := hzz
    exact ⟨(tube_shift_on_end hw hu (hcut.trans hzy)).mpr hz,by change cut+u ≤ _; rw [hax]; linarith⟩
  · rintro ⟨ht,hh⟩
    change cut+u ≤ shift d u y 0 at hh
    rw [hax] at hh
    have hy : cut ≤ y 0 := by linarith
    exact ⟨y,⟨(tube_shift_on_end hw hu (hcut.trans hy)).mp ht,hy⟩,rfl⟩

abbrev LocalGates (d : ℕ) (micro cut : ℝ) (C : Circuit (Hairpin.Ambient d)) :=
  ∀ L ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1, L.gate j = cfg.toGate ∧
    (∃ b ∈ cfg.support, cfg.support ⊆ ball b 1) ∧ ∀ x ∈ cfg.support, cut ≤ x 0

/-- Translate the reference circuit on the actual forward collar and carry
the longer straight arms untouched. This does not translate the quantum state. -/
theorem translate_step {d : ℕ} {w p c r l u micro : ℝ} (hw : 0<w) (hp : 2 ≤ p) (hc : 0 ≤ c)
    (hu : 0≤u) (hl : 3*w ≤ l) {C : Circuit (Hairpin.Ambient d)} (hne : C ≠ [])
    (hC : C.Transforms (tube d r w p c l) (tube d r w p c (l-w/p)))
    (hg : LocalGates d micro (l-w/2) C) :
    ∃ D : Circuit (Hairpin.Ambient d), D.length = C.length ∧
      D.Transforms (tube d r w p c (l+u)) (tube d r w p c (l+u-w/p)) ∧ LocalGates d micro (l+u-w/2) D := by
  let cut := l-w/2
  let T := shift d u
  let D := C.image T (shift_inj d u)
  have hs : ∀ L ∈ C, ∀ j, (L.gate j).support ⊆ {x | cut ≤ x 0} := by
    intro L hL j
    obtain ⟨cfg,_,he,_,h⟩ := hg L hL j
    rw [he]
    exact h
  have htr := (restrict_run hC {x | cut ≤ x 0} hs).image T (shift_inj d u)
  have hcut : 11*w/8 ≤ cut := by dsimp [cut]; linarith
  change D.Transforms (T '' _) (T '' _) at htr
  dsimp only [T] at htr
  rw [shift_window hw hu hcut,shift_window hw hu hcut] at htr
  let K := tube d r w p c (l+u) \ {x | cut+u ≤ x 0}
  have hdg : LocalGates d micro (cut+u) D := by
    intro L hL j
    obtain ⟨L₀,hL₀,rfl⟩ := List.mem_map.mp hL
    obtain ⟨cfg,hcfg,he,⟨z,hz,hball⟩,hwin⟩ := hg L₀ hL₀ j
    refine ⟨cfg.translate (plane d u 0),standardScheduledConfigurations_translate hcfg _,?_,⟨T z,?_,?_⟩,?_⟩
    · change (L₀.gate j).image T = _
      rw [he]; exact (cfg.toGate_translate _).symm
    · rw [Configuration.support_translate]; exact ⟨z,hz,rfl⟩
    · rw [Configuration.support_translate]
      rintro _ ⟨y,hy,rfl⟩; simpa [T,shift,mem_ball] using hball hy
    · rw [Configuration.support_translate]
      rintro _ ⟨y,hy,rfl⟩
      have hh : cut ≤ y 0 := hwin y hy
      change cut+u ≤ (plane d u 0) 0+y 0
      rw [plane_zero]; linarith
  have hdis : ∀ L ∈ D, ∀ j, Disjoint K (L.gate j).support := by
    intro L hL j
    obtain ⟨cfg,_,he,_,h⟩ := hdg L hL j
    rw [he]
    exact Set.disjoint_left.mpr (fun x hx hy => hx.2 (h x hy))
  have hfull := htr.union_untouched hdis
  have hD : D ≠ [] := by simpa [D,Circuit.image] using hne
  have hτ : w/p ≤ w/2 := (div_le_div_iff₀ (by linarith : 0<p) (by norm_num)).mpr
    (by nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hp)])
  refine ⟨D,Circuit.image_length ..,(hfull.mono_source hD ?_).mono_target hD ?_,?_⟩
  · exact union_subset inter_subset_left sdiff_subset
  · intro x hx
    by_cases hv : cut+u ≤ x 0
    · exact Or.inl ⟨by convert hx using 2 <;> ring,hv⟩
    · refine Or.inr ⟨?_,hv⟩
      by_contra hn
      have hf := (outside_target_translates hw (by linarith) hc hx hn).1
      dsimp only [cut] at hv
      linarith
  · simpa [cut,sub_add_eq_add_sub] using hdg

end ExtendibilityPaper.SectionNine.Retraction
