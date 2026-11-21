import ExtendibilityPaper.SectionNine.HairpinHandlePorts
import ExtendibilityPaper.SectionNine.HairpinJoinedModel

/-! Physical metric collars of the handle. On either straight arm every
point in a ball has a lift to the same marked material arm. Beyond the cut
the whole ball belongs to the embedded shortened tube. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Hairpin HairpinSeedGeometry HairpinSeedGeometry.Shoulder Geometry MovingAnnuli SectionEight Set Metric
open scoped Topology
variable {d : ℕ} {R ε s K len r c : ℝ}
variable (hs : 0<s) (hK : 1≤K) (hl : 0≤len)
variable (F : UniformFinger d R ε (terminalLength s K len) (terminalLength_nonneg hs hK hl))
variable (H : AmbientSpinSystem (Hairpin.Ambient d))
local notation "S" => retainedSource hs hK hl F (r:=r) H
local notation "Q" => retainedArms hs hK hl F (r:=r)
local notation "T" => Retraction.finalTube d r (s/4) c

/-- The axial cut decides which parent carries the whole ball. The left
alternative identifies the material sheet by its Bool label even when
another part of the annulus covers the same physical spin. -/
theorem handle_ball_in_parent (hc : 0≤c) (hr : s/8<r) {t η ρ : ℝ}
    (hstart : -s*(K+10)≤(Hairpin.core d (3*(s/4)) r t) 0)
    (hρ : ρ≤s/16) (hwidth : η+ρ≤s/8-c)
    {x : Hairpin.Ambient d} (hx : dist x (Hairpin.core d (3*(s/4)) r t)≤η) :
    (∃ i : Bool, ∀ y∈closedBall x ρ, ∃ p : proximal S Q T (3*s/16),
      (S).map p.val=y ∧ ∃ z : RoundBall.Source (d+2),
        p.val.val=pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i z)) ∨
      closedBall x ρ ⊆ distal T (s/16) := by
  have hr₀ : 0<r := by linarith
  have hthin : (s/4)/2-c<r := by linarith
  by_cases hcut : x 0≤s/8
  · by_cases hneg : ρ<0
    · exact Or.inl ⟨false,fun y hy => False.elim (by linarith [mem_closedBall.mp hy,show 0≤dist y x from dist_nonneg])⟩
    have hnonneg := le_of_not_gt hneg
    have hxax := (abs_le.mp ((coordinate_clearance d x (Hairpin.core d (3*(s/4)) r t) 0).trans hx)).1
    have ht : 1≤|t| := by
      by_contra! ht
      have htsq := (sq_lt_sq₀ (abs_nonneg t) (by norm_num : (0:ℝ)≤1)).mpr ht
      rw [sq_abs] at htsq
      simp only [Hairpin.core,plane_zero] at hxax
      nlinarith [mul_pos hr₀ (show 0<1-t^2 by linarith)]
    have hor : ∃ i, r*height t=ordinate r i := by
      rcases le_abs.mp ht with h|h
      · exact ⟨false, by simp [height_upper h,ordinate]⟩
      · exact ⟨true, by simp [height_lower (by linarith : t≤ -1),ordinate]⟩
    obtain ⟨i,hi⟩ := hor
    refine Or.inl ⟨i,fun y hy => ?_⟩
    have hdist : dist y (Hairpin.core d (3*(s/4)) r t)≤η+ρ := by
      linarith [dist_triangle y x (Hairpin.core d (3*(s/4)) r t),mem_closedBall.mp hy]
    have hyax := abs_le.mp ((coordinate_clearance d y (Hairpin.core d (3*(s/4)) r t) 0).trans hdist)
    have hy₀ := (abs_le.mp ((coordinate_clearance d y x 0).trans (mem_closedBall.mp hy))).2
    have hyl : -s*(K+11)≤y 0 := by linarith only [hyax.1,hstart,hwidth,hc,hs,
      show -s*(K+11)= -s*(K+10)-s by ring]
    have hyhi : y 0≤3*s/16 := by linarith
    have hyper := radial_le_plane_dist y (3*(s/4)+r*(2-t^2)) (r*height t)
    change _≤dist y (Hairpin.core d (3*(s/4)) r t) at hyper
    rw [hi] at hyper
    obtain ⟨z,hz⟩ := terminal_coverage_from_port hs hK hl F r i y hyl (by linarith)
      (hyper.trans (hdist.trans (by linarith)))
    let q := pairOccurrence (coreOccurrence d) (1,MaterialSum.tag i z)
    have hq : (F.pairHost hs K r 1).f.map q=y :=
      (F.pair_arm_occurrence hs K r 1 (MaterialSum.tag i z)).trans hz
    have hm : q∈armMarks d := ⟨MaterialSum.tag i z,rfl⟩
    let p : retained hs hK hl F r := ⟨q,Or.inr ⟨hm,by change (F.pairHost hs K r 1).f.map q 0≤s/4; rw [hq]; linarith⟩⟩
    have hpy : (S).map p=y := hq
    have hp : p∈proximal S Q T (3*s/16) := by
      by_cases hleft : y 0≤0
      · apply Or.inl
        change (S).map p 0≤0
        rwa [hpy]
      · apply Or.inr
        refine ⟨⟨hm,?_⟩,?_⟩
        · change (S).map p∈T
          rw [hpy]
          exact finalTube_of_core_distance hr₀ hc hthin (le_of_not_ge hleft)
            (hdist.trans (by linarith))
        · change (S).map p 0≤3*s/16
          rw [hpy]; exact hyhi
    exact ⟨⟨p,hp⟩,hpy,z,rfl⟩
  · exact Or.inr (closedBall_subset_distal hr₀ hc hthin (by positivity)
      (by linarith only [hcut,hρ]) hx (by linarith))

end ExtendibilityPaper.SectionNine.HairpinJoin
