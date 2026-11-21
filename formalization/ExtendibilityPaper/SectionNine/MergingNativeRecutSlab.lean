import ExtendibilityPaper.SectionNine.MergingNativeRecut
import ExtendibilityPaper.SectionNine.MergingFixedCutCollar

/-!
# The round bottom face of the lowered end, with its collar

After the cut of the rounded end filling is lowered by `ℓ`
(`exists_lowered_end_profile`), the end shell `O \ interior D'` is, in the
whole-disk cut collar `Φ`, a product over the round ball of radius `R` on a
slab of heights which reaches below the rounding of the original cut.

`LoweredEnd` records this for a pair of fillings `D`, `D'`:

* `shell`: on the box `‖v‖ ≤ R + r₁`, `c·b - ℓ ≤ t ≤ 31b/1024`, the shell is
  exactly the cylinder `‖v‖ ≤ R`. Every slice `Φ '' (closedBall 0 R × {t})`
  at these heights is a round face of the shell, with the collar `Φ`, and
  its lateral boundary is on the wall of the tube.
* `below`: on the box, at heights at most `-(c·b) - ℓ`, nothing of the shell
  remains.
* `middle`: every slice at a height in `[c·b - ℓ, -(c·b)]` is in the rounded
  middle `loweredBody` and in the shell. For `2·c·b < ℓ` this slab has
  nonempty interior: the middle and the lowered end overlap in a product of
  the round ball and an interval.
* `off`, `offInt`: the fillings `D'` and `D`, and their interiors, have the
  same points off the closed cylinder
  `Φ '' (closedBall 0 R × [-31b/1024,31b/1024])`.

`exists_lowered_end_slab` constructs `D'` from an exact end filling `D` and a
cut collar, together with the re-cut motion `Θ` (`RecutMotion`): `D'` is `D`
followed by `Θ`, and the lowered shell `O \ interior D'` is the image of the
shell `O \ interior D` by `Θ`. `exists_end_rounding_lowered` does so for the rounded filling of
`exists_end_rounding_exact` and the collar of `exists_fixed_cut_collar`, for
`c ≤ 1/256` and `0 ≤ ℓ ≤ b/100`.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

variable {m : ℕ} [NeZero m] (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1))
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

/-- The filling `D'` is the filling `D` of end `j` with its cut lowered by
`ℓ` in the collar `Φ`: its shell in `O` is a product over the round ball of
radius `R` above the rounding of the lowered cut. -/
structure LoweredEnd (j : Bool) (b c ℓ R r₁ : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)) (O D D' : Set (Ambient (m+1))) :
    Prop where
  /-- Above the rounding of the lowered cut the shell is the round cylinder. -/
  shell : ∀ v : normalHyperplane (capAxis i j), ‖v‖ ≤ R + r₁ →
    ∀ t ∈ Icc (c*b - ℓ) (31*b/1024), (Φ (v,t) ∈ O \ interior D' ↔ ‖v‖ ≤ R)
  /-- Below the rounding of the lowered cut the box is in the filling. -/
  below : ∀ v : normalHyperplane (capAxis i j), ‖v‖ ≤ R + r₁ →
    ∀ t ∈ Icc (-(31*b/1024)) (-(c*b) - ℓ), Φ (v,t) ∈ interior D'
  /-- The slab between the two roundings is in the rounded middle and in
  the shell. -/
  middle : ∀ χ : Ambient (m+1) → ℝ, (∀ y, χ y ∈ Icc 0 1) → SelectsCutCaps F i ν hs tube b χ →
    ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Icc (c*b - ℓ) (-(c*b)),
      Φ (v,t) ∈ loweredBody F i ν hs tube b c χ (b/16) ∩ (O \ interior D')
  /-- Off the closed cylinder the fillings have the same points. -/
  off : ∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
    Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ D' ↔ y ∈ D)
  /-- Off the closed cylinder the fillings have the same interior points. -/
  offInt : ∀ y, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
    Icc (-(31*b/1024)) (31*b/1024)) → (y ∈ interior D' ↔ y ∈ interior D)

variable {b c : ℝ} (H : TubeData F i ν s b c) (j : Bool)
include H

section Collar
variable {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1)}
  (C : CutCollar F i ν hs tube j b c (b/32) R Φ)
include C

/-- **The lowered end with its round bottom slab.** -/
theorem exists_lowered_end_slab (hΦ : ContDiff ℝ ∞ Φ) (hR : 0 < R) (hc : c ≤ 1/256)
    {O I₁ : Set (Ambient (m+1))} (buf : cthickening b (capImage F i j) ⊆ O)
    (D : SmoothDiskEmbedding (m+1)) (E : EndExact F i ν hs tube j b c I₁ D.image)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓb : ℓ ≤ b/100) :
    ∃ r₁ > 0, ∃ Θ : Ambient (m+1) → Ambient (m+1), RecutMotion F i ν hs tube j b c R r₁ Φ Θ ∧
    ∃ D' : SmoothDiskEmbedding (m+1), (∀ x, D'.map x = Θ (D.map x)) ∧
      LoweredEnd F i ν hs tube j b c ℓ R r₁ Φ O D.image D'.image ∧
      O \ interior D'.image = Θ '' (O \ interior D.image) := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have cb : c*b ≤ b/256 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hc128 : c ≤ 1/128 := by linarith
  obtain ⟨r₁,hr₁,Θ,motion,D',hD',-,out,inn,ann,off,offInt⟩ :=
    exists_lowered_end_profile F i ν hs tube H j C hΦ hR hc buf D E hℓ hℓb
  have inO : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/32)) (b/32), Φ (v,t) ∈ O := fun v hv t ht =>
    buf (cutEndWindow_subset_cthickening F i ν hs tube H j
      (collar_mem_window F i ν hs tube H j C le_rfl hv ht))
  have ball : ∀ {v : normalHyperplane (capAxis i j)}, ‖v‖ ≤ R → v ∈ closedBall (0 : _) R :=
    fun h => by rwa [mem_closedBall,dist_zero_right]
  have shell : ∀ v : normalHyperplane (capAxis i j), ‖v‖ ≤ R + r₁ →
      ∀ t ∈ Icc (c*b - ℓ) (31*b/1024), (Φ (v,t) ∈ O \ interior D'.image ↔ ‖v‖ ≤ R) := by
    intro v near t ht
    have tI : t ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    constructor
    · intro mem
      by_contra far
      exact mem.2 (ann v (lt_of_not_ge far) near t ⟨by linarith [ht.1],ht.2⟩)
    · intro hv
      exact ⟨inO v (ball hv) t tI,out v (ball hv) t tI ht.1⟩
  have inWindow : ∀ z ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) (R + r₁) ×ˢ
      Icc (-(31*b/1024)) (31*b/1024)), z ∈ O := by
    rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hv
    exact buf (cutEndWindow_subset_cthickening F i ν hs tube H j (motion.window v hv t ht))
  have imgO : Θ '' O = O := by
    apply Subset.antisymm
    · rintro _ ⟨z,zO,rfl⟩
      by_cases inBox : z ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) (R + r₁) ×ˢ
          Icc (-(31*b/1024)) (31*b/1024))
      · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := inBox
        obtain ⟨t',ht',eq⟩ := motion.fiber v (by rwa [mem_closedBall,dist_zero_right] at hv) t ht
        rw [eq]
        exact inWindow _ ⟨(v,t'),⟨hv,ht'⟩,rfl⟩
      · rw [motion.fixed z inBox]
        exact zO
    · intro y yO
      obtain ⟨z,rfl⟩ := motion.bijective.2 y
      refine ⟨z,?_,rfl⟩
      by_cases inBox : z ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) (R + r₁) ×ˢ
          Icc (-(31*b/1024)) (31*b/1024))
      · exact inWindow z inBox
      · rw [motion.fixed z inBox] at yO
        exact yO
  have intEq : interior D'.image = Θ '' interior D.image :=
    disk_comp_interior hD' motion.bijective.1.injOn
  have shellEq : O \ interior D'.image = Θ '' (O \ interior D.image) :=
    calc O \ interior D'.image = Θ '' O \ Θ '' interior D.image := by rw [imgO,intEq]
      _ = Θ '' (O \ interior D.image) := (image_sdiff motion.bijective.1 _ _).symm
  refine ⟨r₁,hr₁,Θ,motion,D',hD',⟨shell,?_,?_,off,offInt⟩,shellEq⟩
  · intro v near t ht
    by_cases hv : ‖v‖ ≤ R
    · exact inn v (ball hv) t ⟨by linarith [ht.1],by linarith [ht.2]⟩ ht.2
    · exact ann v (lt_of_not_ge hv) near t ⟨ht.1,by linarith [ht.2]⟩
  · intro χ bound sel v hv t ht
    have tI : t ∈ Ioo (-(b/32)) (b/32) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have nv : ‖v‖ ≤ R := by rwa [mem_closedBall,dist_zero_right] at hv
    refine ⟨(lowered_iff_rounded_wide F i ν hs tube H j C hc128 bound sel hv tI).mpr ?_,
      (shell v (by linarith) t ⟨ht.1,by linarith [ht.2]⟩).mpr nv⟩
    exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith [ht.2])
      (C.wall_nonpos F i ν hs tube H.hc0 hb hv tI) (Or.inl ht.2)

end Collar

/-- **The rounded end filling and the same filling with its cut lowered.**
For the smoothing parameter `c ≤ 1/256` and a drop `0 ≤ ℓ ≤ b/100`, the
fixed cut collar of end `j`, the rounded filling `D` of the original filling
`I` with its comparison and exact description, and a smooth disk `D'` which
is `D` with its cut lowered by `ℓ`. -/
theorem exists_end_rounding_lowered {ρ : ℝ} (hρ : 0 < ρ) (small : ρ ≤ b/2/16384)
    (hc : c ≤ 1/256) (I : SmoothDiskEmbedding (m+1))
    (init : I.image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ) {O : Set (Ambient (m+1))}
    (buf : cthickening b (capImage F i j) ⊆ O)
    (front : frontier (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) =
      {y | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ y = b/2})
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hℓb : ℓ ≤ b/100) :
    ∃ R > 0, ∃ Φ : normalHyperplane (capAxis i j) × ℝ → Ambient (m+1),
      ContDiff ℝ ∞ Φ ∧ CutCollar F i ν hs tube j b c (b/32) R Φ ∧
      ∃ D : SmoothDiskEmbedding (m+1), EndRounding F i ν hs tube j b c O I.image D.image ∧
        EndExact F i ν hs tube j b c (faceBody F i j (b/2) ρ (half_pos H.hb) hρ) D.image ∧
        ∃ r₁ > 0, ∃ Θ : Ambient (m+1) → Ambient (m+1),
          RecutMotion F i ν hs tube j b c R r₁ Φ Θ ∧
          ∃ D' : SmoothDiskEmbedding (m+1), (∀ x, D'.map x = Θ (D.map x)) ∧
            LoweredEnd F i ν hs tube j b c ℓ R r₁ Φ O D.image D'.image ∧
            O \ interior D'.image = Θ '' (O \ interior D.image) := by
  obtain ⟨R,hR,Φ,hΦ,C⟩ := exists_fixed_cut_collar F i ν hs tube H j
  obtain ⟨D,rounding,exact⟩ := exists_end_rounding_exact F i ν hs tube H j hρ small
    (by linarith) I init buf front
  obtain ⟨r₁,hr₁,Θ,motion,D',lowered⟩ :=
    exists_lowered_end_slab F i ν hs tube H j C hΦ hR hc buf D exact hℓ hℓb
  exact ⟨R,hR,Φ,hΦ,C,D,rounding,exact,r₁,hr₁,Θ,motion,D',lowered⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_lowered_end_slab,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_end_rounding_lowered] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
