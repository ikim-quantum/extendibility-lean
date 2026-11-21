import ExtendibilityPaper.SectionNine.ReverseUniformCompletedArmRecipe

/-! # The fillet of a rounded normal tube and the isotropic choice of its height

The rounded normal tube `roundedTube η b ρ ℓ` differs from the sharp tube
over the cap only where the squared stereographic radius exceeds `ρ^2*(1-η)`
and the normal height exceeds `ℓ*(b-η)`. With `b = 1` and `ℓ = a` the normal
extent of this fillet is `a*η`. For a cap of the replacement lens `η` is
comparable to `a` divided by the size of the lens, so the fillet is much
flatter in the normal direction than it is wide, and no reach proportional
to `a` can be expected for that shape. With `b = κ*η` and `ℓ = a/(κ*η)` the
faces stay at height `±a` and the fillet has normal extent `a/κ`.

The arm identities, the separation and the strength ordering use only the
two inclusions between the hole and the sharp tubes over the cap and over
its flat part. They are proved here for every such hole, so the rounding
remains a free choice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore ReverseCompletedArm

section Cylinder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The standard rounded cylinder contains the whole unit cylinder up to
height `b-η`. Its side is straight there. -/
theorem mem_standardRoundedCylinder_of_side {η b : ℝ} (hη : 0 < η) (hb : 4*η ≤ b)
    {p : WithLp 2 (E × ℝ)} (hz : ‖p.fst‖ ≤ 1) (hy : |p.snd| ≤ b - η) :
    p ∈ standardRoundedCylinder η b := by
  change smoothMaximum η (‖p.fst‖^2-1) (smoothMaximum η (0-b-p.snd) (p.snd-0-b)) ≤ 0
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hz2 : ‖p.fst‖^2 ≤ 1 := by nlinarith [norm_nonneg p.fst]
  have hin : smoothMaximum η (0-b-p.snd) (p.snd-0-b) ≤ -η := by
    by_cases h : η ≤ |(0-b-p.snd) - (p.snd-0-b)|
    · rw [smoothMaximum_eq_max hη h]
      exact max_le (by linarith) (by linarith)
    · have h2 := smoothMaximum_le_max_add hη (0-b-p.snd) (p.snd-0-b)
      have h3 : |(0-b-p.snd) - (p.snd-0-b)| < η := not_le.mp h
      rw [show (0-b-p.snd) - (p.snd-0-b) = -(2*p.snd) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 2)] at h3
      have hm : max (0-b-p.snd) (p.snd-0-b) ≤ |p.snd| - b :=
        max_le (by linarith [neg_le_abs p.snd]) (by linarith [le_abs_self p.snd])
      linarith
  exact smoothMaximum_nonpos hη (by linarith) (by linarith) (by linarith)

end Cylinder

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)

local notation "Tube" => WorkingCollar.normalTube F.toImmersedRegion normal
local notation "T" => F.stereographicNormalMap normal n hn

section Fillet

/-- The wall of the rounded tube is the straight normal wall over the rim
of the cap up to height `ℓ*(b-η)`. -/
theorem side_subset_roundedTube {η b ρ ℓ : ℝ} (hη : 0 < η) (hb : 4*η ≤ b) (hρ : 0 < ρ)
    (hℓ : 0 < ℓ) :
    T '' (closedBall 0 ρ ×ˢ Icc (-(ℓ*(b-η))) (ℓ*(b-η))) ⊆ roundedTube F normal n hn η b ρ ℓ := by
  rintro _ ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩
  refine ⟨WithLp.toLp 2 (ρ⁻¹ • v, ℓ⁻¹ * t),?_,?_⟩
  · apply mem_standardRoundedCylinder_of_side hη hb
    · change ‖ρ⁻¹ • v‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), inv_mul_le_iff₀ hρ, mul_one]
      exact mem_closedBall_zero_iff.mp hv
    · change |ℓ⁻¹ * t| ≤ b - η
      rw [abs_mul, abs_of_pos (inv_pos.mpr hℓ), inv_mul_le_iff₀ hℓ]
      exact abs_le.mpr ht
  · change T (ρ • (ρ⁻¹ • v), ℓ * (ℓ⁻¹ * t)) = _
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]

/-- The anisotropy of the height-one recipe. The wall of `roundedTube η 1 ρ a`
is straight up to height `a*(1-η)`, so its fillet has normal extent at most
`a*η` whatever its tangential width. -/
theorem heightOne_side {η ρ a : ℝ} (hη : 0 < η) (hη4 : 4*η ≤ 1) (hρ : 0 < ρ) (ha : 0 < a) :
    T '' (closedBall 0 ρ ×ˢ Icc (-(a*(1-η))) (a*(1-η))) ⊆ roundedTube F normal n hn η 1 ρ a :=
  side_subset_roundedTube F normal n hn hη hη4 hρ ha

/-- With height `κ*η` in the model and normal scale `a/(κ*η)` the wall is
straight up to height `a*(1-1/κ)`. The fillet has normal extent `a/κ`,
independent of `η`. -/
theorem isotropic_side {η ρ a κ : ℝ} (hη : 0 < η) (hκ : 4 ≤ κ) (hρ : 0 < ρ) (ha : 0 < a) :
    T '' (closedBall 0 ρ ×ˢ Icc (-(a*(1-1/κ))) (a*(1-1/κ))) ⊆
      roundedTube F normal n hn η (κ*η) ρ (a/(κ*η)) := by
  have hκ0 : 0 < κ := by linarith
  have h := side_subset_roundedTube F normal n hn (b := κ*η) (ℓ := a/(κ*η)) hη
    (by nlinarith) hρ (by positivity)
  have e : a/(κ*η)*(κ*η-η) = a*(1-1/κ) := by field_simp
  rwa [e] at h

end Fillet

section Sandwich

/-- A hole between the sharp normal tubes of height `a` over the flat part
of a cap and over the whole cap. -/
structure HoleSandwich (a ρ η : ℝ) (H : Set (Ambient d)) : Prop where
  inner : T '' ({v | ‖v‖^2 ≤ ρ^2*(1-η)} ×ˢ Icc (-a) a) ⊆ H
  outer : H ⊆ T '' (closedBall 0 ρ ×ˢ Icc (-a) a)

/-- Every rounded tube whose normal scale times model height is `a` lies
between the two sharp tubes. -/
theorem roundedTube_sandwich {η b ρ ℓ a : ℝ} (hη : 0 < η) (hb : 4*η ≤ b) (hρ : 0 < ρ)
    (hℓ : 0 < ℓ) (hab : ℓ*b = a) :
    HoleSandwich F normal n hn a ρ η (roundedTube F normal n hn η b ρ ℓ) := by
  constructor
  · have h := subset_roundedTube F normal n hn (b := b) hη hb hρ hℓ
    rwa [hab] at h
  · have h := roundedTube_subset F normal n hn (b := b) hη hρ hℓ
    rwa [hab] at h

variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable {a δ s ρ η : ℝ} {H : Set (Ambient d)}

include hTube in
theorem sandwich_gap (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (K : CapControl F n hn a δ s ρ η) (S : HoleSandwich F normal n hn a ρ η H) :
    ∀ x ∈ collar F a \ H, infDist x (farPatch F n) + δ < infDist x (nearPatch F n) := by
  rintro x ⟨hx,hxH⟩
  rw [collar_eq_tube F normal a] at hx
  obtain ⟨⟨p,t⟩,⟨_,ht⟩,rfl⟩ := hx
  have hout : ∀ v : normalHyperplane n, ‖v‖^2 ≤ ρ^2*(1-η) → inverseStereoSphere n hn v ≠ p := by
    intro v hv hvp
    apply hxH
    apply S.inner
    refine ⟨(v,t),⟨hv,⟨ht.1.le,ht.2.le⟩⟩,?_⟩
    rw [SmoothDiskEmbedding.stereographicNormalMap_eq_normalTube, hvp]
  have hside : F.boundaryMap p ∈ farPatch F n := by
    refine ⟨p,?_,rfl⟩
    by_contra hpos
    have hpos' : 0 ≤ ⟪n,p.val⟫_ℝ := (not_le.mp hpos).le
    have hp1 : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    apply hout (hemisphereStereo n hn p.val)
    · have h1 := norm_hemisphereStereo_le_one n hn hp1 hpos'
      have h2 : ‖hemisphereStereo n hn p.val‖^2 ≤ 1 := by
        nlinarith [norm_nonneg (hemisphereStereo n hn p.val)]
      exact h2.trans K.flat
    · exact Subtype.ext (inverseStereo_hemisphereStereo n hn hp1 hpos')
  exact tube_gap F normal hTube hR h8 hδ K.margin K.s_nonneg (abs_lt.mpr ht)
    (nearPatch_subset F n) (isCompact_nearPatch F n) (nearPatch_nonempty F n hn) p hside
    (K.far p hout)

include hTube in
theorem sandwich_near (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R)
    (K : CapControl F n hn a δ s ρ η) (S : HoleSandwich F normal n hn a ρ η H) :
    collar F a ∩ H ⊆ thickening (2*a) (nearPatch F n) := by
  rintro x ⟨hx,hxH⟩
  obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := S.outer hxH
  have habs : |t| ≤ a := abs_le.mpr ht
  have hd := tube_infDist F normal hTube (inverseStereoSphere n hn v) t (by linarith)
  change Tube (inverseStereoSphere n hn v,t) ∈ collar F a at hx
  change Tube (inverseStereoSphere n hn v,t) ∈ _
  have hlt : |t| < a := by
    rw [← hd]
    exact (mem_thickening_iff_infDist_lt ⟨_,mem_range_self (inverseStereoSphere n hn v)⟩).mp hx
  exact tube_near F normal hTube hR ha h8 hlt (nearPatch_subset F n) (isCompact_nearPatch F n)
    (nearPatch_nonempty F n hn) _ (K.near v (mem_closedBall_zero_iff.mp hv))

theorem sandwich_subset_cthickening (S : HoleSandwich F normal n hn a ρ η H) :
    H ⊆ cthickening a (range F.boundaryMap) := by
  intro x hxH
  obtain ⟨⟨v,t⟩,⟨_,ht⟩,rfl⟩ := S.outer hxH
  change Tube (inverseStereoSphere n hn v,t) ∈ _
  apply mem_cthickening_of_dist_le _ (F.boundaryMap (inverseStereoSphere n hn v)) _ _
    (mem_range_self _)
  rw [tube_dist_foot F normal]
  exact abs_le.mpr ht

include hTube in
theorem interior_sandwich_subset_collar (ha : 0 < a) (haR : a < R)
    (S : HoleSandwich F normal n hn a ρ η H) : interior H ⊆ collar F a := by
  intro x hx
  obtain ⟨⟨v,t⟩,⟨_,ht⟩,rfl⟩ := S.outer (interior_subset hx)
  set p := inverseStereoSphere n hn v with hp
  change Tube (p,t) ∈ interior H at hx
  change Tube (p,t) ∈ collar F a
  have hbound : ∀ y ∈ H, infDist y (range F.boundaryMap) ≤ a := by
    intro y hy
    obtain ⟨⟨w,u⟩,⟨_,hu⟩,rfl⟩ := S.outer hy
    change infDist (Tube (inverseStereoSphere n hn w,u)) (range F.boundaryMap) ≤ a
    rw [tube_infDist F normal hTube _ u (lt_of_le_of_lt (abs_le.mpr hu) haR)]
    exact abs_le.mpr hu
  by_cases hlt : |t| < a
  · rw [collar_eq_tube F normal a]
    exact ⟨(p,t),⟨mem_univ _,abs_lt.mp hlt⟩,rfl⟩
  · exfalso
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    set m := min (ε/2) ((R-a)/2) with hm
    have hm0 : 0 < m := lt_min (half_pos hε) (by linarith)
    have hmε : m < ε := (min_le_left _ _).trans_lt (by linarith)
    have hmR : a + m < R := by
      have := min_le_right (ε/2) ((R-a)/2)
      linarith
    have hta : |t| = a := le_antisymm (abs_le.mpr ht) (not_lt.mp hlt)
    have step (t' : ℝ) (habs : |t'| = a + m) (hdist : |t' - t| = m) : False := by
      have hy : Tube (p,t') ∈ H := by
        apply hball
        rw [mem_ball, dist_eq_norm]
        change ‖F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p)‖ < ε
        rw [show F.boundaryMap p + t' • normal.map p - (F.boundaryMap p + t • normal.map p) =
          (t' - t) • normal.map p by rw [sub_smul]; abel, norm_smul, normal.norm_one,
          Real.norm_eq_abs, mul_one, hdist]
        exact hmε
      have h1 := hbound _ hy
      rw [tube_infDist F normal hTube p t' (by rw [habs]; exact hmR), habs] at h1
      linarith
    rcases abs_eq (by linarith : (0:ℝ) ≤ a) |>.mp hta with h | h
    · refine step (a + m) (abs_of_pos (by linarith)) ?_
      rw [h, add_sub_cancel_left, abs_of_pos hm0]
    · refine step (-(a + m)) (by rw [abs_neg, abs_of_pos (by linarith)]) ?_
      rw [h, show -(a + m) - -a = -m by ring, abs_neg, abs_of_pos hm0]

end Sandwich

section Assembly
variable (i : Fin d)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ s₁ ρ₁ η₁ s₂ ρ₂ η₂ : ℝ}

local notation "e" => EuclideanSpace.single i (1:ℝ)

include hTube in
/-- Both completed arms for any two smooth disks lying between the sharp
tubes over two controlled caps. The rounding of the disks does not enter. -/
theorem completedArms_of_sandwich (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (Ku : CapControl F (e : Ambient d) (norm_pole i) a δ s₁ ρ₁ η₁)
    (Kl : CapControl F (-(e : Ambient d)) (norm_neg_pole i) a δ s₂ ρ₂ η₂)
    (Gu Gl : SmoothDiskEmbedding d)
    (Su : HoleSandwich F normal (e : Ambient d) (norm_pole i) a ρ₁ η₁ Gu.image)
    (Sl : HoleSandwich F normal (-(e : Ambient d)) (norm_neg_pole i) a ρ₂ η₂ Gl.image) :
    ∃ q : Configuration (Ambient d), CompletedArms F i a δ
      (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R/4) hc) q Gu Gl := by
  have haR : a < R := by linarith
  have haR4 : a ≤ R/4 := by linarith
  have hB : ∀ x ∈ collar F a \ Gu.image, patchDifference F i x < -δ := by
    intro x hx
    have h := sandwich_gap F normal (e : Ambient d) (norm_pole i) hTube hR ha h8 hδ Ku Su x hx
    rw [farPatch_pole, nearPatch_pole] at h
    unfold patchDifference
    linarith
  have hD : ∀ x ∈ collar F a \ Gl.image, δ < patchDifference F i x := by
    intro x hx
    have h := sandwich_gap F normal (-(e : Ambient d)) (norm_neg_pole i) hTube hR ha h8 hδ Kl Sl
      x hx
    rw [farPatch_neg_pole, nearPatch_neg_pole] at h
    unfold patchDifference
    linarith
  have cover : collar F a ⊆ Gu.image ∪ Gl.image := by
    intro x hx
    by_contra hcon
    rw [mem_union, not_or] at hcon
    linarith [hB x ⟨hx,hcon.1⟩, hD x ⟨hx,hcon.2⟩]
  let q := armConfiguration F i a Gu.image Gl.image cover
  have hsep := armConfiguration_separated F i cover hB hD
  have hcut := armConfiguration_occupiedCut F i cover hB hD ha haR4 normal hR hTube hc
  have hup : collar F a ∩ Gu.image ⊆ thickening (2*a) (F.upperPatch i) := by
    rw [← nearPatch_pole]
    exact sandwich_near F normal (e : Ambient d) (norm_pole i) hTube hR ha h8 Ku Su
  have hlo : collar F a ∩ Gl.image ⊆ thickening (2*a) (F.lowerPatch i) := by
    rw [← nearPatch_neg_pole]
    exact sandwich_near F normal (-(e : Ambient d)) (norm_neg_pole i) hTube hR ha h8 Kl Sl
  have hsupp : q.support = (F.configuration i a).support := armConfiguration_support F i cover
  have hcollar : collar F a ⊆ q.support := by
    rw [hsupp, F.configuration_support i a]
    exact subset_union_right
  have hclosed : cthickening a (range F.boundaryMap) ⊆ closure q.support := by
    rw [← closure_thickening ha]
    exact closure_mono hcollar
  have hintu : interior Gu.image ⊆ collar F a :=
    interior_sandwich_subset_collar F normal (e : Ambient d) (norm_pole i) hTube ha haR Su
  have hintl : interior Gl.image ⊆ collar F a :=
    interior_sandwich_subset_collar F normal (-(e : Ambient d)) (norm_neg_pole i) hTube ha haR Sl
  refine ⟨q,?_⟩
  exact {
    core := rfl
    support := hsupp
    stronger := armConfiguration_stronger F i cover (by linarith) hup hlo
    separated := hsep
    occupied := hcut
    overlap := hcut.closed_overlap (by positivity) (fun x hx y hy => by
      have h := hsep x hx y hy
      linarith)
    upper_trace := (armConfiguration_discardedSide F i cover).symm
    lower_trace := (armConfiguration_input F i cover).symm
    upper_hole := (sandwich_subset_cthickening F normal (e : Ambient d) (norm_pole i) Su).trans
      hclosed
    lower_hole := (sandwich_subset_cthickening F normal (-(e : Ambient d)) (norm_neg_pole i)
      Sl).trans hclosed
    upper_interior := hintu.trans hcollar
    lower_interior := hintl.trans hcollar
    lower_arm := fun Y hY => completedArm_lower F i cover hintu hY
    upper_arm := fun Y hY => completedArm_upper F i cover hintl hY }

end Assembly

end ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.side_subset_roundedTube,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.isotropic_side,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.roundedTube_sandwich,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArmTameness.completedArms_of_sandwich] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
