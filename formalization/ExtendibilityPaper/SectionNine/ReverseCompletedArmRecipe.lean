import ExtendibilityPaper.SectionNine.ReverseCompletedArmMetric

/-! # Both completed arms of the reverse bridge in Theorem 9.13

For a tame smooth disk the two holes are the rounded normal tubes over two
stereographic caps, one about each pole of the marked coordinate. Each is
the image of a smooth disk embedding. The collar outside the first hole is
the attaching region `B`, the collar outside the second is `D`, and their
common part of the collar is erased. Each completed arm, the closed
attaching region together with the core and the annular material outside
the support, is then exactly the complement of the open hole.

The cap conditions are supplied in two ways. A compactness argument gives
them for every tame disk with some positive separation. For a prescribed
separation they are stated as hypotheses on the two caps. The last theorem
applies the construction to the smooth replacement of an actual standard
recipe at the selected physical scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArm
open ExtendibilityPaper.Geometry RoundBall MicroRecipe ReverseParallelCore

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

local notation "e" => EuclideanSpace.single i (1:ℝ)

theorem norm_pole : ‖(e : Ambient d)‖ = 1 := by simp

theorem norm_neg_pole : ‖-(e : Ambient d)‖ = 1 := by simp

theorem nearPatch_pole : nearPatch F (e : Ambient d) = F.upperPatch i := by
  unfold nearPatch SmoothDiskEmbedding.upperPatch
  congr 1
  ext x
  change 0 ≤ ⟪(e : Ambient d),x.val⟫_ℝ ↔ 0 ≤ x.val i
  simp [EuclideanSpace.inner_single_left]

theorem farPatch_pole : farPatch F (e : Ambient d) = F.lowerPatch i := by
  unfold farPatch SmoothDiskEmbedding.lowerPatch
  congr 1
  ext x
  change ⟪(e : Ambient d),x.val⟫_ℝ ≤ 0 ↔ x.val i ≤ 0
  simp [EuclideanSpace.inner_single_left]

theorem nearPatch_neg_pole : nearPatch F (-(e : Ambient d)) = F.lowerPatch i := by
  unfold nearPatch SmoothDiskEmbedding.lowerPatch
  congr 1
  ext x
  change 0 ≤ ⟪-(e : Ambient d),x.val⟫_ℝ ↔ x.val i ≤ 0
  simp [EuclideanSpace.inner_single_left]

theorem farPatch_neg_pole : farPatch F (-(e : Ambient d)) = F.upperPatch i := by
  unfold farPatch SmoothDiskEmbedding.upperPatch
  congr 1
  ext x
  change ⟪-(e : Ambient d),x.val⟫_ℝ ≤ 0 ↔ 0 ≤ x.val i
  simp [EuclideanSpace.inner_single_left]

/-- The two completed arms of a configuration `q` relative to a smooth disk
`F` at thickness `a`. The disks `Gu` and `Gl` are the holes over the upper
and lower patches, `J` parametrizes the core, and `δ` is the separation of
the two attaching regions. -/
structure CompletedArms (a δ : ℝ) (J : SmoothDiskEmbedding d) (q : Configuration (Ambient d))
    (Gu Gl : SmoothDiskEmbedding d) : Prop where
  core : q.C = (F.configuration i a).C
  support : q.support = (F.configuration i a).support
  stronger : Configuration.Stronger q (F.configuration i (2*a))
  separated : ∀ x ∈ q.B, ∀ y ∈ q.D, δ < dist x y
  occupied : OccupiedCut J i q (4*δ)
  overlap : closure (q.B ∪ lowerBody J i) ∩ closure (q.D ∪ upperBody J i) =
    ReverseParallelCore.cut J i
  upper_trace : thickening a (range F.boundaryMap) ∩ Gu.image = q.D ∪ q.E
  lower_trace : thickening a (range F.boundaryMap) ∩ Gl.image = q.B ∪ q.E
  upper_hole : Gu.image ⊆ closure q.support
  lower_hole : Gl.image ⊆ closure q.support
  upper_interior : interior Gu.image ⊆ q.support
  lower_interior : interior Gl.image ⊆ q.support
  lower_arm : ∀ Y, closure q.support ⊆ Y →
    Y \ interior Gu.image = (Y \ q.support) ∪ closure q.B ∪ q.C
  upper_arm : ∀ Y, closure q.support ⊆ Y →
    Y \ interior Gl.image = (Y \ q.support) ∪ closure q.D ∪ q.C

section Assembly
variable (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable {a δ s₁ ρ₁ η₁ s₂ ρ₂ η₂ : ℝ}

include hTube hc in
/-- Two controlled caps give both completed arms. The holes are the rounded
normal tubes over the caps, each the image of a smooth disk embedding. -/
theorem completedArms_of_capControl (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R) (hδ : 0 < δ)
    (Ku : CapControl F (e : Ambient d) (norm_pole i) a δ s₁ ρ₁ η₁)
    (Kl : CapControl F (-(e : Ambient d)) (norm_neg_pole i) a δ s₂ ρ₂ η₂) :
    ∃ (Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)),
      Gu.image = hole F normal (e : Ambient d) (norm_pole i) a ρ₁ η₁ ∧
      Gl.image = hole F normal (-(e : Ambient d)) (norm_neg_pole i) a ρ₂ η₂ ∧
      CompletedArms F i a δ
        (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R/4) hc) q Gu Gl := by
  have haR : a < R := by linarith
  have haR4 : a ≤ R/4 := by linarith
  obtain ⟨Gu,hGu⟩ := exists_roundedTube_disk F normal (e : Ambient d) (norm_pole i) hc hTube
    Ku.eta_pos Ku.eta_small (by linarith [Ku.eta_small] : 4*η₁ ≤ 1) Ku.radius_pos ha
    (by linarith : a*1 < R)
  obtain ⟨Gl,hGl⟩ := exists_roundedTube_disk F normal (-(e : Ambient d)) (norm_neg_pole i) hc hTube
    Kl.eta_pos Kl.eta_small (by linarith [Kl.eta_small] : 4*η₂ ≤ 1) Kl.radius_pos ha
    (by linarith : a*1 < R)
  have hB : ∀ x ∈ collar F a \ Gu.image, patchDifference F i x < -δ := by
    intro x hx
    rw [hGu] at hx
    have h := hole_gap F normal hTube (e : Ambient d) (norm_pole i) hR ha h8 hδ Ku x hx
    rw [farPatch_pole, nearPatch_pole] at h
    unfold patchDifference
    linarith
  have hD : ∀ x ∈ collar F a \ Gl.image, δ < patchDifference F i x := by
    intro x hx
    rw [hGl] at hx
    have h := hole_gap F normal hTube (-(e : Ambient d)) (norm_neg_pole i) hR ha h8 hδ Kl x hx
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
    rw [hGu, ← nearPatch_pole]
    exact hole_near F normal hTube (e : Ambient d) (norm_pole i) hR ha h8 Ku
  have hlo : collar F a ∩ Gl.image ⊆ thickening (2*a) (F.lowerPatch i) := by
    rw [hGl, ← nearPatch_neg_pole]
    exact hole_near F normal hTube (-(e : Ambient d)) (norm_neg_pole i) hR ha h8 Kl
  have hsupp : q.support = (F.configuration i a).support := armConfiguration_support F i cover
  have hcollar : collar F a ⊆ q.support := by
    rw [hsupp, F.configuration_support i a]
    exact subset_union_right
  have hclosed : cthickening a (range F.boundaryMap) ⊆ closure q.support := by
    rw [← closure_thickening ha]
    exact closure_mono hcollar
  have hintu : interior Gu.image ⊆ collar F a := by
    rw [hGu]
    exact interior_hole_subset_collar F normal hTube (e : Ambient d) (norm_pole i) ha haR
      Ku.eta_pos Ku.radius_pos
  have hintl : interior Gl.image ⊆ collar F a := by
    rw [hGl]
    exact interior_hole_subset_collar F normal hTube (-(e : Ambient d)) (norm_neg_pole i) ha haR
      Kl.eta_pos Kl.radius_pos
  refine ⟨Gu,Gl,q,hGu,hGl,?_⟩
  refine {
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
    upper_hole := ?_
    lower_hole := ?_
    upper_interior := hintu.trans hcollar
    lower_interior := hintl.trans hcollar
    lower_arm := fun Y hY => completedArm_lower F i cover hintu hY
    upper_arm := fun Y hY => completedArm_upper F i cover hintl hY }
  · rw [hGu]
    exact (hole_subset_cthickening F normal (e : Ambient d) (norm_pole i) ha Ku.eta_pos
      Ku.radius_pos).trans hclosed
  · rw [hGl]
    exact (hole_subset_cthickening F normal (-(e : Ambient d)) (norm_neg_pole i) ha Kl.eta_pos
      Kl.radius_pos).trans hclosed

/-- The margin of a cap controlled at distance `7a/8` allows the separation
`a/4` of the buffered recipe. -/
theorem capControl_margin_quarter (a : ℝ) : 2*a*(a/4)+(a/4)^2 ≤ 3/4*(7/8*a)^2 := by
  nlinarith [sq_nonneg a]

include hTube hc in
/-- The uniform form. If both caps are controlled with the separation `a/4`,
the two attaching regions are at distance more than `a/4`, and the cut of
the occupied tube has the rim clearance `a/8` of the buffered recipe. -/
theorem completedArms_of_capControl_quarter (hR : 0 < R) (ha : 0 < a) (h8 : 8*a ≤ R)
    (Ku : CapControl F (e : Ambient d) (norm_pole i) a (a/4) s₁ ρ₁ η₁)
    (Kl : CapControl F (-(e : Ambient d)) (norm_neg_pole i) a (a/4) s₂ ρ₂ η₂) :
    ∃ (Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)),
      OccupiedCut (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R/4) hc) i q a ∧
      CompletedArms F i a (a/4)
        (F.smoothInnerDisk normal hR hTube ha (by linarith : a ≤ R/4) hc) q Gu Gl := by
  obtain ⟨Gu,Gl,q,_,_,H⟩ := completedArms_of_capControl F i normal hTube hc hR ha h8
    (by positivity : 0 < a/4) Ku Kl
  refine ⟨Gu,Gl,q,?_,H⟩
  have h := H.occupied
  rwa [show 4*(a/4) = a by ring] at h

end Assembly

section Compactness
variable (n : Ambient d) (hn : ‖n‖ = 1)

/-- Every smooth disk admits a controlled cap about any pole. The distance
`s` is positive and every sufficiently small separation is allowed. -/
theorem exists_capControl {a : ℝ} (ha : 0 < a) :
    ∃ s ρ η : ℝ, 0 < s ∧ ∀ δ : ℝ, 2*a*δ+δ^2 ≤ 3/4*s^2 → CapControl F n hn a δ s ρ η := by
  let A := nearPatch F n
  have hAc : IsCompact A := isCompact_nearPatch F n
  have hAne : A.Nonempty := nearPatch_nonempty F n hn
  -- the cap radius
  let g : normalHyperplane n → ℝ := fun v => infDist (F.stereographicBoundaryParam n hn v) A
  have hg : Continuous g :=
    (continuous_infDist_pt A).comp (F.contDiff_stereographicBoundaryParam n hn).continuous
  have hU : IsOpen {v | g v < 3/2*a} := isOpen_lt hg continuous_const
  have hball : closedBall (0 : normalHyperplane n) 1 ⊆ {v | g v < 3/2*a} := by
    intro v hv
    have hmem : F.stereographicBoundaryParam n hn v ∈ A := by
      change _ ∈ F.boundaryMap '' {x : Boundary d | 0 ≤ ⟪n,x.val⟫_ℝ}
      rw [← F.image_stereographicBoundaryParam_closedBall n hn]
      exact mem_image_of_mem _ hv
    change infDist _ A < 3/2*a
    rw [infDist_zero_of_mem hmem]
    positivity
  obtain ⟨ε,hε,hthick⟩ := (isCompact_closedBall (0 : normalHyperplane n) 1).exists_thickening_subset_open
    hU hball
  rw [thickening_closedBall hε zero_le_one] at hthick
  let ρ := 1 + ε/2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ2 : 1 < ρ^2 := by nlinarith
  let η := min (1/8) ((ρ^2-1)/(2*ρ^2))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hη8 : η ≤ 1/8 := min_le_left _ _
  have hηρ : ρ^2*η ≤ (ρ^2-1)/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/8) ((ρ^2-1)/(2*ρ^2)))
      (by positivity : (0:ℝ) ≤ ρ^2)
    have he : ρ^2*((ρ^2-1)/(2*ρ^2)) = (ρ^2-1)/2 := by field_simp
    rw [he] at h
    exact h
  let r := ρ^2*(1-η)
  have hr1 : 1 < r := by dsimp [r]; nlinarith
  -- the far part of the sphere
  let c := (1-r)/(1+r)
  have hc0 : c < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hc1 : -1 ≤ c := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  let K : Set (Boundary d) := {p | ⟪n,p.val⟫_ℝ ≤ c}
  have hKc : IsCompact K :=
    (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).isCompact
  have hKne : K.Nonempty := by
    refine ⟨⟨-n,mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, hn])⟩,?_⟩
    change ⟪n,-n⟫_ℝ ≤ c
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hn]
    linarith
  let h : Boundary d → ℝ := fun p => infDist (F.boundaryMap p) A
  have hh : Continuous h := (continuous_infDist_pt A).comp F.boundaryMap.contMDiff.continuous
  obtain ⟨p₀,hp₀,hmin⟩ := hKc.exists_isMinOn hKne hh.continuousOn
  have hpos : 0 < h p₀ := by
    apply (hAc.isClosed.notMem_iff_infDist_pos hAne).mp
    rintro ⟨x,hx,hxp⟩
    have hx' : (0:ℝ) ≤ ⟪n,x.val⟫_ℝ := hx
    have hp' : ⟪n,p₀.val⟫_ℝ ≤ c := hp₀
    rw [F.boundaryMap_injective hxp] at hx'
    linarith
  refine ⟨h p₀,ρ,η,hpos,fun δ hδ => ?_⟩
  refine ⟨hη0,hη8,hρ0,hr1.le,hδ,hpos.le,?_,?_⟩
  · intro p hout
    have hpK : p ∈ K := by
      by_contra hcon
      have hlt : c < ⟪n,p.val⟫_ℝ := not_le.mp hcon
      have hp1 : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
      have hd : 0 < 1+⟪n,p.val⟫_ℝ := by linarith
      obtain ⟨hinv,hnorm⟩ := inverseStereo_hemisphereStereo_of_pos n hn hp1 hd
      apply hout (hemisphereStereo n hn p.val) _ (Subtype.ext hinv)
      rw [hnorm, div_le_iff₀ hd]
      have hlt' : (1-r)/(1+r) < ⟪n,p.val⟫_ℝ := hlt
      rw [div_lt_iff₀ (by linarith)] at hlt'
      change 1-⟪n,p.val⟫_ℝ ≤ r*(1+⟪n,p.val⟫_ℝ)
      nlinarith
    exact hmin hpK
  · intro v hv
    have hmem : v ∈ ball (0 : normalHyperplane n) (ε+1) := by
      rw [mem_ball_zero_iff]
      have hv' : ‖v‖ ≤ 1 + ε/2 := hv
      linarith
    exact (hthick hmem).le

end Compactness

section Tame
variable {a R : ℝ}

/-- Both completed arms for a tame smooth disk. The holes are smoothly
embedded disks. The separation is some positive number depending on the
disk. -/
theorem exists_completedArms (ha : 0 < a) (h8 : 8*a ≤ R) (htame : F.IsTameBoundary R) :
    ∃ (J Gu Gl : SmoothDiskEmbedding d) (q : Configuration (Ambient d)) (δ : ℝ),
      0 < δ ∧ J.image = q.C ∧ CompletedArms F i a δ J q Gu Gl := by
  obtain ⟨hR,normal,hc,hTube⟩ := htame
  obtain ⟨s₁,ρ₁,η₁,hs₁,K₁⟩ := exists_capControl F (e : Ambient d) (norm_pole i) ha
  obtain ⟨s₂,ρ₂,η₂,hs₂,K₂⟩ := exists_capControl F (-(e : Ambient d)) (norm_neg_pole i) ha
  let δ := min a (min (s₁^2/(4*a)) (s₂^2/(4*a)))
  have hδ : 0 < δ := lt_min ha (lt_min (by positivity) (by positivity))
  have hδa : δ ≤ a := min_le_left _ _
  have h1 : δ ≤ s₁^2/(4*a) := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ s₂^2/(4*a) := (min_le_right _ _).trans (min_le_right _ _)
  have m1 : 2*a*δ+δ^2 ≤ 3/4*s₁^2 := by
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have m2 : 2*a*δ+δ^2 ≤ 3/4*s₂^2 := by
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  obtain ⟨Gu,Gl,q,_,_,H⟩ := completedArms_of_capControl F i normal hTube hc hR ha h8 hδ
    (K₁ δ m1) (K₂ δ m2)
  exact ⟨_,Gu,Gl,q,δ,hδ,H.occupied.image,H⟩

end Tame

end ExtendibilityPaper.SectionNine.ReverseCompletedArm

namespace ExtendibilityPaper.SectionNine
open Set Metric Geometry Geometry.MicroRecipe ReverseParallelCore ReverseCompletedArm

/-- The completed arms in the selected physical recipe of Theorem 9.13.
From the original standard configuration at sufficiently large scale one
obtains a stronger configuration with the same core and support as the
smooth replacement, a smooth disk `J` parametrizing its core `C` whose
equatorial cross-section cuts the occupied tube into two closed arms, and
two smoothly embedded disks `Gu` and `Gl` inside the closed support. For
every set `Y` containing the closed support, the first completed arm, the
part of `Y` outside the support together with the closure of `B` and the
core, is `Y` with the interior of `Gu` removed. The second completed arm is
`Y` with the interior of `Gl` removed. -/
theorem exists_completed_arm_disks {n : ℕ} {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F J Gu Gl : SmoothDiskEmbedding (n+1)) (q : Configuration (Ambient (n+1))) (δ : ℝ),
      0 < δ ∧ F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧
      Configuration.Stronger q p.configuration ∧ J.image = q.C ∧
      CompletedArms F j a δ J q Gu Gl := by
  dsimp only
  have ha := mul_pos hm hr
  obtain ⟨F,hT,hreach,hstrong,_,_⟩ := p.exists_smooth_scale_reduction
    (by linarith : 0 < 2*m) (by norm_num : (0:ℝ)<4) hr hlarge
  rw [show 4*(2*m*r)=8*(m*r) by ring] at hT hreach
  rw [show 2*m*r=2*(m*r) by ring] at hstrong
  obtain ⟨J,Gu,Gl,q,δ,hδ,hJ,H⟩ := exists_completedArms F (Fin.last n) ha le_rfl hT
  exact ⟨F,J,Gu,Gl,q,δ,hδ,hT,hreach,H.stronger.trans hstrong,hJ,H⟩

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.completedArms_of_capControl,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.completedArms_of_capControl_quarter,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.exists_capControl,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.exists_completedArms,
      ``ExtendibilityPaper.SectionNine.exists_completed_arm_disks] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.exists_completed_arm_disks
#print axioms ExtendibilityPaper.SectionNine.ReverseCompletedArm.completedArms_of_capControl_quarter
#print axioms ExtendibilityPaper.SectionNine.ReverseCompletedArm.exists_roundedTube_disk
