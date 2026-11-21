import ExtendibilityPaper.Geometry.SmoothDiskRegularCompatibleHostOffset

/-!
# Injectivity of the actual compatible-host inward normal displacement

Same-copy collisions reduce to the corresponding complete holed-piece tube.
A cross-copy collision is shared; quantitative clearance puts both original
feet in the exterior, where the common tube proves their equality. The source
labels are retained throughout.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R a L depth b : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (ha : 0<a) (haR : a≤R/2) (hL : 0<L)
  (hcover : thickening (2*a) F.image⊆ball F.outerBallCenter (L-depth))
  (hmargin : a/256≤depth) (hb : 0≤b)
local notation "H" => F.RegularCompatibleHost i (closedBall F.outerBallCenter (L+b)) a ha
local notation "N" => F.RegularCompatibleHostBoundary i htame hΓ ha haR hL hcover hmargin hb
local notation "D" => F.RegularCompatibleHostOffsetDomain i htame hΓ ha haR hL hcover hmargin hb
local notation "P" => F.regularCompatibleHostPhysical i (closedBall F.outerBallCenter (L+b)) a ha
local notation "ν" => F.regularCompatibleHostNormalValue i htame hΓ ha haR hL hcover hmargin hb
local notation "Ψ" => F.regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb
local notation "G" => F.regularCompatibleSharedRegion i (closedBall F.outerBallCenter (L+b)) a ha

include hcover in
private theorem offsetInjective_bufferedCover :
    thickening (2*a) F.image⊆ball F.outerBallCenter ((L+b)-(depth+b)) := by
  convert hcover using 1
  congr 1
  ring

private theorem offsetDomain_ext {x y : D} (hfeet : x.val.1=y.val.1)
    (hdepth : x.val.2.val 0=y.val.2.val 0) : x=y := by
  apply Subtype.ext
  apply Prod.ext hfeet
  apply Subtype.ext
  ext j
  have hj : j=0 := Subsingleton.elim _ _
  subst j
  exact hdepth

private theorem neg_depth_mem_strip (x : D) :
    -(x.val.2.val 0) ∈ Ioo (-regularCompatibleTameRadius d a) (regularCompatibleTameRadius d a) :=
  ⟨neg_lt_neg x.property,(neg_nonpos.mpr x.val.2.property).trans_lt (regularCompatibleTameRadius_pos d ha)⟩

private theorem inwardPhysical_eq_of_offset_eq {x y : D} (h : Ψ x=Ψ y) :
    P x.val.1.val-x.val.2.val 0 • ν x.val.1 =
      P y.val.1.val-y.val.2.val 0 • ν y.val.1 := by
  have hh := congrArg P h
  simpa only [F.regularCompatibleHostInwardOffset_physical i htame hΓ ha haR hL hcover hmargin hb] using hh

private theorem inwardOffset_injective_nonneg {x y : D} (hx : 0≤x.val.1.val.val.2)
    (hy : 0≤y.val.1.val.val.2) (he : Ψ x=Ψ y) : x=y := by
  let p : F.RegularCompatibleUpperHoledBoundary i a ha (L+b) :=
    ⟨P x.val.1.val,F.regularCompatibleHostBoundary_left_zero_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx⟩
  let q : F.RegularCompatibleUpperHoledBoundary i a ha (L+b) :=
    ⟨P y.val.1.val,F.regularCompatibleHostBoundary_left_zero_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy⟩
  have hnx : ν x.val.1=SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha (L+b)) p.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_left_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx
  have hny : ν y.val.1=SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha (L+b)) q.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_left_of_nonneg
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy
  have heq : NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleUpperHoledBoundary i a ha (L+b) → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha (L+b)) z.val)
      (p,-(x.val.2.val 0)) =
      NormalTube.normalMap Subtype.val
      (fun z => SmoothLevel.normal (F.regularCompatibleLeftDefiningFunction i a ha (L+b)) z.val)
      (q,-(y.val.2.val 0)) := by
    have hh := F.inwardPhysical_eq_of_offset_eq i htame hΓ ha haR hL hcover hmargin hb he
    rw [hnx,hny] at hh
    simpa only [NormalTube.normalMap,neg_smul,sub_eq_add_neg] using hh
  have hpq := F.regularCompatibleUpperHoled_normalMap_injOn i htame hΓ ha haR
    (by linarith : 0<L+b) (F.offsetInjective_bufferedCover hcover) (by linarith : a/256≤depth+b)
    (show (p,-(x.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb x⟩)
    (show (q,-(y.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb y⟩) heq
  have hfoot : P x.val.1.val=P y.val.1.val :=
    congrArg (fun z : F.RegularCompatibleUpperHoledBoundary i a ha (L+b) × ℝ => z.1.val) hpq
  have ht : x.val.2.val 0=y.val.2.val 0 := neg_injective (congrArg Prod.snd hpq)
  apply F.offsetDomain_ext i htame hΓ ha haR hL hcover hmargin hb _ ht
  apply Subtype.ext
  exact DoubledCompactSource.physical_injOn_nonneg hx hy hfoot

private theorem inwardOffset_injective_nonpos {x y : D} (hx : x.val.1.val.val.2≤0)
    (hy : y.val.1.val.val.2≤0) (he : Ψ x=Ψ y) : x=y := by
  let p : F.RegularCompatibleLowerHoledBoundary i a ha (L+b) :=
    ⟨P x.val.1.val,F.regularCompatibleHostBoundary_right_zero_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx⟩
  let q : F.RegularCompatibleLowerHoledBoundary i a ha (L+b) :=
    ⟨P y.val.1.val,F.regularCompatibleHostBoundary_right_zero_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy⟩
  have hnx : ν x.val.1=SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha (L+b)) p.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_right_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx
  have hny : ν y.val.1=SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha (L+b)) q.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_right_of_nonpos
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy
  have heq : NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleLowerHoledBoundary i a ha (L+b) → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha (L+b)) z.val)
      (p,-(x.val.2.val 0)) =
      NormalTube.normalMap Subtype.val
      (fun z => SmoothLevel.normal (F.regularCompatibleRightDefiningFunction i a ha (L+b)) z.val)
      (q,-(y.val.2.val 0)) := by
    have hh := F.inwardPhysical_eq_of_offset_eq i htame hΓ ha haR hL hcover hmargin hb he
    rw [hnx,hny] at hh
    simpa only [NormalTube.normalMap,neg_smul,sub_eq_add_neg] using hh
  have hpq := F.regularCompatibleLowerHoled_normalMap_injOn i htame hΓ ha haR
    (by linarith : 0<L+b) (F.offsetInjective_bufferedCover hcover) (by linarith : a/256≤depth+b)
    (show (p,-(x.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb x⟩)
    (show (q,-(y.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb y⟩) heq
  have hfoot : P x.val.1.val=P y.val.1.val :=
    congrArg (fun z : F.RegularCompatibleLowerHoledBoundary i a ha (L+b) × ℝ => z.1.val) hpq
  have ht : x.val.2.val 0=y.val.2.val 0 := neg_injective (congrArg Prod.snd hpq)
  apply F.offsetDomain_ext i htame hΓ ha haR hL hcover hmargin hb _ ht
  apply Subtype.ext
  exact DoubledCompactSource.physical_injOn_nonpos hx hy hfoot

private theorem inwardOffset_injective_exterior {x y : D} (hx : P x.val.1.val∉F.image)
    (hy : P y.val.1.val∉F.image) (he : Ψ x=Ψ y) : x=y := by
  let p : F.RegularCompatibleCommonHoledBoundary i a ha (L+b) :=
    ⟨P x.val.1.val,F.regularCompatibleHostBoundary_common_zero_of_exterior
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx⟩
  let q : F.RegularCompatibleCommonHoledBoundary i a ha (L+b) :=
    ⟨P y.val.1.val,F.regularCompatibleHostBoundary_common_zero_of_exterior
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy⟩
  have hnx : ν x.val.1=SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha (L+b)) p.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior
      i htame hΓ ha haR hL hcover hmargin hb x.val.1 hx
  have hny : ν y.val.1=SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha (L+b)) q.val :=
    F.regularCompatibleHostBoundary_selectedNormal_eq_common_of_exterior
      i htame hΓ ha haR hL hcover hmargin hb y.val.1 hy
  have heq : NormalTube.normalMap
      (Subtype.val : F.RegularCompatibleCommonHoledBoundary i a ha (L+b) → Ambient d)
      (fun z => SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha (L+b)) z.val)
      (p,-(x.val.2.val 0)) =
      NormalTube.normalMap Subtype.val
      (fun z => SmoothLevel.normal (F.regularCompatibleCommonDefiningFunction i a ha (L+b)) z.val)
      (q,-(y.val.2.val 0)) := by
    have hh := F.inwardPhysical_eq_of_offset_eq i htame hΓ ha haR hL hcover hmargin hb he
    rw [hnx,hny] at hh
    simpa only [NormalTube.normalMap,neg_smul,sub_eq_add_neg] using hh
  have hpq := F.regularCompatibleCommonHoled_normalMap_injOn i htame hΓ ha haR
    (by linarith : 0<L+b) (F.offsetInjective_bufferedCover hcover) (by linarith : a/256≤depth+b)
    (show (p,-(x.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb x⟩)
    (show (q,-(y.val.2.val 0)) ∈ _ from ⟨mem_univ _,F.neg_depth_mem_strip i htame hΓ ha haR hL hcover hmargin hb y⟩) heq
  have hfoot : P x.val.1.val=P y.val.1.val :=
    congrArg (fun z : F.RegularCompatibleCommonHoledBoundary i a ha (L+b) × ℝ => z.1.val) hpq
  have ht : x.val.2.val 0=y.val.2.val 0 := neg_injective (congrArg Prod.snd hpq)
  apply F.offsetDomain_ext i htame hΓ ha haR hL hcover hmargin hb _ ht
  apply Subtype.ext
  exact DoubledCompactSource.physical_injOn_over
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb)
    (U := F.imageᶜ) (fun _ hz hab => ⟨hab,fun hi => hz (interior_subset hi)⟩) hx hy hfoot

theorem regularCompatibleHostOffsetBase_exterior_of_shared_target (x : D) (hx : P (Ψ x)∈G) :
    P x.val.1.val∉F.image := by
  apply F.regularCompatibleSharedRegion_closedBall_subset_exterior i ha hx
  change dist (P x.val.1.val) (P (Ψ x))≤a/8
  have hd : dist (P (Ψ x)) (P x.val.1.val)=x.val.2.val 0 :=
    F.dist_regularCompatibleHostInwardOffset i htame hΓ ha haR hL hcover hmargin hb x
  rw [dist_comm,hd]
  have ht : x.val.2.val 0<regularCompatibleTameRadius d a := x.property
  have hr := regularCompatibleTameRadius_le_scale d a
  linarith

private theorem inwardOffset_injective_mixed {x y : D}
    (hx : 0≤x.val.1.val.val.2) (hy : y.val.1.val.val.2≤0) (he : Ψ x=Ψ y) : x=y := by
  have hxp := F.regularCompatibleHostInwardOffset_height_nonneg i htame hΓ ha haR hL hcover hmargin hb x hx
  have hyp := F.regularCompatibleHostInwardOffset_height_nonpos i htame hΓ ha haR hL hcover hmargin hb y hy
  rw [← he] at hyp
  have hzero : (Ψ x).val.2=0 := le_antisymm hyp hxp
  have hshared := DoubledCompactSource.physical_mem_shared_of_height_zero
    (F.isClosed_compatibleHostSharedRegion isClosed_closedBall)
    (F.regularCompatibleSharedRegion_nonempty i ha hcover hmargin hb) (Ψ x) hzero
  change P (Ψ x)∈G at hshared
  have hxE := F.regularCompatibleHostOffsetBase_exterior_of_shared_target i htame hΓ ha haR hL hcover hmargin hb x hshared
  have hyE := F.regularCompatibleHostOffsetBase_exterior_of_shared_target i htame hΓ ha haR hL hcover hmargin hb y
    (by rwa [← he])
  exact F.inwardOffset_injective_exterior i htame hΓ ha haR hL hcover hmargin hb hxE hyE he

/-- The actual inward normal displacement is injective on the entire
quantitative strip, including across the retained source copies. -/
theorem regularCompatibleHostInwardOffset_injective : Function.Injective Ψ := by
  intro x y he
  by_cases hx : 0≤x.val.1.val.val.2
  · by_cases hy : 0≤y.val.1.val.val.2
    · exact F.inwardOffset_injective_nonneg i htame hΓ ha haR hL hcover hmargin hb hx hy he
    · exact F.inwardOffset_injective_mixed i htame hΓ ha haR hL hcover hmargin hb hx (le_of_not_ge hy) he
  · by_cases hy : 0≤y.val.1.val.val.2
    · exact (F.inwardOffset_injective_mixed i htame hΓ ha haR hL hcover hmargin hb hy (le_of_not_ge hx) he.symm).symm
    · exact F.inwardOffset_injective_nonpos i htame hΓ ha haR hL hcover hmargin hb
        (le_of_not_ge hx) (le_of_not_ge hy) he

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostOffsetBase_exterior_of_shared_target,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleHostInwardOffset_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
