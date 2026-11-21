import ExtendibilityPaper.SectionNine.ReverseParallelCoreRecipe

/-! # The four regions cut out of the collar by two prescribed holes

For Theorem 9.13 the collar of thickness `a` about the smooth replacement
sphere is divided by two closed sets `H₁` and `H₂`, the holes of the two
completed arms. The surviving regions are `B = collar \ H₁` and
`D = collar \ H₂`, the erased region is `collar ∩ H₁ ∩ H₂`, and `C` is the
core of the original recipe. The statements below use only the difference of
the distances to the two marked patches. They give the strength ordering,
the separation of `B` and `D`, the cut of the occupied tube, and the exact
form of each completed arm: after the annular material outside the support
is added, the closed arm `B ∪ C` is the complement of the open hole. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace ExtendibilityPaper.SectionNine.ReverseCompletedArm
open Set Metric Topology Geometry MicroRecipe ReverseParallelCore

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The open collar of thickness `a` about the boundary sphere. -/
def collar (a : ℝ) : Set (Ambient d) := thickening a (range F.boundaryMap)

theorem isOpen_collar (a : ℝ) : IsOpen (collar F a) := isOpen_thickening

theorem core_disjoint_collar (a : ℝ) : Disjoint (F.configuration i a).C (collar F a) := by
  rw [F.configuration_C i a]
  exact disjoint_sdiff_left

/-- The configuration whose two attaching regions are the parts of the
collar outside the two holes. -/
def armConfiguration (a : ℝ) (H₁ H₂ : Set (Ambient d)) (cover : collar F a ⊆ H₁ ∪ H₂) :
    Configuration (Ambient d) where
  B := collar F a \ H₁
  C := (F.configuration i a).C
  D := collar F a \ H₂
  E := collar F a ∩ H₁ ∩ H₂
  disjoint_BC := (core_disjoint_collar F i a).symm.mono_left sdiff_subset
  disjoint_BD := disjoint_left.mpr fun _ hx hy => (cover hx.1).elim hx.2 hy.2
  disjoint_BE := disjoint_left.mpr fun _ hx hy => hx.2 hy.1.2
  disjoint_CD := (core_disjoint_collar F i a).mono_right sdiff_subset
  disjoint_CE := (core_disjoint_collar F i a).mono_right
    (inter_subset_left.trans inter_subset_left)
  disjoint_DE := disjoint_left.mpr fun _ hx hy => hx.2 hy.2

variable {a : ℝ} {H₁ H₂ : Set (Ambient d)} (cover : collar F a ⊆ H₁ ∪ H₂)

theorem armConfiguration_support :
    (armConfiguration F i a H₁ H₂ cover).support = (F.configuration i a).support := by
  rw [F.configuration_support i a]
  ext x
  have hc := @cover x
  change x ∈ (collar F a \ H₁) ∪ (F.configuration i a).C ∪ (collar F a \ H₂) ∪
    (collar F a ∩ H₁ ∩ H₂) ↔ x ∈ interior F.image ∪ collar F a
  rw [F.configuration_C i a]
  change x ∈ (collar F a \ H₁) ∪ (interior F.image \ collar F a) ∪ (collar F a \ H₂) ∪
    (collar F a ∩ H₁ ∩ H₂) ↔ x ∈ interior F.image ∪ collar F a
  simp only [mem_union, mem_sdiff, mem_inter_iff] at hc ⊢
  tauto

theorem armConfiguration_input :
    (armConfiguration F i a H₁ H₂ cover).input = collar F a ∩ H₂ := by
  ext x
  have hc := @cover x
  change x ∈ (collar F a \ H₁) ∪ (collar F a ∩ H₁ ∩ H₂) ↔ x ∈ collar F a ∩ H₂
  simp only [mem_union, mem_sdiff, mem_inter_iff] at hc ⊢
  tauto

theorem armConfiguration_discardedSide :
    (armConfiguration F i a H₁ H₂ cover).discardedSide = collar F a ∩ H₁ := by
  ext x
  have hc := @cover x
  change x ∈ (collar F a \ H₂) ∪ (collar F a ∩ H₁ ∩ H₂) ↔ x ∈ collar F a ∩ H₁
  simp only [mem_union, mem_sdiff, mem_inter_iff] at hc ⊢
  tauto

/-- The two-hole configuration is stronger than the recipe of any larger
thickness whose patch neighborhoods contain the two holes inside the collar. -/
theorem armConfiguration_stronger {c : ℝ} (hac : a ≤ c)
    (upper : collar F a ∩ H₁ ⊆ thickening c (F.upperPatch i))
    (lower : collar F a ∩ H₂ ⊆ thickening c (F.lowerPatch i)) :
    Configuration.Stronger (armConfiguration F i a H₁ H₂ cover) (F.configuration i c) := by
  constructor
  · rw [armConfiguration_input, F.configuration_input]
    exact lower
  · rw [armConfiguration_discardedSide, F.configuration_discardedSide]
    exact upper
  · exact (F.configuration_stronger i hac).interior_subset
  · rw [armConfiguration_support]
    exact (F.configuration_stronger i hac).support_subset

theorem patchDifference_sub_le (x y : Ambient d) :
    patchDifference F i x - patchDifference F i y ≤ 2 * dist x y := by
  have h₁ : infDist x (F.lowerPatch i) ≤ infDist y (F.lowerPatch i) + dist x y :=
    infDist_le_infDist_add_dist
  have h₂ : infDist y (F.upperPatch i) ≤ infDist x (F.upperPatch i) + dist y x :=
    infDist_le_infDist_add_dist
  rw [dist_comm y x] at h₂
  unfold patchDifference
  linarith

section Separation
variable {δ : ℝ}
variable (hB : ∀ x ∈ collar F a \ H₁, patchDifference F i x < -δ)
variable (hD : ∀ x ∈ collar F a \ H₂, δ < patchDifference F i x)

include hB hD in
/-- A gap in the patch-distance difference separates the two attaching
regions in the physical metric. -/
theorem armConfiguration_separated :
    ∀ x ∈ (armConfiguration F i a H₁ H₂ cover).B,
      ∀ y ∈ (armConfiguration F i a H₁ H₂ cover).D, δ < dist x y := by
  intro x hx y hy
  have h := patchDifference_sub_le F i y x
  rw [dist_comm y x] at h
  linarith [hB x hx, hD y hy]

include hB hD in
/-- The inward parallel disk of the core cuts the occupied tube of the
two-hole configuration. The clearance at the rim is half the gap. -/
theorem armConfiguration_occupiedCut {R : ℝ} (ha : 0 < a) (haR : a ≤ R/4)
    (normal : F.toImmersedRegion.UnitNormal) (hR : 0 < R)
    (ht : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    OccupiedCut (F.smoothInnerDisk normal hR ht ha haR hc) i
      (armConfiguration F i a H₁ H₂ cover) (4*δ) := by
  let J := F.smoothInnerDisk normal hR ht ha haR hc
  let q := armConfiguration F i a H₁ H₂ cover
  have hJ : J.image = q.C := F.smoothInnerDisk_image_configuration normal hR ht ha haR hc i
  obtain ⟨hl,hu⟩ := parallel_patch_signs i F ha haR normal hR ht hc
  have lc (x : Ambient d) (hx : x ∈ J.lowerPatch i) (y : Ambient d) (hy : y ∈ q.D) :
      4*δ/8 < dist x y := by
    have h := patchDifference_sub_le F i y x
    rw [dist_comm y x] at h
    linarith [hl x hx, hD y hy]
  have uc (x : Ambient d) (hx : x ∈ J.upperPatch i) (y : Ambient d) (hy : y ∈ q.B) :
      4*δ/8 < dist x y := by
    linarith [patchDifference_sub_le F i x y, hu x hx, hB y hy]
  have hUnion := (half_union J i).trans hJ
  refine ⟨hJ,?_,?_,lc,uc,?_⟩
  · rw [← hUnion]
    ext x
    simp only [mem_union]
    tauto
  · rw [← half_inter]
    ext x
    have hcL : lowerBody J i ⊆ q.C := hUnion ▸ subset_union_left
    have hcU : upperBody J i ⊆ q.C := hUnion ▸ subset_union_right
    have hbc : x ∈ q.B → x ∈ q.C → False := fun h k => disjoint_left.mp q.disjoint_BC h k
    have hbd : x ∈ q.B → x ∈ q.D → False := fun h k => disjoint_left.mp q.disjoint_BD h k
    have hcd : x ∈ q.C → x ∈ q.D → False := fun h k => disjoint_left.mp q.disjoint_CD h k
    have h₁ := @hcL x
    have h₂ := @hcU x
    simp only [mem_union,mem_inter_iff]
    tauto
  · intro x hx y hy
    have hdist : dist x y ≤ 4*δ/8 := by simpa [dist_comm] using hy
    have h₁ : y ∉ q.B := fun h => (uc x (J.equator_subset_upperPatch i hx) y h).not_ge hdist
    have h₂ : y ∉ q.D := fun h => (lc x (J.equator_subset_lowerPatch i hx) y h).not_ge hdist
    simp only [mem_union]
    tauto

end Separation

/-- Removing an open hole from any set containing the closed support leaves
the material outside the support, the closure of the part of the collar
outside the hole, and the core. -/
theorem sdiff_interior_hole {H Y : Set (Ambient d)} (hH : interior H ⊆ collar F a)
    (hY : closure ((F.configuration i a).support) ⊆ Y) :
    Y \ interior H = (Y \ (F.configuration i a).support) ∪ closure (collar F a \ H) ∪
      (F.configuration i a).C := by
  have hsupp : (F.configuration i a).support = interior F.image ∪ collar F a :=
    F.configuration_support i a
  have hC : (F.configuration i a).C = interior F.image \ collar F a := F.configuration_C i a
  have hcollar : collar F a ⊆ (F.configuration i a).support := by
    rw [hsupp]
    exact subset_union_right
  ext x
  constructor
  · rintro ⟨hxY,hx⟩
    by_cases hs : x ∈ (F.configuration i a).support
    · by_cases hk : x ∈ collar F a
      · refine Or.inl (Or.inr ?_)
        have hcl : x ∈ closure Hᶜ := by
          rw [closure_compl]
          exact hx
        have h := (isOpen_collar F a).inter_closure (t := Hᶜ) ⟨hk,hcl⟩
        rwa [← sdiff_eq] at h
      · refine Or.inr ?_
        rw [hC]
        rw [hsupp] at hs
        exact ⟨hs.resolve_right hk,hk⟩
    · exact Or.inl (Or.inl ⟨hxY,hs⟩)
  · rintro ((⟨hxY,hs⟩|hx)|hx)
    · exact ⟨hxY,fun h => hs (hcollar (hH h))⟩
    · refine ⟨hY (closure_mono (sdiff_subset.trans hcollar) hx),?_⟩
      have h : closure (collar F a \ H) ⊆ closure Hᶜ :=
        closure_mono fun y hy => hy.2
      rw [closure_compl] at h
      exact h hx
    · refine ⟨hY (subset_closure ?_),fun h => ?_⟩
      · rw [hC] at hx
        rw [hsupp]
        exact Or.inl hx.1
      · exact disjoint_left.mp (core_disjoint_collar F i a) hx (hH h)

/-- The first completed arm. After the material outside the support is
added, the closed attaching region `B` together with the core `C` is the
complement of the open first hole. -/
theorem completedArm_lower {Y : Set (Ambient d)} (hH : interior H₁ ⊆ collar F a)
    (hY : closure ((armConfiguration F i a H₁ H₂ cover).support) ⊆ Y) :
    Y \ interior H₁ = (Y \ (armConfiguration F i a H₁ H₂ cover).support) ∪
      closure (armConfiguration F i a H₁ H₂ cover).B ∪
        (armConfiguration F i a H₁ H₂ cover).C := by
  rw [armConfiguration_support] at hY ⊢
  exact sdiff_interior_hole F i hH hY

/-- The second completed arm, with the closed attaching region `D`. -/
theorem completedArm_upper {Y : Set (Ambient d)} (hH : interior H₂ ⊆ collar F a)
    (hY : closure ((armConfiguration F i a H₁ H₂ cover).support) ⊆ Y) :
    Y \ interior H₂ = (Y \ (armConfiguration F i a H₁ H₂ cover).support) ∪
      closure (armConfiguration F i a H₁ H₂ cover).D ∪
        (armConfiguration F i a H₁ H₂ cover).C := by
  rw [armConfiguration_support] at hY ⊢
  exact sdiff_interior_hole F i hH hY

end ExtendibilityPaper.SectionNine.ReverseCompletedArm

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.armConfiguration,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.armConfiguration_stronger,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.armConfiguration_separated,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.armConfiguration_occupiedCut,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.completedArm_lower,
      ``ExtendibilityPaper.SectionNine.ReverseCompletedArm.completedArm_upper] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
