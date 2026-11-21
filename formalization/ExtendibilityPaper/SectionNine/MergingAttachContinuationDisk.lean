import ExtendibilityPaper.SectionNine.MergingAttachContinuation
import ExtendibilityPaper.SectionNine.MergingWholeTrenchDisk

/-!
# The attaching disks from a small starting level

The continuation of the cap-side excess superlevels carries any starting
level `0 < t₀ ≤ (1/16 + c) b²` onto the planar attaching set. Hence, if one
starting superlevel is the image of the round closed unit ball under a
diffeomorphism of the stereographic hyperplane, so is the planar attaching
set. The starting disk is the only input; it is used in the corollaries only.

The physical attaching disk `δ_j` is then the image of the round closed unit
ball under one `C∞` injective immersion of the hyperplane, the attaching chart
composed with that diffeomorphism. Both disks lie on the frontier of the
rounded tube body, which is the boundary sphere of its smooth disk, and they
are disjoint.

Nothing is claimed about the annuli or about the complete merged region.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped InnerProductSpace ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

private theorem fderiv_diffeomorph_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Θ : E ≃ₘ[ℝ] E) (v : E) : Injective (fderiv ℝ Θ v) := by
  have h₁ : HasFDerivAt Θ (fderiv ℝ Θ v) v := (Θ.contDiff.differentiable (by simp) v).hasFDerivAt
  have h₂ : HasFDerivAt Θ.symm (fderiv ℝ Θ.symm (Θ v)) (Θ v) :=
    (Θ.symm.contDiff.differentiable (by simp) _).hasFDerivAt
  have hcomp := h₂.comp v h₁
  have hid : (Θ.symm ∘ Θ) = id := funext fun x => Θ.symm_apply_apply x
  rw [hid] at hcomp
  have he := hcomp.unique (hasFDerivAt_id v)
  intro x y hxy
  have hx := DFunLike.congr_fun he x
  have hy := DFunLike.congr_fun he y
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hx hy
  rw [← hx,← hy,hxy]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

section Planar
variable (j : Bool) {b c : ℝ} (H : AttachData F i ν j s b)
include H

/-- **Continuation onto the planar attaching set.** From any starting level
`0 < t₀ ≤ (1/16 + c) b²`, an ambient diffeomorphism of the hyperplane carries
the cap-side superlevel onto the planar attaching set and fixes the
complement of the open stereographic disk. -/
theorem attachingPlanar_continuation (hc1 : c ≤ 1/32) {t₀ ρ : ℝ} (h₀ : 0 < t₀)
    (h₀₁ : t₀ ≤ (1/16 + c)*b^2) (hρ : 0 < ρ) :
    ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Ψ '' capSuperlevel F i ν hs tube j b t₀ = attachingPlanar F i ν hs tube j b c ∧
      ∀ z ∈ capFixed F i ν hs tube j b ((1/16 + c)*b^2) ρ, Ψ z = z := by
  rw [attachingPlanar_eq_capSuperlevel]
  exact capSuperlevel_continuation F i ν hs tube j H h₀ h₀₁
    (by nlinarith [sq_nonneg b]) hρ

/-- Any set carried onto a starting superlevel by a diffeomorphism of the
hyperplane is carried onto the planar attaching set by another one. -/
theorem attachingPlanar_of_start (hc1 : c ≤ 1/32) {t₀ : ℝ} (h₀ : 0 < t₀)
    (h₀₁ : t₀ ≤ (1/16 + c)*b^2) {S : Set (normalHyperplane (capAxis i j))}
    (hstart : ∃ Θ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Θ '' S = capSuperlevel F i ν hs tube j b t₀) :
    ∃ Θ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Θ '' S = attachingPlanar F i ν hs tube j b c := by
  obtain ⟨Θ,hΘ⟩ := hstart
  obtain ⟨Ψ,hΨ,-⟩ := attachingPlanar_continuation F i ν hs tube j H hc1 h₀ h₀₁ one_pos
  exact ⟨Θ.trans Ψ,by rw [Diffeomorph.coe_trans,image_comp,hΘ,hΨ]⟩

/-- **The physical attaching disk is a smooth embedded disk.** If a starting
superlevel is a round closed unit ball up to a diffeomorphism of the
hyperplane, the attaching disk is the image of the round closed unit ball
under a `C∞` injective immersion of the hyperplane into the ambient space. -/
theorem attachingDisk_smooth_of_start (hc0 : 0 < c) (hc1 : c ≤ 1/32) {t₀ : ℝ} (h₀ : 0 < t₀)
    (h₀₁ : t₀ ≤ (1/16 + c)*b^2)
    (hstart : ∃ Θ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Θ '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
        capSuperlevel F i ν hs tube j b t₀) :
    ∃ ι : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
      ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
        attachingDisk F i ν hs tube j b c := by
  obtain ⟨Θ,hΘ⟩ := attachingPlanar_of_start F i ν hs tube j H hc1 h₀ h₀₁ hstart
  have hchart := contDiff_attachingChart F i ν hs tube j b
  refine ⟨attachingChart F i ν hs tube j b ∘ Θ,hchart.comp Θ.contDiff,
    (attachingChart_injective F i ν hs tube j H.hb H.hbs).comp Θ.injective,fun v => ?_,?_⟩
  · have hΘd : HasFDerivAt Θ (fderiv ℝ Θ v) v :=
      (Θ.contDiff.differentiable (by simp) v).hasFDerivAt
    have hcd : HasFDerivAt (attachingChart F i ν hs tube j b)
        (fderiv ℝ (attachingChart F i ν hs tube j b) (Θ v)) (Θ v) :=
      (hchart.differentiable (by simp) _).hasFDerivAt
    rw [(hcd.comp v hΘd).fderiv]
    exact (fderiv_attachingChart_injective F i ν hs tube H.curv j H.hb H.hbs (Θ v)).comp
      (fderiv_diffeomorph_injective Θ v)
  · rw [image_comp,hΘ,attachingDisk_eq_chart_image F i ν hs tube j H.hb H.hbs hc0]

end Planar

/-- The two attaching disks are disjoint when the caps are separated. -/
theorem disjoint_attachingDisk
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q) {b c : ℝ}
    (hb : 0 < b) (hbs : b ≤ s/4) :
    Disjoint (attachingDisk F i ν hs tube false b c) (attachingDisk F i ν hs tube true b c) := by
  rw [Set.disjoint_left]
  rintro x ⟨q,hq,rfl⟩ ⟨q',hq',heq⟩
  have hmem (p : Boundary d) : (p,b/2) ∈ (univ : Set (Boundary d)) ×ˢ Ioo (-s) s :=
    ⟨trivial,by constructor <;> linarith⟩
  have hpair : (q',b/2) = (q,b/2) :=
    F.outwardNormal_normalTube_injOn ν hs tube (hmem q') (hmem q) heq
  have hqq : q' = q := congrArg Prod.fst hpair
  subst hqq
  have h := hsep (F.boundaryMap q') ⟨q',hq.1,rfl⟩ (F.boundaryMap q') ⟨q',hq'.1,rfl⟩
  rw [dist_self] at h
  linarith

/-- **The rounded tube body with its two smooth attaching faces.** For a
sphere tame at `s` in dimension at least two, trench scale `0 < b ≤ s/8`,
rounding width `0 < c ≤ 1/32`, caps separated by `s` and rims with reach `s`:
the rounded tube body is the image of a smooth embedded disk. If moreover,
for each cap, one cap-side superlevel at a level `0 < t₀ ≤ (1/16 + c) b²` is a
round closed unit ball up to a diffeomorphism of the stereographic
hyperplane, then each attaching disk is the image of the round closed unit
ball under a `C∞` injective immersion of the hyperplane, lies on the boundary
sphere of that disk, and the two attaching disks are disjoint. -/
theorem roundedTubeBody_disk_with_attaching_faces (hd : 2 ≤ d)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {b c : ℝ} (hb : 0 < b) (hb8 : b ≤ s/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s)
    (hstart : ∀ j : Bool, ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ (1/16 + c)*b^2 ∧
      ∃ Θ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Θ '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
          capSuperlevel F i ν hs tube j b t₀) :
    ∃ D : SmoothDiskEmbedding d, D.image = roundedTubeBody F i ν hs tube b c ∧
      (∀ j : Bool, ∃ ι : normalHyperplane (capAxis i j) → Ambient d,
        ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
        ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
          attachingDisk F i ν hs tube j b c ∧
        attachingDisk F i ν hs tube j b c ⊆ range D.boundaryMap) ∧
      Disjoint (attachingDisk F i ν hs tube false b c) (attachingDisk F i ν hs tube true b c) := by
  have hbs : b ≤ s/4 := by linarith
  obtain ⟨-,-,-,D,hD,-⟩ := roundedTubeBody_smooth_disk F i ν hs tube hd curv hb hb8 hc0 hc1 hsep hΓ
  refine ⟨D,hD,fun j => ?_,disjoint_attachingDisk F i ν hs tube hsep hb hbs⟩
  obtain ⟨t₀,h₀,h₀₁,hΘ⟩ := hstart j
  have H : AttachData F i ν j s b := ⟨hd,curv,hΓ j,hb,hbs⟩
  obtain ⟨ι,hιs,hιi,hιd,hιimage⟩ :=
    attachingDisk_smooth_of_start F i ν hs tube j H hc0 hc1 h₀ h₀₁ hΘ
  refine ⟨ι,hιs,hιi,hιd,hιimage,?_⟩
  rw [D.boundaryMap_range_eq_frontier,hD]
  exact fun x hx => (attachingDisk_subset_tube F i ν hs tube hd hsep j hb hbs hc0 hc1 hx).2

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingPlanar_continuation,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingPlanar_of_start,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.attachingDisk_smooth_of_start,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.disjoint_attachingDisk,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.roundedTubeBody_disk_with_attaching_faces] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
