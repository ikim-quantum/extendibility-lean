import ExtendibilityPaper.SectionNine.MergingAttachContinuationDisk
import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedComplete
import ExtendibilityPaper.Geometry.ConfinedOuterEnlargement

/-! # The merging tube and its two physical attaching disks -/
noncomputable section
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Set.Ioo (-s) s))

/-- The physical rounded tube is a smooth closed disk. Each prescribed attaching
face is the embedded image of a closed unit disk on its boundary, and the two
images are disjoint. All three disk conclusions use the same physical data. -/
theorem exists_rounded_handle_with_physical_faces (hd : 2 ≤ d)
    (curv : F.toImmersedRegion.CurvatureBound ν s) {b c : ℝ} (hb : 0 < b) (hb8 : b ≤ s/8)
    (hc0 : 0 < c) (hc1 : c ≤ 1/32)
    (hsep : ∀ p ∈ capImage F i false, ∀ q ∈ capImage F i true, s ≤ dist p q)
    (hΓ : ∀ j, HasReach (F.boundaryMap '' rim i j) s) :
    ∃ D : SmoothDiskEmbedding d, D.image = roundedTubeBody F i ν hs tube b c ∧
      (∀ j : Bool, ∃ ι : normalHyperplane (capAxis i j) → Ambient d,
        ContDiff ℝ ∞ ι ∧ Injective ι ∧ (∀ v, Injective (fderiv ℝ ι v)) ∧
        ι '' closedBall (0 : normalHyperplane (capAxis i j)) 1 =
          attachingDisk F i ν hs tube j b c ∧
        attachingDisk F i ν hs tube j b c ⊆ range D.boundaryMap) ∧
      Disjoint (attachingDisk F i ν hs tube false b c) (attachingDisk F i ν hs tube true b c) := by
  apply roundedTubeBody_disk_with_attaching_faces F i ν hs tube hd curv hb hb8 hc0 hc1 hsep hΓ
  intro j
  have hbs : b ≤ s/4 := by linarith
  have hc : 0 < 1/16 + c := by linarith
  obtain ⟨r, hr, Φ, hΦ⟩ := exists_diffeomorph_attachingPlanar F i ν hs tube curv hd j
    (hΓ j) hb hbs hc hc1
  let S := ConfinedOuterEnlargement.centeredDilation (0 : normalHyperplane (capAxis i j)) r hr
  have hS : S '' closedBall 0 1 = closedBall 0 r := by
    have eq : (⇑S) = fun x => r • x := by
      funext x
      simp [S]
    rw [eq, Metric.smul_image_closedBall hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  refine ⟨(1/16+c)*b^2, mul_pos hc (sq_pos_of_pos hb), le_rfl, S.trans Φ, ?_⟩
  change (Φ ∘ S) '' closedBall 0 1 = _
  rw [Set.image_comp, hS, hΦ, attachingPlanar_eq_capSuperlevel]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_rounded_handle_with_physical_faces
