import ExtendibilityPaper.SectionNine.MergingPhysicalMarkedHandle
import ExtendibilityPaper.SectionNine.MergingTrenchSupport

/-! Clearance of the rim of each physical attaching disk. At the trench
scale used in the merging construction the entire closed seven-eighths
thickness neighborhood of the rim lies in the erased set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

theorem parametrized_attaching_rim {a c : ℝ} (ha : 0 < a) (has : a ≤ s/4) (j : Bool)
    (hd : 2 ≤ d) (curv : F.toImmersedRegion.CurvatureBound ν s)
    (reach : HasReach (F.boundaryMap '' rim i j) s) (hc : 0 < c) (hc' : c ≤ 1/32) :
    let b := a/8
    ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      let k := attachingChart F i ν hs tube j b ∘ Φ
      k '' closedBall 0 1=attachingDisk F i ν hs tube j b c ∧
      ∀ x∈sphere 0 1, infDist (k x) (F.boundaryMap '' rim i j)^2=(5/16+c)*b^2 ∧
        closedBall (k x) (7*a/8) ⊆ (configuration F i a).E := by
  intro b
  have hb : 0 < b := by dsimp [b]; positivity
  have hbs : b ≤ s/4 := by dsimp [b]; linarith
  let L := normalHyperplane (capAxis i j)
  let _ : Nontrivial L := Module.nontrivial_of_finrank_pos (R:=ℝ) (by
    change 0 < Module.finrank ℝ (normalHyperplane (capAxis i j))
    rw [finrank_normalHyperplane _ (capAxis_norm i j)]
    omega)
  let t := (1/16+c)*b^2
  have ht : 0 < t := mul_pos (by linarith) (sq_pos_of_pos hb)
  have hi : t ≤ 3*b^2/32 := by dsimp [t]; nlinarith [mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg b)]
  have H : AttachData F i ν j s b := ⟨hd,curv,reach,hb,hbs⟩
  obtain ⟨r,hr,A,img⟩ := exists_diffeomorph_attachingPlanar F i ν hs tube curv hd j reach hb hbs (by linarith : 0 < 1/16+c) hc'
  let S := ConfinedOuterEnlargement.centeredDilation (0:L) r hr
  have dil : S '' closedBall 0 1=closedBall 0 r := by
    have eq : (⇑S)=fun x => r • x := by funext x; simp [S]
    rw [eq,Metric.smul_image_closedBall hr.ne']; simp [Real.norm_of_nonneg hr.le]
  let Φ := S.trans A
  have ball : Φ '' closedBall 0 1=attachingPlanar F i ν hs tube j b c := by
    change (A ∘ S) '' _=_
    rw [Set.image_comp,dil,img]
  refine ⟨Φ,(Set.image_comp ..).trans ((congrArg _ ball).trans (attachingDisk_eq_chart_image F i ν hs tube j hb hbs hc).symm),?_⟩
  intro x hx
  have fr : Φ x∈frontier (attachingPlanar F i ν hs tube j b c) := by
    rw [←ball]
    change Φ x ∈ frontier (Φ.toHomeomorph '' closedBall (0:L) 1)
    rw [←Φ.toHomeomorph.image_frontier,frontier_closedBall _ one_ne_zero]
    exact mem_image_of_mem _ hx
  rw [attachingPlanar_eq_capSuperlevel,frontier_capSuperlevel F i ν hs tube j H ht hi] at fr
  let y := attachingChart F i ν hs tube j b (Φ x)
  let Γ := F.boundaryMap '' rim i j
  have depth : infDist y Γ^2=(5/16+c)*b^2 := by
    have he := fr.2
    change (1/16+c)*b^2-(infDist y Γ^2-(b/2)^2)=0 at he
    linarith only [he]
  refine ⟨depth,?_⟩
  have sep : infDist y Γ < 3*b/4 := by
    have bound := mul_nonneg (sub_nonneg.mpr hc') (sq_nonneg b)
    nlinarith [sq_pos_of_pos hb,infDist_nonneg (x:=y) (s:=Γ)]
  obtain ⟨z,hz,distEq⟩ := (isCompact_rimImage F i j).exists_infDist_eq_dist (physical_rim_nonempty F i hd j) y
  intro w hw
  apply rim_buffer_subset_erased F i j ha (show 7*a/8+3*b/4<a by dsimp [b]; linarith)
  apply mem_cthickening_of_dist_le w z _ _ hz
  have near : dist w y ≤ 7*a/8 := hw
  linarith [dist_triangle w y z]
end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.parametrized_attaching_rim
