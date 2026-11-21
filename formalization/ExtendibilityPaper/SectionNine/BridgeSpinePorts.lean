import ExtendibilityPaper.SectionNine.BridgeSpineSource
import ExtendibilityPaper.Geometry.ImmersionTopology

/-! Two transverse cuts on the connecting segment can always be made at
distinct physical points, even when the immersed collars coincide. -/
noncomputable section
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- At each chosen level the cut of the segment is a single material point.
Compactness and local injectivity let the second cut avoid the entire
physical fiber of the first. -/
theorem distinct_spine_ports (j f : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : r<1/2) (model : range j.map=roundSource u v r) (avoid : Ambient d → Ambient d) :
    ∃ (b : ℝ) (p q : M), b∈Ioo (1:ℝ) (5/4) ∧ f.map p≠f.map q ∧ avoid (f.map p)≠f.map q ∧
      (∀ x, j.map x∈segment ℝ u v → dist (j.map x) u=3/4 → x=p) ∧
      (∀ x, j.map x∈segment ℝ u v → dist (j.map x) u=b → x=q) := by
  have huv : dist u v=2 := le_antisymm (by
    calc dist u v ≤ dist u 0 + dist 0 v := dist_triangle ..
         _ ≤ 2 := by rw [dist_zero_right,dist_zero_left]; linarith) sep
  let point (s : ℝ) := AffineMap.lineMap u v (s/2)
  have cut (s : ℝ) (hs : s∈Icc (3/4:ℝ) (5/4)) :
      ∃ p : M, dist (j.map p) u=s ∧
        ∀ x, j.map x∈segment ℝ u v → dist (j.map x) u=s → x=p := by
    have ht : s/2∈Icc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have onSeg : point s∈segment ℝ u v := by
      rw [segment_eq_image_lineMap]; exact ⟨s/2,ht,rfl⟩
    have dl : dist (point s) u=s := by
      simp only [point,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1,huv]; ring
    have dr : dist (point s) v=2-s := by
      simp only [point,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),huv]; ring
    have inside : point s∈closedBall (0:Ambient d) 1 :=
      (convex_closedBall (0:Ambient d) 1).segment_subset (by simpa using hu) (by simpa using hv) onSeg
    have inRange : point s∈range j.map := by
      rw [model]; refine ⟨closedBall_subset_closedBall (by norm_num) inside,?_⟩
      rintro (l|l)
      · have := mem_ball.mp l; linarith [hs.1]
      · have := mem_ball.mp l; linarith [hs.2]
    obtain ⟨p,hp⟩ := inRange
    refine ⟨p,hp ▸ dl,?_⟩
    intro x hx dx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t,ht',eq⟩ := hx
    rw [← eq,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht'.1,huv] at dx
    exact ij (eq.symm.trans ((congrArg (AffineMap.lineMap u v) (by linarith : t=s/2)).trans hp.symm))
  obtain ⟨p,_,hp⟩ := cut (3/4) ⟨le_rfl,by norm_num⟩
  have hf (z : Ambient d) : {x : M | f.map x=z}.Finite :=
    AmbientSpinSystem.finite_fiber f.map.contMDiff.continuous f.isLocallyInjective z
  have finiteCuts := ((hf (f.map p)).union (hf (avoid (f.map p)))).image (fun x => dist (j.map x) u)
  obtain ⟨b,hb,skip⟩ := (Ioo_infinite (by norm_num : (1:ℝ)<5/4)).exists_notMem_finite finiteCuts
  obtain ⟨q,hq,unique⟩ := cut b ⟨by linarith [hb.1],hb.2.le⟩
  exact ⟨b,p,q,hb,fun eq => skip ⟨q,Or.inl eq.symm,hq⟩,
    fun eq => skip ⟨q,Or.inr eq.symm,hq⟩,hp,unique⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
