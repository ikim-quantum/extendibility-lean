import ExtendibilityPaper.SectionNine.BridgeSpineCompression

/-! Cut the connecting segment strictly inside both collars. The entire
remaining neck then lies in the interior of the two-holed source. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.SectionNine.BridgeSpine
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cutTime (r a : ℝ) := (r+a)/4

def protectedRadius (r a : ℝ) := (3*r+a)/4

theorem round_neck_cuts (u v : E) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2) :
    ∃ p q : E, p=AffineMap.lineMap u v (cutTime r a) ∧
      q=AffineMap.lineMap u v (1-cutTime r a) ∧ p∈ball u a ∧ q∈ball v a ∧ p≠q ∧
      segment ℝ p q ⊆ interior (roundSource u v r) ∧
      segment ℝ u v ⊆ ball u a ∪ ball v a ∪ segment ℝ p q := by
  have duv : dist u v=2 := le_antisymm (by
    calc dist u v ≤ dist u 0+dist 0 v := dist_triangle ..
         _ ≤ 2 := by rw [dist_zero_right,dist_zero_left]; linarith) sep
  let b := (r+a)/4
  have hb : 0<b := by dsimp [b]; linarith
  have hsmall : b<1/2 := by dsimp [b]; linarith
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap u v
  have dl {t : ℝ} (ht : 0≤t) : dist (L t) u=t*2 := by
    rw [dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht,duv]
  have dr {t : ℝ} (ht : t≤1) : dist (L t) v=(1-t)*2 := by
    rw [dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),duv]
  have middle : segment ℝ (L b) (L (1-b))=L '' Icc b (1-b) := by
    rw [←image_segment,segment_eq_Icc (by linarith : b≤1-b)]
  let U := ball (0:E) 3 \ (closedBall u r ∪ closedBall v r)
  have openU : IsOpen U := isOpen_ball.sdiff (isClosed_closedBall.union isClosed_closedBall)
  have sub : U ⊆ roundSource u v r := fun x hx =>
    ⟨ball_subset_closedBall hx.1,fun h => hx.2 (h.imp (fun t => ball_subset_closedBall t) (fun t => ball_subset_closedBall t))⟩
  refine ⟨L b,L (1-b),rfl,rfl,?_,?_,?_,?_,?_⟩
  · rw [mem_ball,dl hb.le]; dsimp [b]; linarith
  · rw [mem_ball,dr (by linarith)]; dsimp [b]; linarith
  · intro h
    have eq := congrArg (fun x => dist x u) h
    change dist (L b) u=dist (L (1-b)) u at eq
    rw [dl hb.le,dl (by linarith)] at eq; linarith
  · rw [middle]; rintro _ ⟨t,ht,rfl⟩; apply interior_maximal sub openU
    have h₀ : 0≤t := by linarith [ht.1]
    have h₁ : t≤1 := by linarith [ht.2]
    have on : L t∈segment ℝ u v := lineMap_mem_segment ℝ u v ⟨h₀,h₁⟩
    have norm := (convex_closedBall (0:E) 1).segment_subset (by simpa using hu) (by simpa using hv) on
    refine ⟨closedBall_subset_ball (by norm_num : (1:ℝ)<3) norm,?_⟩
    rintro (bad|bad)
    · have bad' := mem_closedBall.mp bad; rw [dl h₀] at bad'; dsimp [b] at ht; linarith [ht.1]
    · have bad' := mem_closedBall.mp bad; rw [dr h₁] at bad'; dsimp [b] at ht; linarith [ht.2]
  · rw [segment_eq_image_lineMap,middle]
    rintro _ ⟨t,ht,rfl⟩
    by_cases h₀ : t<b
    · exact Or.inl (Or.inl (mem_ball.mpr (by rw [dl ht.1]; dsimp [b] at h₀; linarith)))
    by_cases h₁ : 1-b<t
    · exact Or.inl (Or.inr (mem_ball.mpr (by rw [dr ht.2]; dsimp [b] at h₁; linarith)))
    exact Or.inr ⟨t,⟨le_of_not_gt h₀,le_of_not_gt h₁⟩,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
