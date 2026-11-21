import ExtendibilityPaper.SectionNine.BridgeSpineNeckCuts

/-! Open material sets for gluing a thin neck to its two collars. The
overlaps are confined to the prescribed end bands of the tube. -/
noncomputable section
open Set Function Metric Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The small collar protected during compression lies strictly before
either cut of the joining axis. -/
theorem cut_outside_protected (u v : E) (duv : dist u v=2) {r a : ℝ}
    (hr : 0<r) (hra : r<a) {s : ℝ}
    (hs : s∈Icc (cutTime r a) (1-cutTime r a)) :
    AffineMap.lineMap u v s∉closedBall u (protectedRadius r a) ∪ closedBall v (protectedRadius r a) := by
  have h₀ : 0≤s := by dsimp [cutTime] at hs; linarith [hs.1]
  have h₁ : s≤1 := by dsimp [cutTime] at hs; linarith [hs.2]
  rintro (h|h)
  · rw [mem_closedBall,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg h₀,duv] at h
    dsimp [protectedRadius] at h; dsimp [cutTime] at hs; linarith [hs.1]
  · rw [mem_closedBall,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),duv] at h
    dsimp [protectedRadius] at h; dsimp [cutTime] at hs; linarith [hs.2]

theorem axial_collar_cover (u v p q : E) (duv : dist u v=2) {r a w : ℝ}
    (hr : 0<r) (hra : r<a) (ha : a<1/2) (hw : 0<w)
    (pc : p=AffineMap.lineMap u v (cutTime r a)) (qc : q=AffineMap.lineMap u v (1-cutTime r a))
    (B : (ℝ × V) ≃L[ℝ] E) (axis : ∀ s : ℝ, p+B (s,0)=AffineMap.lineMap p q s) :
    let z (x : E) := B.symm (x-p)
    ∃ (b : ℝ) (L R T : Set E), r<b ∧ b<protectedRadius r a ∧ b<1/2 ∧
      IsOpen L ∧ IsOpen R ∧ IsOpen T ∧ Disjoint L R ∧
      closedBall u b ⊆ L ∧ closedBall v b ⊆ R ∧ L ⊆ ball u a ∧ R ⊆ ball v a ∧
      segment ℝ u v ⊆ L ∪ R ∪ T ∧
      (∀ x∈T, (z x).1∈Ioo (0:ℝ) 1 ∧ ‖(z x).2‖<w) ∧
      (∀ x∈L∩T, (z x).1<w) ∧ (∀ x∈R∩T, 1-w<(z x).1) := by
  let z (x : E) := B.symm (x-p)
  have cz : Continuous z := B.symm.continuous.comp (continuous_id.sub continuous_const)
  let k := cutTime r a
  let m := protectedRadius r a
  let b := (r+m)/2
  have cuts : 0<k ∧ k<1/2 := by dsimp [k,cutTime]; constructor <;> linarith
  have margins : r<b ∧ b<m ∧ m<a := by dsimp [b,m,protectedRadius]; exact ⟨by linarith,by linarith,by linarith⟩
  let L := (ball u a ∩ {x | (z x).1<w}) ∪ ball u m
  let R := (ball v a ∩ {x | 1-w<(z x).1}) ∪ ball v m
  let T := ({x | (z x).1∈Ioo (0:ℝ) 1} ∩ {x | ‖(z x).2‖<w}) \
    (closedBall u m ∪ closedBall v m)
  have ol : IsOpen L := (isOpen_ball.inter (isOpen_lt cz.fst continuous_const)).union isOpen_ball
  have or' : IsOpen R := (isOpen_ball.inter (isOpen_lt continuous_const cz.fst)).union isOpen_ball
  have ot : IsOpen T := ((isOpen_Ioo.preimage cz.fst).inter (isOpen_lt cz.snd.norm continuous_const)).sdiff
    (isClosed_closedBall.union isClosed_closedBall)
  have hl : L⊆ball u a := union_subset inter_subset_left (ball_subset_ball margins.2.2.le)
  have hr' : R⊆ball v a := union_subset inter_subset_left (ball_subset_ball margins.2.2.le)
  have dis : Disjoint L R := (Metric.ball_disjoint_ball (by rw [duv]; linarith : a+a≤dist u v)).mono hl hr'
  refine ⟨b,L,R,T,margins.1,margins.2.1,margins.2.1.trans (margins.2.2.trans ha),
    ol,or',ot,dis,(closedBall_subset_ball margins.2.1).trans subset_union_right,
    (closedBall_subset_ball margins.2.1).trans subset_union_right,hl,hr',?_,fun x hx => hx.1,?_,?_⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    let s := (t-k)/(1-2*k)
    have pos : 0<1-2*k := by linarith [cuts.2]
    have eq : AffineMap.lineMap p q s=AffineMap.lineMap u v t := by
      rw [pc,qc,←(AffineMap.lineMap u v : ℝ →ᵃ[ℝ] E).apply_lineMap]
      congr 1
      change AffineMap.lineMap k (1-k) s=t
      rw [AffineMap.lineMap_apply]
      change s*((1-k)-k)+k=t
      dsimp [s]; rw [show 1-k-k=1-2*k by ring,div_mul_cancel₀ _ pos.ne']; ring
    have coords : z (AffineMap.lineMap u v t)=(s,0) := by
      dsimp [z]; rw [←eq,←axis,add_sub_cancel_left,B.symm_apply_apply]
    rcases le_or_gt t k with left|lo
    · apply Or.inl; apply Or.inl; apply Or.inl; constructor
      · rw [mem_ball,dist_lineMap_left,Real.norm_eq_abs,abs_of_nonneg ht.1,duv]
        dsimp [k,cutTime] at left; linarith
      · change (z _).1<w; rw [coords]
        exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr left) pos.le).trans_lt hw
    rcases le_or_gt (1-k) t with right|hi
    · apply Or.inl; apply Or.inr; apply Or.inl; constructor
      · rw [mem_ball,dist_lineMap_right,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),duv]
        dsimp [k,cutTime] at right; linarith
      · change 1-w<(z _).1; rw [coords]
        exact (by linarith : 1-w<1).trans_le ((one_le_div pos).mpr (by linarith : 1-2*k≤t-k))
    · apply Or.inr; refine ⟨?_,cut_outside_protected u v duv hr hra ⟨lo.le,hi.le⟩⟩
      change (z _).1∈Ioo (0:ℝ) 1 ∧ ‖(z _).2‖<w
      rw [coords]
      exact ⟨⟨div_pos (sub_pos.mpr lo) pos,(div_lt_one pos).mpr (by linarith)⟩,by simpa using hw⟩
  · rintro x ⟨left,tube⟩
    exact (left.resolve_right (fun hx => tube.2 (Or.inl (ball_subset_closedBall hx)))).2
  · rintro x ⟨right,tube⟩
    exact (right.resolve_right (fun hx => tube.2 (Or.inr (ball_subset_closedBall hx)))).2

end ExtendibilityPaper.SectionNine.BridgeSpine
