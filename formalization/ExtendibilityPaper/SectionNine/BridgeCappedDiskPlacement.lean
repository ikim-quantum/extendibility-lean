import ExtendibilityPaper.SectionNine.BridgeSpineFillingPlacement

/-! Compactly supported simultaneous placement of two labeled disks, for
straightening the caps in the material source of a bridge. -/
noncomputable section
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Cut off the increments of a given ambient motion outside a compact ball.
On the prescribed compact set the new motion agrees throughout the unit interval. -/
theorem supported_compact_track (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d)
    (hs : ContDiff ℝ ∞ (fun p : ℝ × Ambient d => H p.1 p.2)) (start : ∀ x, H 0 x=x)
    {K : Set (Ambient d)} (hc : IsCompact K) :
    ∃ (A : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (S : Set (Ambient d)), IsCompact S ∧
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => A z.1 z.2) ∧ (∀ x, A 0 x=x) ∧
      ∀ t∈Icc (0:ℝ) 1, EqOn (A t) id Sᶜ ∧ EqOn (A t) (H t) K := by
  let T := (fun p : ℝ × Ambient d => H p.1 p.2) '' (Icc (0:ℝ) 1 ×ˢ K)
  have ht : IsCompact T := (isCompact_Icc.prod hc).image hs.continuous
  obtain ⟨R,_,hR⟩ := ht.isBounded.subset_ball_lt 0 0
  obtain ⟨χ,sχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤)
    (isOpen_ball (x:=(0:Ambient d)) (ε:=R)) ht.isClosed hR
  let G (a b : ℝ) (x : Ambient d) := x + χ x • (H b ((H a).symm x)-x)
  have first : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Ambient d => (z.1.1,z.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have sg : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × Ambient d => G z.1.1 z.1.2 z.2) :=
    contDiff_snd.add ((sχ.comp contDiff_snd).smul ((hs.comp ((contDiff_snd.comp contDiff_fst).prodMk
      ((SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hs).comp first))).sub contDiff_snd))
  let S := closedBall (0:Ambient d) R
  have fix (a b : ℝ) (x : Ambient d) (hx : x ∉ S) : G a b x=x := by
    have hz : χ x=0 := notMem_support.mp (supp ▸ fun h => hx (ball_subset_closedBall h))
    simp [G,hz]
  let P (t : ℝ) : K ⊕ (Sᶜ : Set (Ambient d)) → Ambient d :=
    Sum.elim (fun x => H t x) Subtype.val
  obtain ⟨A,sA,startA,track⟩ := realize_increments G P sg (fun a x => by simp [G]) R
    (fun a b x hx => fix a b x (by simpa [S,mem_closedBall_zero_iff] using hx))
    (by
      intro t h u _ z
      cases z with
      | inl x =>
        have hx := (one _).mp (show H t x ∈ T from ⟨(t,x),⟨h,x.property⟩,rfl⟩)
        simp [P,G,hx]
      | inr x => exact fix t u x x.property)
  refine ⟨A,S,isCompact_closedBall _ _,sA,startA,fun t ht => ⟨fun x hx => track t ht (Sum.inr ⟨x,hx⟩),?_⟩⟩
  intro x hx
  simpa only [P,Sum.elim_inl,start] using track t ht (Sum.inl ⟨x,hx⟩)

private theorem disk_gap (F G : SmoothDiskEmbedding d) (h : Disjoint F.image G.image) :
    ∃ δ : ℝ, 0<δ ∧ ∀ x∈F.image, ∀ y∈G.image, δ ≤ dist x y := by
  have cf : IsCompact F.image := isCompact_range F.map.contMDiff.continuous
  have cg : IsCompact G.image := isCompact_range G.map.contMDiff.continuous
  obtain ⟨r,hr,sub⟩ := cf.exists_cthickening_subset_open cg.isClosed.isOpen_compl h.subset_compl_right
  exact ⟨r,hr,fun x hx y hy => le_of_not_ge fun far =>
    sub (mem_cthickening_of_dist_le y x r F.image hx (dist_comm x y ▸ far)) hy⟩

/-- One compactly supported ambient diffeomorphism places two arbitrarily
shaped disjoint closed disks on two specified disjoint disk images. -/
theorem supported_disk_pair_placement (hd : 2≤d) (F G F' G' : SmoothDiskEmbedding d)
    (apart : Disjoint F.image G.image) (apart' : Disjoint F'.image G'.image) :
    ∃ (A : Ambient d ≃ₘ[ℝ] Ambient d) (S : Set (Ambient d)), IsCompact S ∧ EqOn A id Sᶜ ∧
      A '' F.image=F'.image ∧ A '' G.image=G'.image := by
  obtain ⟨r,hr,h⟩ := disk_gap F G apart
  obtain ⟨s,hs,k⟩ := disk_gap F' G' apart'
  obtain ⟨u,v,⟨P,sP,p₀,p₁,p₂,_⟩,Q,sQ,q₀,q₁,q₂,_⟩ := common_round_fillings hd F G F' G'
    (lt_min hr hs) (fun x hx y hy => (min_le_left r s).trans (h x hx y hy))
    (fun x hx y hy => (min_le_right r s).trans (k x hx y hy))
  let H (t : ℝ) := (P t).trans (Q t).symm
  have sH : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) :=
    (SmoothDiffeomorphFamilyInverse.contDiff_inverse_family Q sQ).comp (contDiff_fst.prodMk sP)
  have start (x) : H 0 x=x := (Q 0).injective (by change Q 0 ((Q 0).symm (P 0 x))=Q 0 x; rw [Diffeomorph.apply_symm_apply,p₀,q₀])
  obtain ⟨path,S,cS,_,_,acts⟩ := supported_compact_track H sH start
    ((isCompact_range F.map.contMDiff.continuous).union (isCompact_range G.map.contMDiff.continuous))
  let A := path 1
  obtain ⟨fix,eq⟩ := acts 1 ⟨zero_le_one,le_rfl⟩
  have move {X Y T : Set (Ambient d)} (sub : X ⊆ F.image ∪ G.image)
      (x : P 1 '' X=T) (y : Q 1 '' Y=T) : A '' X=Y := by
    rw [(eq.mono sub).image_eq]
    change ((Q 1).symm ∘ P 1) '' X=Y
    rw [image_comp,x,← y,←image_comp]
    exact (show (Q 1).symm ∘ Q 1=id from funext (Q 1).symm_apply_apply) ▸ image_id Y
  exact ⟨A,S,cS,fix,move subset_union_left p₁ q₁,move subset_union_right p₂ q₂⟩
end ExtendibilityPaper.SectionNine.BridgeSpine
