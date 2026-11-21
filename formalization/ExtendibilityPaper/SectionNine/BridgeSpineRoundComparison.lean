import ExtendibilityPaper.SectionNine.BridgeSpineNeckComparison
import ExtendibilityPaper.SectionNine.BridgeSpineAxialCover

/-! Apply the framed neck comparison to the actual endpoint immersions on
the round material source. The starting maps are their restrictions to
one material tube, and the terminal maps agree on the entire tube. -/
noncomputable section
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

theorem round_source_neck_comparison (hd : 2≤d) (j f h : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)))
    (c d' : Ambient d) {R T δ : ℝ} (hR : 0<R) (hT : 0<T) (hδ : 0≤δ)
    (dis : Disjoint (ball c R) (ball d' T))
    (gap : ∀ x∈closedBall c R, ∀ y∈closedBall d' T, δ≤dist x y) :
    ∃ p q : Ambient d, p=AffineMap.lineMap u v (cutTime r a) ∧
      q=AffineMap.lineMap u v (1-cutTime r a) ∧ p∈ball u a ∧ q∈ball v a ∧ p≠q ∧
      segment ℝ u v ⊆ ball u a ∪ ball v a ∪ segment ℝ p q ∧
      let V := (ℝ ∙ (q-p))ᗮ
      ∃ (B : (ℝ × V) ≃L[ℝ] Ambient d) (D : (ℝ × V) ≃ₘ[ℝ] (ℝ × V)) (e : ℝ × V → M)
        (O : Set (ℝ × V)) (w : ℝ) (shift : ℝ → Ambient d) (g k : ℝ × V → Ambient d),
        (∀ s : ℝ, p+B (s,0)=AffineMap.lineMap p q s) ∧ D 0=0 ∧ D (1,0)=(1,0) ∧
        (∀ z, (p+B z∉ball u a ∪ ball v a ∨
          p+B z∈closedBall u (protectedRadius r a) ∪ closedBall v (protectedRadius r a) ∨
          p+B z∉range j.map) → D z=z) ∧
        IsOpen O ∧ (∀ s∈Icc (0:ℝ) 1, (s,0)∈O) ∧ (∀ z∈O, j.map (e z)=p+B (D z)) ∧
        EqOn g (f.map ∘ e) O ∧ EqOn k (h.map ∘ e) O ∧
        0<w ∧ Icc (0:ℝ) 1 ×ˢ closedBall (0:V) w ⊆ O ∧ ContDiff ℝ ∞ shift ∧ shift 0=0 ∧
        ∃ (F : NeckMotion g shift (closedBall c R) (closedBall d' T) δ w)
          (H : NeckMotion k shift (closedBall c R) (closedBall d' T) δ w),
          F.neck 1=H.neck 1 ∧ ∀ x, F.distal 1 x=H.distal 1 x := by
  obtain ⟨p,q,pc,qc,hp,hq,hpq,cover,B,e,g,k,O,axis,oO,core,je,sg,sk,eg,ek,reg,eq₀,eq₁⟩ :=
    matched_neck_germs j f h ij u v hu hv sep hr hra ha model same
  let V := (ℝ ∙ (q-p))ᗮ
  have nz := sub_ne_zero.mpr hpq.symm
  have fin := (ℝ ∙ (q-p)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton nz,finrank_euclideanSpace_fin] at fin
  let : Nontrivial V := Module.finrank_pos_iff.mp (by change 0<Module.finrank ℝ (ℝ ∙ (q-p))ᗮ; omega)
  let A (z : ℝ × V) := p+B z
  let C := closedBall u (protectedRadius r a) ∪ closedBall v (protectedRadius r a)
  let S := O ∩ (A ⁻¹' ((ball u a ∪ ball v a) \ C))
  have duv : dist u v=2 := le_antisymm (by
    calc dist u v ≤ dist u 0+dist 0 v := dist_triangle ..
         _ ≤ 2 := by rw [dist_zero_right,dist_zero_left]; linarith) sep
  have order : cutTime r a≤1-cutTime r a := by unfold cutTime; linarith
  have outsideP : p∉C := pc ▸ cut_outside_protected u v duv hr hra ⟨le_rfl,order⟩
  have outsideQ : q∉C := qc ▸ cut_outside_protected u v duv hr hra ⟨order,le_rfl⟩
  have oS : IsOpen S := oO.inter (((isOpen_ball.union isOpen_ball).sdiff
    (isClosed_closedBall.union isClosed_closedBall)).preimage (continuous_const.add B.continuous))
  have s₀ : (0:ℝ × V)∈S := by
    refine ⟨core 0 ⟨le_rfl,zero_le_one⟩,?_⟩
    change p+B (0,0)∈(ball u a ∪ ball v a) \ C; rw [axis,AffineMap.lineMap_apply_zero]
    exact ⟨Or.inl hp,outsideP⟩
  have s₁ : ((1,0):ℝ × V)∈S := by
    refine ⟨core 1 ⟨zero_le_one,le_rfl⟩,?_⟩
    change p+B (1,0)∈(ball u a ∪ ball v a) \ C; rw [axis,AffineMap.lineMap_apply_one]
    exact ⟨Or.inr hq,outsideQ⟩
  obtain ⟨D,w,shift,D₀,D₁,DO,keep,hw,ss,start,F,H,finish,ends⟩ :=
    compare_necks_of_matching_germs g k sg sk oO core reg eq₀ eq₁ S oS s₀ s₁ c d' hR hT hδ dis gap
  have fixed (z : ℝ × V) (out : A z∉ball u a ∪ ball v a ∨ A z∈C ∨ A z∉range j.map) : D z=z := by
    apply keep z
    intro hz
    rcases out with hc|hc|hc
    · exact hc hz.2.1
    · exact hz.2.2 hc
    · exact hc ⟨e z,je z hz.1⟩
  have into : MapsTo D O O := mapsTo_iff_image_subset.mpr DO.le
  obtain ⟨Z,Y,_,oY,iZ,iY,inO⟩ := generalized_tube_lemma isCompact_Icc (isCompact_singleton (x:=(0:V))) oO
    (by rintro ⟨t,y⟩ ⟨ht,hy⟩; change y=0 at hy; subst y; exact core t ht)
  obtain ⟨b,hb,fit⟩ := Metric.mem_nhds_iff.mp (oY.mem_nhds (iY (mem_singleton _)))
  let w' := min w (b/2)
  have smaller : w'≤w := min_le_left ..
  have closedFit : Icc (0:ℝ) 1 ×ˢ closedBall (0:V) w' ⊆ O := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    exact inO ⟨iZ hs,fit (closedBall_subset_ball ((min_le_right ..).trans_lt (half_lt_self hb)) hy)⟩
  let thin {l : ℝ × V → Ambient d} (L : NeckMotion l shift (closedBall c R) (closedBall d' T) δ w) :
      NeckMotion l shift (closedBall c R) (closedBall d' T) δ w' := { L with
    regular := fun t s hs y hy => L.regular t s hs y (hy.trans smaller)
    left := fun t s hs y hy => L.left t s ⟨hs.1,hs.2.trans smaller⟩ y (hy.trans smaller)
    right := fun t s hs y hy => L.right t s ⟨(sub_le_sub_left smaller 1).trans hs.1,hs.2⟩ y (hy.trans smaller) }
  exact ⟨p,q,pc,qc,hp,hq,hpq,cover,B,D,e ∘ D,O,w',shift,g ∘ D,k ∘ D,axis,D₀,D₁,fixed,oO,core,
    fun z hz => je (D z) (into hz),fun _ hz => eg (into hz),fun _ hz => ek (into hz),
    lt_min hw (half_pos hb),closedFit,ss,start,thin F,thin H,finish,ends⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.round_source_neck_comparison do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
