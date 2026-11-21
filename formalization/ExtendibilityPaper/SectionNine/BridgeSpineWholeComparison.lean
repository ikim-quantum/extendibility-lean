import ExtendibilityPaper.SectionNine.BridgeSpineRoundComparison
import ExtendibilityPaper.SectionNine.BridgeSpineAdaptedSource
import ExtendibilityPaper.SectionNine.BridgeSpineGlueMotion

/-! On a common round source, agreement on the parametrized end collars
suffices to compare the two prescribed whole bridge maps. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

omit [IsManifold (𝓡∂ d) ∞ M] in
private theorem compression_prefix (f : ImmersedRegion d M N) (e : ℝ → M → M)
    (se : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡∂ d) ∞ (uncurry e))
    (re : ∀ t x, Injective (mfderiv (𝓡∂ d) (𝓡∂ d) (e t) x)) (start : ∀ x, e 0 x=x)
    (U W : Set M) (fix : ∀ t, EqOn (e t) id (U∪W)) {A B : Set (Ambient d)} {δ : ℝ}
    (gap : ∀ x∈A, ∀ y∈B, δ≤dist x y) :
    ∃ P : TrackedMaterialPath f U W A B δ, (∀ x, (P.region 1).map x=f.map (e 1 x)) ∧
      (∀ x, P.first 1 x=x) ∧ (∀ x, P.last 1 x=x) := by
  have slice (t : ℝ) := se.comp ((contMDiff_const (c:=t)).prodMk contMDiff_id)
  let P : TrackedMaterialPath f U W A B δ := {
    region := fun t => sourceComposition f (e t) (slice t) (re t)
    first := fun _ => Diffeomorph.refl (𝓡 d) (Ambient d) ∞
    last := fun _ => Diffeomorph.refl (𝓡 d) (Ambient d) ∞
    boundary := fun _ => rfl, smooth := f.map.contMDiff.comp se
    first_smooth := contDiff_snd, last_smooth := contDiff_snd
    start := fun x => congrArg f.map (start x)
    first_start := fun _ => rfl, last_start := fun _ => rfl
    at_first := fun t x hx => congrArg f.map (fix t (Or.inl hx))
    at_last := fun t x hx => congrArg f.map (fix t (Or.inr hx))
    gap := by rintro t _ _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩; exact gap x hx y hy }
  exact ⟨P,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- Glue on a compressed neighborhood and undo the compression at the
target. The collar motions extend to ambient diffeomorphisms on both
sides, with full clearance for the designated round fillings. -/
theorem round_source_matched_comparison [CompactSpace M] [T2Space M] (hd : 2≤d)
    (j f h : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)))
    (c d' : Ambient d) {R T δ : ℝ} (hR : 0<R) (hT : 0<T) (hδ : 0≤δ)
    (dis : Disjoint (ball c R) (ball d' T))
    (gap : ∀ x∈closedBall c R, ∀ y∈closedBall d' T, δ≤dist x y) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ pair : MatchedPathPair f h
      (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b)
      (j.map ⁻¹' closedBall u b) (j.map ⁻¹' closedBall v b)
      (closedBall c R) (closedBall d' T) (closedBall c R) (closedBall d' T) δ,
      (∀ x, pair.alignment x=x) ∧ (∀ x, pair.left.first 1 x=pair.right.first 1 x) ∧
      (∀ x, pair.left.last 1 x=pair.right.last 1 x) := by
  obtain ⟨p,q,pc,qc,hp,hq,pq,_,B,D,e,O,w,shift,g,k,axis,_,_,keep,oO,core,je,eg,ek,
    hw,closedFit,ss,start,P,Q,endN,endR⟩ :=
    round_source_neck_comparison hd j f h ij u v hu hv sep hr hra ha model same c d' hR hT hδ dis gap
  let V := (ℝ ∙ (q-p))ᗮ
  let caps := ball u a ∪ ball v a
  let prot := closedBall u (protectedRadius r a) ∪ closedBall v (protectedRadius r a)
  obtain ⟨J,iJ,rJ,fixed,inCaps,read,sz,rz⟩ := adapt_source_to_neck j ij p B D caps prot keep
  let z (x : M) := B.symm (J.map x-p)
  have duv : dist u v=2 := le_antisymm (by
    calc dist u v ≤ dist u 0+dist 0 v := dist_triangle ..
         _ ≤ 2 := by rw [dist_zero_right,dist_zero_left]; linarith) sep
  obtain ⟨b,L,S,H,rb,bm,bh,oL,oS,oH,disjoint,Lu,Sv,La,Sa,cover,band,near,far⟩ :=
    axial_collar_cover u v p q duv hr hra ha hw pc qc B axis
  let Y := J.map ⁻¹' (L ∪ S ∪ H)
  have fits : J.map ⁻¹' (closedBall u b ∪ closedBall v b ∪ segment ℝ u v) ⊆ Y := by
    rintro x ((l|r')|s)
    · exact Or.inl (Or.inl (Lu l))
    · exact Or.inl (Or.inr (Sv r'))
    · exact cover s
  obtain ⟨m,_,sm,_,rm,m₀,mfix,inside,_⟩ := compress_material_source J f iJ u v hu hv sep hr rb bh
    (rJ.trans model) Y (((oL.union oS).union oH).preimage J.map.contMDiff.continuous) fits
  let U := j.map ⁻¹' closedBall u b
  let W := j.map ⁻¹' closedBall v b
  have onCollar {x : M} (hx : x∈U∪W) : J.map x=j.map x := by
    apply fixed
    exact hx.imp (fun h => closedBall_subset_closedBall bm.le h) (fun h => closedBall_subset_closedBall bm.le h)
  have fix (t : ℝ) : EqOn (m t) id (U∪W) := by
    intro x hx; apply mfix t; change J.map x∈closedBall u b ∪ closedBall v b; rw [onCollar hx]; exact hx
  obtain ⟨F,fm,fA,fB⟩ := compression_prefix f m sm rm m₀ U W fix gap
  obtain ⟨G,gm,gA,gB⟩ := compression_prefix h m sm rm m₀ U W fix gap
  let y (x : M) := J.map (m 1 x)
  have s₁ : ContMDiff (𝓡∂ d) (𝓡∂ d) ∞ (m 1) := sm.comp ((contMDiff_const (c:=(1:ℝ))).prodMk contMDiff_id)
  have cy : Continuous y := J.map.contMDiff.continuous.comp s₁.continuous
  let C : HandleCharts (d:=d) M V := {
    left := y ⁻¹' L, right := y ⁻¹' S, neck := y ⁻¹' H
    open_left := oL.preimage cy, open_right := oS.preimage cy, open_neck := oH.preimage cy
    disjoint := disjoint.preimage y
    cover := fun x => or_assoc.mp (inside (mem_range_self x))
    chart := z ∘ m 1, smooth_chart := (sz.comp s₁).contMDiffOn
    regular_chart := fun x _ => by
      change Injective (mfderiv (𝓡∂ d) 𝓘(ℝ,ℝ × V) (z ∘ m 1) x)
      rw [mfderiv_comp _ (sz.mdifferentiableAt (by simp)) (s₁.mdifferentiableAt (by simp))]
      exact (rz _).comp (rm 1 x) }
  have uL : U ⊆ C.left := by
    intro x hx; change J.map (m 1 x)∈L; rw [fix 1 (Or.inl hx)]; change J.map x∈L
    rw [onCollar (Or.inl hx)]; exact Lu hx
  have wR : W ⊆ C.right := by
    intro x hx; change J.map (m 1 x)∈S; rw [fix 1 (Or.inr hx)]; change J.map x∈S
    rw [onCollar (Or.inr hx)]; exact Sv hx
  have regularBand (x : M) (hx : x∈C.neck) : (C.chart x).1∈Icc (0:ℝ) 1 ∧ ‖(C.chart x).2‖≤w := by
    obtain ⟨ht,hv'⟩ := band (y x) hx; exact ⟨⟨ht.1.le,ht.2.le⟩,hv'.le⟩
  have material (x : M) (hx : x∈C.neck) : C.chart x∈O ∧ e (C.chart x)=m 1 x := by
    have hh := regularBand x hx
    have ho : C.chart x∈O := closedFit ⟨hh.1,by simpa using hh.2⟩
    exact ⟨ho,ij ((je _ ho).trans (read (m 1 x)).symm)⟩
  have eqf : EqOn (g ∘ C.chart) (F.region 1).map C.neck := by
    intro x hx; obtain ⟨ho,equal⟩ := material x hx
    exact (eg ho).trans ((congrArg f.map equal).trans (fm x).symm)
  have eqh : EqOn (k ∘ C.chart) (G.region 1).map C.neck := by
    intro x hx; obtain ⟨ho,equal⟩ := material x hx
    exact (ek ho).trans ((congrArg h.map equal).trans (gm x).symm)
  have agree : EqOn (F.region 1).map (G.region 1).map (C.left∪C.right) := by
    intro x hx; rw [fm,gm]; exact same (inCaps _ (hx.imp (fun l => La l) (fun rr => Sa rr)))
  obtain ⟨pair,idAlign,leftEnd,rightEnd⟩ := glue_matching_necks (F.region 1) (G.region 1) P Q ss start endN endR C U W uL wR
    regularBand (fun x hx => (near (y x) hx).le) (fun x hx => (far (y x) hx).le) eqf eqh agree
  have img {Z : Set (Ambient d)} {L : Ambient d ≃ₘ[ℝ] Ambient d} (h : ∀ x, L x=x) : L '' Z=Z := by
    rw [show (L : Ambient d → Ambient d)=id from funext h,image_id]
  let total := pair.prepend F G (F.boundary 1) (G.boundary 1) (fun _ => rfl) (fun _ => rfl)
    (img fA) (img fB) (img gA) (img gB)
  refine ⟨b,rb,bm.trans (by unfold protectedRadius; linarith),total,idAlign,?_,?_⟩
  · intro x
    change (F.append pair.left (F.boundary 1) (fun _ => rfl) (img fA) (img fB)).first 1 x=(G.append pair.right (G.boundary 1) (fun _ => rfl) (img gA) (img gB)).first 1 x
    rw [TrackedMaterialPath.append_first_one,TrackedMaterialPath.append_first_one,fA,gA,leftEnd]
  · intro x
    change (F.append pair.left (F.boundary 1) (fun _ => rfl) (img fA) (img fB)).last 1 x=(G.append pair.right (G.boundary 1) (fun _ => rfl) (img gA) (img gB)).last 1 x
    rw [TrackedMaterialPath.append_last_one,TrackedMaterialPath.append_last_one,fB,gB,rightEnd]

theorem round_source_whole_comparison [CompactSpace M] [T2Space M] (hd : 2≤d)
    (j f h : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)))
    (c d' : Ambient d) {R T δ : ℝ} (hR : 0<R) (hT : 0<T) (hδ : 0≤δ)
    (dis : Disjoint (ball c R) (ball d' T))
    (gap : ∀ x∈closedBall c R, ∀ y∈closedBall d' T, δ≤dist x y) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ P : TrackedMaterialPath f (j.map ⁻¹' closedBall u b)
      (j.map ⁻¹' closedBall v b) (closedBall c R) (closedBall d' T) δ,
      ∀ x, (P.region 1).map x=h.map x := by
  obtain ⟨b,rb,ba,pair,idAlign,_,_⟩ := round_source_matched_comparison hd j f h ij u v hu hv sep
    hr hra ha model same c d' hR hT hδ dis gap
  obtain ⟨path,hpath⟩ := pair.connect
  exact ⟨b,rb,ba,path,fun x => (hpath x).trans (congrArg h.map (idAlign x))⟩

/-- At zero clearance the actual fillings may coincide. The two collar
maps remain tracked throughout, including their material parametrizations. -/
theorem round_source_whole_comparison_overlap [CompactSpace M] [T2Space M] (hd : 2≤d)
    (j f h : ImmersedRegion d M N) (ij : Injective j.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r a : ℝ} (hr : 0<r) (hra : r<a) (ha : a<1/2)
    (model : range j.map=roundSource u v r)
    (same : EqOn f.map h.map (j.map ⁻¹' (ball u a ∪ ball v a)))
    (A B : Set (Ambient d)) :
    ∃ b : ℝ, r<b ∧ b<a ∧ ∃ P : TrackedMaterialPath f (j.map ⁻¹' closedBall u b)
      (j.map ⁻¹' closedBall v b) A B 0, ∀ x, (P.region 1).map x=h.map x := by
  have dis : Disjoint (ball u (1/4:ℝ)) (ball v (1/4:ℝ)) :=
    Metric.ball_disjoint_ball (by linarith)
  obtain ⟨b,rb,ba,P,finish⟩ := round_source_whole_comparison hd j f h ij u v hu hv sep hr hra ha model same
    u v (by norm_num) (by norm_num) le_rfl dis (fun _ _ _ _ => dist_nonneg)
  exact ⟨b,rb,ba,{P with gap := fun _ _ _ _ _ _ => dist_nonneg},finish⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.round_source_whole_comparison do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
