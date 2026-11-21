import ExtendibilityPaper.SectionNine.BridgeFramePrecomposeCaps
import ExtendibilityPaper.SectionNine.BridgeFrameCoreExtension

/-! Realize the whole narrowed source as a constructed bridge for an
arbitrary physical immersion, fixing the original occupied marked ends. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f h : ImmersedRegion d M N} {a b : MarkedAnnularEnd f} {c e : MarkedAnnularEnd h} {profile : MaterialTubeProfile}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

private theorem same_cap {q : ImmersedRegion d M N} (c : MarkedAnnularEnd h) (c' : MarkedAnnularEnd q) (F : M→M)
    (hw : ∀ x,q.map x=h.map (F x)) (isCap : BijOn F c.source c.source) (mk : c'.mark=c.mark) :
    range c'.annulus.map=range c.annulus.map := by
  rw [←marked_shell_image,←marked_shell_image,show c'.source=c.source by simp only [MarkedAnnularEnd.source,mk]]
  rw [show (q.map : M→Ambient d)=h.map ∘ F from funext hw,image_comp,isCap.image_eq]

private theorem inj_cap {q : ImmersedRegion d M N} (c : MarkedAnnularEnd q) : InjOn q.map c.source := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ he
  rw [c.physical,c.physical] at he; exact congrArg c.mark (c.embedded he)

/-- Only the construction's fixed source data are needed. The physical
endpoint can be any immersion with the same two marked annuli. -/
theorem material_chart_by_source_narrowing {B : MaterialBridgeChart a b profile V}
    (C : InteriorCoreChart B) (st : CompressionStable B) (c e : MarkedAnnularEnd h)
    (hn : a.mark=c.mark) (hf : b.mark=e.mark) :
    ∃ Q : ℝ → ImmersedRegion d M N,
      ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (Q z.1).map z.2) ∧
      (∀ x, (Q 0).map x=h.map x) ∧
      (∀ t, ∃ L R : MarkedAnnularEnd (Q t), L.mark=c.mark ∧ R.mark=e.mark ∧ L.outer=c.outer ∧ R.outer=e.outer) ∧
      ∃ L R : MarkedAnnularEnd (Q 1), L.mark=c.mark ∧ R.mark=e.mark ∧ L.outer=c.outer ∧ R.outer=e.outer ∧
        Nonempty (MaterialBridgeChart L R profile V) := by
  obtain ⟨g,hg,O,hO,haxis,hOd,he,reg⟩ := C.extend h
  obtain ⟨n,m,ls,rs⟩ := C.physical_sides c e hn hf
  have n₀ : (0:ℝ × V)∈O := haxis _ ⟨le_rfl,zero_le_one⟩
  have m₁ : ((1,0):ℝ × V)∈O := haxis _ ⟨zero_le_one,le_rfl⟩
  have physN : g 0=c.annulus.map (B.nearPoint,0) := (he n₀).trans ((congrArg h.map n).trans (c.physical _))
  have physF : g (1,0)=e.annulus.map (B.farPoint,0) := (he m₁).trans ((congrArg h.map m).trans (e.physical _))
  let L := interior {z : ℝ × V | g z∈range c.annulus.map ↔ z.1≤0} ∩ g ⁻¹' interior c.outer.image
  let R := interior {z : ℝ × V | g z∈range e.annulus.map ↔ 1≤z.1} ∩ g ⁻¹' interior e.outer.image
  have oL : IsOpen L := isOpen_interior.inter (isOpen_interior.preimage hg.continuous)
  have oR : IsOpen R := isOpen_interior.inter (isOpen_interior.preimage hg.continuous)
  have inL : (0:ℝ × V)∈L := by
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,by change g 0∈interior c.outer.image; rw [physN]; exact c.inner_in_outer _⟩
    filter_upwards [ls,hO.mem_nhds n₀] with z hz ho
    exact (he ho) ▸ hz
  have inR : ((1,0):ℝ × V)∈R := by
    refine ⟨mem_interior_iff_mem_nhds.mpr ?_,by change g (1,0)∈interior e.outer.image; rw [physF]; exact e.inner_in_outer _⟩
    filter_upwards [rs,hO.mem_nhds m₁] with z hz ho
    exact (he ho) ▸ hz
  obtain ⟨k,hk,hle,allTube,atL,atR⟩ := B.uniform_compression O L R hO oL oR haxis inL inR
  obtain ⟨K⟩ := narrow_whole_source B st hk hle
  obtain ⟨Q,hQ,phys,start,marks⟩ := K.at_immersion hn hf
  obtain ⟨A,D,am,dm,af,df⟩ := marks 1
  refine ⟨Q,hQ,start,marks,A,D,am,dm,af,df,?_⟩
  let S := B.pieces
  let T := B.charts
  let F := compress (V:=V) k
  let G := g ∘ F
  have hF : ContDiff ℝ ∞ F := smooth_compress.comp (contDiff_const.prodMk contDiff_id)
  have hG := hg.comp hF
  have toO := allTube k ⟨hk.le,le_rfl⟩
  have capsN : A.source=c.source := by simp only [MarkedAnnularEnd.source,am]
  have capsF : D.source=e.source := by simp only [MarkedAnnularEnd.source,dm]
  have nearSrc : S.left=A.source := B.near_source.trans (by simp only [MarkedAnnularEnd.source,am,hn])
  have farSrc : S.right=D.source := B.far_source.trans (by simp only [MarkedAnnularEnd.source,dm,hf])
  have capN := same_cap c A (K.map 1) (phys 1) (by simpa only [MarkedAnnularEnd.source,hn] using K.near 1) am
  have capF := same_cap e D (K.map 1) (phys 1) (by simpa only [MarkedAnnularEnd.source,hf] using K.far 1) dm
  have atTube (x : M) (hx : x∈S.tube) : (Q 1).map x=G (T.chart x) := by
    obtain ⟨ht,hh⟩ := K.tube 1 x hx
    rw [K.width_one] at hh
    have hd := hOd (toO (mem_image_of_mem _ hx))
    rw [phys,show G (T.chart x)=h.map (C.eval (F (T.chart x))) from he (toO (mem_image_of_mem _ hx))]
    exact congrArg h.map ((C.inverse _ ht (hh ▸ hd)).symm.trans (congrArg C.eval hh))
  have at_center (x : M) (hx : x∈S.tube) (hzero : (T.chart x).2=0) : K.map 1 x=x := by
    obtain ⟨hx',he⟩ := K.tube 1 x hx
    change (B.charts.chart x).2=0 at hzero
    apply S.tube_chart hx' hx
    exact he.trans (Prod.ext rfl (by simp [compress,hzero]))
  have rn : g 0=A.annulus.map (B.nearPoint,0) := by
    rw [←A.physical,am,←hn,phys,at_center _ C.near_in (by change (B.charts.chart _).2=0; rw [C.near_coord]; rfl)]
    rw [physN,hn,c.physical]
  have rf : g (1,0)=D.annulus.map (B.farPoint,0) := by
    rw [←D.physical,dm,←hf,phys,at_center _ C.far_in (by change (B.charts.chart _).2=0; rw [C.far_coord])]
    rw [physF,hf,e.physical]
  have gReg (z : ℝ × V) (hz : F z∈O) : (fderiv ℝ G z).IsInvertible := by
    have inj : Injective (fderiv ℝ G z) := by
      rw [show G=g ∘ F from rfl,fderiv_comp z (hg.differentiable (by simp) _) (hF.differentiable (by simp) _)]
      exact (reg _ hz).injective.comp (regular_compress _ hk.ne' _)
    obtain ⟨H,_⟩ := B.germs.regular 0 ⟨le_rfl,zero_le_one⟩
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ inj H.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,rfl⟩
  have Fzero : F 0=0 := by change ((0:ℝ),k • (0:V))=(0,0); simp
  have Fone : F (1,0)=(1,0) := by change ((1:ℝ),k • (0:V))=(1,0); simp
  have germ : MaterialTubeGerms G (A.profile B.nearPoint) (D.profile B.farPoint) := by
    refine ⟨hG,fun s hs => gReg _ (by simpa [F,compress] using haxis _ hs),?_,?_,?_,?_⟩
    · change g (F 0)=A.annulus.map _; rwa [Fzero]
    · change g (F (1,0))=D.annulus.map _; rwa [Fone]
    · have hh : F 0∈L := by rwa [Fzero]
      filter_upwards [hF.continuous.continuousAt (oL.mem_nhds hh)] with z hz
      change g (F z)∈range A.annulus.map ↔ z.1≤0
      rw [capN]; exact interior_subset (s:={z | g z∈range c.annulus.map ↔ z.1≤0}) hz.1
    · have hh : F (1,0)∈R := by rwa [Fone]
      filter_upwards [hF.continuous.continuousAt (oR.mem_nhds hh)] with z hz
      change g (F z)∈range D.annulus.map ↔ 1≤z.1
      rw [capF]; exact interior_subset (s:={z | g z∈range e.annulus.map ↔ 1≤z.1}) hz.1
  let S' : HandlePieces (Q 1) T := { S with left_embedded := nearSrc ▸ inj_cap A, right_embedded := farSrc ▸ inj_cap D }
  have faces : HandleFaces S' := ⟨B.faces.cover,B.faces.near,B.faces.far⟩
  have inc (U : Set M) (i : InjOn (Q 1).map U) : InjOn G (T.chart '' (U∩S.tube)) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    exact congrArg T.chart (i hx.1 hy.1 ((atTube _ hx.2).trans (eq.trans (atTube _ hy.2).symm)))
  have gn : (Q 1).map '' S'.left=range c.annulus.map := (congrArg (image (Q 1).map) nearSrc).trans ((marked_shell_image A).trans capN)
  have gf : (Q 1).map '' S'.right=range e.annulus.map := (congrArg (image (Q 1).map) farSrc).trans ((marked_shell_image D).trans capF)
  apply material_chart_from_faces T S' faces _ _ G germ nearSrc farSrc (fun x hx => atTube _ (C.neck hx)) _
    B.full.bound B.full.width B.tube_shape B.near_shape B.far_shape
  · refine ⟨inc _ S'.left_embedded,fun z hz => gReg _ (toO (image_mono inter_subset_right hz)),st.near,?_,Iic 0,?_⟩
    · intro z hz; rw [af]; exact (atL hz).2
    · intro x hx
      filter_upwards [hF.continuous.continuousAt (oL.mem_nhds (atL hx))] with z hz
      rw [gn]; exact interior_subset (s:={z | g z∈range c.annulus.map ↔ z.1≤0}) hz.1
  · refine ⟨inc _ S'.right_embedded,fun z hz => gReg _ (toO (image_mono inter_subset_right hz)),st.far,?_,Ici 1,?_⟩
    · intro z hz; rw [df]; exact (atR hz).2
    · intro x hx
      filter_upwards [hF.continuous.continuousAt (oR.mem_nhds (atR hx))] with z hz
      rw [gf]; exact interior_subset (s:={z | g z∈range e.annulus.map ↔ 1≤z.1}) hz.1
  · intro j hj _ x hx
    apply (gReg _ ?_).injective
    have hkj : k*j∈Icc (0:ℝ) k := ⟨mul_nonneg hk.le hj.1,by simpa using mul_le_mul_of_nonneg_left hj.2 hk.le⟩
    simpa [F,compress,smul_smul] using allTube _ hkj (mem_image_of_mem _ (C.neck hx))

end ExtendibilityPaper.SectionNine.BridgeFrame
