import ExtendibilityPaper.SectionNine.BridgeFrameFixedWidth

/-! A compact attaching disk suffices to construct a regular, embedded
collar invariant under transverse contraction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

structure AttachingFace {g : ℝ × V → Ambient d} (F Cap : Set (Ambient d)) (K : Set (ℝ × V)) where
  embedded : InjOn g K
  regular : ∀ x∈K, (fderiv ℝ g x).IsInvertible
  compressible : ∀ k∈Icc (0:ℝ) 1, MapsTo (compress k) K K
  inside : MapsTo g K (interior F)
  heights : Set ℝ
  side : ∀ x∈K, ∀ᶠ z in 𝓝 x, g z∈Cap ↔ z.1∈heights

/-- Compactness and the inverse-function theorem simultaneously give an
embedded collar of the full attaching disk, with exactly its original
physical side and enough room for arbitrary positive thinning. -/
theorem AttachingFace.exists_sheet {g : ℝ × V → Ambient d} {F Cap : Set (Ambient d)} {K : Set (ℝ × V)}
    (P : AttachingFace (g:=g) F Cap K) (hg : ContDiff ℝ ∞ g) (hK : IsCompact K) :
    ∃ L : LabelledPortSheet g F Cap, K⊆interior L.sheet := by
  let Reg := {x | (fderiv ℝ g x).IsInvertible}
  have reg : IsOpen Reg := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage (hg.continuous_fderiv (by simp))
  obtain ⟨O,ho,hKO,hOi⟩ := P.embedded.exists_isOpen_superset hK (fun _ _ => hg.continuous.continuousAt)
    (fun x hx => by
      obtain ⟨B,hB⟩ := P.regular x hx
      have hd : HasFDerivAt g B.toContinuousLinearMap x := hB ▸ (hg.differentiable (by simp) x).hasFDerivAt
      let e := hg.contDiffAt.toOpenPartialHomeomorph g hd (by simp)
      exact ⟨e.source,e.open_source.mem_nhds (hg.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)),e.injOn⟩)
  let W := interior {z | g z∈Cap ↔ z.1∈P.heights}
  let G := (O∩Reg)∩(W∩g ⁻¹' interior F)
  have hG : IsOpen G := (ho.inter reg).inter (isOpen_interior.inter (isOpen_interior.preimage hg.continuous))
  have hKG : K⊆G := fun x hx => ⟨⟨hKO hx,P.regular _ hx⟩,mem_interior_iff_mem_nhds.mpr (P.side _ hx),P.inside hx⟩
  obtain ⟨U,B,_,hB,hIU,hKB,hsub⟩ := generalized_tube_lemma (isCompact_Icc (a:=(0:ℝ)) (b:=1)) hK
    (hG.preimage smooth_compress.continuous) (fun x hx => hKG (P.compressible x.1 hx.1 hx.2))
  obtain ⟨C,hC,hKC,hCB⟩ := exists_compact_between hK hB hKB
  let S := uncurry (compress (V:=V)) '' (Icc (0:ℝ) 1 ×ˢ C)
  have hCS : C⊆S := fun x hx => ⟨(1,x),⟨⟨zero_le_one,le_rfl⟩,hx⟩,by simp [uncurry,compress]⟩
  have hSG : S⊆G := by
    rintro _ ⟨z,hz,rfl⟩
    exact hsub ⟨hIU hz.1,hCB hz.2⟩
  have hst (k : ℝ) (hk : k∈Icc (0:ℝ) 1) : MapsTo (compress k) S S := by
    rintro _ ⟨⟨t,z⟩,⟨ht,hz⟩,rfl⟩
    exact ⟨(k*t,z),⟨⟨mul_nonneg hk.1 ht.1,(mul_le_of_le_one_left ht.1 hk.2).trans ht.2⟩,hz⟩,by simp [uncurry,compress,mul_smul]⟩
  exact ⟨⟨⟨S,(isCompact_Icc.prod hC).image smooth_compress.continuous,hOi.mono (fun x hx => (hSG hx).1.1),
    fun x hx => (hSG hx).1.2,hst,fun x hx => by obtain ⟨z,hz,rfl⟩ := hx; exact (hSG hz).2.2⟩,
    P.heights,W,isOpen_interior,fun x hx => (hSG hx).2.1,fun x hx =>
      (interior_subset (s:={z | g z∈Cap ↔ z.1∈P.heights})) hx⟩,hKC.trans (interior_mono hCS)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
