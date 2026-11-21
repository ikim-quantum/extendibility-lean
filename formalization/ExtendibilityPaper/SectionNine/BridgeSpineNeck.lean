import ExtendibilityPaper.SectionNine.BridgeFrameCoreSheet
import ExtendibilityPaper.SectionNine.BridgeSpineSource

/-! One system of product coordinates for the physical necks of all
immersions of a given material source. Only the source chart is embedded. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry BridgeFrame
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [CompactSpace M]
  [IsManifold (𝓡∂ d) ∞ M] {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- Any segment in the interior of the embedded source has one common
material parametrization for both endpoint immersions. Each physical
map has a smooth Euclidean representative with invertible differential
on a neighborhood of the entire closed segment. -/
theorem neck_coordinates (j : ImmersedRegion d M N) (ij : Injective j.map)
    (p q : Ambient d) (distinct : q≠p) (inside : segment ℝ p q ⊆ interior (range j.map)) :
    let V := (ℝ ∙ (q-p))ᗮ
    ∃ (B : (ℝ × V) ≃L[ℝ] Ambient d) (e : (ℝ × V) → M),
      (∀ t : ℝ, p+B (t,0)=AffineMap.lineMap p q t) ∧
      ∀ f : ImmersedRegion d M N, ∃ (g : (ℝ × V) → Ambient d) (O : Set (ℝ × V)),
        ContDiff ℝ ∞ g ∧ IsOpen O ∧ (∀ s∈Icc (0:ℝ) 1, (s,0)∈O) ∧
        (∀ z∈O, j.map (e z)=p+B z) ∧ EqOn g (f.map ∘ e) O ∧
        ∀ z∈O, (fderiv ℝ g z).IsInvertible := by
  let S := ℝ ∙ (q-p)
  let V := Sᗮ
  let L := LinearEquiv.toSpanNonzeroSingleton ℝ (Ambient d) (q-p) (sub_ne_zero.mpr distinct)
  let B := ((L.prodCongr (LinearEquiv.refl ℝ V)).trans (S.prodEquivOfIsCompl V S.isCompl_orthogonal)).toContinuousLinearEquiv
  let A (z : ℝ × V) := p+B z
  have axis (t : ℝ) : A (t,0)=AffineMap.lineMap p q t := by
    change p+(t • (q-p)+(0:Ambient d))=_
    rw [add_zero,AffineMap.lineMap_apply]; exact add_comm ..
  let U := A ⁻¹' interior (range j.map)
  have sA : ContDiff ℝ ∞ A := contDiff_const.add B.contDiff
  have oU : IsOpen U := isOpen_interior.preimage sA.continuous
  have core (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : (s,0)∈U := by
    apply inside; rw [axis,segment_eq_image_lineMap]; exact ⟨s,hs,rfl⟩
  have ran {z : ℝ × V} (hz : z∈U) : A z∈range j.map := interior_subset hz
  obtain ⟨x,hx⟩ := ran (core 0 ⟨le_rfl,zero_le_one⟩)
  let : Nonempty M := ⟨x⟩
  let e (z : ℝ × V) := invFun j.map (A z)
  have phys : EqOn (j.map ∘ e) A U := by
    intro z hz; exact invFun_eq (ran hz)
  have emb := (j.map.contMDiff.continuous.isClosedEmbedding ij).isEmbedding
  have ce : ContinuousOn e U := emb.continuousOn_iff.mpr (sA.continuous.continuousOn.congr phys)
  have se := smooth_open_lift j ce oU sA phys
  have reg (z : ℝ × V) (hz : z∈U) : Injective (mfderiv 𝓘(ℝ,ℝ × V) (𝓡∂ d) e z) := by
    have eq : j.map ∘ e =ᶠ[𝓝 z] A := by filter_upwards [oU.mem_nhds hz] with y hy using phys hy
    have dj := mfderiv_comp z (j.map.contMDiff.mdifferentiableAt (by simp))
      (((se z hz).contMDiffAt (oU.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at dj
    change fderiv ℝ (j.map ∘ e) z=_ at dj
    have da : HasFDerivAt A B.toContinuousLinearMap z := B.hasFDerivAt.const_add p
    rw [eq.fderiv_eq,da.fderiv] at dj
    intro a b h
    apply B.injective; change B.toContinuousLinearMap a=B.toContinuousLinearMap b
    rw [dj]; exact congrArg (mfderiv (𝓡∂ d) (𝓡 d) j.map _) h
  refine ⟨B,e,axis,?_⟩
  intro f
  have sf := f.map.contMDiff.comp_contMDiffOn se
  obtain ⟨g,sg,O,oO,contains,sub,agree⟩ := smooth_extension_at_compact
    (isCompact_Icc.prod (isCompact_singleton (x:=(0:V)))) oU
    (by rintro ⟨s,y⟩ ⟨hs,hy⟩; change y=0 at hy; subst y; exact core s hs)
    (f.map ∘ e) (fun z hz => ((sf z hz).contMDiffAt (oU.mem_nhds hz)).contDiffAt)
  refine ⟨g,O,sg,oO,fun s hs => contains ⟨hs,rfl⟩,fun z hz => phys (sub hz),agree,?_⟩
  intro z hz
  have eq : g =ᶠ[𝓝 z] f.map ∘ e := by filter_upwards [oO.mem_nhds hz] with y hy using agree hy
  have df := mfderiv_comp z (f.map.contMDiff.mdifferentiableAt (by simp))
    (((se z (sub hz)).contMDiffAt (oU.mem_nhds (sub hz))).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at df
  change fderiv ℝ (f.map ∘ e) z=_ at df
  have inj : Injective (fderiv ℝ g z) := by
    rw [eq.fderiv_eq,df]; exact (f.differential_injective _).comp (reg z (sub hz))
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ inj B.toLinearEquiv.finrank_eq).toContinuousLinearEquiv,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
