import ExtendibilityPaper.SectionNine.BridgeInwardExteriorGapModel

/-! The exponential deformation preserves the bridge condition in the plane.
For a bounded reference bridge the starting rate can be chosen so that the
exponential is injective on its entire physical image, including its tube.
Increasing the rate is a regular homotopy even when the tube crosses itself. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped ContDiff Manifold Real
namespace ExtendibilityPaper.SectionNine.ExteriorGap
open Geometry

theorem expMap_rescale (a s : ℝ) (x : Ambient 2) :
    expMap a (s • x) = expMap (a*s) x := by
  simp only [expMap, map_smul, Complex.real_smul, Complex.ofReal_mul, mul_assoc]

/-- A single rate works for every piece of a bounded bridge. -/
theorem exists_injective_start (S : Set (Ambient 2)) (bounded : Bornology.IsBounded S)
    {b : ℝ} (hb : 0 < b) :
    ∃ a ∈ Ioo (0:ℝ) b, InjOn (expMap a) S := by
  obtain ⟨r, inside⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp bounded
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let a := min (b/2) (π/(2*R))
  have ha : 0 < a := lt_min (by linarith) (by positivity)
  have haR : a*R < π := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (b/2) (π/(2*R))) hR.le
    calc a*R ≤ π/(2*R)*R := h
         _ = π/2 := by field_simp
         _ < π := by linarith [Real.pi_pos]
  refine ⟨a,⟨ha,lt_of_le_of_lt (min_le_left ..) (by linarith)⟩,?_⟩
  have normalizes {x : Ambient 2} (hx : x ∈ S) : R⁻¹ • x ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
    rw [inv_mul_eq_div,div_le_one hR]
    exact (mem_closedBall_zero_iff.mp (inside hx)).trans (le_max_left ..)
  have scale (x : Ambient 2) : expMap (a*R) (R⁻¹ • x) = expMap a x := by
    rw [←expMap_rescale,smul_inv_smul₀ hR.ne']
  intro x hx y hy eq
  have h := expMap_injOn (mul_pos ha hR) haR (normalizes hx) (normalizes hy)
    ((scale x).trans (eq.trans (scale y).symm))
  simpa [smul_smul,hR.ne'] using congrArg (R • ·) h

/-- The starting immersion embeds each piece on which the original map was
injective. Spatial derivatives stay injective through the final rate. -/
theorem exponential_regular_path (S : Set (Ambient 2)) (bounded : Bornology.IsBounded S)
    {b : ℝ} (hb : 0 < b) :
    ∃ H : ℝ → Ambient 2 → Ambient 2,
      ContDiff ℝ ∞ (fun p : ℝ × Ambient 2 => H p.1 p.2) ∧
      InjOn (H 0) S ∧ H 1 = expMap b ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Injective (fderiv ℝ (H t) x) := by
  obtain ⟨a,ha,inj⟩ := exists_injective_start S bounded hb
  let rate := fun t : ℝ => a+t*(b-a)
  refine ⟨fun t => expMap (rate t),?_,by simpa [rate] using inj,?_,?_⟩
  · have ht : ContDiff ℝ ∞ (fun z : ℝ × Ambient 2 => rate z.1) :=
      contDiff_const.add (contDiff_fst.mul contDiff_const)
    let G := fun z : ℝ × Ambient 2 => (rate z.1, z.2)
    have hG : ContDiff ℝ ∞ G := ht.prodMk contDiff_snd
    exact contDiff_expMap.comp (f := G) hG
  · simp [rate]
  · intro t ht x
    have pos : 0 < rate t := add_pos_of_pos_of_nonneg ha.1 (mul_nonneg ht.1 (sub_nonneg.mpr ha.2.le))
    rw [(hasFDerivAt_expMap (rate t) x).fderiv]
    exact expDerivative_injective pos.ne' x

/-- On a compact immersed source, every originally embedded piece is still
embedded at the start of one regular homotopy to the exponential immersion. -/
theorem exponential_regular_path_on_source
    {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [TopologicalSpace N] [ChartedSpace (Ambient (2-1)) N] [CompactSpace M]
    (f : ImmersedRegion 2 M N) {b : ℝ} (hb : 0 < b) :
    ∃ H : ℝ → M → Ambient 2,
      ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 2)) (𝓡 2) ∞ (fun p : ℝ × M => H p.1 p.2) ∧
      (∀ K : Set M, InjOn f.map K → InjOn (H 0) K) ∧ H 1 = expMap b ∘ f.map ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 2) (H t) x) := by
  obtain ⟨G,sG,iG,G₁,reg⟩ := exponential_regular_path (range f.map)
    (isCompact_range f.map.contMDiff.continuous).isBounded hb
  refine ⟨fun t => G t ∘ f.map,?_,fun K inj => iG.comp inj (fun x _ => mem_range_self x),
    congrArg (fun g => g ∘ f.map) G₁,?_⟩
  · let ψ := fun p : ℝ × M => (p.1, f.map p.2)
    have sψ : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ × Ambient 2)) ∞ ψ :=
      (contMDiff_prod_module_iff ψ).mpr ⟨contMDiff_fst, f.map.contMDiff.comp contMDiff_snd⟩
    exact sG.contMDiff.comp (f := ψ) sψ
  · intro t ht x
    have st : ContDiff ℝ ∞ (G t) :=
      sG.comp (f := fun z : Ambient 2 => (t,z)) (contDiff_const.prodMk contDiff_id)
    rw [mfderiv_comp x (st.contMDiff.mdifferentiableAt (by simp))
      (f.map.contMDiff.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact (reg t ht (f.map x)).comp (f.differential_injective x)

end ExtendibilityPaper.SectionNine.ExteriorGap
#print axioms ExtendibilityPaper.SectionNine.ExteriorGap.exponential_regular_path
#print axioms ExtendibilityPaper.SectionNine.ExteriorGap.exponential_regular_path_on_source
