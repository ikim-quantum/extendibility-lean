import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import ExtendibilityPaper.Geometry.SmoothLocalNearIdentity
import ExtendibilityPaper.Geometry.SmoothNearIdentityIsotopy

/-! A physical port-germ change tangent to identity can be realized by an
ambient isotopy preserving both sides of the flat attaching face. The
support can be confined to an arbitrarily small physical neighborhood. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem uniform_neighborhood {H : ℝ × E → E} (hH : Continuous H)
    {U : Set E} (hU : IsOpen U) (h₀ : ∀ t∈Icc (0:ℝ) 1, H (t,0)∈U) :
    ∃ r>0, ∀ t∈Icc (0:ℝ) 1, ∀ x∈closedBall 0 r, H (t,x)∈U := by
  let K := Icc (0:ℝ) 1 ×ˢ ({0} : Set E)
  obtain ⟨r,hr,h⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    (hU.preimage hH) (show K⊆H ⁻¹' U from by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      obtain rfl : x=0 := hx
      exact h₀ t ht)
  refine ⟨r,hr,fun t ht x hx => h (mem_cthickening_of_dist_le (t,x) (t,0) _ _ ⟨ht,rfl⟩ ?_)⟩
  simpa [Prod.dist_eq] using hx

omit [FiniteDimensional ℝ E] in
private theorem blend_side (height : E →L[ℝ] ℝ) {x y : E}
    (hs : height x≤0 ↔ height y≤0) {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    height (x+a • (y-x))≤0 ↔ height x≤0 := by
  have he : height (x+a • (y-x))=(1-a)*height x+a*height y := by
    simp [mul_sub]; ring
  rw [he]
  by_cases hx : height x≤0
  · have hy := hs.mp hx
    simp only [hx,iff_true]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.2) hx)
      (mul_nonpos_of_nonneg_of_nonpos ha.1 hy)
  · have hy : 0<height y := lt_of_not_ge (fun h => hx (hs.mpr h))
    have hx' := lt_of_not_ge hx
    simp only [hx,iff_false,not_le]
    obtain ha₀|ha₀ := ha.1.eq_or_lt
    · simp [←ha₀,hx']
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha.2) hx'.le) (mul_pos ha₀ hy)

/-- Localize an ambient germ path which already preserves the sign of a
flat defining function near the port center. All resulting slices fix
the exterior and preserve the full half-space. -/
theorem localize_halfspace_path (H : ℝ → E ≃ₘ[ℝ] E)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
    (hstart : ∀ x, H 0 x=x) (hcenter : ∀ t, H t 0=0)
    (height : E →L[ℝ] ℝ) {U : Set E} (hU : IsOpen U) (h0 : (0:E)∈U)
    (hside : ∀ t∈Icc (0:ℝ) 1, ∀ x∈U, height (H t x)≤0 ↔ height x≤0) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t x, height (A t x)≤0 ↔ height x≤0) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉U, A t x=x) ∧ ∀ x∈closedBall 0 r, A 1 x=H 1 x := by
  have hInv := Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family H hH
  have hc (t : ℝ) : (H t).symm 0=0 := (H t).injective (by simp [hcenter])
  obtain ⟨R,hR,hball⟩ := uniform_neighborhood hInv.continuous hU (by simpa [hc] using fun t (_ : t∈Icc (0:ℝ) 1) => h0)
  let V := U ∩ ball (0:E) R
  have hV : IsOpen V := hU.inter isOpen_ball
  obtain ⟨a,ha,haV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds ⟨h0,mem_ball_self hR⟩)
  let C := closedBall (0:E) (a/2)
  have hC : C⊆V := (closedBall_subset_ball (half_lt_self ha)).trans haV
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) hV isClosed_closedBall hC
  obtain ⟨r,hr,hinside⟩ := uniform_neighborhood hH.continuous (isOpen_ball (x:=(0:E)) (ε:=a/2))
    (fun t _ => by rw [hcenter]; exact mem_ball_self (half_pos ha))
  let b := Real.smoothTransition
  let J (t : ℝ) := H (b t)
  have hJ : ContDiff ℝ ∞ (fun z : ℝ × E => J z.1 z.2) :=
    hH.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hJi := Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family J hJ
  let G (a b : ℝ) (x : E) := x+χ x • (J b ((J a).symm x)-x)
  let P (t : ℝ) : ↥(closedBall (0:E) r) ⊕ ↥(Uᶜ) → E := Sum.elim (fun x => J t x) Subtype.val
  have ho (x : E) (hx : x∉V) : χ x=0 := notMem_support.mp (hχsupp ▸ hx)
  have hb (t : ℝ) : b t∈Icc (0:ℝ) 1 := ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => G z.1.1 z.1.2 z.2) :=
    contDiff_snd.add ((hχ.comp contDiff_snd).smul ((hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk
      (hJi.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))).sub contDiff_snd))
  obtain ⟨A,hA,hA₀,hlabel,htrack⟩ := realize_increments_preserving (fun x => height x≤0) G P hG
    (fun a x => by simp [G]) R
    (fun a b x hx => by simp [G,ho x (fun h => (not_lt_of_ge hx.le) (by simpa using h.2))])
    (by
      intro a b x
      apply propext
      by_cases hx : x∈V
      · apply blend_side
        · let y := (J a).symm x
          have hy := hball _ (hb a) x (ball_subset_closedBall hx.2)
          have he := hside _ (hb a) y hy
          have hf := hside _ (hb b) y hy
          change height (J a y)≤0 ↔ height y≤0 at he
          rw [show J a y=x from (J a).apply_symm_apply x] at he
          exact he.trans hf.symm
        · exact hχrange (mem_range_self x)
      · simp [G,ho x hx])
    (by
      intro a _ b _ z
      cases z with
      | inl z =>
        have hv := (hχone _).mp (ball_subset_closedBall (hinside _ (hb a) z.val z.property))
        simp [P,G,J,hv]
      | inr z => simp [P,G,ho z.val (fun h => z.property h.1)])
  refine ⟨r,hr,A,hA,hA₀,fun t x => Iff.of_eq (hlabel t x),?_,?_⟩
  · intro t ht x hx
    exact htrack _ ht (Sum.inr ⟨x,hx⟩)
  · intro x hx
    simpa [P,J,b,hstart] using htrack 1 ⟨zero_le_one,le_rfl⟩ (Sum.inl ⟨x,hx⟩)

/-- A side-preserving germ with identity derivative is representable by
a supported cap-preserving ambient isotopy on a positive-radius disk. -/
theorem realize_halfspace_germ {g : E → E} {U : Set E} (hU : IsOpen U) (h0 : (0:E)∈U)
    (hg : ContDiffOn ℝ ∞ g U) (hg₀ : g 0=0) (hD : fderiv ℝ g 0=ContinuousLinearMap.id ℝ E)
    (height : E →L[ℝ] ℝ) (hside : ∀ x∈U, height (g x)≤0 ↔ height x≤0) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t x, height (A t x)≤0 ↔ height x≤0) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉U, A t x=x) ∧ ∀ x∈closedBall 0 r, A 1 x=g x := by
  obtain ⟨r,hr,hrU,G,hG,hagree,_,hLip⟩ :=
    Geometry.SmoothLocalNearIdentity.exists_globalization_within hU h0 hg hg₀ hD
  let H := Geometry.SmoothNearIdentityIsotopy.diffeomorph G (by norm_num : (1/2:ℝ≥0)<1) hLip hG
  have hsm : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) :=
    Geometry.SmoothNearIdentityIsotopy.contDiff_familyMap hG
  have he (t : ℝ) (x : E) : H t x=x+Real.smoothTransition t • (G x-x) := rfl
  have hG₀ : G 0=0 := (hagree (mem_ball_self hr)).trans hg₀
  have hball : ball (0:E) r⊆U := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (show r≤2*r by linarith))).trans hrU
  have hloc (t : ℝ) (_ : t∈Icc (0:ℝ) 1) (x : E) (hx : x∈ball 0 r) :
      height (H t x)≤0 ↔ height x≤0 := by
    rw [he,hagree hx]
    exact blend_side height (hside x (hball hx)).symm
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  obtain ⟨s,hs,A,hA,hA₀,hlabel,hfix,hend⟩ := localize_halfspace_path H hsm
    (fun x => by simp [he]) (fun t => by simp [he,hG₀]) height (U:=ball (0:E) r)
    isOpen_ball (mem_ball_self hr) hloc
  refine ⟨min s (r/2),lt_min hs (half_pos hr),A,hA,hA₀,hlabel,
    fun t ht x hx => hfix t ht x (fun h => hx (hball h)),?_⟩
  intro x hx
  have hx' := (closedBall_subset_closedBall (min_le_left s (r/2))) hx
  have hxr := closedBall_subset_ball ((min_le_right s (r/2)).trans_lt (half_lt_self hr)) hx
  rw [hend _ hx',he,hagree hxr,Real.smoothTransition.one,one_smul]
  abel

/-- A smooth path of side-preserving complete linear frames handles the
derivative of an arbitrary smooth port germ. The residual has derivative
identity and is realized without disturbing either occupied side. -/
theorem realize_germ_with_linear_path {g : E → E} {U : Set E} (hU : IsOpen U) (h0 : (0:E)∈U)
    (hg : ContDiffOn ℝ ∞ g U) (hg₀ : g 0=0) (height : E →L[ℝ] ℝ)
    (hside : ∀ x∈U, height (g x)≤0 ↔ height x≤0)
    (L : ℝ → E ≃L[ℝ] E) (hL : ContDiff ℝ ∞ (fun z : ℝ × E => L z.1 z.2))
    (hL₀ : ∀ x, L 0 x=x) (hLD : HasFDerivAt g (L 1).toContinuousLinearMap 0)
    (hsL : ∀ t∈Icc (0:ℝ) 1, ∀ x, height (L t x)≤0 ↔ height x≤0) :
    ∃ r>0, ∃ A : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t x, height (A t x)≤0 ↔ height x≤0) ∧
      (∀ t∈Icc (0:ℝ) 1, ∀ x∉U, A t x=x) ∧ ∀ x∈closedBall 0 r, A 1 x=g x := by
  let f := (L 1).symm ∘ g
  have hf : ContDiffOn ℝ ∞ f U := (L 1).symm.contDiff.comp_contDiffOn hg
  have hf₀ : f 0=0 := by simp [f,hg₀]
  have hfD : fderiv ℝ f 0=ContinuousLinearMap.id ℝ E := by
    rw [show fderiv ℝ f 0=_ from ((L 1).symm.toContinuousLinearMap.hasFDerivAt.comp 0 hLD).fderiv]
    ext x
    simp
  have hfs (x : E) (hx : x∈U) : height (f x)≤0 ↔ height x≤0 := by
    have h := hsL 1 ⟨zero_le_one,le_rfl⟩ (f x)
    exact h.symm.trans (by simpa [f] using hside x hx)
  obtain ⟨r,hr,H,hH,hH₀,hHs,hHf,hH₁⟩ := realize_halfspace_germ hU h0 hf hf₀ hfD height hfs
  obtain ⟨s,hs,J,hJ,hJ₀,hJs,hJf,hJ₁⟩ := localize_halfspace_path (fun t => (L t).toDiffeomorph)
    hL hL₀ (fun t => (L t).map_zero) height hU h0 (fun t ht x _ => hsL t ht x)
  have hnear : ball (0:E) r ∩ f ⁻¹' ball (0:E) s ∈ 𝓝 0 := inter_mem (ball_mem_nhds _ hr)
    ((hf.continuousOn.continuousAt (hU.mem_nhds h0)) (by simpa [hf₀] using ball_mem_nhds (0:E) hs))
  obtain ⟨a,ha,hasub⟩ := Metric.mem_nhds_iff.mp hnear
  let A (t : ℝ) := (H t).trans (J t)
  refine ⟨a/2,half_pos ha,A,hJ.comp (contDiff_fst.prodMk hH),
    fun x => (congrArg (J 0) (hH₀ x)).trans (hJ₀ x),
    fun t x => (hJs t (H t x)).trans (hHs t x),
    fun t ht x hx => (congrArg (J t) (hHf t ht x hx)).trans (hJf t ht x hx),?_⟩
  intro x hx
  have hk := hasub (closedBall_subset_ball (half_lt_self ha) hx)
  change J 1 (H 1 x)=g x
  rw [hH₁ _ (ball_subset_closedBall hk.1),hJ₁ _ (ball_subset_closedBall hk.2)]
  exact (L 1).apply_symm_apply _

/-- If the cap agrees with a half-space on the support, every localized
side-preserving slice fixes the cap as an actual physical occupied set. -/
theorem image_cap_of_local_side {U S : Set E} (e : E ≃ₘ[ℝ] E) (height : E →L[ℝ] ℝ)
    (hS : ∀ x∈U, x∈S ↔ height x≤0) (hside : ∀ x, height (e x)≤0 ↔ height x≤0)
    (hfix : ∀ x∉U, e x=x) : e '' S=S := by
  have hm (x : E) : e x∈S ↔ x∈S := by
    by_cases hx : x∈U
    · have he : e x∈U := by
        by_contra h
        have hid : e x=x := e.injective (hfix _ h)
        exact h (hid.symm ▸ hx)
      exact (hS _ he).trans ((hside _).trans (hS _ hx).symm)
    · rw [hfix x hx]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (hm _).mpr hz
  · intro hx
    obtain ⟨z,rfl⟩ := e.surjective x
    exact ⟨z,(hm _).mp hx,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
