import ExtendibilityPaper.SectionNine.MergingCompactLevelFamily

/-!
# A round ball enlarged by a regular band is a diffeomorphic ball

`exists_diffeomorph_ball_of_regular_band`: in a finite dimensional inner
product space let `g` be smooth on an open set `Ω` containing the sphere of
radius `ρ`, with the closed ball equal, inside `Ω`, to the superlevel
`c₁ ≤ g`. If the band `c₀ ≤ g ≤ c₁` in `Ω` is compact and has no critical
point, then a diffeomorphism of the whole space maps the union of the closed
ball and the superlevel `c₀ ≤ g` onto the closed ball. The points sent to
the sphere are exactly points of `Ω` on the level `c₀`.

Nothing is assumed about `g` inside the ball away from `Ω`. The proof is
the continuation of compact regular bodies of `MergingCompactLevelFamily`
along the levels between `c₀` and `c₁`.

`exists_lt_of_fderiv_ne_zero`: near a point with nonzero differential a
function takes smaller values.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging
open _root_.ExtendibilityPaper.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Near a point with nonzero differential a function takes smaller
values. -/
theorem exists_lt_of_fderiv_ne_zero {g : E → ℝ} {y : E} (dg : DifferentiableAt ℝ g y)
    (ne : fderiv ℝ g y ≠ 0) {N : Set E} (hN : N ∈ 𝓝 y) : ∃ y' ∈ N, g y' < g y := by
  obtain ⟨w₀,hw₀⟩ : ∃ w, fderiv ℝ g y w ≠ 0 := by
    by_contra none
    apply ne
    ext w
    by_contra h
    exact none ⟨w,h⟩
  obtain ⟨w,hw⟩ : ∃ w, fderiv ℝ g y w < 0 := by
    rcases lt_or_gt_of_ne hw₀ with h|h
    · exact ⟨w₀,h⟩
    · exact ⟨-w₀,by rw [map_neg]; linarith⟩
  let h : ℝ → ℝ := fun s => g (y + s • w)
  have e : y + (0:ℝ) • w = y := by simp
  have line : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add y
    simpa using this
  have dg' : HasFDerivAt g (fderiv ℝ g y) (y + (0:ℝ) • w) := by
    rw [e]
    exact dg.hasFDerivAt
  have dh : HasDerivAt h (fderiv ℝ g y w) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := g) (f := fun s : ℝ => y + s • w) 0 dg' line
  have tend : Tendsto (slope h 0) (𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ g y w)) :=
    (hasDerivAt_iff_tendsto_slope.mp dh).mono_left
      (nhdsWithin_mono _ (fun s hs => ne_of_gt hs))
  have neg : ∀ᶠ s in 𝓝[>] (0:ℝ), slope h 0 s < 0 := tend.eventually (Iio_mem_nhds hw)
  have near : ∀ᶠ s in 𝓝[>] (0:ℝ), y + s • w ∈ N := by
    have cont : ContinuousAt (fun s : ℝ => y + s • w) 0 := line.continuousAt
    have hN' : N ∈ 𝓝 (y + (0:ℝ) • w) := by rw [e]; exact hN
    exact nhdsWithin_le_nhds (cont.preimage_mem_nhds hN')
  obtain ⟨s,⟨hneg,hnear⟩,hs⟩ := ((neg.and near).and self_mem_nhdsWithin).exists
  have pos : (0:ℝ) < s := hs
  refine ⟨y + s • w,hnear,?_⟩
  have val : h s - h 0 = slope h 0 s * s := by
    rw [slope_def_field,sub_zero]
    field_simp
  have h0 : h 0 = g y := by
    change g (y + (0:ℝ) • w) = g y
    rw [e]
  have lt : h s - h 0 < 0 := by
    rw [val]
    exact mul_neg_of_neg_of_pos hneg pos
  change h s < g y
  linarith

/-- **A round ball enlarged by a compact regular band is a diffeomorphic
image of the ball.** -/
theorem exists_diffeomorph_ball_of_regular_band {Ω : Set E} (op : IsOpen Ω) {g : E → ℝ}
    (smooth : ContDiffOn ℝ ∞ g Ω) {ρ c₀ c₁ : ℝ} (hρ : 0 < ρ) (hc : c₀ ≤ c₁)
    (sphere_mem : sphere (0:E) ρ ⊆ Ω)
    (ball_ge : ∀ y ∈ closedBall (0:E) ρ, y ∈ Ω → c₁ ≤ g y)
    (ge_ball : ∀ y ∈ Ω, c₁ ≤ g y → y ∈ closedBall (0:E) ρ)
    (band : IsCompact {y | y ∈ Ω ∧ c₀ ≤ g y ∧ g y ≤ c₁})
    (reg : ∀ y ∈ Ω, c₀ ≤ g y → g y ≤ c₁ → fderiv ℝ g y ≠ 0) :
    ∃ D : E ≃ₘ[ℝ] E, D '' (closedBall 0 ρ ∪ {y | y ∈ Ω ∧ c₀ ≤ g y}) = closedBall 0 ρ ∧
      ∀ y, D y ∈ sphere (0:E) ρ → y ∈ Ω ∧ g y = c₀ := by
  let Band : Set E := {y | y ∈ Ω ∧ c₀ ≤ g y ∧ g y ≤ c₁}
  let level : ℝ → ℝ := fun τ => c₀ + τ*(c₁ - c₀)
  let 𝒯 : ℝ → Set E := fun τ => closedBall 0 ρ ∪ {y | y ∈ Ω ∧ level τ ≤ g y}
  let φ : ℝ → E → ℝ := fun τ y => level τ - g y
  let I : Set ℝ := Icc 0 1
  have lo : ∀ τ ∈ I, c₀ ≤ level τ := fun τ hτ => by
    change c₀ ≤ c₀ + τ*(c₁ - c₀)
    nlinarith [hτ.1,mul_nonneg hτ.1 (sub_nonneg.mpr hc)]
  have hi : ∀ τ ∈ I, level τ ≤ c₁ := fun τ hτ => by
    change c₀ + τ*(c₁ - c₀) ≤ c₁
    nlinarith [hτ.2,mul_nonneg (sub_nonneg.mpr hτ.2) (sub_nonneg.mpr hc)]
  have bandSub : Band ⊆ Ω := fun y hy => hy.1
  have contg : ContinuousOn g Ω := smooth.continuousOn
  have alt : ∀ τ ∈ I, 𝒯 τ = closedBall 0 ρ ∪ (Band ∩ g ⁻¹' Ici (level τ)) := by
    intro τ hτ
    ext y
    constructor
    · rintro (h|⟨hΩ,hl⟩)
      · exact Or.inl h
      · by_cases top : g y ≤ c₁
        · exact Or.inr ⟨⟨hΩ,(lo τ hτ).trans hl,top⟩,hl⟩
        · exact Or.inl (ge_ball y hΩ (le_of_not_ge top))
    · rintro (h|⟨hB,hl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hB.1,hl⟩
  have closedPart : ∀ τ, IsClosed (Band ∩ g ⁻¹' Ici (level τ)) := fun τ =>
    (contg.mono bandSub).preimage_isClosed_of_isClosed band.isClosed isClosed_Ici
  have compact : ∀ τ ∈ I, IsCompact (𝒯 τ) := by
    intro τ hτ
    rw [alt τ hτ]
    exact (isCompact_closedBall 0 ρ).union
      (band.of_isClosed_subset (closedPart τ) inter_subset_left)
  have mem : ∀ τ ∈ I, ∀ x ∈ Ω, x ∈ 𝒯 τ ↔ φ τ x ≤ 0 := by
    intro τ hτ x hx
    change x ∈ 𝒯 τ ↔ level τ - g x ≤ 0
    constructor
    · rintro (h|⟨-,hl⟩)
      · linarith [ball_ge x h hx,hi τ hτ]
      · linarith
    · intro h
      exact Or.inr ⟨hx,by linarith⟩
  have upper : ∀ τ ∈ I, ∀ x ∈ Ω, level τ < g x → x ∈ interior (𝒯 τ) := by
    intro τ hτ x hx gt
    have openSet : IsOpen (Ω ∩ g ⁻¹' Ioi (level τ)) := contg.isOpen_inter_preimage op isOpen_Ioi
    exact interior_maximal (fun y hy => Or.inr ⟨hy.1,le_of_lt hy.2⟩) openSet ⟨hx,gt⟩
  have edge : ∀ τ ∈ I, frontier (𝒯 τ) = {x | x ∈ Ω ∧ φ τ x = 0} := by
    intro τ hτ
    rw [(compact τ hτ).isClosed.frontier_eq]
    ext x
    constructor
    · rintro ⟨hT,notInt⟩
      have hΩ : x ∈ Ω := by
        rcases hT with h|h
        · by_cases inner : x ∈ ball (0:E) ρ
          · exact (notInt (interior_maximal (fun y hy => Or.inl (ball_subset_closedBall hy))
              isOpen_ball inner)).elim
          · apply sphere_mem
            rw [mem_sphere_zero_iff_norm]
            rw [mem_ball_zero_iff] at inner
            rw [mem_closedBall_zero_iff] at h
            linarith
        · exact h.1
      have ge := (mem τ hτ x hΩ).mp hT
      change level τ - g x ≤ 0 at ge
      refine ⟨hΩ,?_⟩
      change level τ - g x = 0
      by_contra ne
      have gt : level τ < g x := by
        rcases lt_or_eq_of_le ge with h|h
        · linarith
        · exact (ne h).elim
      exact notInt (upper τ hτ x hΩ gt)
    · rintro ⟨hΩ,zero⟩
      change level τ - g x = 0 at zero
      have eq : g x = level τ := by linarith
      refine ⟨Or.inr ⟨hΩ,by linarith⟩,fun inner => ?_⟩
      have dg : DifferentiableAt ℝ g x :=
        (smooth.contDiffAt (op.mem_nhds hΩ)).differentiableAt (by simp)
      have ne := reg x hΩ (by rw [eq]; exact lo τ hτ) (by rw [eq]; exact hi τ hτ)
      obtain ⟨y,⟨hy,hyΩ⟩,lt⟩ := exists_lt_of_fderiv_ne_zero dg ne
        (inter_mem (isOpen_interior.mem_nhds inner) (op.mem_nhds hΩ))
      have ge := (mem τ hτ y hyΩ).mp (interior_subset hy)
      change level τ - g y ≤ 0 at ge
      linarith
  have reg' : ∀ τ ∈ I, ∀ x ∈ Ω, φ τ x = 0 → fderiv ℝ (φ τ) x ≠ 0 := by
    intro τ hτ x hx zero
    change level τ - g x = 0 at zero
    have eq : g x = level τ := by linarith
    have ne := reg x hx (by rw [eq]; exact lo τ hτ) (by rw [eq]; exact hi τ hτ)
    have dg : DifferentiableAt ℝ g x :=
      (smooth.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)
    have value : fderiv ℝ (φ τ) x = -fderiv ℝ g x :=
      (dg.hasFDerivAt.const_sub (level τ)).fderiv
    rw [value]
    exact neg_ne_zero.mpr ne
  have fixed : ∀ t ∈ I, ∀ u ∈ I, ∀ x ∉ Band, x ∈ 𝒯 u ↔ x ∈ 𝒯 t := by
    have one : ∀ t ∈ I, ∀ x ∉ Band, x ∈ 𝒯 t → x ∈ closedBall (0:E) ρ := by
      rintro t ht x out (h|⟨hΩ,hl⟩)
      · exact h
      · apply ge_ball x hΩ
        by_contra top
        exact out ⟨hΩ,(lo t ht).trans hl,le_of_not_ge top⟩
    intro t ht u hu x out
    exact ⟨fun h => Or.inl (one u hu x out h),fun h => Or.inl (one t ht x out h)⟩
  have smoothφ : ContDiffOn ℝ ∞ (Function.uncurry φ) ((univ : Set ℝ) ×ˢ Ω) := by
    have first : ContDiff ℝ ∞ (fun z : ℝ × E => c₀ + z.1*(c₁ - c₀)) :=
      contDiff_const.add (contDiff_fst.mul contDiff_const)
    exact first.contDiffOn.sub (smooth.comp contDiff_snd.contDiffOn (fun z hz => hz.2))
  obtain ⟨D,map,-⟩ := exists_diffeomorph_of_local_steps (𝒯 := 𝒯) ∅ (by norm_num : (0:ℝ) ≤ 1) (by
    intro τ hτ
    obtain ⟨δ,hδ,step⟩ := compact_level_family_step (φ := φ) (T := 𝒯) (J := (univ : Set ℝ))
      (Ω := Ω) (K := Band) op isOpen_univ smoothφ (subset_univ I) compact mem edge reg' band
      bandSub fixed τ hτ
    refine ⟨δ,hδ,fun u hu close => ?_⟩
    obtain ⟨D,map⟩ := step u hu close
    exact ⟨D,map,fun _ h => h.elim⟩)
  have start : 𝒯 0 = closedBall 0 ρ ∪ {y | y ∈ Ω ∧ c₀ ≤ g y} := by
    change closedBall 0 ρ ∪ {y | y ∈ Ω ∧ c₀ + 0*(c₁ - c₀) ≤ g y} = _
    simp
  have finish : 𝒯 1 = closedBall (0:E) ρ := by
    apply Subset.antisymm
    · rintro y (h|⟨hΩ,hl⟩)
      · exact h
      · apply ge_ball y hΩ
        have : level 1 = c₁ := by
          change c₀ + 1*(c₁ - c₀) = c₁
          ring
        linarith
    · exact fun y hy => Or.inl hy
  have zero : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  refine ⟨D,by rw [← start,map,finish],?_⟩
  intro y hy
  have fr := D.toHomeomorph.image_frontier (𝒯 0)
  change D '' frontier (𝒯 0) = frontier (D '' 𝒯 0) at fr
  rw [map,finish,frontier_closedBall _ hρ.ne'] at fr
  rw [← fr] at hy
  obtain ⟨y',hy',eq⟩ := hy
  have same : y' = y := D.injective eq
  rw [same,edge 0 zero] at hy'
  obtain ⟨hΩ,val⟩ := hy'
  change c₀ + 0*(c₁ - c₀) - g y = 0 at val
  exact ⟨hΩ,by linarith⟩

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_lt_of_fderiv_ne_zero,
      ``ExtendibilityPaper.SectionNine.StandardMerging.exists_diffeomorph_ball_of_regular_band] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.exists_diffeomorph_ball_of_regular_band
