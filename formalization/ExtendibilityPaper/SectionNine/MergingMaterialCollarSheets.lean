import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import ExtendibilityPaper.Geometry.SmoothLevelNormal

/-!
# Sheeted materials and their intrinsic normal collars

A *material* is a topological space `W` with a continuous physical map `phys : W → E`
that need not be injective: distinct points of `W` over the same physical point are
different sheets. Around every point there is a *sheet* of a fixed radius `r`: an open
set on which `phys` is injective and whose image is the ball of radius `r` cut by a
model set. No smooth structure on `W` is used.

The outward unit normal of a set at a point is defined from any local defining function
and is shown to depend on the set only. The inward normal translation of a boundary
point is taken inside its own sheet, so it is a point of `W`, not of `E`.

The main statement is intrinsic: if two inward translations of depth less than `ε`,
`2ε ≤ r`, are the same point *of `W`*, then the second foot lies on the sheet of the
first one, the two models agree near it, and injectivity of the collar of that single
model identifies the feet and the depths. Coincidences of the physical images of two
translations on different sheets are not collisions and nothing is claimed about them.
-/

noncomputable section
open Set Metric Topology Filter
open scoped InnerProductSpace

namespace ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar
open Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `n` is the outward unit normal of `S` at `x`: near `x` the set is the sublevel of a
function vanishing at `x` whose differential there is a positive multiple of `⟪n, ·⟫`. -/
def IsOutwardNormal (S : Set E) (x n : E) : Prop :=
  ‖n‖ = 1 ∧ ∃ (f : E → ℝ) (m : ℝ), 0 < m ∧ HasFDerivAt f (m • innerSL ℝ n) x ∧ f x = 0 ∧
    ∀ᶠ z in 𝓝 x, (z ∈ S ↔ f z ≤ 0)

/-- The model collar: inward normal translations of depth below `ε` from frontier points
in `U` are injective, for whatever outward normals the feet have. -/
def CollarInj (S U : Set E) (ε : ℝ) : Prop :=
  ∀ x y n n' : E, ∀ t t' : ℝ, x ∈ U → y ∈ U → IsOutwardNormal S x n → IsOutwardNormal S y n' →
    t ∈ Ico 0 ε → t' ∈ Ico 0 ε → x - t • n = y - t' • n' → x = y ∧ t = t'

private theorem eventually_pos_of_hasFDerivAt {f : E → ℝ} {x : E} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hfx : f x = 0) {w : E} (hw : 0 < L w) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < f (x + t • w) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add x
  have hf' : HasFDerivAt f L (x + (0:ℝ) • w) := by simpa using hf
  have hg : HasDerivAt (fun t : ℝ => f (x + t • w)) (L w) 0 := hf'.comp_hasDerivAt 0 hline
  have hs := hasDerivAt_iff_tendsto_slope.mp hg
  have hev : ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < slope (fun t : ℝ => f (x + t • w)) 0 t :=
    hs.eventually (lt_mem_nhds hw)
  have hev' : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < slope (fun t : ℝ => f (x + t • w)) 0 t :=
    hev.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)
  filter_upwards [hev', self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field] at ht
  simp only [zero_smul, add_zero, hfx, sub_zero] at ht
  exact (div_pos_iff_of_pos_right ht0).mp ht

private theorem eventually_neg_of_hasFDerivAt {f : E → ℝ} {x : E} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L x) (hfx : f x = 0) {w : E} (hw : L w < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f (x + t • w) < 0 := by
  have h := eventually_pos_of_hasFDerivAt (f := fun z => -f z) (L := -L) hf.neg
    (by simp [hfx]) (w := w) (by simpa using hw)
  filter_upwards [h] with t ht
  linarith

private theorem eventually_line {x w : E} {P : E → Prop} (h : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), P (x + t • w) := by
  have hc : Tendsto (fun t : ℝ => x + t • w) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t • w := by fun_prop
    simpa using this.tendsto 0
  exact (hc.eventually h).filter_mono nhdsWithin_le_nhds

private theorem segment_mem_of_avoid {A B : Set E} {x w : E} {ε : ℝ} (hA : IsOpen A)
    (hB : IsOpen B) (hAB : Disjoint A B) (hcover : ∀ t ∈ Ioo 0 ε, x + t • w ∈ A ∪ B)
    (hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • w ∉ B) : ∀ t ∈ Ioo 0 ε, x + t • w ∈ A := by
  intro t ht
  by_contra htA
  have hc : Continuous fun s : ℝ => x + s • w := by fun_prop
  have hε : 0 < ε := ht.1.trans ht.2
  have hlt : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Iio ε := nhdsWithin_le_nhds (Iio_mem_nhds hε)
  obtain ⟨s, hsB, hsε, hs0⟩ := (hsmall.and (hlt.and self_mem_nhdsWithin)).exists
  have hs : s ∈ Ioo 0 ε := ⟨hs0, hsε⟩
  have hsA : x + s • w ∈ A := (hcover s hs).resolve_right hsB
  have htB : x + t • w ∈ B := (hcover t ht).resolve_left htA
  obtain ⟨τ, -, hτA, hτB⟩ := isPreconnected_Ioo (a := (0:ℝ)) (b := ε) _ _ (hA.preimage hc)
    (hB.preimage hc) (fun τ hτ => hcover τ hτ) ⟨s, hs, hsA⟩ ⟨t, ht, htB⟩
  exact Set.disjoint_left.mp hAB hτA hτB

private theorem mem_frontier_congr {S S' : Set E} {x : E}
    (h : ∀ᶠ z in 𝓝 x, (z ∈ S ↔ z ∈ S')) (hx : x ∈ frontier S) : x ∈ frontier S' := by
  refine ⟨mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp hx.1).mp (h.mono fun z hz => hz.mp)), fun hint => hx.2 ?_⟩
  rw [mem_interior_iff_mem_nhds] at hint ⊢
  filter_upwards [h, hint] with z hz hz' using hz.mpr hz'

theorem IsOutwardNormal.congr_set {S S' : Set E} {x n : E}
    (h : ∀ᶠ z in 𝓝 x, (z ∈ S ↔ z ∈ S')) (hn : IsOutwardNormal S x n) :
    IsOutwardNormal S' x n := by
  obtain ⟨h1, f, m, hm, hf, hfx, hS⟩ := hn
  refine ⟨h1, f, m, hm, hf, hfx, ?_⟩
  filter_upwards [h, hS] with z hz hz' using hz.symm.trans hz'

/-- The outward normal is determined by the set. -/
theorem IsOutwardNormal.unique {S : Set E} {x n n' : E}
    (hn : IsOutwardNormal S x n) (hn' : IsOutwardNormal S x n') : n = n' := by
  obtain ⟨h1, f, m, hm, hf, hfx, hS⟩ := hn
  obtain ⟨h1', g, m', hm', hg, hgx, hS'⟩ := hn'
  by_contra hne
  have hlt : ⟪n, n'⟫_ℝ < 1 := (inner_lt_one_iff_real_of_norm_eq_one h1 h1').mpr hne
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hnn' : ⟪n', n'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1']; norm_num
  have hw1 : (m • innerSL ℝ n) (n' - n) < 0 := by
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_sub_right, hnn,
      smul_eq_mul]
    nlinarith [mul_pos hm (sub_pos.mpr hlt)]
  have hw2 : 0 < (m' • innerSL ℝ n') (n' - n) := by
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_sub_right, hnn',
      smul_eq_mul, real_inner_comm n n']
    nlinarith [mul_pos hm' (sub_pos.mpr hlt)]
  have e1 := eventually_neg_of_hasFDerivAt hf hfx hw1
  have e2 := eventually_pos_of_hasFDerivAt hg hgx hw2
  have e3 := eventually_line (w := n' - n) hS
  have e4 := eventually_line (w := n' - n) hS'
  obtain ⟨t, a1, a2, a3, a4⟩ := (e1.and (e2.and (e3.and e4))).exists
  have := a4.mp (a3.mpr a1.le)
  linarith

theorem IsOutwardNormal.mem_frontier {S : Set E} {x n : E} (hn : IsOutwardNormal S x n) :
    x ∈ frontier S := by
  obtain ⟨h1, f, m, hm, hf, hfx, hS⟩ := hn
  have hxS : x ∈ S := hS.self_of_nhds.mpr hfx.le
  refine ⟨subset_closure hxS, fun hint => ?_⟩
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hw : 0 < (m • innerSL ℝ n) n := by
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, hnn, smul_eq_mul, mul_one]
    exact hm
  have e1 := eventually_pos_of_hasFDerivAt hf hfx hw
  have e2 := eventually_line (w := n) hS
  have e3 := eventually_line (w := n) (P := fun z => z ∈ S) (mem_interior_iff_mem_nhds.mp hint)
  obtain ⟨t, a1, a2, a3⟩ := (e1.and (e2.and e3)).exists
  have := a2.mp a3
  linarith

/-- A regular zero of a local defining function carries the normalized gradient as
outward normal. -/
theorem isOutwardNormal_of_level {S : Set E} {f : E → ℝ} {x : E} [CompleteSpace E]
    (hf : DifferentiableAt ℝ f x) (hgrad : 0 < ‖fderiv ℝ f x‖) (hx : f x = 0)
    (hS : ∀ᶠ z in 𝓝 x, (z ∈ S ↔ f z ≤ 0)) :
    IsOutwardNormal S x (SmoothLevel.normal f x) := by
  refine ⟨SmoothLevel.norm_normal f hgrad, f, ‖fderiv ℝ f x‖, hgrad, ?_, hx, hS⟩
  have h : fderiv ℝ f x = ‖fderiv ℝ f x‖ • innerSL ℝ (SmoothLevel.normal f x) := by
    ext v
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, SmoothLevel.normal,
      real_inner_smul_left, SmoothLevel.inner_scalarGradient, SmoothLevel.norm_scalarGradient,
      smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hgrad.ne', one_mul]
  rw [← h]
  exact hf.hasFDerivAt

/-- A short inward normal segment that never returns to the frontier stays in the
interior. -/
theorem IsOutwardNormal.inward_mem_interior {S : Set E} {x n : E} (hn : IsOutwardNormal S x n)
    {ε : ℝ} (avoid : ∀ t ∈ Ioo 0 ε, x - t • n ∉ frontier S) :
    ∀ t ∈ Ioo 0 ε, x - t • n ∈ interior S := by
  obtain ⟨h1, f, m, hm, hf, hfx, hS⟩ := hn
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hw : (m • innerSL ℝ n) (-n) < 0 := by
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_neg_right, hnn,
      smul_eq_mul]
    linarith
  have hsub : ∀ t : ℝ, x + t • -n = x - t • n := fun t => by rw [smul_neg, sub_eq_add_neg]
  have key : ∀ t ∈ Ioo 0 ε, x + t • -n ∈ interior S := by
    refine segment_mem_of_avoid (B := (closure S)ᶜ) isOpen_interior
      isClosed_closure.isOpen_compl ?_ ?_ ?_
    · exact Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
    · intro t ht
      by_cases h : x + t • -n ∈ interior S
      · exact Or.inl h
      · refine Or.inr fun hc => avoid t ht ?_
        rw [← hsub]
        exact ⟨hc, h⟩
    · filter_upwards [eventually_neg_of_hasFDerivAt hf hfx hw, eventually_line (w := -n) hS]
        with t a1 a2
      exact fun hc => hc (subset_closure (a2.mpr a1.le))
  intro t ht
  rw [← hsub]
  exact key t ht

/-- A short outward normal segment that never returns to the frontier stays outside
the closure. -/
theorem IsOutwardNormal.outward_notMem_closure {S : Set E} {x n : E}
    (hn : IsOutwardNormal S x n) {ε : ℝ} (avoid : ∀ t ∈ Ioo 0 ε, x + t • n ∉ frontier S) :
    ∀ t ∈ Ioo 0 ε, x + t • n ∉ closure S := by
  obtain ⟨h1, f, m, hm, hf, hfx, hS⟩ := hn
  have hnn : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have hw : 0 < (m • innerSL ℝ n) n := by
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, hnn, smul_eq_mul, mul_one]
    exact hm
  refine segment_mem_of_avoid (A := (closure S)ᶜ) (B := interior S)
    isClosed_closure.isOpen_compl isOpen_interior ?_ ?_ ?_
  · exact Set.disjoint_left.mpr fun z hz hz' => hz (subset_closure (interior_subset hz'))
  · intro t ht
    by_cases h : x + t • n ∈ interior S
    · exact Or.inr h
    · exact Or.inl fun hc => avoid t ht ⟨hc, h⟩
  · filter_upwards [eventually_pos_of_hasFDerivAt hf hfx hw, eventually_line (w := n) hS]
      with t a1 a2
    exact fun hc => absurd (a2.mp (interior_subset hc)) (not_le.mpr a1)

variable {W : Type*} [TopologicalSpace W]

/-- **Sheet persistence.** A path whose points, whenever they are on the open sheet `O`,
are in a closed part `C` of it, and which ends on the sheet, starts on the sheet. -/
theorem mem_of_path_end {O C : Set W} (hO : IsOpen O) (hC : IsClosed C) {a b : ℝ} (hab : a ≤ b)
    {γ : ℝ → W} (hγ : ContinuousOn γ (Icc a b))
    (stay : ∀ τ ∈ Icc a b, γ τ ∈ O → γ τ ∈ C) (hC' : C ⊆ O) (hb : γ b ∈ O) : γ a ∈ O := by
  by_contra ha
  obtain ⟨U', hU', hUeq⟩ := _root_.continuousOn_iff'.mp hγ O hO
  obtain ⟨V', hV', hVeq⟩ := _root_.continuousOn_iff'.mp hγ Cᶜ hC.isOpen_compl
  have haI : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hbI : b ∈ Icc a b := right_mem_Icc.mpr hab
  have memU : ∀ τ ∈ Icc a b, (τ ∈ U' ↔ γ τ ∈ O) := fun τ hτ => by
    have := Set.ext_iff.mp hUeq τ
    simp only [mem_inter_iff, mem_preimage, hτ, and_true] at this
    exact this.symm
  have memV : ∀ τ ∈ Icc a b, (τ ∈ V' ↔ γ τ ∉ C) := fun τ hτ => by
    have := Set.ext_iff.mp hVeq τ
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, hτ, and_true] at this
    exact this.symm
  obtain ⟨τ, hτ, hτU, hτV⟩ := isPreconnected_Icc (a := a) (b := b) U' V' hU' hV'
    (fun τ hτ => by
      by_cases h : γ τ ∈ O
      · exact Or.inl ((memU τ hτ).mpr h)
      · exact Or.inr ((memV τ hτ).mpr fun hc => h (hC' hc)))
    ⟨b, hbI, (memU b hbI).mpr hb⟩ ⟨a, haI, (memV a haI).mpr fun hc => ha (hC' hc)⟩
  exact (memV τ hτ).mp hτV (stay τ hτ ((memU τ hτ).mp hτU))

/-- A sheet of radius `r` around `p`: an open set on which the physical map is
injective, with image the ball cut by the model, and with compact closed cores. -/
structure Sheet (phys : W → E) (p : W) (r : ℝ) where
  dom : Set W
  model : Set E
  isOpen_dom : IsOpen dom
  mem_dom : p ∈ dom
  injOn : InjOn phys dom
  image_eq : phys '' dom = ball (phys p) r ∩ model
  isCompact_core : ∀ ρ, ρ < r → IsCompact (dom ∩ phys ⁻¹' closedBall (phys p) ρ)

/-- A material with sheets of radius `r` whose models have normal collars of depth `ε`. -/
structure Material (phys : W → E) (r ε : ℝ) where
  sheet : ∀ p, Sheet phys p r
  normal_exists : ∀ p, phys p ∈ frontier (sheet p).model →
    ∃ n, IsOutwardNormal (sheet p).model (phys p) n
  collar_inj : ∀ p, CollarInj (sheet p).model (ball (phys p) r) ε
  inward : ∀ p n, IsOutwardNormal (sheet p).model (phys p) n →
    ∀ t ∈ Ico 0 ε, phys p - t • n ∈ (sheet p).model

namespace Material
variable {phys : W → E} {r ε : ℝ} (M : Material phys r ε)

/-- The boundary of the material: the points lying on the frontier of their own model. -/
def bd : Set W := {p | phys p ∈ frontier (M.sheet p).model}

open Classical in
/-- The outward unit normal at a boundary point, as an ambient vector. -/
def ν (p : W) : E :=
  if h : phys p ∈ frontier (M.sheet p).model then Classical.choose (M.normal_exists p h) else 0

open Classical in
/-- The inward normal translation of depth `t`, taken on the sheet of the foot. -/
def col (p : W) (t : ℝ) : W :=
  if h : ∃ m ∈ (M.sheet p).dom, phys m = phys p - t • M.ν p then Classical.choose h else p

theorem isOutwardNormal_ν {p : W} (hp : p ∈ M.bd) :
    IsOutwardNormal (M.sheet p).model (phys p) (M.ν p) := by
  have hp' : phys p ∈ frontier (M.sheet p).model := hp
  unfold ν
  rw [dif_pos hp']
  exact Classical.choose_spec (M.normal_exists p hp')

theorem norm_ν {p : W} (hp : p ∈ M.bd) : ‖M.ν p‖ = 1 := (M.isOutwardNormal_ν hp).1

private theorem norm_smul_ν {p : W} (hp : p ∈ M.bd) {t : ℝ} (ht : 0 ≤ t) :
    ‖t • M.ν p‖ = t := by
  rw [norm_smul, M.norm_ν hp, mul_one, Real.norm_of_nonneg ht]

/-- The translation stays on the sheet of its foot and has the stated physical position. -/
theorem col_spec (hεr : ε ≤ r) {p : W} (hp : p ∈ M.bd) {t : ℝ} (ht : t ∈ Ico 0 ε) :
    M.col p t ∈ (M.sheet p).dom ∧ phys (M.col p t) = phys p - t • M.ν p := by
  have hy : phys p - t • M.ν p ∈ (M.sheet p).model :=
    M.inward p _ (M.isOutwardNormal_ν hp) t ht
  have hb : phys p - t • M.ν p ∈ ball (phys p) r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, M.norm_smul_ν hp ht.1]
    exact ht.2.trans_le hεr
  have hex : ∃ m ∈ (M.sheet p).dom, phys m = phys p - t • M.ν p := by
    have : phys p - t • M.ν p ∈ phys '' (M.sheet p).dom := by
      rw [(M.sheet p).image_eq]
      exact ⟨hb, hy⟩
    obtain ⟨m, hm, hmy⟩ := this
    exact ⟨m, hm, hmy⟩
  unfold col
  rw [dif_pos hex]
  exact Classical.choose_spec hex

theorem col_zero (p : W) : M.col p 0 = p := by
  have hex : ∃ m ∈ (M.sheet p).dom, phys m = phys p - (0:ℝ) • M.ν p :=
    ⟨p, (M.sheet p).mem_dom, by simp⟩
  unfold col
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec hex
  exact (M.sheet p).injOn h1 (M.sheet p).mem_dom (by simpa using h2)

/-- Each normal segment is a continuous path in the material. -/
theorem continuousOn_col [T2Space W] (hphys : Continuous phys) (hεr : ε ≤ r) {p : W}
    (hp : p ∈ M.bd) : ContinuousOn (M.col p) (Ico 0 ε) := by
  have claim : ∀ t₁, t₁ < ε → ContinuousOn (M.col p) (Icc 0 t₁) := by
    intro t₁ ht₁
    rw [continuousOn_iff_isClosed]
    intro Z hZ
    have hCc : IsCompact ((M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) t₁) :=
      (M.sheet p).isCompact_core t₁ (ht₁.trans_le hεr)
    have hK : IsClosed (phys '' (Z ∩ ((M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) t₁))) :=
      ((hCc.inter_left hZ).image hphys).isClosed
    have hσ : Continuous fun t : ℝ => phys p - t • M.ν p := by fun_prop
    refine ⟨(fun t : ℝ => phys p - t • M.ν p) ⁻¹'
      (phys '' (Z ∩ ((M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) t₁))), hK.preimage hσ, ?_⟩
    ext t
    simp only [mem_inter_iff, mem_preimage]
    refine and_congr_left fun htI => ?_
    have htε : t ∈ Ico 0 ε := ⟨htI.1, htI.2.trans_lt ht₁⟩
    obtain ⟨hdom, hpos⟩ := M.col_spec hεr hp htε
    have hmC : M.col p t ∈ (M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) t₁ := by
      refine ⟨hdom, ?_⟩
      rw [mem_preimage, mem_closedBall, hpos, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        M.norm_smul_ν hp htI.1]
      exact htI.2
    constructor
    · intro hZt
      exact ⟨M.col p t, ⟨hZt, hmC⟩, hpos⟩
    · rintro ⟨m, ⟨hmZ, hmC'⟩, hm⟩
      have : m = M.col p t := (M.sheet p).injOn hmC'.1 hdom (hm.trans hpos.symm)
      rw [← this]
      exact hmZ
  intro t₀ ht₀
  obtain ⟨t₁, h01, h1ε⟩ := exists_between ht₀.2
  refine ((claim t₁ h1ε).continuousWithinAt ⟨ht₀.1, h01.le⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  exact ⟨Iio t₁, isOpen_Iio, h01, fun s hs => ⟨hs.2.1, le_of_lt hs.1⟩⟩

omit M in
/-- Near a point of a sheet, the model is covered by the image of any neighbourhood of
that point in the sheet. -/
private theorem sheet_local_image [T2Space W] (hphys : Continuous phys) {a q : W}
    (s : Sheet phys a r) (hq : q ∈ s.dom) {N : Set W} (hN : IsOpen N) (hqN : q ∈ N) :
    ∃ δ > 0, ∀ z ∈ ball (phys q) δ, z ∈ s.model → ∃ m ∈ N, m ∈ s.dom ∧ phys m = z := by
  have hqb : dist (phys q) (phys a) < r := by
    have : phys q ∈ phys '' s.dom := mem_image_of_mem phys hq
    rw [s.image_eq] at this
    exact mem_ball.mp this.1
  obtain ⟨ρ, hdρ, hρr⟩ := exists_between hqb
  have hCc : IsCompact (s.dom ∩ phys ⁻¹' closedBall (phys a) ρ) := s.isCompact_core ρ hρr
  have hK : IsClosed (phys '' ((s.dom ∩ phys ⁻¹' closedBall (phys a) ρ) \ N)) :=
    ((hCc.diff hN).image hphys).isClosed
  have hqK : phys q ∉ phys '' ((s.dom ∩ phys ⁻¹' closedBall (phys a) ρ) \ N) := by
    rintro ⟨m, ⟨hmC, hmN⟩, hm⟩
    have : m = q := s.injOn hmC.1 hq hm
    rw [this] at hmN
    exact hmN hqN
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl (phys q) hqK
  refine ⟨min δ₀ (ρ - dist (phys q) (phys a)), lt_min hδ₀ (sub_pos.mpr hdρ), ?_⟩
  intro z hz hzm
  rw [mem_ball] at hz
  have hz1 : dist z (phys q) < δ₀ := hz.trans_le (min_le_left _ _)
  have hz2 : dist z (phys q) < ρ - dist (phys q) (phys a) := hz.trans_le (min_le_right _ _)
  have hzρ : dist z (phys a) ≤ ρ := by
    have := dist_triangle z (phys q) (phys a)
    linarith
  have hzi : z ∈ phys '' s.dom := by
    rw [s.image_eq]
    exact ⟨mem_ball.mpr (hzρ.trans_lt hρr), hzm⟩
  obtain ⟨m, hm, rfl⟩ := hzi
  refine ⟨m, ?_, hm, rfl⟩
  by_contra hmN
  exact hball (mem_ball.mpr hz1) ⟨m, ⟨⟨hm, hzρ⟩, hmN⟩, rfl⟩

/-- On a common sheet the two models agree near the point. -/
theorem models_agree [T2Space W] (hphys : Continuous phys) {p q : W} (hq : q ∈ (M.sheet p).dom) :
    ∀ᶠ z in 𝓝 (phys q), (z ∈ (M.sheet p).model ↔ z ∈ (M.sheet q).model) := by
  have hN : IsOpen ((M.sheet p).dom ∩ (M.sheet q).dom) :=
    (M.sheet p).isOpen_dom.inter (M.sheet q).isOpen_dom
  have hqN : q ∈ (M.sheet p).dom ∩ (M.sheet q).dom := ⟨hq, (M.sheet q).mem_dom⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := sheet_local_image hphys (M.sheet p) hq hN hqN
  obtain ⟨δ₂, hδ₂, h₂⟩ := sheet_local_image hphys (M.sheet q) (M.sheet q).mem_dom hN hqN
  filter_upwards [ball_mem_nhds _ hδ₁, ball_mem_nhds _ hδ₂] with z hz₁ hz₂
  constructor
  · intro hz
    obtain ⟨m, hmN, -, rfl⟩ := h₁ z hz₁ hz
    have : phys m ∈ phys '' (M.sheet q).dom := mem_image_of_mem phys hmN.2
    rw [(M.sheet q).image_eq] at this
    exact this.2
  · intro hz
    obtain ⟨m, hmN, -, rfl⟩ := h₂ z hz₂ hz
    have : phys m ∈ phys '' (M.sheet p).dom := mem_image_of_mem phys hmN.1
    rw [(M.sheet p).image_eq] at this
    exact this.2

/-- **Colliding translations start on one sheet.** If two inward translations of depth
below `ε` are the same point of the material, the second foot lies on the sheet of the
first. -/
theorem common_sheet [T2Space W] (hphys : Continuous phys) (hε : 2*ε ≤ r) {p q : W}
    (hp : p ∈ M.bd) (hq : q ∈ M.bd) {t t' : ℝ} (ht : t ∈ Ico 0 ε) (ht' : t' ∈ Ico 0 ε)
    (h : M.col p t = M.col q t') : q ∈ (M.sheet p).dom := by
  have hε0 : 0 < ε := ht.1.trans_lt ht.2
  have hεr : ε ≤ r := by linarith
  obtain ⟨hpd, hpp⟩ := M.col_spec hεr hp ht
  obtain ⟨hqd, hqp⟩ := M.col_spec hεr hq ht'
  have key : phys p - t • M.ν p = phys q - t' • M.ν q := by rw [← hpp, ← hqp, h]
  have hCc : IsCompact ((M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) (t + t')) :=
    (M.sheet p).isCompact_core _ (by linarith [ht.2, ht'.2])
  have hγ : ContinuousOn (M.col q) (Icc 0 t') :=
    (M.continuousOn_col hphys hεr hq).mono fun τ hτ => ⟨hτ.1, hτ.2.trans_lt ht'.2⟩
  have hstay : ∀ τ ∈ Icc 0 t', M.col q τ ∈ (M.sheet p).dom →
      M.col q τ ∈ (M.sheet p).dom ∩ phys ⁻¹' closedBall (phys p) (t + t') := by
    intro τ hτ hτO
    refine ⟨hτO, ?_⟩
    obtain ⟨-, hτp⟩ := M.col_spec hεr hq (t := τ) ⟨hτ.1, hτ.2.trans_lt ht'.2⟩
    rw [mem_preimage, mem_closedBall, hτp, dist_eq_norm]
    have hQ : phys q = phys p - t • M.ν p + t' • M.ν q := by rw [key]; abel
    have e : phys q - τ • M.ν q - phys p = (t' - τ) • M.ν q - t • M.ν p := by
      rw [sub_smul]
      nth_rewrite 1 [hQ]
      abel
    rw [e]
    calc ‖(t' - τ) • M.ν q - t • M.ν p‖ ≤ ‖(t' - τ) • M.ν q‖ + ‖t • M.ν p‖ := norm_sub_le _ _
      _ = (t' - τ) + t := by
        rw [M.norm_smul_ν hq (sub_nonneg.mpr hτ.2), M.norm_smul_ν hp ht.1]
      _ ≤ t + t' := by linarith [hτ.1]
  have hend : M.col q t' ∈ (M.sheet p).dom := by rw [← h]; exact hpd
  have h0 := mem_of_path_end (γ := M.col q) (M.sheet p).isOpen_dom hCc.isClosed ht'.1 hγ hstay
    inter_subset_left hend
  rwa [M.col_zero] at h0

/-- **The intrinsic normal collar is injective.** -/
theorem collar_injective [T2Space W] (hphys : Continuous phys) (hε : 2*ε ≤ r) {p q : W}
    (hp : p ∈ M.bd) (hq : q ∈ M.bd) {t t' : ℝ} (ht : t ∈ Ico 0 ε) (ht' : t' ∈ Ico 0 ε)
    (h : M.col p t = M.col q t') : p = q ∧ t = t' := by
  have hε0 : 0 < ε := ht.1.trans_lt ht.2
  have hεr : ε ≤ r := by linarith
  have hr : 0 < r := by linarith
  have hqO := M.common_sheet hphys hε hp hq ht ht' h
  have hag := M.models_agree hphys hqO
  have hnq : IsOutwardNormal (M.sheet p).model (phys q) (M.ν q) :=
    (M.isOutwardNormal_ν hq).congr_set (hag.mono fun z hz => hz.symm)
  have hqb : phys q ∈ ball (phys p) r := by
    have : phys q ∈ phys '' (M.sheet p).dom := mem_image_of_mem phys hqO
    rw [(M.sheet p).image_eq] at this
    exact this.1
  obtain ⟨hpd, hpp⟩ := M.col_spec hεr hp ht
  obtain ⟨hqd, hqp⟩ := M.col_spec hεr hq ht'
  have key : phys p - t • M.ν p = phys q - t' • M.ν q := by rw [← hpp, ← hqp, h]
  obtain ⟨hpq, htt⟩ := M.collar_inj p (phys p) (phys q) (M.ν p) (M.ν q) t t' (mem_ball_self hr)
    hqb (M.isOutwardNormal_ν hp) hnq ht ht' key
  exact ⟨(M.sheet p).injOn (M.sheet p).mem_dom hqO hpq, htt⟩

/-- Points at positive depth are interior points of the material: they do not lie on the
frontier of the model of the sheet of their foot. -/
theorem col_notMem_frontier [T2Space W] (hphys : Continuous phys) (hεr : ε ≤ r) {p : W}
    (hp : p ∈ M.bd) {t : ℝ} (ht : t ∈ Ioo 0 ε) :
    phys (M.col p t) ∉ frontier (M.sheet p).model := by
  intro hfr
  have ht' : t ∈ Ico 0 ε := ⟨ht.1.le, ht.2⟩
  have hr : 0 < r := by linarith [ht.1, ht.2]
  obtain ⟨hmd, hmp⟩ := M.col_spec hεr hp ht'
  have hag := M.models_agree hphys hmd
  have hfr' : phys (M.col p t) ∈ frontier (M.sheet (M.col p t)).model :=
    mem_frontier_congr hag hfr
  obtain ⟨n', hn'⟩ := M.normal_exists _ hfr'
  have hn'' : IsOutwardNormal (M.sheet p).model (phys (M.col p t)) n' :=
    hn'.congr_set (hag.mono fun z hz => hz.symm)
  have hmb : phys (M.col p t) ∈ ball (phys p) r := by
    have : phys (M.col p t) ∈ phys '' (M.sheet p).dom := mem_image_of_mem phys hmd
    rw [(M.sheet p).image_eq] at this
    exact this.1
  obtain ⟨-, ht0⟩ := M.collar_inj p (phys p) (phys (M.col p t)) (M.ν p) n' t 0
    (mem_ball_self hr) hmb (M.isOutwardNormal_ν hp) hn'' ht' ⟨le_rfl, ht.1.trans ht.2⟩
    (by rw [hmp]; simp)
  exact ht.1.ne' ht0

end Material

end ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.IsOutwardNormal.unique,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.common_sheet,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.collar_injective,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.continuousOn_col,
      ``ExtendibilityPaper.SectionNine.StandardMerging.MaterialCollar.Material.col_notMem_frontier] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
