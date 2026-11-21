import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothHeight

/-! # A smooth collar compression along normals

A smooth strictly increasing profile of the real line fixes all heights
below a chosen depth and sends height zero to a prescribed negative height.
It is the inverse of an expanding map, so no bound on the derivative of a
cutoff is needed. Applied to the signed normal height of a compact regular
level with reach, it gives a smooth map that moves points along their
normal segments, is the identity deep inside, and carries the closed
sublevel onto its inner truncation. -/
noncomputable section
set_option linter.unusedSectionVars false
open Set Metric Filter Topology Function
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothLevel
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

section Profile

/-- A smooth monotone ramp, zero up to zero and the identity from one on. -/
def ramp (u : ℝ) : ℝ := u * Real.smoothTransition u

theorem ramp_of_nonpos {u : ℝ} (hu : u ≤ 0) : ramp u = 0 := by
  unfold ramp
  rw [Real.smoothTransition.zero_of_nonpos hu, mul_zero]

theorem ramp_of_one_le {u : ℝ} (hu : 1 ≤ u) : ramp u = u := by
  unfold ramp
  rw [Real.smoothTransition.one_of_one_le hu, mul_one]

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := by
  rcases le_total u 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h (Real.smoothTransition.nonneg u)

theorem ramp_monotone : Monotone ramp := by
  intro u v huv
  rcases le_total u 0 with h | h
  · rw [ramp_of_nonpos h]
    exact ramp_nonneg v
  · exact mul_le_mul huv (Real.smoothTransition.monotone huv) (Real.smoothTransition.nonneg u)
      (h.trans huv)

theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul Real.smoothTransition.contDiff

/-- The expanding profile. -/
def expand (a c s : ℝ) : ℝ := s + a * ramp ((s + c)/(c - a))

variable {a c : ℝ}

theorem contDiff_expand (a c : ℝ) : ContDiff ℝ ∞ (expand a c) :=
  contDiff_id.add (contDiff_const.mul
    (contDiff_ramp.comp ((contDiff_id.add contDiff_const).div_const _)))

theorem expand_of_le (hac : a < c) {s : ℝ} (hs : s ≤ -c) : expand a c s = s := by
  unfold expand
  rw [ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

theorem expand_of_ge (hac : a < c) {s : ℝ} (hs : -a ≤ s) :
    expand a c s = s + a * ((s + c)/(c - a)) := by
  unfold expand
  rw [ramp_of_one_le ((one_le_div (by linarith)).mpr (by linarith))]

theorem expand_neg (hac : a < c) : expand a c (-a) = 0 := by
  rw [expand_of_ge hac le_rfl]
  have h : c - a ≠ 0 := by linarith
  field_simp
  ring

theorem expand_sub_monotone (ha : 0 < a) (hac : a < c) :
    Monotone (fun s => expand a c s - s) := by
  intro s t hst
  have h := ramp_monotone (div_le_div_of_nonneg_right (show s + c ≤ t + c by linarith)
    (show (0:ℝ) ≤ c - a by linarith))
  have h' := mul_le_mul_of_nonneg_left h ha.le
  unfold expand
  linarith

theorem le_expand (ha : 0 < a) (a' c' : ℝ) (s : ℝ) (h : a' = a) : s ≤ expand a' c' s := by
  subst h
  unfold expand
  have := mul_nonneg ha.le (ramp_nonneg ((s + c')/(c' - a')))
  linarith

theorem expand_strictMono (ha : 0 < a) (hac : a < c) : StrictMono (expand a c) := by
  intro s t hst
  have h := expand_sub_monotone ha hac hst.le
  simp only at h
  linarith

theorem expand_surjective (ha : 0 < a) (hac : a < c) : Surjective (expand a c) := by
  apply (contDiff_expand a c).continuous.surjective
  · exact tendsto_atTop_mono (fun s => le_expand ha a c s rfl) tendsto_id
  · have hid : Tendsto (fun s : ℝ => s) atBot atBot := tendsto_id
    apply hid.congr'
    filter_upwards [eventually_le_atBot (-c)] with s hs
    exact (expand_of_le hac hs).symm

theorem one_le_deriv_expand (ha : 0 < a) (hac : a < c) (s : ℝ) : 1 ≤ deriv (expand a c) s := by
  have hd : DifferentiableAt ℝ (expand a c) s := (contDiff_expand a c).differentiable (by simp) s
  have h1 : deriv (fun s => expand a c s - s) s = deriv (expand a c) s - 1 :=
    (hd.hasDerivAt.sub (hasDerivAt_id s)).deriv
  have h2 := (expand_sub_monotone ha hac).deriv_nonneg (x := s)
  linarith

/-- The compressing profile, the inverse of the expanding one. -/
def compressProfile (a c : ℝ) : ℝ → ℝ := Function.invFun (expand a c)

theorem compress_expand (ha : 0 < a) (hac : a < c) (s : ℝ) :
    compressProfile a c (expand a c s) = s :=
  Function.leftInverse_invFun (expand_strictMono ha hac).injective s

theorem expand_compress (ha : 0 < a) (hac : a < c) (s : ℝ) :
    expand a c (compressProfile a c s) = s :=
  Function.rightInverse_invFun (expand_surjective ha hac) s

theorem contDiff_compressProfile (ha : 0 < a) (hac : a < c) :
    ContDiff ℝ ∞ (compressProfile a c) := by
  let e : ℝ ≃ₜ ℝ := ((expand_strictMono ha hac).orderIsoOfSurjective _
    (expand_surjective ha hac)).toHomeomorph
  have he : (e : ℝ → ℝ) = expand a c := rfl
  have hsymm : (e.symm : ℝ → ℝ) = compressProfile a c := by
    funext s
    apply (expand_strictMono ha hac).injective
    rw [expand_compress ha hac]
    exact e.apply_symm_apply s
  rw [← hsymm]
  apply Homeomorph.contDiff_symm_deriv (f' := deriv (expand a c))
  · intro x
    have := one_le_deriv_expand ha hac x
    linarith
  · intro x
    exact ((contDiff_expand a c).differentiable (by simp) x).hasDerivAt
  · rw [he]
    exact contDiff_expand a c

theorem compress_zero (ha : 0 < a) (hac : a < c) : compressProfile a c 0 = -a := by
  rw [← expand_neg hac, compress_expand ha hac]

theorem compress_of_le (ha : 0 < a) (hac : a < c) {s : ℝ} (hs : s ≤ -c) :
    compressProfile a c s = s := by
  conv_lhs => rw [← expand_of_le hac hs]
  exact compress_expand ha hac s

theorem compress_strictMono (ha : 0 < a) (hac : a < c) : StrictMono (compressProfile a c) := by
  intro s t hst
  by_contra hcon
  have h := (expand_strictMono ha hac).monotone (not_lt.mp hcon)
  rw [expand_compress ha hac, expand_compress ha hac] at h
  linarith

theorem compress_le (ha : 0 < a) (hac : a < c) (s : ℝ) : compressProfile a c s ≤ s := by
  have h := le_expand ha a c (compressProfile a c s) rfl
  rwa [expand_compress ha hac] at h

theorem abs_compress_lt (ha : 0 < a) (hac : a < c) {R s : ℝ} (hcR : c < R) (hs : |s| < R) :
    |compressProfile a c s| < R := by
  have hs' := abs_lt.mp hs
  rw [abs_lt]
  refine ⟨?_, (compress_le ha hac s).trans_lt hs'.2⟩
  rcases le_total s (-c) with h | h
  · rw [compress_of_le ha hac h]
    exact hs'.1
  · have h1 := (compress_strictMono ha hac).monotone h
    rw [compress_of_le ha hac le_rfl] at h1
    linarith

end Profile

section Collar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → ℝ} {S : Set E} {R : ℝ}

open Classical in
/-- Replace the signed normal height of a point of the tube by its image
under a profile, and leave every other point fixed. -/
def collarMap (f : E → ℝ) (hS : IsCompact S) (R : ℝ) (φ : ℝ → ℝ) (z : E) : E :=
  if z ∈ thickening R S then
    NearestPoint.extension hS R z +
      φ (signedDepth f hS R z) • normal f (NearestPoint.extension hS R z)
  else z

theorem collarMap_of_mem {hS : IsCompact S} {φ : ℝ → ℝ} {z : E} (hz : z ∈ thickening R S) :
    collarMap f hS R φ z = NearestPoint.extension hS R z +
      φ (signedDepth f hS R z) • normal f (NearestPoint.extension hS R z) := by
  simp [collarMap, hz]

theorem collarMap_of_notMem {hS : IsCompact S} {φ : ℝ → ℝ} {z : E} (hz : z ∉ thickening R S) :
    collarMap f hS R φ z = z := by
  simp [collarMap, hz]

variable (hf : ContDiff ℝ ∞ f) (hS : IsCompact S) (hSf : ∀ x, x ∈ S ↔ f x = 0)
  (hreg : ∀ x ∈ S, 0 < ‖fderiv ℝ f x‖) (hreach : HasReach S R)

include hf hSf hreg hreach in
theorem collarMap_normal (φ : ℝ → ℝ) {p : E} (hp : p ∈ S) {s : ℝ} (hs : |s| < R) :
    collarMap f hS R φ (p + s • normal f p) = p + φ s • normal f p := by
  rw [collarMap_of_mem (mem_thickening_normal hf hS hSf hreg hreach hp hs),
    extension_normal hf hS hSf hreg hreach hp hs, signedDepth_normal hf hS hSf hreg hreach hp hs]

include hf hSf hreg hreach in
theorem contDiffOn_collarMap {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiffOn ℝ ∞ (collarMap f hS R φ) (thickening R S) := by
  have hπ := contDiffOn_extension hf hS hSf hreg hreach
  have hsd := contDiffOn_signedDepth hf hS hSf hreg hreach
  have hN : ContDiffOn ℝ ∞ (fun z => normal f (NearestPoint.extension hS R z))
      (thickening R S) := fun z hz =>
    ((contDiffAt_normal hf (hreg _ (extension_mem hS hz))).comp z
      (contDiffAt_extension hf hS hSf hreg hreach hz)).contDiffWithinAt
  exact (hπ.add ((hφ.comp_contDiffOn hsd).smul hN)).congr (fun z hz => collarMap_of_mem hz)

include hf hSf hreg hreach in
/-- The image stays on the same normal segment, at the new height. -/
theorem collarMap_coordinates {φ : ℝ → ℝ} (hφR : ∀ s, |s| < R → |φ s| < R) {z : E}
    (hz : z ∈ thickening R S) :
    collarMap f hS R φ z ∈ thickening R S ∧
      NearestPoint.extension hS R (collarMap f hS R φ z) = NearestPoint.extension hS R z ∧
      signedDepth f hS R (collarMap f hS R φ z) = φ (signedDepth f hS R z) := by
  have hq := extension_mem hS hz
  have habs := (signedDepth_spec hf hS hSf hreg hz).2
  have hlt : |φ (signedDepth f hS R z)| < R := hφR _ (by
    rw [habs]
    exact (mem_thickening_iff_infDist_lt ⟨_, hq⟩).mp hz)
  rw [collarMap_of_mem hz]
  exact ⟨mem_thickening_normal hf hS hSf hreg hreach hq hlt,
    extension_normal hf hS hSf hreg hreach hq hlt,
    signedDepth_normal hf hS hSf hreg hreach hq hlt⟩

include hf hSf hreg hreach in
theorem collarMap_leftInverse {φ ψ : ℝ → ℝ} (hφR : ∀ s, |s| < R → |φ s| < R)
    (hinv : ∀ s, ψ (φ s) = s) {z : E} (hz : z ∈ thickening R S) :
    collarMap f hS R ψ (collarMap f hS R φ z) = z := by
  obtain ⟨hm, hπ, hsd⟩ := collarMap_coordinates hf hS hSf hreg hreach hφR hz
  rw [collarMap_of_mem hm, hπ, hsd, hinv]
  exact (signedDepth_spec hf hS hSf hreg hz).1.symm

include hf hSf hreg hreach in
/-- The smooth collar compression of the closed sublevel onto its inner
truncation. It is smooth on an open neighbourhood of the sublevel, is
injective with injective differential there, moves points along their
normal segments, and is the identity at depth at least the chosen support
width. -/
theorem exists_collar_compression (hne : S.Nonempty) {a c : ℝ} (ha : 0 < a) (hac : a < c)
    (hcR : c < R) :
    ∃ (κ : E → E) (O : Set E), IsOpen O ∧ {z | f z ≤ 0} ⊆ O ∧
      ContDiffOn ℝ ∞ κ O ∧ InjOn κ O ∧ (∀ z ∈ O, Injective (fderiv ℝ κ z)) ∧
      κ '' {z | f z ≤ 0} = {z | f z ≤ 0 ∧ a ≤ infDist z S} ∧
      (∀ z, f z ≤ 0 → c ≤ infDist z S → κ z = z) ∧
      (∀ z ∈ thickening R S, NearestPoint.extension hS R (κ z) = NearestPoint.extension hS R z) := by
  have hφR : ∀ s, |s| < R → |compressProfile a c s| < R :=
    fun s hs => abs_compress_lt ha hac hcR hs
  have hφ := contDiff_compressProfile ha hac
  have hκtube := contDiffOn_collarMap hf hS hSf hreg hreach hφ
  -- the identity deep inside
  have hdeep : ∀ z, f z ≤ 0 → c ≤ infDist z S → collarMap f hS R (compressProfile a c) z = z := by
    intro z hfz hcz
    by_cases hz : z ∈ thickening R S
    · have hsd := signedDepth_of_nonpos hf hS hSf hreg hreach hz hfz
      rw [collarMap_of_mem hz, compress_of_le ha hac (by rw [hsd]; linarith)]
      exact (signedDepth_spec hf hS hSf hreg hz).1.symm
    · exact collarMap_of_notMem hz
  have hDopen : IsOpen {z | f z < 0 ∧ c < infDist z S} :=
    (isOpen_lt hf.continuous continuous_const).inter
      (isOpen_lt continuous_const (continuous_infDist_pt S))
  have hDid : ∀ z ∈ {z | f z < 0 ∧ c < infDist z S},
      collarMap f hS R (compressProfile a c) =ᶠ[𝓝 z] id := by
    intro z hz
    filter_upwards [hDopen.mem_nhds hz] with x hx
    exact hdeep x hx.1.le hx.2.le
  refine ⟨collarMap f hS R (compressProfile a c),
    thickening R S ∪ {z | f z < 0 ∧ c < infDist z S}, isOpen_thickening.union hDopen,
    ?_, ?_, ?_, ?_, ?_, hdeep, ?_⟩
  · intro z hz
    by_cases hS0 : f z = 0
    · exact Or.inl (mem_thickening_iff.mpr ⟨z, (hSf z).mpr hS0, by
        rw [dist_self]
        exact lt_trans (lt_trans ha hac) hcR⟩)
    · by_cases hzt : z ∈ thickening R S
      · exact Or.inl hzt
      · refine Or.inr ⟨lt_of_le_of_ne hz hS0, ?_⟩
        by_contra hcon
        exact hzt ((mem_thickening_iff_infDist_lt hne).mpr (by linarith))
  · rintro z (hz | hz)
    · exact (hκtube.contDiffAt (isOpen_thickening.mem_nhds hz)).contDiffWithinAt
    · exact (contDiffAt_id.congr_of_eventuallyEq (hDid z hz)).contDiffWithinAt
  · intro x hx y hy hxy
    by_cases hxt : x ∈ thickening R S
    · by_cases hyt : y ∈ thickening R S
      · obtain ⟨_, hπx, hsx⟩ := collarMap_coordinates hf hS hSf hreg hreach hφR hxt
        obtain ⟨_, hπy, hsy⟩ := collarMap_coordinates hf hS hSf hreg hreach hφR hyt
        rw [hxy, hπy] at hπx
        rw [hxy, hsy] at hsx
        have hs := (compress_strictMono ha hac).injective hsx
        rw [(signedDepth_spec hf hS hSf hreg hxt).1, (signedDepth_spec hf hS hSf hreg hyt).1,
          ← hπx, ← hs]
      · have h1 := (collarMap_coordinates hf hS hSf hreg hreach hφR hxt).1
        rw [hxy, collarMap_of_notMem hyt] at h1
        exact absurd h1 hyt
    · by_cases hyt : y ∈ thickening R S
      · have h1 := (collarMap_coordinates hf hS hSf hreg hreach hφR hyt).1
        rw [← hxy, collarMap_of_notMem hxt] at h1
        exact absurd h1 hxt
      · rwa [collarMap_of_notMem hxt, collarMap_of_notMem hyt] at hxy
  · rintro z (hz | hz)
    · have hm := (collarMap_coordinates hf hS hSf hreg hreach hφR hz).1
      apply injective_fderiv_of_leftInverse (h := collarMap f hS R (expand a c))
      · exact ((hκtube.contDiffAt (isOpen_thickening.mem_nhds hz)).differentiableAt (by simp))
      · exact (((contDiffOn_collarMap hf hS hSf hreg hreach (contDiff_expand a c)).contDiffAt
          (isOpen_thickening.mem_nhds hm)).differentiableAt (by simp))
      · filter_upwards [isOpen_thickening.mem_nhds hz] with x hx
        exact collarMap_leftInverse hf hS hSf hreg hreach hφR (expand_compress ha hac) hx
    · rw [(hDid z hz).fderiv_eq, fderiv_id]
      exact fun u v h => h
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change f x ≤ 0 at hx
      by_cases hxt : x ∈ thickening R S
      · have hq := extension_mem hS hxt
        have hsd := signedDepth_of_nonpos hf hS hSf hreg hreach hxt hx
        obtain ⟨hm, hπ, hs⟩ := collarMap_coordinates hf hS hSf hreg hreach hφR hxt
        have hle : compressProfile a c (signedDepth f hS R x) ≤ -a := by
          rw [← compress_zero ha hac]
          exact (compress_strictMono ha hac).monotone (by rw [hsd]; linarith [infDist_nonneg (x := x) (s := S)])
        have hneg : signedDepth f hS R (collarMap f hS R (compressProfile a c) x) < 0 := by
          rw [hs]
          linarith
        refine ⟨(neg_of_signedDepth_neg hf hS hSf hreg hreach hm hneg).le, ?_⟩
        rw [← (signedDepth_spec hf hS hSf hreg hm).2, hs, abs_of_nonpos (by linarith)]
        linarith
      · rw [collarMap_of_notMem hxt]
        refine ⟨hx, ?_⟩
        by_contra hcon
        exact hxt ((mem_thickening_iff_infDist_lt hne).mpr (by linarith))
    · rintro ⟨hfy, hay⟩
      by_cases hyt : y ∈ thickening R S
      · have hq := extension_mem hS hyt
        have hsd := signedDepth_of_nonpos hf hS hSf hreg hreach hyt hfy
        obtain ⟨hrep, habs⟩ := signedDepth_spec hf hS hSf hreg hyt
        have hlow : -R < signedDepth f hS R y := by
          rw [hsd]
          linarith [(mem_thickening_iff_infDist_lt ⟨_, hq⟩).mp hyt]
        have hup : expand a c (signedDepth f hS R y) ≤ 0 := by
          rw [← expand_neg hac]
          exact (expand_strictMono ha hac).monotone (by rw [hsd]; linarith)
        have hge := le_expand ha a c (signedDepth f hS R y) rfl
        have hlt : |expand a c (signedDepth f hS R y)| < R := by
          rw [abs_of_nonpos hup]
          linarith
        refine ⟨NearestPoint.extension hS R y +
          expand a c (signedDepth f hS R y) • normal f (NearestPoint.extension hS R y), ?_, ?_⟩
        · change f _ ≤ 0
          rcases hup.lt_or_eq with hneg | hzero
          · exact ((sign_normal hf hS hSf hreg hreach hq hlt).2 hneg).le
          · rw [hzero, zero_smul, add_zero]
            exact ((hSf _).mp hq).le
        · rw [collarMap_normal hf hS hSf hreg hreach _ hq hlt, compress_expand ha hac]
          exact hrep.symm
      · exact ⟨y, hfy, collarMap_of_notMem hyt⟩
  · intro z hz
    exact (collarMap_coordinates hf hS hSf hreg hreach hφR hz).2.1

end Collar

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiff_compressProfile,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.contDiffOn_collarMap,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.exists_collar_compression] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
