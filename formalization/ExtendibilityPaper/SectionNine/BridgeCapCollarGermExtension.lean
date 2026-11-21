import ExtendibilityPaper.SectionNine.BridgeFrameTracking
import ExtendibilityPaper.Geometry.SmoothNearIdentity
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse
import ExtendibilityPaper.Geometry.SmoothRegion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Extension of a collar germ along the whole closed attaching face.

A smooth map defined near the closed unit disk in the zero hyperplane,
fixing the hyperplane pointwise there and with positive normal derivative,
agrees near the whole closed disk, rim included, with a global smooth
diffeomorphism. The diffeomorphism fixes the entire hyperplane and is the
identity outside any prescribed open neighborhood of the face.

The first jet along the face is a fiberwise dilation followed by a shear.
Both lie on a path of global diffeomorphisms fixing the hyperplane, and
short localized increments of that path give a supported diffeomorphism
with the same first jet. The residual is tangent to the identity along
the face and is cut off on a thin collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry

namespace CollarGerm

/-- A cutoff supported in an open set globalizes a function smooth there. -/
theorem contDiff_cutoff_smul {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {χ : X → ℝ} {f : X → Y} {O : Set X}
    (hχ : ContDiff ℝ ∞ χ) (hO : IsOpen O) (hsupp : tsupport χ ⊆ O) (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hO.mem_nhds (hsupp hx)))
  · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- The product of a cutoff at scale `r` and a function which is small and
has small Lipschitz constant on the support of the cutoff. -/
theorem cutoff_lipschitz {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {r κ K : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hK : 0 ≤ K)
    {u : X → Y} {χ : X → ℝ} (hχ : ∀ x, ‖χ x‖ ≤ 1)
    (hχlip : ∀ x y, dist (χ x) (χ y) ≤ K / r * dist x y)
    (hu : ∀ x y, χ x ≠ 0 → χ y ≠ 0 → dist (u x) (u y) ≤ κ * dist x y)
    (hunorm : ∀ x, χ x ≠ 0 → ‖u x‖ ≤ κ * (2*r)) :
    ∀ x y, dist (χ x • u x) (χ y • u y) ≤ (1+2*K)*κ*dist x y := by
  intro x y
  by_cases hx : χ x = 0
  · by_cases hy : χ y = 0
    · simp only [hx, hy, zero_smul, dist_self]
      positivity
    · calc
        dist (χ x • u x) (χ y • u y) = dist (χ x) (χ y) * ‖u y‖ := by
          simp [hx, norm_smul, dist_eq_norm]
        _ ≤ (K/r*dist x y) * (κ*(2*r)) :=
          mul_le_mul (hχlip x y) (hunorm y hy) (norm_nonneg _) (by positivity)
        _ = 2*K*κ*dist x y := by field_simp
        _ ≤ (1+2*K)*κ*dist x y := by nlinarith [mul_nonneg hκ (dist_nonneg (x := x) (y := y))]
  · by_cases hy : χ y = 0
    · calc
        dist (χ x • u x) (χ y • u y) = dist (χ x) (χ y) * ‖u x‖ := by
          simp [hy, norm_smul, dist_eq_norm]
        _ ≤ (K/r*dist x y) * (κ*(2*r)) :=
          mul_le_mul (hχlip x y) (hunorm x hx) (norm_nonneg _) (by positivity)
        _ = 2*K*κ*dist x y := by field_simp
        _ ≤ (1+2*K)*κ*dist x y := by nlinarith [mul_nonneg hκ (dist_nonneg (x := x) (y := y))]
    · calc
        dist (χ x • u x) (χ y • u y) ≤
            dist (χ x • u x) (χ x • u y) + dist (χ x • u y) (χ y • u y) :=
          dist_triangle _ _ _
        _ = ‖χ x‖ * dist (u x) (u y) + dist (χ x) (χ y) * ‖u y‖ := by
          rw [dist_smul₀]
          congr 1
          simp only [dist_eq_norm, ← sub_smul, norm_smul]
        _ ≤ 1 * (κ*dist x y) + (K/r*dist x y)*(κ*(2*r)) :=
          add_le_add (mul_le_mul (hχ x) (hu x y hx hy) dist_nonneg zero_le_one)
            (mul_le_mul (hχlip x y) (hunorm y hy) (norm_nonneg _) (by positivity))
        _ = (1+2*K)*κ*dist x y := by field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The closed attaching face in the zero hyperplane. -/
abbrev face (E : Type*) [NormedAddCommGroup E] : Set (ℝ × E) := {0} ×ˢ closedBall (0:E) 1

theorem isCompact_face : IsCompact (face E) :=
  isCompact_singleton.prod (isCompact_closedBall _ _)

/-- A map tangent to the identity along the face, and fixing the hyperplane
near it, is cut off on a thin collar of the whole closed face. -/
theorem globalize_tangent_residual {g : ℝ × E → ℝ × E} {T : Set (ℝ × E)} (hT : IsOpen T)
    (hFT : face E ⊆ T) (hg : ContDiffOn ℝ ∞ g T) (hfix : ∀ p ∈ T, p.1 = 0 → g p = p)
    (hD : ∀ p ∈ T, p.1 = 0 → fderiv ℝ g p = ContinuousLinearMap.id ℝ (ℝ × E)) :
    ∃ G : ℝ × E → ℝ × E, ContDiff ℝ ∞ G ∧ LipschitzWith (1/2) (fun p => G p - p) ∧
      (∃ W, IsOpen W ∧ face E ⊆ W ∧ EqOn G g W) ∧ (∀ x : E, G (0,x) = (0,x)) ∧
      ∀ p ∉ T, G p = p := by
  -- a larger closed disk in the hyperplane still lies in the domain
  have hι : Continuous (fun x : E => ((0:ℝ),x)) := continuous_const.prodMk continuous_id
  obtain ⟨δ,hδ,hδT⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open
    (hT.preimage hι) (fun x hx => hFT ⟨rfl,hx⟩)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδT
  have hdisk (x : E) (hx : ‖x‖ ≤ 1+δ) : ((0:ℝ),x) ∈ T :=
    hδT (by rw [mem_closedBall_zero_iff]; linarith)
  -- the two cutoff profiles and their Lipschitz constants
  let η : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let ψ : ContDiffBump (0:E) := ⟨1+δ/2,1+δ,by positivity,by linarith⟩
  obtain ⟨Kη,hKη⟩ := ContDiff.lipschitzWith_of_hasCompactSupport η.hasCompactSupport
    (η.contDiff : ContDiff ℝ ∞ η) (by simp)
  obtain ⟨Kψ,hKψ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport ψ.hasCompactSupport
    (ψ.contDiff : ContDiff ℝ ∞ ψ) (by simp)
  let K : ℝ := Kη+Kψ
  have hK : 0 ≤ K := add_nonneg Kη.coe_nonneg Kψ.coe_nonneg
  let κ : ℝ := 1/(2*(1+2*K))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκeq : (1+2*K)*κ = 1/2 := by
    dsimp [κ]
    field_simp
  -- the deviation has small derivative near the enlarged face
  let u : ℝ × E → ℝ × E := fun p => g p-p
  have hu : ContDiffOn ℝ ∞ u T := hg.sub contDiffOn_id
  have hud (p : ℝ × E) (hp : p ∈ T) : DifferentiableAt ℝ u p :=
    (hu.contDiffAt (hT.mem_nhds hp)).differentiableAt (by simp)
  have hDu (p : ℝ × E) (hp : p ∈ T) (h0 : p.1 = 0) : fderiv ℝ u p = 0 := by
    change fderiv ℝ (g-id) p = 0
    rw [fderiv_sub ((hg.contDiffAt (hT.mem_nhds hp)).differentiableAt (by simp))
      differentiableAt_id,hD p hp h0,fderiv_id,sub_self]
  have hu0 (p : ℝ × E) (hp : p ∈ T) (h0 : p.1 = 0) : u p = 0 := by
    simp [u,hfix p hp h0]
  let O : Set (ℝ × E) := T ∩ (fun p => ‖fderiv ℝ u p‖) ⁻¹' Iio κ
  have hO : IsOpen O :=
    (hu.continuousOn_fderiv_of_isOpen hT (by simp)).norm.isOpen_inter_preimage hT isOpen_Iio
  let F' : Set (ℝ × E) := {0} ×ˢ closedBall (0:E) (1+δ)
  have hF'O : F' ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    have hxT := hdisk x (mem_closedBall_zero_iff.mp hx)
    refine ⟨hxT,?_⟩
    have h0 : ‖fderiv ℝ u (0,x)‖ = 0 := by
      rw [hDu _ hxT rfl]
      exact ContinuousLinearMap.opNorm_zero
    change ‖fderiv ℝ u (0,x)‖ < κ
    rw [h0]
    exact hκ
  obtain ⟨δ₂,hδ₂,hδO⟩ := (isCompact_singleton.prod (isCompact_closedBall (0:E) (1+δ))
    ).exists_cthickening_subset_open hO hF'O
  let ε : ℝ := min δ₂ 1/2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεδ : 2*ε ≤ δ₂ := by dsimp [ε]; linarith [min_le_left δ₂ 1]
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith [min_le_right δ₂ 1]
  let S : Set (ℝ × E) := Icc (-(2*ε)) (2*ε) ×ˢ closedBall (0:E) (1+δ)
  have hSO : S ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    refine hδO (mem_cthickening_of_dist_le (t,x) (0,x) δ₂ F' ⟨rfl,hx⟩ ?_)
    have habs : |t| ≤ 2*ε := abs_le.mpr ht
    simpa [Prod.dist_eq,Real.dist_eq] using habs.trans hεδ
  have hSconv : Convex ℝ S := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hSclosed : IsClosed S := isClosed_Icc.prod isClosed_closedBall
  have huLip : LipschitzOnWith ⟨κ,hκ.le⟩ u S :=
    hSconv.lipschitzOnWith_of_nnnorm_fderiv_le (fun p hp => hud p (hSO hp).1)
      (fun p hp => by
        rw [← NNReal.coe_le_coe,coe_nnnorm]
        exact (hSO hp).2.le)
  have huS (p : ℝ × E) (hp : p ∈ S) : ‖u p‖ ≤ κ*(2*ε) := by
    have hq : ((0:ℝ),p.2) ∈ S := ⟨⟨by linarith,by linarith⟩,hp.2⟩
    have hh := huLip.dist_le_mul p hp (0,p.2) hq
    rw [hu0 (0,p.2) (hSO hq).1 rfl,dist_zero_right] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hκ.le)
    have habs : |p.1| ≤ 2*ε := abs_le.mpr hp.1
    simpa [Prod.dist_eq,Real.dist_eq] using habs
  -- the collar cutoff
  let χ : ℝ × E → ℝ := fun p => η (ε⁻¹ * p.1) * ψ p.2
  have hχc : ContDiff ℝ ∞ χ :=
    (η.contDiff.comp (contDiff_const.mul contDiff_fst)).mul (ψ.contDiff.comp contDiff_snd)
  have hχnorm (p : ℝ × E) : ‖χ p‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg η.nonneg ψ.nonneg)]
    nlinarith [η.le_one (x := ε⁻¹ * p.1),ψ.le_one (x := p.2),η.nonneg (x := ε⁻¹ * p.1),
      ψ.nonneg (x := p.2)]
  have hχS (p : ℝ × E) (hp : χ p ≠ 0) : p ∈ S := by
    by_contra hpS
    apply hp
    by_cases h1 : p.1 ∈ Icc (-(2*ε)) (2*ε)
    · have h2 : p.2 ∉ closedBall (0:E) (1+δ) := fun h2 => hpS ⟨h1,h2⟩
      have hz : ψ p.2 = 0 := ψ.zero_of_le_dist (le_of_lt (by simpa using h2))
      simp [χ,hz]
    · have hz : η (ε⁻¹ * p.1) = 0 := by
        apply η.zero_of_le_dist
        rw [dist_zero_right,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hε)]
        have habs : 2*ε < |p.1| := by
          by_contra hle
          exact h1 (abs_le.mp (not_lt.mp hle))
        exact (le_inv_mul_iff₀ hε).mpr (by linarith)
      simp [χ,hz]
  have hχT : tsupport χ ⊆ T :=
    (closure_minimal (fun p hp => hχS p hp) hSclosed).trans (hSO.trans inter_subset_left)
  have hχlip (p q : ℝ × E) : dist (χ p) (χ q) ≤ K/ε * dist p q := by
    have h1 : dist (η (ε⁻¹ * p.1)) (η (ε⁻¹ * q.1)) ≤ Kη/ε * dist p q := by
      have hh := hKη.dist_le_mul (ε⁻¹ * p.1) (ε⁻¹ * q.1)
      have hd : dist (ε⁻¹ * p.1) (ε⁻¹ * q.1) = ε⁻¹ * dist p.1 q.1 := by
        rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hε),Real.dist_eq]
      rw [hd] at hh
      calc
        dist (η (ε⁻¹ * p.1)) (η (ε⁻¹ * q.1)) ≤ Kη*(ε⁻¹ * dist p.1 q.1) := hh
        _ = Kη/ε * dist p.1 q.1 := by ring
        _ ≤ Kη/ε * dist p q := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    have h2 : dist (ψ p.2) (ψ q.2) ≤ Kψ/ε * dist p q := by
      calc
        dist (ψ p.2) (ψ q.2) ≤ Kψ * dist p.2 q.2 := hKψ.dist_le_mul p.2 q.2
        _ ≤ Kψ * dist p q := mul_le_mul_of_nonneg_left (le_max_right _ _) Kψ.coe_nonneg
        _ ≤ Kψ/ε * dist p q := by
          apply mul_le_mul_of_nonneg_right _ dist_nonneg
          rw [le_div_iff₀ hε]
          nlinarith [Kψ.coe_nonneg]
    calc
      dist (χ p) (χ q) ≤ dist (η (ε⁻¹ * p.1) * ψ p.2) (η (ε⁻¹ * q.1) * ψ p.2) +
          dist (η (ε⁻¹ * q.1) * ψ p.2) (η (ε⁻¹ * q.1) * ψ q.2) := dist_triangle _ _ _
      _ = dist (η (ε⁻¹ * p.1)) (η (ε⁻¹ * q.1)) * ψ p.2 +
          η (ε⁻¹ * q.1) * dist (ψ p.2) (ψ q.2) := by
        simp only [Real.dist_eq,← sub_mul,← mul_sub,abs_mul,abs_of_nonneg ψ.nonneg,
          abs_of_nonneg η.nonneg]
      _ ≤ (Kη/ε * dist p q) * 1 + 1 * (Kψ/ε * dist p q) :=
        add_le_add (mul_le_mul h1 ψ.le_one ψ.nonneg (by positivity))
          (mul_le_mul η.le_one h2 dist_nonneg zero_le_one)
      _ = K/ε * dist p q := by dsimp [K]; ring
  let v : ℝ × E → ℝ × E := fun p => χ p • u p
  have hvc : ContDiff ℝ ∞ v := contDiff_cutoff_smul hχc hT hχT hu
  have hvLip : LipschitzWith (1/2) v := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    have hh := cutoff_lipschitz hε hκ.le hK hχnorm hχlip
      (fun p q hp hq => huLip.dist_le_mul p (hχS p hp) q (hχS q hq))
      (fun p hp => huS p (hχS p hp)) p q
    simpa only [hκeq,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using hh
  refine ⟨fun p => p+v p,contDiff_id.add hvc,by simpa only [add_sub_cancel_left] using hvLip,
    ⟨{p | |p.1| < ε ∧ ‖p.2‖ < 1+δ/2},?_,?_,?_⟩,?_,?_⟩
  · exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  · rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    exact ⟨by simpa using hε,by linarith [mem_closedBall_zero_iff.mp hx]⟩
  · rintro p ⟨hp1,hp2⟩
    have hη1 : η (ε⁻¹ * p.1) = 1 := by
      apply η.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hε)]
      exact (inv_mul_le_iff₀ hε).mpr (by linarith)
    have hψ1 : ψ p.2 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hp2.le)
    simp [v,χ,u,hη1,hψ1]
  · intro x
    by_cases hx : χ (0,x) = 0
    · simp [v,hx]
    · have hxS := hχS _ hx
      simp [v,hu0 _ (hSO hxS).1 rfl]
  · intro p hp
    have hx : χ p = 0 := by
      by_contra hx
      exact hp (hSO (hχS p hx)).1
    simp [v,hx]

/-- A path of diffeomorphisms fixing the zero hyperplane pointwise is
realized near the closed face by a single diffeomorphism supported in any
prescribed neighborhood of the face and still fixing the hyperplane. -/
theorem localize_path (J : ℝ → (ℝ × E) ≃ₘ[ℝ] (ℝ × E))
    (hJ : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => J z.1 z.2)) (hstart : ∀ p, J 0 p = p)
    (hplane : ∀ u (x : E), J u (0,x) = (0,x)) {N : Set (ℝ × E)} (hN : IsOpen N)
    (hFN : face E ⊆ N) :
    ∃ A : (ℝ × E) ≃ₘ[ℝ] (ℝ × E), (∃ W, IsOpen W ∧ face E ⊆ W ∧ EqOn A (J 1) W) ∧
      (∀ x : E, A (0,x) = (0,x)) ∧ ∀ p ∉ N, A p = p := by
  let b := Real.smoothTransition
  have hb (t : ℝ) : b t ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let J' (t : ℝ) := J (b t)
  have hJ' : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => J' z.1 z.2) :=
    hJ.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hJi := Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family J' hJ'
  let V := N ∩ ball (0 : ℝ × E) 2
  have hV : IsOpen V := hN.inter isOpen_ball
  have hFV : face E ⊆ V := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    refine ⟨hFN ⟨rfl,hx⟩,?_⟩
    rw [mem_ball_zero_iff,Prod.norm_def]
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    simpa using hx'.trans_lt one_lt_two
  obtain ⟨a,ha,haV⟩ := isCompact_face.exists_cthickening_subset_open hV hFV
  have hCs : cthickening (a/2) (face E) ⊆ V := (cthickening_mono (by linarith) _).trans haV
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV
    (isClosed_cthickening (δ := a/2) (E := face E)) hCs
  have ho (p : ℝ × E) (hp : p ∉ V) : χ p = 0 := notMem_support.mp (hχsupp ▸ hp)
  let K : Set (ℝ × (ℝ × E)) := Icc (0:ℝ) 1 ×ˢ face E
  have hKsub : K ⊆ (fun z : ℝ × (ℝ × E) => J z.1 z.2) ⁻¹' thickening (a/2) (face E) := by
    rintro ⟨t,s,x⟩ ⟨_,hs,hx⟩
    obtain rfl : s = 0 := hs
    change J t (0,x) ∈ thickening (a/2) (face E)
    rw [hplane]
    exact self_subset_thickening (half_pos ha) _ ⟨rfl,hx⟩
  obtain ⟨r,hr,hrK⟩ := (isCompact_Icc.prod (isCompact_face (E := E))).exists_cthickening_subset_open
    ((isOpen_thickening (δ := a/2) (E := face E)).preimage hJ.continuous) hKsub
  let W := thickening r (face E)
  have hW (t : ℝ) (p : ℝ × E) (hp : p ∈ W) : χ (J' t p) = 1 := by
    obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hp
    have hqK : ((b t,q) : ℝ × (ℝ × E)) ∈ K := ⟨hb t,hq⟩
    have hdist : dist ((b t,p) : ℝ × (ℝ × E)) (b t,q) ≤ r := by
      rw [Prod.dist_eq,dist_self]
      exact max_le hr.le hd.le
    have hmemK : ((b t,p) : ℝ × (ℝ × E)) ∈ cthickening r K :=
      mem_cthickening_of_dist_le _ _ r K hqK hdist
    have hpre : ((b t,p) : ℝ × (ℝ × E)) ∈
        (fun z : ℝ × (ℝ × E) => J z.1 z.2) ⁻¹' thickening (a/2) (face E) := hrK hmemK
    have hmem : J (b t) p ∈ thickening (a/2) (face E) := hpre
    exact (hχone (J' t p)).mp (thickening_subset_cthickening _ _ hmem)
  let G (a b : ℝ) (p : ℝ × E) := p+χ p • (J' b ((J' a).symm p)-p)
  have hG : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × (ℝ × E) => G z.1.1 z.1.2 z.2) :=
    contDiff_snd.add ((hχ.comp contDiff_snd).smul
      ((hJ'.comp ((contDiff_snd.comp contDiff_fst).prodMk
        (hJi.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)))).sub contDiff_snd))
  let Pt (t : ℝ) : ↥W ⊕ (↥(Nᶜ) ⊕ E) → ℝ × E :=
    Sum.elim (fun p => J' t p) (Sum.elim Subtype.val (fun x => (0,x)))
  obtain ⟨H,_,_,htrack⟩ := BridgeFrame.realize_increments G Pt hG (fun a p => by simp [G]) 2
    (fun a b p hp => by
      simp [G,ho p (fun h => (not_lt_of_ge hp.le) (by simpa using h.2))])
    (by
      intro a _ b _ z
      rcases z with z | z | x
      · simp [Pt,G,hW a z.val z.property]
      · simp [Pt,G,ho z.val (fun h => z.property h.1)]
      · have hs : (J' a).symm (0,x) = (0,x) := (J' a).injective (by simp [J',hplane])
        simp [Pt,G,hs,J',hplane])
  refine ⟨H 1,⟨W,isOpen_thickening,self_subset_thickening hr _,?_⟩,?_,?_⟩
  · intro p hp
    have h := htrack 1 ⟨zero_le_one,le_rfl⟩ (Sum.inl ⟨p,hp⟩)
    simpa [Pt,J',b,hstart] using h
  · intro x
    simpa [Pt] using htrack 1 ⟨zero_le_one,le_rfl⟩ (Sum.inr (Sum.inr x))
  · intro p hp
    simpa [Pt] using htrack 1 ⟨zero_le_one,le_rfl⟩ (Sum.inr (Sum.inl ⟨p,hp⟩))

/-- Fiberwise dilation of the normal coordinate by a positive smooth factor. -/
def dilation (a : E → ℝ) (ha : ContDiff ℝ ∞ a) (pos : ∀ x, 0 < a x) :
    (ℝ × E) ≃ₘ[ℝ] (ℝ × E) where
  toFun p := (a p.2 * p.1,p.2)
  invFun p := (p.1 / a p.2,p.2)
  left_inv p := Prod.ext (mul_div_cancel_left₀ p.1 (pos p.2).ne') rfl
  right_inv p := Prod.ext (mul_div_cancel₀ p.1 (pos p.2).ne') rfl
  contMDiff_toFun := (((ha.comp contDiff_snd).mul contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.div (ha.comp contDiff_snd)
    (fun p => (pos p.2).ne')).prodMk contDiff_snd).contMDiff

omit [FiniteDimensional ℝ E] in
@[simp] theorem dilation_apply (a : E → ℝ) (ha : ContDiff ℝ ∞ a) (pos : ∀ x, 0 < a x)
    (p : ℝ × E) : dilation a ha pos p = (a p.2 * p.1,p.2) := rfl

/-- A bounded normal clock with unit slope at the hyperplane. -/
def clock (ε t : ℝ) : ℝ := ε * Real.sin (ε⁻¹ * t)

theorem contDiff_clock (ε : ℝ) : ContDiff ℝ ∞ (clock ε) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

@[simp] theorem clock_zero (ε : ℝ) : clock ε 0 = 0 := by simp [clock]

theorem abs_clock_le {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) : |clock ε t| ≤ ε := by
  rw [clock,abs_mul,abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε (Real.abs_sin_le_one _)

theorem hasDerivAt_clock {ε : ℝ} (hε : ε ≠ 0) : HasDerivAt (clock ε) 1 0 := by
  have h1 : HasDerivAt (fun t : ℝ => ε⁻¹ * t) ε⁻¹ 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul ε⁻¹
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (ε⁻¹ * t)) (Real.cos (ε⁻¹ * 0) * ε⁻¹) 0 :=
    (Real.hasDerivAt_sin _).comp 0 h1
  have h3 := h2.const_mul ε
  have he : ε * (Real.cos (ε⁻¹ * 0) * ε⁻¹) = 1 := by simp [hε]
  rw [he] at h3
  exact h3

/-- A path of global diffeomorphisms from the identity through fiberwise
shears and dilations. Every slice fixes the hyperplane pointwise, and the
final slice has the prescribed normal derivative along the hyperplane. -/
theorem exists_jet_path (α : E → ℝ) (hα : ContDiff ℝ ∞ α) (pos : ∀ x, 0 < α x)
    (β : E → E) (hβ : ContDiff ℝ ∞ β) (hβs : HasCompactSupport β) :
    ∃ J : ℝ → (ℝ × E) ≃ₘ[ℝ] (ℝ × E), ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => J z.1 z.2) ∧
      (∀ p, J 0 p = p) ∧ (∀ u (x : E), J u (0,x) = (0,x)) ∧
      ∀ x : E, HasDerivAt (fun t : ℝ => J 1 (t,x)) (α x,β x) 0 := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hβs hβ (by simp)
  let ε : ℝ := 1/(2*(K+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεK : ε * K ≤ 1/2 := by
    dsimp [ε]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    nlinarith [K.coe_nonneg]
  let st := Real.smoothTransition
  have hst (u : ℝ) : st u ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  let c (u t : ℝ) : ℝ := st u * clock ε t
  have hc (u t : ℝ) : |c u t| * K ≤ 1/2 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ K.coe_nonneg) hεK
    rw [abs_mul,abs_of_nonneg (hst u).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hst u).2).trans (abs_clock_le hε.le t)
  have hlip (u t : ℝ) : LipschitzWith (1/2) (fun x : E => (x+c u t • β x)-x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [add_sub_cancel_left,dist_smul₀,Real.norm_eq_abs]
    calc
      |c u t| * dist (β x) (β y) ≤ |c u t| * (K * dist x y) :=
        mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (abs_nonneg _)
      _ = (|c u t| * K) * dist x y := by ring
      _ ≤ (1/2) * dist x y := mul_le_mul_of_nonneg_right (hc u t) dist_nonneg
      _ = ((1/2 : ℝ≥0) : ℝ) * dist x y := by norm_num
  have hcsm : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => c z.1.1 z.1.2) :=
    (Real.smoothTransition.contDiff.comp (contDiff_fst.comp contDiff_fst)).mul
      ((contDiff_clock ε).comp (contDiff_snd.comp contDiff_fst))
  have hshear : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × E => z.2+c z.1.1 z.1.2 • β z.2) :=
    contDiff_snd.add (hcsm.smul (hβ.comp contDiff_snd))
  let Sh (u t : ℝ) : E ≃ₘ[ℝ] E :=
    perturbationDiffeomorph (fun x => x+c u t • β x) (by norm_num : (1/2 : ℝ≥0) < 1) (hlip u t)
      (contDiff_id.add (contDiff_const.smul hβ))
  have hSh (u : ℝ) : ContDiff ℝ ∞ (fun z : ℝ × E => Sh u z.1 z.2) :=
    hshear.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  let a (u : ℝ) (x : E) : ℝ := 1+st u * (α x-1)
  have ha (u : ℝ) : ContDiff ℝ ∞ (a u) :=
    contDiff_const.add (contDiff_const.mul (hα.sub contDiff_const))
  have hapos (u : ℝ) (x : E) : 0 < a u x := by
    have h := hst u
    have hx := pos x
    dsimp only [a]
    nlinarith [mul_nonneg h.1 hx.le,h.1,h.2]
  let J (u : ℝ) : (ℝ × E) ≃ₘ[ℝ] (ℝ × E) :=
    (SmoothDiffeomorphFamilyInverse.totalDiffeomorph (fun t => Sh u t) (hSh u)).trans
      (dilation (a u) (ha u) (hapos u))
  have hJapply (u : ℝ) (p : ℝ × E) :
      J u p = ((1+st u * (α (p.2+c u p.1 • β p.2)-1)) * p.1,p.2+c u p.1 • β p.2) := rfl
  have hy : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) => z.2.2+c z.1 z.2.1 • β z.2.2) :=
    hshear.comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  refine ⟨J,?_,?_,?_,?_⟩
  · have h : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × E) =>
        ((1+st z.1 * (α (z.2.2+c z.1 z.2.1 • β z.2.2)-1)) * z.2.1,
          z.2.2+c z.1 z.2.1 • β z.2.2)) :=
      ((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((hα.comp hy).sub contDiff_const))).mul (contDiff_fst.comp contDiff_snd)).prodMk hy
    exact h
  · intro p
    simp [hJapply,c,st]
  · intro u x
    simp [hJapply,c]
  · intro x
    have hcl : HasDerivAt (fun t : ℝ => x+clock ε t • β x) (β x) 0 := by
      simpa using ((hasDerivAt_clock hε.ne').smul_const (β x)).const_add x
    have hαd : HasDerivAt (fun t : ℝ => α (x+clock ε t • β x))
        (fderiv ℝ α (x+clock ε 0 • β x) (β x)) 0 :=
      ((hα.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt 0 hcl
    have hfirst : HasDerivAt (fun t : ℝ => α (x+clock ε t • β x) * t) (α x) 0 := by
      have h := hαd.mul (hasDerivAt_id' (0:ℝ))
      have he : fderiv ℝ α (x+clock ε 0 • β x) (β x) * (0:ℝ)+α (x+clock ε 0 • β x) * 1 = α x := by
        simp
      rw [he] at h
      exact h
    have hfun : (fun t : ℝ => J 1 (t,x)) =
        fun t : ℝ => (α (x+clock ε t • β x) * t,x+clock ε t • β x) := by
      funext t
      simp [hJapply,c,st]
    rw [hfun]
    exact hfirst.prodMk hcl

/-- A collar germ along the closed face extends to a global diffeomorphism
fixing the hyperplane and supported in any neighborhood of the face. -/
theorem exists_extension {U N : Set (ℝ × E)} (hU : IsOpen U) (hN : IsOpen N)
    (hFU : face E ⊆ U) (hFN : face E ⊆ N) {C : ℝ × E → ℝ × E} (hC : ContDiffOn ℝ ∞ C U)
    (hfix : ∀ x : E, ((0:ℝ),x) ∈ U → C (0,x) = (0,x))
    (hpos : ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ C (0,x) (1,0)).1) :
    ∃ D : (ℝ × E) ≃ₘ[ℝ] (ℝ × E),
      (∃ W, IsOpen W ∧ face E ⊆ W ∧ W ⊆ U ∩ N ∧ EqOn D C W) ∧
      (∀ x : E, D (0,x) = (0,x)) ∧ ∀ p ∉ N, D p = p := by
  -- the normal derivative along the hyperplane
  let ι : E → ℝ × E := fun x => (0,x)
  have hι : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_id
  let U₀ : Set E := ι ⁻¹' U
  have hU₀ : IsOpen U₀ := hU.preimage hι.continuous
  let w : E → ℝ × E := fun x => fderiv ℝ C (0,x) (1,0)
  have hw : ContDiffOn ℝ ∞ w U₀ :=
    ((hC.fderiv_of_isOpen hU (by simp)).comp hι.contDiffOn (fun x hx => hx)).clm_apply
      contDiffOn_const
  let O₁ : Set E := U₀ ∩ (fun x => (w x).1) ⁻¹' Ioi 0
  have hO₁ : IsOpen O₁ :=
    (continuous_fst.comp_continuousOn hw.continuousOn).isOpen_inter_preimage hU₀ isOpen_Ioi
  obtain ⟨δ,hδ,hδO⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open hO₁
    (fun x hx => ⟨hFU ⟨rfl,hx⟩,hpos x hx⟩)
  rw [cthickening_closedBall hδ.le zero_le_one] at hδO
  let ψ : ContDiffBump (0:E) := ⟨1+δ/2,1+δ,by positivity,by linarith⟩
  have hψsupp : tsupport ψ ⊆ U₀ := by
    rw [ψ.tsupport_eq]
    exact fun x hx => (hδO (by rw [add_comm]; exact hx)).1
  have hψO (x : E) (hx : ψ x ≠ 0) : x ∈ O₁ :=
    hδO (by
      rw [add_comm]
      exact ψ.tsupport_eq ▸ subset_tsupport _ hx)
  let α : E → ℝ := fun x => 1+ψ x • ((w x).1-1)
  have hα : ContDiff ℝ ∞ α :=
    contDiff_const.add (contDiff_cutoff_smul ψ.contDiff hU₀ hψsupp
      ((contDiff_fst.comp_contDiffOn hw).sub contDiffOn_const))
  have hαpos (x : E) : 0 < α x := by
    by_cases hx : ψ x = 0
    · simp [α,hx]
    · have h1 : 0 < (w x).1 := (hψO x hx).2
      have h2 : 0 < ψ x := lt_of_le_of_ne ψ.nonneg (Ne.symm hx)
      have h3 : ψ x ≤ 1 := ψ.le_one
      dsimp only [α]
      rw [smul_eq_mul]
      nlinarith [mul_pos h2 h1]
  let β : E → E := fun x => ψ x • (w x).2
  have hβ : ContDiff ℝ ∞ β :=
    contDiff_cutoff_smul ψ.contDiff hU₀ hψsupp (contDiff_snd.comp_contDiffOn hw)
  have hβs : HasCompactSupport β := ψ.hasCompactSupport.smul_right
  have hjet (x : E) (hx : ‖x‖ ≤ 1+δ/2) : (α x,β x) = w x := by
    have h1 : ψ x = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)
    simp [α,β,h1]
  -- a supported diffeomorphism with the same first jet along the face
  obtain ⟨J,hJ,hJ₀,hJplane,hJder⟩ := exists_jet_path α hα hαpos β hβ hβs
  obtain ⟨A,⟨WA,hWA,hFWA,hAJ⟩,hAplane,hAN⟩ := localize_path J hJ hJ₀ hJplane hN hFN
  let T : Set (ℝ × E) := ((WA ∩ U) ∩ N) ∩ {p | ‖p.2‖ < 1+δ/2}
  have hT : IsOpen T := ((hWA.inter hU).inter hN).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hFT : face E ⊆ T := fun p hp =>
    ⟨⟨⟨hFWA hp,hFU hp⟩,hFN hp⟩,by
      have h := mem_closedBall_zero_iff.mp hp.2
      change ‖p.2‖ < 1+δ/2
      linarith⟩
  let g : ℝ × E → ℝ × E := A.symm ∘ C
  have hg : ContDiffOn ℝ ∞ g T :=
    A.symm.contDiff.comp_contDiffOn (hC.mono (fun p hp => hp.1.1.2))
  have hAsymm (x : E) : A.symm (0,x) = (0,x) := A.injective (by simp [hAplane])
  have hgfix (p : ℝ × E) (hp : p ∈ T) (h0 : p.1 = 0) : g p = p := by
    obtain ⟨t,x⟩ := p
    obtain rfl : t = 0 := h0
    change A.symm (C (0,x)) = (0,x)
    rw [hfix x hp.1.1.2,hAsymm]
  have hgD (p : ℝ × E) (hp : p ∈ T) (h0 : p.1 = 0) :
      fderiv ℝ g p = ContinuousLinearMap.id ℝ (ℝ × E) := by
    obtain ⟨t,x⟩ := p
    obtain rfl : t = 0 := h0
    have hpU : ((0:ℝ),x) ∈ U := hp.1.1.2
    have hCd : DifferentiableAt ℝ C (0,x) :=
      (hC.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
    have hAd : DifferentiableAt ℝ A (0,x) := A.contDiff.differentiable (by simp) _
    have hJd : DifferentiableAt ℝ (J 1) (0,x) := (J 1).contDiff.differentiable (by simp) _
    let L := fderiv ℝ C (0,x)
    let M := fderiv ℝ A (0,x)
    have hLr : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.inr ℝ ℝ E := by
      have h1 : HasFDerivAt (C ∘ ι) (L.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hCd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x)
      have h2 : ι =ᶠ[𝓝 x] C ∘ ι := by
        filter_upwards [hU₀.mem_nhds (show x ∈ U₀ from hpU)] with y hy
        exact (hfix y hy).symm
      exact (h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x)
    have hMr : M.comp (ContinuousLinearMap.inr ℝ ℝ E) = ContinuousLinearMap.inr ℝ ℝ E := by
      have h1 : HasFDerivAt (A ∘ ι) (M.comp (ContinuousLinearMap.inr ℝ ℝ E)) x :=
        hAd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x)
      have h2 : ι =ᶠ[𝓝 x] A ∘ ι := Eventually.of_forall (fun y => (hAplane y).symm)
      exact (h1.congr_of_eventuallyEq h2).unique (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:ℝ) x)
    have hcurve : HasDerivAt (fun t : ℝ => (t,x)) ((1:ℝ),(0:E)) 0 :=
      (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
    have hMl : M (1,0) = L (1,0) := by
      have hMJ : M = fderiv ℝ (J 1) (0,x) :=
        Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [hWA.mem_nhds hp.1.1.1] with q hq
          exact hAJ hq)
      have h1 : HasDerivAt (fun t : ℝ => J 1 (t,x)) (fderiv ℝ (J 1) (0,x) (1,0)) 0 :=
        hJd.hasFDerivAt.comp_hasDerivAt 0 hcurve
      rw [hMJ,h1.unique (hJder x)]
      exact hjet x hp.2.le
    have hLM : L = M := by
      apply ContinuousLinearMap.ext
      rintro ⟨s,v⟩
      have hsv : ((s,v) : ℝ × E) = s • ((1:ℝ),(0:E))+ContinuousLinearMap.inr ℝ ℝ E v := by
        ext <;> simp
      have hL := DFunLike.congr_fun hLr v
      have hM := DFunLike.congr_fun hMr v
      simp only [ContinuousLinearMap.comp_apply] at hL hM
      rw [hsv,map_add,map_add,map_smul,map_smul,hMl,hL,hM]
    have hgp : g (0,x) = (0,x) := hgfix _ hp rfl
    have hgd : DifferentiableAt ℝ g (0,x) :=
      (hg.contDiffAt (hT.mem_nhds hp)).differentiableAt (by simp)
    have hAg : A ∘ g = C := funext (fun q => A.apply_symm_apply (C q))
    have hAd' : HasFDerivAt A M (g (0,x)) := by
      rw [hgp]
      exact hAd.hasFDerivAt
    have h3 : HasFDerivAt (A ∘ g) (M.comp (fderiv ℝ g (0,x))) (0,x) :=
      hAd'.comp (0,x) hgd.hasFDerivAt
    have h4 : M.comp (fderiv ℝ g (0,x)) = M := by
      rw [hAg] at h3
      exact (h3.unique hCd.hasFDerivAt).trans hLM
    apply ContinuousLinearMap.ext
    intro v
    apply (SmoothDiffeomorphFamilyInverse.diffeomorph_fderiv_bijective A (0,x)).1
    exact DFunLike.congr_fun h4 v
  -- the residual is tangent to the identity and is cut off on a thin collar
  obtain ⟨G,hG,hGlip,⟨WG,hWG,hFWG,hGg⟩,hGplane,hGT⟩ :=
    globalize_tangent_residual hT hFT hg hgfix hgD
  let D' : (ℝ × E) ≃ₘ[ℝ] (ℝ × E) :=
    perturbationDiffeomorph G (by norm_num : (1/2 : ℝ≥0) < 1) hGlip hG
  have hD' (p : ℝ × E) : D' p = G p := rfl
  refine ⟨D'.trans A,⟨WG ∩ (U ∩ N),hWG.inter (hU.inter hN),
    fun p hp => ⟨hFWG hp,hFU hp,hFN hp⟩,inter_subset_right,?_⟩,?_,?_⟩
  · intro p hp
    change A (D' p) = C p
    rw [hD',hGg hp.1]
    exact A.apply_symm_apply (C p)
  · intro x
    change A (D' (0,x)) = (0,x)
    rw [hD',hGplane,hAplane]
  · intro p hp
    change A (D' p) = p
    rw [hD',hGT p (fun h => hp h.1.2),hAN p hp]

end CollarGerm

variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × Ambient m

/-- Collar germ extension along the whole closed attaching face. A smooth
map near the closed unit disk of the zero hyperplane which fixes the
hyperplane there and has positive normal derivative on the closed disk
agrees, on an open neighborhood of the closed disk including its rim, with
a global smooth diffeomorphism. The diffeomorphism fixes the entire zero
hyperplane and is the identity outside the prescribed neighborhood `N`. -/
theorem extend_collar_germ_supported {U N : Set P} (hU : IsOpen U) (hN : IsOpen N)
    (hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U)
    (hFN : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ N)
    {C : P → P} (hC : ContDiffOn ℝ ∞ C U)
    (hfix : ∀ x : E, ((0:ℝ),x) ∈ U → C (0,x) = (0,x))
    (hpos : ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ C (0,x) (1,0)).1) :
    ∃ D : P ≃ₘ[ℝ] P,
      (∃ W : Set P, IsOpen W ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ W ∧ W ⊆ U ∩ N ∧
        EqOn D C W) ∧
      (∀ x : E, D (0,x) = (0,x)) ∧ ∀ p ∉ N, D p = p :=
  CollarGerm.exists_extension hU hN hFU hFN hC hfix hpos

/-- Collar germ extension along the whole closed attaching face, with no
support requirement. -/
theorem extend_collar_germ {U : Set P} (hU : IsOpen U)
    (hFU : ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ U)
    {C : P → P} (hC : ContDiffOn ℝ ∞ C U)
    (hfix : ∀ x : E, ((0:ℝ),x) ∈ U → C (0,x) = (0,x))
    (hpos : ∀ x ∈ closedBall (0:E) 1, 0 < (fderiv ℝ C (0,x) (1,0)).1) :
    ∃ D : P ≃ₘ[ℝ] P,
      (∃ W : Set P, IsOpen W ∧ ({0} : Set ℝ) ×ˢ closedBall (0:E) 1 ⊆ W ∧ W ⊆ U ∧
        EqOn D C W) ∧
      ∀ x : E, D (0,x) = (0,x) := by
  obtain ⟨D,⟨W,hW,hFW,hWU,hDC⟩,hplane,_⟩ :=
    extend_collar_germ_supported hU isOpen_univ hFU (subset_univ _) hC hfix hpos
  exact ⟨D,⟨W,hW,hFW,hWU.trans inter_subset_left,hDC⟩,hplane⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarGerm.globalize_tangent_residual,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarGerm.localize_path,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarGerm.exists_jet_path,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarGerm.exists_extension,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.extend_collar_germ_supported,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.extend_collar_germ] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
