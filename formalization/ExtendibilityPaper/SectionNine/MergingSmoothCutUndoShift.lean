import ExtendibilityPaper.SectionNine.MergingSmoothCutUndoProfile
import ExtendibilityPaper.Geometry.SmoothChartSupportedMotion
import ExtendibilityPaper.SectionNine.MergingSmoothMaxContact

/-!
# Moving a rounded cut inside the adapted collar

In an adapted cut collar the rounding of the cut at level `L` is the set
`smoothMax (c·b) (t - L) (V_j (Φ (v,0))) ≤ 0`: a fixed profile translated in
the collar parameter. This module realizes the translation by an ambient
diffeomorphism and identifies the image of the physical rounded middle.

* `exists_chart_of_injOn_immersion`: a `C∞` injective immersion of an open
  set between spaces of the same dimension is an open chart with `C∞`
  inverse.
* `shiftCutoff`: an explicit cutoff, one for `|t| ≤ b/64` and zero for
  `|t| ≥ 19b/1024`, with Lipschitz constant `16384/(3b)`.
* `exists_cut_shift`: for every `|L| ≤ b/16384` an ambient diffeomorphism
  `G`, supported in the collar chart, with `G (Φ (v,t)) = Φ (v,τ t)` on the
  closed disk, where `τ` is an increasing bijection of the line which is the
  translation by `L` for `|t| ≤ b/64` and the identity for `|t| ≥ 19b/1024`.
  It preserves the tube and fixes every tube point outside the collar.
* `shiftedMiddle`: the middle rounded at level `L`: the lowered body outside
  the collar and the nonpositive set of the physical rounding function
  `smoothMax (c·b) (U + b/16 - L) V_j` inside it.
* `exists_shifted_rounded_middle`: `G` carries the physical rounded middle
  onto `shiftedMiddle L`.
* `shiftedMiddle_above`, `shiftedMiddle_below`: above its cutting level the
  shifted middle meets the collar exactly in the flat disk
  `{V_j (Φ (v,0)) ≤ -c·b} × {L}`; below `L - c·b` it contains the whole
  product. The collar between two such levels is the room for a handle.

The rounded middle and its shifts are therefore the same smooth disk up to
ambient diffeomorphisms which are the identity away from the cut and are
translations of the collar near it. No piece with a corner is compared with
a smooth disk.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.CutUndo
open Geometry

/-- A `C∞` injective immersion of an open set between spaces of the same
dimension is an open chart with `C∞` inverse. -/
theorem exists_chart_of_injOn_immersion {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (hfin : Module.finrank ℝ X = Module.finrank ℝ Y) {f : X → Y} (hf : ContDiff ℝ ∞ f)
    {S : Set X} (hS : IsOpen S) (hinj : InjOn f S)
    (himm : ∀ p ∈ S, Injective (fderiv ℝ f p)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = S ∧ (∀ p, e p = f p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have deq : ∀ p ∈ S, ∃ D : X ≃L[ℝ] Y, HasFDerivAt f (D : X →L[ℝ] Y) p := by
    intro p hp
    refine ⟨((fderiv ℝ f p).toLinearMap.linearEquivOfInjective (himm p hp)
      hfin).toContinuousLinearEquiv,?_⟩
    exact (hf.differentiable (by simp) p).hasFDerivAt
  have hLH : IsLocalHomeomorphOn f S := by
    intro p hp
    obtain ⟨D,hD⟩ := deq p hp
    exact ⟨hf.contDiffAt.toOpenPartialHomeomorph f hD (by simp),
      hf.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by simp),rfl⟩
  have hopen : IsOpenMap (S.domRestrict f) := by
    have hlocal : IsLocalHomeomorph (S.domRestrict f) := by
      apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
      exact hLH.comp hS.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
        (fun x _ => x.property)
    exact hlocal.isOpenMap
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f S)
    hf.continuous.continuousOn hopen hS
  refine ⟨e,rfl,fun p => rfl,hf.contDiffOn,?_⟩
  intro z hz
  have hp : e.symm z ∈ S := e.map_target hz
  obtain ⟨D,hD⟩ := deq _ hp
  exact (e.contDiffAt_symm hz hD hf.contDiffAt).contDiffWithinAt

end ExtendibilityPaper.SectionNine.StandardMerging.CutUndo

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall

/-! ### The cutoff of the shift -/

/-- One for `|t| ≤ b/64`, zero for `|t| ≥ 19b/1024`. -/
def shiftCutoff (b t : ℝ) : ℝ :=
  softStep ((35*b/2048 - t)/(3*b/2048)) * softStep ((35*b/2048 + t)/(3*b/2048))

theorem contDiff_shiftCutoff (b : ℝ) : ContDiff ℝ ∞ (shiftCutoff b) :=
  (contDiff_softStep.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (contDiff_softStep.comp ((contDiff_const.add contDiff_id).div_const _))

theorem shiftCutoff_of_abs_le {b t : ℝ} (hb : 0 < b) (h : |t| ≤ b/64) : shiftCutoff b t = 1 := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  unfold shiftCutoff
  rw [softStep_of_ge ((one_le_div (by positivity)).mpr (by linarith)),
    softStep_of_ge ((one_le_div (by positivity)).mpr (by linarith)),mul_one]

theorem shiftCutoff_of_le_abs {b t : ℝ} (hb : 0 < b) (h : 19*b/1024 ≤ |t|) :
    shiftCutoff b t = 0 := by
  unfold shiftCutoff
  rcases le_abs.mp h with h1 | h1
  · rw [softStep_of_le ((div_le_iff₀ (by positivity)).mpr (by linarith)),zero_mul]
  · rw [softStep_of_le (t := (35*b/2048 + t)/(3*b/2048))
      ((div_le_iff₀ (by positivity)).mpr (by linarith)),mul_zero]

theorem abs_shiftCutoff_sub_le {b : ℝ} (hb : 0 < b) (t t' : ℝ) :
    |shiftCutoff b t - shiftCutoff b t'| ≤ 16384/(3*b) * |t - t'| := by
  have hA := abs_softStep_sub_le ((35*b/2048 - t)/(3*b/2048)) ((35*b/2048 - t')/(3*b/2048))
  have hB := abs_softStep_sub_le ((35*b/2048 + t)/(3*b/2048)) ((35*b/2048 + t')/(3*b/2048))
  have e1 : (35*b/2048 - t)/(3*b/2048) - (35*b/2048 - t')/(3*b/2048) =
      -((t - t')*(2048/(3*b))) := by
    field_simp
    ring
  have e2 : (35*b/2048 + t)/(3*b/2048) - (35*b/2048 + t')/(3*b/2048) =
      (t - t')*(2048/(3*b)) := by
    field_simp
    ring
  have hpos : (0:ℝ) < 2048/(3*b) := by positivity
  rw [e1,abs_neg,abs_mul,abs_of_pos hpos] at hA
  rw [e2,abs_mul,abs_of_pos hpos] at hB
  have a0 := softStep_nonneg ((35*b/2048 - t')/(3*b/2048))
  have a1 := softStep_le_one ((35*b/2048 - t')/(3*b/2048))
  have b0 := softStep_nonneg ((35*b/2048 + t)/(3*b/2048))
  have b1 := softStep_le_one ((35*b/2048 + t)/(3*b/2048))
  unfold shiftCutoff
  have hsplit : softStep ((35*b/2048 - t)/(3*b/2048)) * softStep ((35*b/2048 + t)/(3*b/2048)) -
      softStep ((35*b/2048 - t')/(3*b/2048)) * softStep ((35*b/2048 + t')/(3*b/2048)) =
      (softStep ((35*b/2048 - t)/(3*b/2048)) - softStep ((35*b/2048 - t')/(3*b/2048))) *
        softStep ((35*b/2048 + t)/(3*b/2048)) +
      softStep ((35*b/2048 - t')/(3*b/2048)) *
        (softStep ((35*b/2048 + t)/(3*b/2048)) - softStep ((35*b/2048 + t')/(3*b/2048))) := by
    ring
  rw [hsplit]
  have h1 : |(softStep ((35*b/2048 - t)/(3*b/2048)) - softStep ((35*b/2048 - t')/(3*b/2048))) *
      softStep ((35*b/2048 + t)/(3*b/2048))| ≤
      |softStep ((35*b/2048 - t)/(3*b/2048)) - softStep ((35*b/2048 - t')/(3*b/2048))| := by
    rw [abs_mul,abs_of_nonneg b0]
    exact mul_le_of_le_one_right (abs_nonneg _) b1
  have h2 : |softStep ((35*b/2048 - t')/(3*b/2048)) *
      (softStep ((35*b/2048 + t)/(3*b/2048)) - softStep ((35*b/2048 + t')/(3*b/2048)))| ≤
      |softStep ((35*b/2048 + t)/(3*b/2048)) - softStep ((35*b/2048 + t')/(3*b/2048))| := by
    rw [abs_mul,abs_of_nonneg a0]
    exact mul_le_of_le_one_left (abs_nonneg _) a1
  have h3 : ∀ x y : ℝ, |x + y| ≤ |x| + |y| := fun x y =>
    abs_le.mpr ⟨by linarith [neg_abs_le x,neg_abs_le y],by linarith [le_abs_self x,le_abs_self y]⟩
  have hfin : 16384/(3*b) * |t - t'| =
      4 * (|t - t'| * (2048/(3*b))) + 4 * (|t - t'| * (2048/(3*b))) := by
    ring
  rw [hfin]
  exact (h3 _ _).trans (by linarith)

/-- The displacement of the shift is a contraction with constant `1/2`. -/
theorem abs_shift_displacement_le {b L θ : ℝ} (hb : 0 < b) (hL : |L| ≤ b/16384) (hθ : |θ| ≤ 1)
    (t t' : ℝ) : |L*θ*shiftCutoff b t - L*θ*shiftCutoff b t'| ≤ 1/2 * |t - t'| := by
  have hζ := abs_shiftCutoff_sub_le hb t t'
  have e : L*θ*shiftCutoff b t - L*θ*shiftCutoff b t' =
      L*θ*(shiftCutoff b t - shiftCutoff b t') := by ring
  rw [e,abs_mul,abs_mul]
  have h1 : |L| * |θ| ≤ b/16384 := (mul_le_of_le_one_right (abs_nonneg L) hθ).trans hL
  have h2 : |L| * |θ| * |shiftCutoff b t - shiftCutoff b t'| ≤
      b/16384 * (16384/(3*b) * |t - t'|) :=
    mul_le_mul h1 hζ (abs_nonneg _) (by positivity)
  have h3 : b/16384 * (16384/(3*b) * |t - t'|) = 1/3 * |t - t'| := by
    field_simp
  rw [h3] at h2
  nlinarith [abs_nonneg (t - t')]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube

variable {b c : ℝ} (H : TubeData F i ν s b c)
local notation "T" => roundedTubeBody F i ν hs tube b c

/-- The middle of the tube rounded at collar level `L`: the lowered body
outside the collar, and inside it the nonpositive set of the physical
rounding function of the cut at level `L`. -/
def shiftedMiddle (χ : Ambient d → ℝ) (j : Bool) (R : ℝ)
    (Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d) (b c L : ℝ) : Set (Ambient d) :=
  (loweredBody F i ν hs tube b c χ (b/16) \
      Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Ioo (-(b/48)) (b/48))) ∪
    Φ '' {p | p ∈ closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ Ioo (-(b/48)) (b/48) ∧
      smoothMax (c*b) (p.2 - L)
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ p)) ≤ 0}

section Collar
variable {j : Bool} {R : ℝ} {Φ : normalHyperplane (capAxis i j) × ℝ → Ambient d}
  (C : CutCollar F i ν hs tube j b c (b/48) R Φ)
include C

/-- Inside the collar the shifted middle is given by its rounding function. -/
theorem mem_shiftedMiddle_collar (χ : Ambient d → ℝ) (L : ℝ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) :
    Φ (v,t) ∈ shiftedMiddle F i ν hs tube χ j R Φ b c L ↔
      smoothMax (c*b) (t - L)
        (seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,t))) ≤ 0 := by
  constructor
  · rintro (⟨-,hout⟩ | ⟨⟨v',t'⟩,⟨⟨hv',ht'⟩,hprof⟩,heq⟩)
    · exact absurd ⟨(v,t),⟨hv,ht⟩,rfl⟩ hout
    · have hpair := C.injOn (show (v',t') ∈ (univ : Set (normalHyperplane (capAxis i j))) ×ˢ
        Ioo (-(b/48)) (b/48) from ⟨trivial,ht'⟩) (show (v,t) ∈
        (univ : Set (normalHyperplane (capAxis i j))) ×ˢ Ioo (-(b/48)) (b/48)
          from ⟨trivial,ht⟩) heq
      have h1 : v' = v := congrArg Prod.fst hpair
      have h2 : t' = t := congrArg Prod.snd hpair
      subst h1 h2
      exact hprof
  · intro hprof
    exact Or.inr ⟨(v,t),⟨⟨hv,ht⟩,hprof⟩,rfl⟩

include H in
/-- **The cut shift.** An ambient diffeomorphism supported in the collar
chart which translates the collar parameter by `L` near the cut. -/
theorem exists_cut_shift (hR : 0 < R) (hΦ : ContDiff ℝ ∞ Φ) {L : ℝ} (hL : |L| ≤ b/16384) :
    ∃ G : Ambient d ≃ₘ[ℝ] Ambient d, ∃ τ : ℝ → ℝ, StrictMono τ ∧ Surjective τ ∧
      (∀ t, |t| ≤ b/64 → τ t = t + L) ∧ (∀ t, 19*b/1024 ≤ |t| → τ t = t) ∧
      (∀ t ∈ Ioo (-(b/48)) (b/48), τ t ∈ Ioo (-(b/48)) (b/48)) ∧
      (∀ t, τ t ∈ Ioo (-(b/48)) (b/48) → t ∈ Ioo (-(b/48)) (b/48)) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t ∈ Ioo (-(b/48)) (b/48),
        G (Φ (v,t)) = Φ (v,τ t)) ∧
      (∀ y ∈ T, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
        Ioo (-(b/48)) (b/48)) → G y = y) ∧
      G '' T = T := by
  classical
  have hb := H.hb
  have hbs := H.hbs
  have hfin : Module.finrank ℝ (normalHyperplane (capAxis i j) × ℝ) =
      Module.finrank ℝ (Ambient d) :=
    (normalFrame (capAxis i j) (capAxis_norm i j)).toLinearEquiv.finrank_eq
  obtain ⟨e,hes,hef,hesm,heism⟩ := CutUndo.exists_chart_of_injOn_immersion hfin hΦ
    (isOpen_univ.prod isOpen_Ioo) C.injOn (fun p hp => C.immersion p.1 p.2 hp.2)
  have himg := C.image_eq F i ν hs tube H (by linarith : b/48 ≤ b/32)
  -- a neighborhood of the disk whose collar is over the open cap
  have hO' : IsOpen (Φ ⁻¹' cutSlabRegion F i ν hs tube j b (b/48)) :=
    (isOpen_cutSlabRegion_of_le F i ν hs tube H j (by linarith : b/48 ≤ b/32)).preimage
      hΦ.continuous
  have hsub : closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Icc (-(19*b/1024)) (19*b/1024) ⊆ Φ ⁻¹' cutSlabRegion F i ν hs tube j b (b/48) := by
    rintro ⟨v,t⟩ ⟨hv,ht⟩
    have hmem : Φ (v,t) ∈ T ∩ cutSlabRegion F i ν hs tube j b (b/48) := by
      rw [← himg]
      exact ⟨(v,t),⟨hv,by linarith [ht.1],by linarith [ht.2]⟩,rfl⟩
    exact hmem.2
  obtain ⟨u,v',hu,-,hKu,hIv,huv⟩ := generalized_tube_lemma
    (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) R) isCompact_Icc hO' hsub
  obtain ⟨ρ,hρ,hρsub⟩ := (isCompact_closedBall (0 : normalHyperplane (capAxis i j)) R
    ).exists_cthickening_subset_open hu hKu
  have hK' : IsCompact (cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R)) :=
    (isCompact_closedBall _ _).cthickening
  have hKint : closedBall (0 : normalHyperplane (capAxis i j)) R ⊆
      interior (cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R)) :=
    (self_subset_thickening hρ _).trans
      (interior_maximal (thickening_subset_cthickening _ _) isOpen_thickening)
  obtain ⟨ξ,hξone,hξout,hξrange⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,normalHyperplane (capAxis i j)) (n := ⊤) isClosed_closedBall hKint
  have hξs : ContDiff ℝ ∞ (fun z => ξ z) := ξ.contMDiff.contDiff
  have hξ1 : ∀ z ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ξ z = 1 :=
    fun z hz => hξone.self_of_nhdsSet z hz
  have hξabs : ∀ z, |ξ z| ≤ 1 := fun z => by
    rw [abs_of_nonneg (hξrange z).1]
    exact (hξrange z).2
  -- the family of line diffeomorphisms
  let c' : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hc' : c' < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (1:ℝ)/2 < 1
    norm_num
  have hdevLip : ∀ w : normalHyperplane (capAxis i j),
      LipschitzWith c' (fun t : ℝ => (t + L * ξ w * shiftCutoff b t) - t) := by
    intro w
    apply LipschitzWith.of_dist_le_mul
    intro t t'
    rw [Real.dist_eq,Real.dist_eq]
    have e : (t + L * ξ w * shiftCutoff b t - t) - (t' + L * ξ w * shiftCutoff b t' - t') =
        L * ξ w * shiftCutoff b t - L * ξ w * shiftCutoff b t' := by ring
    rw [e]
    exact abs_shift_displacement_le hb hL (hξabs w) t t'
  have hsliceS : ∀ w : normalHyperplane (capAxis i j),
      ContDiff ℝ ∞ (fun t : ℝ => t + L * ξ w * shiftCutoff b t) := fun w =>
    contDiff_id.add (contDiff_const.mul (contDiff_shiftCutoff b))
  let Hf : normalHyperplane (capAxis i j) → ℝ ≃ₘ[ℝ] ℝ := fun w =>
    perturbationDiffeomorph (fun t : ℝ => t + L * ξ w * shiftCutoff b t) hc' (hdevLip w)
      (hsliceS w)
  have hHf : ContDiff ℝ ∞ (fun p : normalHyperplane (capAxis i j) × ℝ => Hf p.1 p.2) := by
    change ContDiff ℝ ∞ (fun p : normalHyperplane (capAxis i j) × ℝ =>
      p.2 + L * ξ p.1 * shiftCutoff b p.2)
    exact contDiff_snd.add ((contDiff_const.mul (hξs.comp contDiff_fst)).mul
      ((contDiff_shiftCutoff b).comp contDiff_snd))
  let hsh := SmoothDiffeomorphFamilyInverse.totalDiffeomorph Hf hHf
  have hshapp : ∀ p : normalHyperplane (capAxis i j) × ℝ,
      hsh p = (p.1,p.2 + L * ξ p.1 * shiftCutoff b p.2) := fun p => rfl
  have hK₀ : IsCompact (cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R) ×ˢ
      Icc (-(19*b/1024)) (19*b/1024)) := hK'.prod isCompact_Icc
  have hK₀U : cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R) ×ˢ
      Icc (-(19*b/1024)) (19*b/1024) ⊆ e.source := by
    rw [hes]
    rintro ⟨w,t⟩ ⟨-,ht⟩
    exact ⟨trivial,by linarith [ht.1],by linarith [ht.2]⟩
  have hfix : ∀ p, p ∉ cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R) ×ˢ
      Icc (-(19*b/1024)) (19*b/1024) → hsh p = p := by
    intro p hp
    have hsecond : p.2 + L * ξ p.1 * shiftCutoff b p.2 = p.2 := by
      by_cases h1 : p.1 ∈ cthickening ρ (closedBall (0 : normalHyperplane (capAxis i j)) R)
      · have h2 : 19*b/1024 ≤ |p.2| := by
          by_contra hlt
          rw [not_le,abs_lt] at hlt
          exact hp ⟨h1,hlt.1.le,hlt.2.le⟩
        rw [shiftCutoff_of_le_abs hb h2,mul_zero,add_zero]
      · rw [hξout p.1 h1,mul_zero,zero_mul,add_zero]
    rw [hshapp,hsecond]
  let G := SmoothChartSupportedMotion.ambientDiffeomorph e hsh hK₀ hK₀U hfix hesm heism
  -- the common line map over the disk
  let τ : ℝ → ℝ := fun t => t + L * shiftCutoff b t
  have hτdev : ∀ t t', |L * shiftCutoff b t - L * shiftCutoff b t'| ≤ 1/2 * |t - t'| := by
    intro t t'
    have := abs_shift_displacement_le hb hL (θ := 1) (by rw [abs_one]) t t'
    simpa only [mul_one] using this
  have hτmono : StrictMono τ := by
    intro t t' htt
    have h := (abs_le.mp (hτdev t' t)).1
    rw [abs_of_pos (sub_pos.mpr htt)] at h
    change t + L * shiftCutoff b t < t' + L * shiftCutoff b t'
    linarith
  have hτsurj : Surjective τ := by
    intro y
    obtain ⟨t,ht⟩ := (Hf 0).surjective y
    refine ⟨t,?_⟩
    have ht' : t + L * ξ 0 * shiftCutoff b t = y := ht
    rw [hξ1 0 (mem_closedBall_self hR.le),mul_one] at ht'
    exact ht'
  have hτ1 : ∀ t, |t| ≤ b/64 → τ t = t + L := by
    intro t ht
    change t + L * shiftCutoff b t = t + L
    rw [shiftCutoff_of_abs_le hb ht,mul_one]
  have hτ0 : ∀ t, 19*b/1024 ≤ |t| → τ t = t := by
    intro t ht
    change t + L * shiftCutoff b t = t
    rw [shiftCutoff_of_le_abs hb ht,mul_zero,add_zero]
  have hm0 : (0:ℝ) < 19*b/1024 := by positivity
  have hτm : τ (19*b/1024) = 19*b/1024 := hτ0 _ (by rw [abs_of_pos hm0])
  have hτm' : τ (-(19*b/1024)) = -(19*b/1024) :=
    hτ0 _ (by rw [abs_neg,abs_of_pos hm0])
  have hτslab : ∀ t ∈ Ioo (-(b/48)) (b/48), τ t ∈ Ioo (-(b/48)) (b/48) := by
    intro t ht
    by_cases h : 19*b/1024 ≤ |t|
    · rw [hτ0 t h]
      exact ht
    · rw [not_le,abs_lt] at h
      have h1 := hτmono h.1
      have h2 := hτmono h.2
      rw [hτm'] at h1
      rw [hτm] at h2
      exact ⟨by linarith,by linarith⟩
  have hτslab' : ∀ t, τ t ∈ Ioo (-(b/48)) (b/48) → t ∈ Ioo (-(b/48)) (b/48) := by
    intro t ht
    by_cases h : 19*b/1024 ≤ |t|
    · rwa [hτ0 t h] at ht
    · rw [not_le,abs_lt] at h
      exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hGapp : ∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R,
      ∀ t ∈ Ioo (-(b/48)) (b/48), G (Φ (v,t)) = Φ (v,τ t) := by
    intro v hv t ht
    have hsrc : (v,t) ∈ e.source := by
      rw [hes]
      exact ⟨trivial,ht⟩
    have h := SmoothChartSupportedMotion.ambientDiffeomorph_apply e hsh hK₀ hK₀U hfix hesm heism
      hsrc
    rw [hef,hef,hshapp] at h
    change G (Φ (v,t)) = Φ (v,t + L * ξ v * shiftCutoff b t) at h
    rw [hξ1 v hv,mul_one] at h
    exact h
  have hfixT : ∀ y ∈ T, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
      Ioo (-(b/48)) (b/48)) → G y = y := by
    intro y hy hout
    apply SmoothChartSupportedMotion.ambientDiffeomorph_fixed
    rintro ⟨p,hp,hpe⟩
    rw [hef] at hpe
    have hslab : Φ p ∈ cutSlabRegion F i ν hs tube j b (b/48) :=
      huv (show (p.1,p.2) ∈ u ×ˢ v' from ⟨hρsub hp.1,hIv hp.2⟩)
    apply hout
    rw [himg]
    exact ⟨hy,hpe ▸ hslab⟩
  have hfwd : ∀ y ∈ T, G y ∈ T := by
    intro y hy
    by_cases hcol : y ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
        Ioo (-(b/48)) (b/48))
    · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := hcol
      rw [hGapp v hv t ht]
      have hmem : Φ (v,τ t) ∈ T ∩ cutSlabRegion F i ν hs tube j b (b/48) := by
        rw [← himg]
        exact ⟨(v,τ t),⟨hv,hτslab t ht⟩,rfl⟩
      exact hmem.1
    · rw [hfixT y hy hcol]
      exact hy
  have hbwd : ∀ y ∈ T, G.symm y ∈ T := by
    intro y hy
    by_cases hcol : y ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
        Ioo (-(b/48)) (b/48))
    · obtain ⟨⟨v,s'⟩,⟨hv,hs'⟩,rfl⟩ := hcol
      obtain ⟨t,rfl⟩ := hτsurj s'
      have ht := hτslab' t hs'
      rw [← hGapp v hv t ht,G.symm_apply_apply]
      have hmem : Φ (v,t) ∈ T ∩ cutSlabRegion F i ν hs tube j b (b/48) := by
        rw [← himg]
        exact ⟨(v,t),⟨hv,ht⟩,rfl⟩
      exact hmem.1
    · have hfixed := hfixT y hy hcol
      have e2 : G.symm y = y := by
        calc G.symm y = G.symm (G y) := by rw [hfixed]
          _ = y := G.symm_apply_apply y
      rw [e2]
      exact hy
  refine ⟨G,τ,hτmono,hτsurj,hτ1,hτ0,hτslab,hτslab',hGapp,hfixT,?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hfwd z hz
  · intro hy
    exact ⟨G.symm y,hbwd y hy,G.apply_symm_apply y⟩

include H in
/-- **The shifted rounded middle.** For an adapted collar the cut shift
carries the physical rounded middle onto the middle rounded at level `L`. -/
theorem exists_shifted_rounded_middle (hc : c ≤ 1/128) {χ : Ambient d → ℝ}
    (bound : ∀ y,χ y ∈ Icc 0 1) (sel : SelectsCutCaps F i ν hs tube b χ) (hR : 0 < R)
    (hΦ : ContDiff ℝ ∞ Φ) (A : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ) {L : ℝ}
    (hL : |L| ≤ b/16384) :
    ∃ G : Ambient d ≃ₘ[ℝ] Ambient d, G '' T = T ∧
      (∀ y ∈ T, y ∉ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
        Ioo (-(b/48)) (b/48)) → G y = y) ∧
      (∀ v ∈ closedBall (0 : normalHyperplane (capAxis i j)) R, ∀ t, |t| ≤ b/64 →
        G (Φ (v,t)) = Φ (v,t + L)) ∧
      G '' loweredBody F i ν hs tube b c χ (b/16) =
        shiftedMiddle F i ν hs tube χ j R Φ b c L := by
  have hb := H.hb
  have pos := mul_pos H.hc0 hb
  have hcb : c*b ≤ b/128 := by linarith [mul_le_mul_of_nonneg_right hc hb.le]
  have hL96 : |L| ≤ b/96 := hL.trans (by linarith)
  obtain ⟨Llo,Lhi⟩ := abs_le.mp hL
  obtain ⟨G,τ,hτmono,hτsurj,hτ1,hτ0,hτslab,hτslab',hGapp,hfixT,hGT⟩ :=
    exists_cut_shift F i ν hs tube H C hR hΦ hL
  have hDT : loweredBody F i ν hs tube b c χ (b/16) ⊆ T := fun y hy =>
    (lowered_subset_middle F i ν hs tube H bound sel hy).1
  refine ⟨G,hGT,hfixT,?_,?_⟩
  · intro v hv t ht
    have htI : t ∈ Ioo (-(b/48)) (b/48) := by
      obtain ⟨lo,hi⟩ := abs_le.mp ht
      exact ⟨by linarith,by linarith⟩
    rw [hGapp v hv t htI,hτ1 t ht]
  · ext z
    constructor
    · rintro ⟨y,hyD,rfl⟩
      by_cases hcol : y ∈ Φ '' (closedBall (0 : normalHyperplane (capAxis i j)) R ×ˢ
          Ioo (-(b/48)) (b/48))
      · obtain ⟨⟨v,t⟩,⟨hv,ht⟩,rfl⟩ := hcol
        rw [hGapp v hv t ht,mem_shiftedMiddle_collar F i ν hs tube C χ L hv (hτslab t ht),
          rounded_profile_eq F i ν hs tube H A hc hv (hτslab t ht) hL96]
        have hprof := (lowered_iff_profile F i ν hs tube H A hc bound sel C hv ht).mp hyD
        obtain ⟨ht0,hw0⟩ := CutReassembly.quadrant_of_rounded pos hprof
        by_cases hin : -(b/64) ≤ t
        · rw [hτ1 t (abs_le.mpr ⟨hin,by linarith⟩),add_sub_cancel_right]
          exact hprof
        · rw [not_le] at hin
          have hlt := hτmono hin
          rw [hτ1 (-(b/64)) (by rw [abs_neg,abs_of_pos (by positivity)])] at hlt
          exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) hw0
            (Or.inl (by linarith))
      · rw [hfixT y (hDT hyD) hcol]
        exact Or.inl ⟨hyD,hcol⟩
    · rintro (⟨hzD,hzcol⟩ | ⟨⟨v,s'⟩,⟨⟨hv,hs'⟩,hprof⟩,rfl⟩)
      · exact ⟨z,hzD,hfixT z (hDT hzD) hzcol⟩
      · obtain ⟨t,rfl⟩ := hτsurj s'
        have ht := hτslab' t hs'
        refine ⟨Φ (v,t),?_,hGapp v hv t ht⟩
        rw [lowered_iff_profile F i ν hs tube H A hc bound sel C hv ht]
        rw [rounded_profile_eq F i ν hs tube H A hc hv hs' hL96] at hprof
        obtain ⟨hu0,hw0⟩ := CutReassembly.quadrant_of_rounded pos hprof
        by_cases hin : |t| ≤ b/64
        · rw [hτ1 t hin,add_sub_cancel_right] at hprof
          exact hprof
        · rw [not_le] at hin
          rcases lt_abs.mp hin with h1 | h1
          · have hlt := hτmono h1
            rw [hτ1 (b/64) (by rw [abs_of_pos (by positivity)])] at hlt
            linarith
          · exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith) hw0
              (Or.inl (by linarith))

include H in
/-- Above its cutting level the shifted middle meets the adapted collar
exactly in the flat disk of the cut. -/
theorem shiftedMiddle_above (hc : c ≤ 1/128) (χ : Ambient d → ℝ)
    (A : WallConstant F i ν hs tube j b (b/48) (b/24) R Φ) {L : ℝ} (hL : |L| ≤ b/96)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) (hLt : L ≤ t) :
    Φ (v,t) ∈ shiftedMiddle F i ν hs tube χ j R Φ b c L ↔
      t = L ∧ seamWall F outN outTube (F.boundaryMap '' rim i j) b (Φ (v,0)) ≤ -(c*b) := by
  have pos := mul_pos H.hc0 H.hb
  rw [mem_shiftedMiddle_collar F i ν hs tube C χ L hv ht,
    rounded_profile_eq F i ν hs tube H A hc hv ht hL]
  constructor
  · intro h
    have hu := (CutReassembly.quadrant_of_rounded pos h).1
    have htL : t = L := by linarith
    rw [htL,sub_self] at h
    exact ⟨htL,(smoothMax_zero_left_nonpos_iff pos).mp h⟩
  · rintro ⟨rfl,hw⟩
    rw [sub_self]
    exact (smoothMax_zero_left_nonpos_iff pos).mpr hw

include H in
/-- Below its rounding strip the shifted middle contains the whole product
collar. -/
theorem shiftedMiddle_below (χ : Ambient d → ℝ) (L : ℝ)
    {v : normalHyperplane (capAxis i j)} (hv : v ∈ closedBall 0 R) {t : ℝ}
    (ht : t ∈ Ioo (-(b/48)) (b/48)) (hLt : t ≤ L - c*b) :
    Φ (v,t) ∈ shiftedMiddle F i ν hs tube χ j R Φ b c L := by
  have pos := mul_pos H.hc0 H.hb
  rw [mem_shiftedMiddle_collar F i ν hs tube C χ L hv ht]
  exact CutReassembly.smoothMax_nonpos_of_deep pos (by linarith)
    (C.wall_nonpos F i ν hs tube H.hc0 H.hb hv ht) (Or.inl (by linarith))

end Collar

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.CutUndo.exists_chart_of_injOn_immersion,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_cut_shift,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_shifted_rounded_middle,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shiftedMiddle_above,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.shiftedMiddle_below] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_shifted_rounded_middle
