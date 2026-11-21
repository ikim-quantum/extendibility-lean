import ExtendibilityPaper.SectionNine.ReverseEquatorialSmoothPieces
import ExtendibilityPaper.SectionNine.ReverseEquatorialCutPhysical

/-! # The smooth equatorial cut of the replacement disk at the physical scale

The smooth cut is recorded together with its chart, the smooth disk in the
core, and the two smooth functions cutting out the capped pieces. The data
are constructed for the smooth disk embedding of the rounded lens, and are
carried through the similarity that restores the physical scale. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped ContDiff NNReal Manifold
namespace ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.SmoothedRoundedLens
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut

/-- A smooth cross-section of a smooth disk through its marked equator.
The cut is the image of the closed unit disk under an injective immersion
of the whole base space. Its part at boundary distance at least any collar
width up to the ribbon width is the image of the closed disk under the
chart composed with a smooth injective immersion of a neighbourhood of the
disk into itself. The body is the sublevel of a smooth function, regular
on the boundary sphere, the capped pieces are the two sides of a smooth
submersion inside the body, and the two differentials are independent
where both functions vanish. -/
structure SmoothEquatorialCut {d : ℕ} (F : SmoothDiskEmbedding (d+1)) (width clearance : ℝ)
    extends EquatorialCut F width clearance where
  chart : Ambient d → Ambient (d+1)
  chart_smooth : ContDiff ℝ ∞ chart
  chart_injective : Injective chart
  chart_immersion : ∀ x, Injective (fderiv ℝ chart x)
  chart_image : chart '' closedBall 0 1 = cut
  core_disk : ∀ a, 0 < a → a ≤ width → ∃ (O : Set (Ambient d)) (K : Ambient d → Ambient d),
    IsOpen O ∧ closedBall 0 1 ⊆ O ∧ ContDiffOn ℝ ∞ K O ∧ InjOn K O ∧
      (∀ x ∈ O, Injective (fderiv ℝ K x)) ∧ K '' closedBall 0 1 ⊆ closedBall 0 1 ∧
      (fun x => chart (K x)) '' closedBall 0 1 =
        {x | x ∈ cut ∧ a ≤ infDist x (range F.boundaryMap)}
  body : Ambient (d+1) → ℝ
  wall : Ambient (d+1) → ℝ
  body_smooth : ContDiff ℝ ∞ body
  wall_smooth : ContDiff ℝ ∞ wall
  image_eq : F.image = {x | body x ≤ 0}
  boundary_eq : range F.boundaryMap = {x | body x = 0}
  upper_eq : upper = {x | body x ≤ 0 ∧ 0 ≤ wall x}
  lower_eq : lower = {x | body x ≤ 0 ∧ wall x ≤ 0}
  body_regular : ∀ x, body x = 0 → ∃ u, fderiv ℝ body x u ≠ 0
  wall_regular : ∀ x, ∃ v, fderiv ℝ wall x v ≠ 0
  corner : ∀ x, body x = 0 → wall x = 0 → ∃ u v, fderiv ℝ body x u ≠ 0 ∧
    fderiv ℝ wall x u = 0 ∧ fderiv ℝ wall x v ≠ 0 ∧ fderiv ℝ body x v = 0

section Transport
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The differential of a function read through an invertible change of
coordinates. -/
theorem fderiv_pushforward {g : F → ℝ} {T : F → F'} {Tinv : F' → F} {T' : F →L[ℝ] F'} {x : F}
    (hg : DifferentiableAt ℝ g x) (hT : HasFDerivAt T T' x)
    (hTinv : DifferentiableAt ℝ Tinv (T x)) (hinv : ∀ y, Tinv (T y) = y) (u : F) :
    fderiv ℝ (fun y => g (Tinv y)) (T x) (T' u) = fderiv ℝ g x u := by
  have hg' : DifferentiableAt ℝ g (Tinv (T x)) := by rw [hinv]; exact hg
  have h1 : HasFDerivAt (fun y => g (Tinv y)) (fderiv ℝ (fun y => g (Tinv y)) (T x)) (T x) :=
    (hg'.comp (T x) hTinv).hasFDerivAt
  have h2 : HasFDerivAt (fun y => g (Tinv (T y)))
      ((fderiv ℝ (fun y => g (Tinv y)) (T x)).comp T') x := h1.comp x hT
  have h3 : (fun y => g (Tinv (T y))) = g := funext fun y => by rw [hinv]
  rw [h3] at h2
  have he := congrArg (fun L : F →L[ℝ] ℝ => L u) (h2.unique hg.hasFDerivAt)
  exact he

theorem image_diff_thickening {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {A : X → Y} (hA : Isometry A) (C L : Set X) (hL : L.Nonempty) (a : ℝ) :
    A '' (C \ thickening a L) = {x | x ∈ A '' C ∧ a ≤ infDist x (A '' L)} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hp, hnot⟩, rfl⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rw [infDist_image hA]
    exact not_lt.mp fun h => hnot ((mem_thickening_iff_infDist_lt hL).mpr h)
  · rintro ⟨⟨p, hp, rfl⟩, ha⟩
    rw [infDist_image hA] at ha
    exact ⟨p, ⟨hp, fun h => not_lt.mpr ha ((mem_thickening_iff_infDist_lt hL).mp h)⟩, rfl⟩

end Transport

section Lens
variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)
variable {w : ℝ}

local notation "S" => baseRim d ρ f
local notation "Φ" => smoothedRoundedLensFunction d ρ hρ f g hf hg η b
local notation "F" => SmoothedRoundedLens.diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "A" => ambientEquiv d
local notation "m" => smoothCutHeight d ρ hρ f g hf hg w

theorem hasFDerivAt_ambientEquiv (p : WithLp 2 (Ambient d × ℝ)) :
    HasFDerivAt (A) ((A).toContinuousLinearEquiv : WithLp 2 (Ambient d × ℝ) →L[ℝ] Ambient (d+1)) p :=
  (A).toContinuousLinearEquiv.hasFDerivAt

theorem differentiable_ambientEquiv_symm : Differentiable ℝ (A).symm :=
  (A).symm.toContinuousLinearEquiv.differentiable

theorem injective_fderiv_ambientEquiv (p : WithLp 2 (Ambient d × ℝ)) :
    Injective (fderiv ℝ (A) p) := by
  rw [(hasFDerivAt_ambientEquiv d p).fderiv]
  exact (A).injective

/-- The smooth equatorial cut of the smooth disk embedding of the rounded
lens, with all of its properties. -/
def smoothLensEquatorialCut (hρ₁ : ρ ≤ 1) (hw : 0 < w) (hwR : w < baseReach d ρ)
    (hwb : 2*w + 2*η ≤ b) (hS : (S).Nonempty) :
    SmoothEquatorialCut (F) (w/2) ((b - 2*η - w)/2) where
  toEquatorialCut := genericEquatorialCut d ρ hρ f g hf hg hfg horder η b hη hηsmall hb
    (isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR) hw hwR hwb hS
  chart := fun x => A (cutChart d ρ hρ f g hf hg w x)
  chart_smooth := (A).toContinuousLinearEquiv.contDiff.comp
    (contDiff_cutChart d ρ hρ f g hf hg hρ₁ hw hwR)
  chart_injective := fun _ _ h => injective_cutChart d ρ hρ f g hf hg ((A).injective h)
  chart_immersion := fun x => injective_fderiv_comp (g := A) (h := cutChart d ρ hρ f g hf hg w)
    (hasFDerivAt_ambientEquiv d _).differentiableAt
    ((contDiff_cutChart d ρ hρ f g hf hg hρ₁ hw hwR).differentiable (by simp) x)
    (injective_fderiv_ambientEquiv d _)
    (injective_fderiv_cutChart d ρ hρ f g hf hg hρ₁ hw hwR x)
  chart_image := by
    change (fun x => A (cutChart d ρ hρ f g hf hg w x)) '' closedBall 0 1 = A '' gcut d ρ f m
    rw [← cutChart_image d ρ hρ f g hf hg, image_image]
  core_disk := by
    intro a ha haw
    have hm := isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR
    obtain ⟨O, K, hO, hsub, hK, hKinj, hKimm, hKball, -, hKimage⟩ :=
      exists_core_compression d ρ hρ f g hf hg hfg horder hρ₁ hw hwR hη hwb ha haw hS
    refine ⟨O, K, hO, hsub, hK, hKinj, hKimm, hKball, ?_⟩
    obtain ⟨y, hy⟩ := hS
    have hlevel : ({p | Φ p = 0} : Set (WithLp 2 (Ambient d × ℝ))).Nonempty :=
      ⟨_, (graph_boundary d ρ hρ f g hf hg hm hη hw (by linarith) y).mpr hy⟩
    change (fun x => A (cutChart d ρ hρ f g hf hg w (K x))) '' closedBall 0 1 =
      {x | x ∈ A '' gcut d ρ f m ∧ a ≤ infDist x (range (F).boundaryMap)}
    rw [diskEmbedding_boundary_eq, ← image_diff_thickening (A).isometry _ _ hlevel, ← hKimage,
      image_image]
  body := euclideanFunction d ρ hρ f g hf hg η b
  wall := fun x => wall m ((A).symm x)
  body_smooth := euclideanFunction_contDiff d ρ hρ f g hf hg η b
  wall_smooth := (contDiff_wall (contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR)).comp
    (A).symm.toContinuousLinearEquiv.contDiff
  image_eq := SmoothedRoundedLens.diskEmbedding_image d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
  boundary_eq :=
    SmoothedRoundedLens.diskEmbedding_boundary_range d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
  upper_eq := by
    change A '' gupper d ρ hρ f g hf hg η b m = _
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h := (mem_gupper_iff d ρ hρ f g hf hg p).mp hp
      change euclideanFunction d ρ hρ f g hf hg η b (A p) ≤ 0 ∧ 0 ≤ wall m ((A).symm (A p))
      rw [euclideanFunction_ambientEquiv, (A).symm_apply_apply]
      exact h
    · rintro ⟨h1, h2⟩
      refine ⟨(A).symm x, (mem_gupper_iff d ρ hρ f g hf hg _).mpr ⟨h1, h2⟩, (A).apply_symm_apply x⟩
  lower_eq := by
    change A '' glower d ρ hρ f g hf hg η b m = _
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h := (mem_glower_iff d ρ hρ f g hf hg p).mp hp
      change euclideanFunction d ρ hρ f g hf hg η b (A p) ≤ 0 ∧ wall m ((A).symm (A p)) ≤ 0
      rw [euclideanFunction_ambientEquiv, (A).symm_apply_apply]
      exact h
    · rintro ⟨h1, h2⟩
      refine ⟨(A).symm x, (mem_glower_iff d ρ hρ f g hf hg _).mpr ⟨h1, h2⟩, (A).apply_symm_apply x⟩
  body_regular := by
    intro x hx
    obtain ⟨u, hu⟩ := body_regular d ρ hρ f g hf hg hfg horder hη hηsmall hb
      (p := (A).symm x) hx
    refine ⟨A u, ?_⟩
    have h := fderiv_pushforward (g := Φ) (T := A) (Tinv := (A).symm)
      ((smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).differentiable (by simp) _)
      (hasFDerivAt_ambientEquiv d ((A).symm x)) (differentiable_ambientEquiv_symm d _)
      (A).symm_apply_apply u
    rw [(A).apply_symm_apply] at h
    change fderiv ℝ (fun y => Φ ((A).symm y)) x (A u) ≠ 0
    change fderiv ℝ (fun y => Φ ((A).symm y)) x (A u) = _ at h
    rw [h]
    exact hu
  wall_regular := by
    intro x
    have hmd := contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR
    refine ⟨A (WithLp.toLp 2 ((0:Ambient d), (1:ℝ))), ?_⟩
    have h := fderiv_pushforward (g := wall m) (T := A) (Tinv := (A).symm)
      ((contDiff_wall hmd).differentiable (by simp) _)
      (hasFDerivAt_ambientEquiv d ((A).symm x)) (differentiable_ambientEquiv_symm d _)
      (A).symm_apply_apply (WithLp.toLp 2 ((0:Ambient d), (1:ℝ)))
    rw [(A).apply_symm_apply] at h
    change fderiv ℝ (fun y => wall m ((A).symm y)) x (A (WithLp.toLp 2 ((0:Ambient d), (1:ℝ)))) = _
      at h
    rw [h, fderiv_wall_vertical hmd]
    exact one_ne_zero
  corner := by
    intro x hx hwx
    have hm := isCutHeight_smooth d ρ hρ f g hf hg hfg horder hρ₁ hw hwR
    have hmd := contDiff_smoothCutHeight d ρ hρ f g hf hg hρ₁ hw hwR
    obtain ⟨u, v, h1, h2, h3, h4⟩ := corner_independent d ρ hρ f g hf hg hm hη hw hwb hmd
      (p := (A).symm x) hx hwx
    have hΦ := fun u' => fderiv_pushforward (g := Φ) (T := A) (Tinv := (A).symm)
      ((smoothedRoundedLensFunction_contDiff d ρ hρ f g hf hg η b).differentiable (by simp) _)
      (hasFDerivAt_ambientEquiv d ((A).symm x)) (differentiable_ambientEquiv_symm d _)
      (A).symm_apply_apply u'
    have hW := fun u' => fderiv_pushforward (g := wall m) (T := A) (Tinv := (A).symm)
      ((contDiff_wall hmd).differentiable (by simp) _)
      (hasFDerivAt_ambientEquiv d ((A).symm x)) (differentiable_ambientEquiv_symm d _)
      (A).symm_apply_apply u'
    rw [(A).apply_symm_apply] at hΦ hW
    refine ⟨A u, A v, ?_, ?_, ?_, ?_⟩
    · exact fun h0 => h1 ((hΦ u).symm.trans h0)
    · exact (hW u).trans h2
    · exact fun h0 => h3 ((hW v).symm.trans h0)
    · exact (hΦ v).trans h4

end Lens

section SimilarityLemmas
variable {n : ℕ}

theorem hasFDerivAt_similarity (c : Ambient n) (s : ℝ) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n)
    (x : Ambient n) :
    HasFDerivAt (fun y : Ambient n => c + s • L y)
      (s • (L.toContinuousLinearEquiv : Ambient n →L[ℝ] Ambient n)) x :=
  ((L.toContinuousLinearEquiv.hasFDerivAt (x := x)).const_smul s).const_add c

theorem contDiff_similarity (c : Ambient n) (s : ℝ) (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) :
    ContDiff ℝ ∞ (fun y : Ambient n => c + s • L y) :=
  contDiff_const.add (L.toContinuousLinearEquiv.contDiff.const_smul s)

theorem injective_fderiv_similarity (c : Ambient n) {s : ℝ} (hs : 0 < s)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (x : Ambient n) :
    Injective (fderiv ℝ (fun y : Ambient n => c + s • L y) x) := by
  rw [(hasFDerivAt_similarity c s L x).fderiv]
  intro u v h
  have h' : s • L u = s • L v := h
  exact L.injective (smul_right_injective _ hs.ne' h')

/-- The differential of a function read through the inverse similarity. -/
theorem fderiv_similarity_pushforward (c : Ambient n) {s : ℝ} (hs : 0 < s)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) {g : Ambient n → ℝ} {y : Ambient n}
    (hg : DifferentiableAt ℝ g ((ambientSimilarity c s hs L).symm y)) (u : Ambient n) :
    fderiv ℝ (fun z => g ((ambientSimilarity c s hs L).symm z)) y (s • L u) =
      fderiv ℝ g ((ambientSimilarity c s hs L).symm y) u := by
  have h := fderiv_pushforward (g := g) (T := fun x : Ambient n => c + s • L x)
    (Tinv := (ambientSimilarity c s hs L).symm)
    (T' := s • (L.toContinuousLinearEquiv : Ambient n →L[ℝ] Ambient n))
    (x := (ambientSimilarity c s hs L).symm y) hg (hasFDerivAt_similarity c s L _)
    ((ambientSimilarity c s hs L).symm.contDiff.differentiable (by simp) _)
    (ambientSimilarity c s hs L).symm_apply_apply u
  have hy : c + s • L ((ambientSimilarity c s hs L).symm y) = y :=
    (ambientSimilarity c s hs L).apply_symm_apply y
  rw [hy] at h
  exact h

theorem similarity_image_setOf (c : Ambient n) {s : ℝ} (hs : 0 < s)
    (L : Ambient n ≃ₗᵢ[ℝ] Ambient n) (P : Ambient n → Prop) :
    (fun x : Ambient n => c + s • L x) '' {x | P x} =
      {y | P ((ambientSimilarity c s hs L).symm y)} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change P ((ambientSimilarity c s hs L).symm ((ambientSimilarity c s hs L) x))
    rw [(ambientSimilarity c s hs L).symm_apply_apply]
    exact hx
  · intro hy
    exact ⟨(ambientSimilarity c s hs L).symm y, hy, (ambientSimilarity c s hs L).apply_symm_apply y⟩

end SimilarityLemmas

namespace SmoothEquatorialCut
variable {d : ℕ} {F : SmoothDiskEmbedding (d+1)} {width clearance : ℝ}

/-- Smaller widths and clearances remain valid. -/
def mono (E : SmoothEquatorialCut F width clearance) {width' clearance' : ℝ}
    (hw : width' ≤ width) (hc : clearance' ≤ clearance) :
    SmoothEquatorialCut F width' clearance' where
  toEquatorialCut := E.toEquatorialCut.mono hw hc
  chart := E.chart
  chart_smooth := E.chart_smooth
  chart_injective := E.chart_injective
  chart_immersion := E.chart_immersion
  chart_image := E.chart_image
  core_disk := fun a ha haw => E.core_disk a ha (haw.trans hw)
  body := E.body
  wall := E.wall
  body_smooth := E.body_smooth
  wall_smooth := E.wall_smooth
  image_eq := E.image_eq
  boundary_eq := E.boundary_eq
  upper_eq := E.upper_eq
  lower_eq := E.lower_eq
  body_regular := E.body_regular
  wall_regular := E.wall_regular
  corner := E.corner

variable [NeZero (d+1)]

/-- A positive similarity carries the smooth cut to the similar disk. -/
def similarity (E : SmoothEquatorialCut F width clearance) (c : Ambient (d+1)) (s : ℝ)
    (hs : 0 < s) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1)) :
    SmoothEquatorialCut (F.similarity c s hs L) (s*width) (s*clearance) where
  toEquatorialCut := E.toEquatorialCut.similarity c s hs L
  chart := fun x => c + s • L (E.chart x)
  chart_smooth := (contDiff_similarity c s L).comp E.chart_smooth
  chart_injective := fun _ _ h => E.chart_injective (similarity_injective c hs L h)
  chart_immersion := fun x => injective_fderiv_comp (g := fun y : Ambient (d+1) => c + s • L y)
    (h := E.chart) ((contDiff_similarity c s L).differentiable (by simp) _)
    (E.chart_smooth.differentiable (by simp) x) (injective_fderiv_similarity c hs L _)
    (E.chart_immersion x)
  chart_image := by
    change (fun x => c + s • L (E.chart x)) '' closedBall 0 1 = (fun x => c + s • L x) '' E.cut
    rw [← E.chart_image, image_image]
  core_disk := by
    intro a ha haw
    have ha' : 0 < a / s := div_pos ha hs
    have haw' : a / s ≤ width := (div_le_iff₀ hs).mpr (by linarith [mul_comm s width])
    obtain ⟨O, K, hO, hsub, hK, hKinj, hKimm, hKball, hKimage⟩ := E.core_disk (a/s) ha' haw'
    refine ⟨O, K, hO, hsub, hK, hKinj, hKimm, hKball, ?_⟩
    change (fun x => c + s • L (E.chart (K x))) '' closedBall 0 1 =
      {x | x ∈ (fun x => c + s • L x) '' E.cut ∧
        a ≤ infDist x (range (F.similarity c s hs L).boundaryMap)}
    rw [SmoothDiskEmbedding.similarity_boundary_range]
    have h1 : (fun x => c + s • L (E.chart (K x))) '' closedBall 0 1 =
        (fun y => c + s • L y) '' ((fun x => E.chart (K x)) '' closedBall 0 1) := by
      rw [image_image]
    rw [h1, hKimage]
    ext x
    constructor
    · rintro ⟨p, ⟨hp, hpa⟩, rfl⟩
      refine ⟨⟨p, hp, rfl⟩, ?_⟩
      rw [infDist_similarity c hs L]
      have h2 := (div_le_iff₀ hs).mp hpa
      linarith [mul_comm s (infDist p (range F.boundaryMap))]
    · rintro ⟨⟨p, hp, rfl⟩, hpa⟩
      rw [infDist_similarity c hs L] at hpa
      exact ⟨p, ⟨hp, (div_le_iff₀ hs).mpr
        (by linarith [mul_comm s (infDist p (range F.boundaryMap))])⟩, rfl⟩
  body := fun y => E.body ((ambientSimilarity c s hs L).symm y)
  wall := fun y => E.wall ((ambientSimilarity c s hs L).symm y)
  body_smooth := E.body_smooth.comp (ambientSimilarity c s hs L).symm.contDiff
  wall_smooth := E.wall_smooth.comp (ambientSimilarity c s hs L).symm.contDiff
  image_eq := by
    rw [SmoothDiskEmbedding.similarity_image, E.image_eq]
    exact similarity_image_setOf c hs L (fun x => E.body x ≤ 0)
  boundary_eq := by
    rw [SmoothDiskEmbedding.similarity_boundary_range, E.boundary_eq]
    exact similarity_image_setOf c hs L (fun x => E.body x = 0)
  upper_eq := by
    change (fun x => c + s • L x) '' E.upper = _
    rw [E.upper_eq]
    exact similarity_image_setOf c hs L (fun x => E.body x ≤ 0 ∧ 0 ≤ E.wall x)
  lower_eq := by
    change (fun x => c + s • L x) '' E.lower = _
    rw [E.lower_eq]
    exact similarity_image_setOf c hs L (fun x => E.body x ≤ 0 ∧ E.wall x ≤ 0)
  body_regular := by
    intro y hy
    obtain ⟨u, hu⟩ := E.body_regular _ hy
    refine ⟨s • L u, ?_⟩
    rw [fderiv_similarity_pushforward c hs L (E.body_smooth.differentiable (by simp) _)]
    exact hu
  wall_regular := by
    intro y
    obtain ⟨v, hv⟩ := E.wall_regular ((ambientSimilarity c s hs L).symm y)
    refine ⟨s • L v, ?_⟩
    rw [fderiv_similarity_pushforward c hs L (E.wall_smooth.differentiable (by simp) _)]
    exact hv
  corner := by
    intro y hy hwy
    obtain ⟨u, v, h1, h2, h3, h4⟩ := E.corner _ hy hwy
    refine ⟨s • L u, s • L v, ?_, ?_, ?_, ?_⟩
    · rw [fderiv_similarity_pushforward c hs L (E.body_smooth.differentiable (by simp) _)]
      exact h1
    · rw [fderiv_similarity_pushforward c hs L (E.wall_smooth.differentiable (by simp) _)]
      exact h2
    · rw [fderiv_similarity_pushforward c hs L (E.wall_smooth.differentiable (by simp) _)]
      exact h3
    · rw [fderiv_similarity_pushforward c hs L (E.body_smooth.differentiable (by simp) _)]
      exact h4

end SmoothEquatorialCut

section Actual
variable (d : ℕ) [NeZero d]
variable (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- The smooth equatorial cut of the actual normalized replacement disk. -/
def smoothReplacementEquatorialCut :
    SmoothEquatorialCut (replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder)
      (cutWidth d t) (t/16) := by
  have hc := smoothedBaseReachCoefficient_pos d
  have hc8 := smoothedBaseReachCoefficient_le d
  have hw : 0 < baseReach d (t/32) / 2 := by
    unfold baseReach
    positivity
  have hwR : baseReach d (t/32) / 2 < baseReach d (t/32) := by linarith
  have hwt : baseReach d (t/32) / 2 ≤ t/512 := by
    unfold baseReach
    nlinarith
  have E := smoothLensEquatorialCut d (t/32) (by positivity) f g hf hg (t/32) (t/4) hfg horder
    (by positivity) (by linarith) (by linarith) (w := baseReach d (t/32) / 2)
    (by linarith) hw hwR (by linarith) (baseRim_nonempty d (t/32) f)
  refine E.mono ?_ ?_
  · unfold cutWidth baseReach
    apply le_of_eq
    ring
  · linarith

variable (δ r : ℝ) (hδ : 0 < δ) (hr : 0 < r) (hδr : δ ≤ r)
variable (c : Ambient (d+1)) (L : Ambient (d+1) ≃ₗᵢ[ℝ] Ambient (d+1))

/-- The smooth equatorial cut of the actual replacement disk at the
physical scale. The ribbon width is a dimensional constant times the
physical thickness δ, and the clearance from the upper and lower faces is
δ/16. -/
def smoothPhysicalEquatorialCut :
    SmoothEquatorialCut
      (PhysicalSmoothReplacement.diskEmbedding d δ r hδ hr hδr f g hf hg hfg horder c L)
      (cutWidth d δ) (δ/16) := by
  have E := (smoothReplacementEquatorialCut d (δ/r) (div_pos hδ hr) ((div_le_one hr).mpr hδr)
    f g hf hg hfg horder).similarity c r hr L
  refine E.mono ?_ ?_
  · unfold cutWidth
    apply le_of_eq
    field_simp
  · apply le_of_eq
    field_simp

end Actual

end ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.smoothLensEquatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.SmoothEquatorialCut.mono,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.SmoothEquatorialCut.similarity,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.smoothReplacementEquatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialSmooth.smoothPhysicalEquatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
