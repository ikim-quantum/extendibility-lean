import ExtendibilityPaper.SectionTen.HemisphereTopologicalWindows
import ExtendibilityPaper.Geometry.SmoothDiskCoordinates

/-! The smooth replacement disk at the gate cut.

For the replacement `f̃` of Proposition `prop:smooth-replacement` and the
configuration `(B̃, C̃, D̃, Ẽ) = λ(a, f̃)`:

* a point within `a` of `C̃` stays in the support, because the open ball
  misses the frontier of the disk (the range gap of Lemma 10.15);
* the open neighborhoods of the lower patch `f̃(S_-)` are topological balls
  at every radius below the tameness radius, by the lower-pole versions of
  the roundification used for the upper patch;
* the collar of `B̃Ẽ = Ba_a(f̃(S_-))` stays in the input of the original gate. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The range gap of `C̃`: an open ball of the thickness around a point of
`C̃` misses both patches, hence the frontier of the disk, and stays inside. -/
theorem configuration_gap {a : ℝ} (ha : 0 < a) {x y : Ambient d}
    (hx : x ∈ (F.configuration i a).C) (hxy : dist x y < a) :
    y ∈ (F.configuration i a).support := by
  rw [configuration_C] at hx
  rw [configuration_support]
  have hcover : ball x a ⊆ interior F.image ∪ F.imageᶜ := by
    intro z hz
    by_cases hzi : z ∈ F.image
    · left
      by_contra hni
      have hfr : z ∈ frontier F.image := ⟨subset_closure hzi, hni⟩
      rw [← F.boundaryMap_range_eq_frontier] at hfr
      exact hx.2 (mem_thickening_iff.mpr ⟨z, hfr, by simpa only [mem_ball, dist_comm] using hz⟩)
    · exact Or.inr hzi
  have hdis : Disjoint (interior F.image) F.imageᶜ :=
    disjoint_left.mpr fun z hz hc => hc (interior_subset hz)
  have hsub := IsPreconnected.subset_left_of_subset_union isOpen_interior
    F.isClosed_image.isOpen_compl hdis hcover ⟨x, mem_ball_self ha, hx.1⟩
    (convex_ball x a).isPreconnected
  exact Or.inl (hsub (by rwa [mem_ball, dist_comm]))

/-- The collar of the thin input is the input at the larger thickness. -/
theorem thickening_input_subset (a ℓ : ℝ) :
    thickening ℓ (F.configuration i a).input ⊆ (F.configuration i (a+ℓ)).input := by
  rw [configuration_input, configuration_input, add_comm]
  exact thickening_thickening_subset ℓ a _

theorem input_isBounded (a : ℝ) : Bornology.IsBounded (F.configuration i a).input := by
  rw [configuration_input]
  exact (F.isCompact_lowerPatch i).isBounded.thickening

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.MicroRecipe
open scoped Topology Manifold

private def restrict_neighborhood' {E : Type*} [TopologicalSpace E]
    {s t A B : Set E} (hs : A ⊆ s) (ht : B ⊆ t) (e : s ≃ₜ t)
    (h : ∀ x : s, (e x).val ∈ B ↔ x.val ∈ A) : A ≃ₜ B where
  toFun x := ⟨(e ⟨x.val,hs x.property⟩).val,(h _).mpr x.property⟩
  invFun y := ⟨(e.symm ⟨y.val,ht y.property⟩).val,(h _).mp (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun u : s => u.val) (e.symm_apply_apply ⟨x.val,hs x.property⟩)
  right_inv y := by
    apply Subtype.ext
    exact congrArg (fun u : t => u.val) (e.apply_symm_apply ⟨y.val,ht y.property⟩)
  continuous_toFun := ((continuous_subtype_val.comp e.continuous).comp
    (continuous_subtype_val.subtype_mk fun x => hs x.property)).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp e.symm.continuous).comp
    (continuous_subtype_val.subtype_mk fun y => ht y.property)).subtype_mk _

/-- Open neighborhoods of the smooth lower patch are topological balls at
every positive radius below the tameness radius, including at the rim. -/
theorem open_lower_neighborhood_ball {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
    (i : Fin d) {R : ℝ} (ht : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
    {a : ℝ} (ha : 0<a) (haR : a<R) :
    Nonempty (thickening a (F.lowerPatch i) ≃ₜ ball (0 : Ambient d) 1) := by
  obtain ⟨b,hb,hbR,hround⟩ := F.exists_regularCompatibleLowerHole_roundifiable i ht hΓ
  obtain ⟨_,_,Hround⟩ := hround b hb le_rfl
  obtain ⟨r,hr,_,H,_,_,_,_,ho,_⟩ := Hround 1 zero_lt_one
  let S := F.lowerPatch i
  have hrch := F.lowerPatch_hasReach i ht hΓ
  have hbr : b<R := by linarith [ht.1]
  let e := NearestPoint.neighborhoodScalingHomeomorph (F.isCompact_lowerPatch i)
    (F.lowerPatch_nonempty i) R hrch ha hb haR hbr
  let h₁ : thickening a S ≃ₜ thickening b S := restrict_neighborhood'
    (thickening_subset_cthickening _ _) (thickening_subset_cthickening _ _) e
    (NearestPoint.neighborhoodScalingHomeomorph_mem_thickening_iff _ _ _ hrch ha hb haR hbr)
  let e₂ := F.regularCompatibleLowerAmbientHomeomorph i ht hΓ hb hbR
  let e₃ := (H 1).toHomeomorph
  have h₂ := F.regularCompatibleLowerAmbientHomeomorph_image_thickening i ht hΓ hb hbR
  let e₀ := e₂.trans e₃
  let c := F.stereographicBoundaryParam (-EuclideanSpace.single i 1) (by simp) 0
  have hem : e₀ '' thickening b S = ball c r := by
    change ((H 1) ∘ e₂) '' thickening b (F.lowerPatch i) = _
    rw [image_comp]
    exact (congrArg (fun T => (H 1) '' T) h₂).trans ho
  let target := (e₀.isEmbedding.homeomorphImage _).trans (Homeomorph.setCongr hem)
  exact ⟨h₁.trans (target.trans
    (OpenPartialHomeomorph.unitBallBall c r hr).toHomeomorphSourceTarget.symm)⟩

variable {n : ℕ} {R : ℝ}

/-- The conclusions of Proposition `prop:smooth-replacement` used in Section
10, as a property of a disk `F` relative to the pair `f` at thickness `r₀`:
tameness and equator reach at `2 c_sm r₀`, and `λ(b, f̃) ≥ λ(r₀, f)` for
every `b ≤ c_sm r₀`. -/
structure IsSmoothReplacement (F : SmoothDiskEmbedding (n+1)) (f : HalfLipschitzPair n R)
    (r₀ : ℝ) : Prop where
  tame : F.IsTameBoundary (2*rawRecipeReplacementConstant n*r₀)
  reach : HasReach (F.equator (Fin.last n)) (2*rawRecipeReplacementConstant n*r₀)
  stronger : ∀ b, 0 < b → b ≤ rawRecipeReplacementConstant n*r₀ →
    (F.configuration (Fin.last n) b).Stronger (f.configuration r₀)

/-- Every standard pair has a smooth replacement at every admissible thickness. -/
theorem exists_isSmoothReplacement (f : HalfLipschitzPair n R) {r₀ : ℝ} (h0 : 0 < r₀)
    (h : r₀ ≤ R/2) : ∃ F : SmoothDiskEmbedding (n+1), IsSmoothReplacement F f r₀ := by
  obtain ⟨F, ht, hΓ, hs⟩ := f.exists_smoothReplacement_all_thicknesses h0 h
  exact ⟨F, ht, hΓ, fun b hb hb' => (hs b hb hb').1⟩

/-- The LTQO region `B̃Ẽ = Ba_a(f̃(S_-))` and its collar are topological balls
whenever `a + ℓ` is below the tameness radius `2 c_sm r₀`. -/
theorem IsSmoothReplacement.lower_windows_are_balls {F : SmoothDiskEmbedding (n+1)}
    {f : HalfLipschitzPair n R} {r₀ a ℓ : ℝ} (hF : IsSmoothReplacement F f r₀)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hsize : a + ℓ < 2*rawRecipeReplacementConstant n*r₀) :
    Nonempty ((F.configuration (Fin.last n) a).input ≃ₜ ball (0 : Ambient (n+1)) 1) ∧
      Nonempty (thickening ℓ (F.configuration (Fin.last n) a).input ≃ₜ
        ball (0 : Ambient (n+1)) 1) := by
  constructor
  · rw [F.configuration_input]
    exact open_lower_neighborhood_ball F _ hF.tame hF.reach ha (by linarith)
  · rw [F.configuration_input, thickening_thickening hℓ ha]
    exact open_lower_neighborhood_ball F _ hF.tame hF.reach (by linarith) (by linarith)

/-- The collar of `B̃Ẽ` lies in the input `BE` of the original gate. -/
theorem IsSmoothReplacement.collar_subset_input {F : SmoothDiskEmbedding (n+1)}
    {f : HalfLipschitzPair n R} {r₀ a ℓ : ℝ} (hF : IsSmoothReplacement F f r₀)
    (ha : 0 < a) (hℓ : 0 < ℓ) (hsize : a + ℓ ≤ rawRecipeReplacementConstant n*r₀) :
    thickening ℓ (F.configuration (Fin.last n) a).input ⊆ (f.configuration r₀).input :=
  (F.thickening_input_subset _ a ℓ).trans
    (hF.stronger (a+ℓ) (by linarith) hsize).input_subset

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.configuration_gap,
      ``ExtendibilityPaper.SectionTen.open_lower_neighborhood_ball,
      ``ExtendibilityPaper.SectionTen.exists_isSmoothReplacement,
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.lower_windows_are_balls,
      ``ExtendibilityPaper.SectionTen.IsSmoothReplacement.collar_subset_input] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
