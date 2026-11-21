import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! # Reach under an actual ambient isometry

The proof transports nearest points and distances exactly, without assuming
nonemptiness. Thus it also applies to the empty equator in the one-dimensional
ambient case.
-/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.HasReach
variable {E F : Type*} [MetricSpace E] [MetricSpace F]
variable {S : Set E} {R : ℝ}

/-- No point lies in the thickening of the empty set, at any radius. -/
theorem empty (R : ℝ) : HasReach (∅:Set E) R := by
  intro x hx
  simp only [thickening_empty,mem_empty_iff_false] at hx

/-- Restricting the neighborhood radius preserves the same nearest points. -/
theorem mono (h : HasReach S R) {r : ℝ} (hrR : r≤R) : HasReach S r :=
  fun x hx => h x (thickening_mono hrR S hx)

/-- Nearest-point existence and uniqueness are invariant under an actual
surjective isometry; no nonempty-set premise is needed. -/
theorem isometryEquiv (h : HasReach S R) (e : E ≃ᵢ F) : HasReach (e '' S) R := by
  intro z hz
  obtain ⟨x,rfl⟩ := e.surjective z
  have hx : x∈thickening R S := by
    obtain ⟨y,⟨v,hv,rfl⟩,hy⟩ := mem_thickening_iff.mp hz
    exact mem_thickening_iff.mpr ⟨v,hv,by simpa only [e.dist_eq] using hy⟩
  obtain ⟨y,⟨hy,hd⟩,hu⟩ := h x hx
  refine ⟨e y,⟨⟨y,hy,rfl⟩,?_⟩,?_⟩
  · rw [e.dist_eq,infDist_image e.isometry]
    exact hd
  · rintro w ⟨⟨v,hv,rfl⟩,hdv⟩
    rw [e.dist_eq,infDist_image e.isometry] at hdv
    exact congrArg e (hu v ⟨hv,hdv⟩)

/-- The exact equivalence also covers zero or negative radius and empty sets. -/
theorem isometryEquiv_iff (e : E ≃ᵢ F) : HasReach (e '' S) R ↔ HasReach S R := by
  constructor
  · intro h
    have hh := h.isometryEquiv e.symm
    have he : e.symm '' (e '' S)=S := by ext x; simp
    rw [he] at hh
    exact hh
  · exact fun h => h.isometryEquiv e

end ExtendibilityPaper.Geometry.HasReach

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.HasReach.empty,
      ``ExtendibilityPaper.Geometry.HasReach.mono,
      ``ExtendibilityPaper.Geometry.HasReach.isometryEquiv,
      ``ExtendibilityPaper.Geometry.HasReach.isometryEquiv_iff] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
