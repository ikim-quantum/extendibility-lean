import ExtendibilityPaper.Geometry.WorkingCollarAnchoredCore

/-! The common protected-core equivalences in literal original-source
coordinates, suitable for the original spin-occurrence readouts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {r R : ℝ} {P : Type*}
variable (E : P → Completion b (4*r) → Completion b (8*r))
variable (Q : P → TameParameterSpace.Point b R) (K : Set (Completion b (8*r)))
variable (hinj : ∀ q, Function.Injective (E q))
variable (hshallow : ∀ q, K ⊆ E q '' (original b (4*r) '' deepOriginal (Q q).collar (3*r)))
variable (hr : 0 < r)

def originalCoreCompletionEquiv (q : P) :
    anchorOriginalCore E K q ≃ anchorCore E K hr q := by
  apply Equiv.ofBijective (fun x => ⟨original b (3*r) x.val,x.property⟩)
  constructor
  · intro x y h
    exact Subtype.ext (original_injective b (3*r) (congrArg Subtype.val h))
  · intro y
    have hy : y.val ∈ original b (3*r) '' anchorOriginalCore E K q := by
      rw [original_image_anchorOriginalCore E Q K hinj hshallow hr]
      exact y.property
    obtain ⟨m,hm,hmy⟩ := hy
    exact ⟨⟨m,hm⟩,Subtype.ext hmy⟩

@[simp] theorem originalCoreCompletionEquiv_val (q : P) (x : anchorOriginalCore E K q) :
    (originalCoreCompletionEquiv E Q K hinj hshallow hr q x).val = original b (3*r) x.val := rfl

def anchorOriginalCoreEquiv (q s : P) : anchorOriginalCore E K s ≃ anchorOriginalCore E K q :=
  (originalCoreCompletionEquiv E Q K hinj hshallow hr s).trans
    ((anchorCoreEquiv E Q K hinj hshallow hr q s).trans
      (originalCoreCompletionEquiv E Q K hinj hshallow hr q).symm)

theorem anchorOriginalCoreEquiv_completed (q s : P) (x : anchorOriginalCore E K s) :
    original b (3*r) (anchorOriginalCoreEquiv E Q K hinj hshallow hr q s x).val =
      (anchorCoreEquiv E Q K hinj hshallow hr q s
        (originalCoreCompletionEquiv E Q K hinj hshallow hr s x)).val := by
  have h := (originalCoreCompletionEquiv E Q K hinj hshallow hr q).apply_symm_apply
    (anchorCoreEquiv E Q K hinj hshallow hr q s
      (originalCoreCompletionEquiv E Q K hinj hshallow hr s x))
  exact congrArg Subtype.val h

theorem anchorOriginalCoreEquiv_anchor (q s : P) (x : anchorOriginalCore E K s) :
    E q (original b (4*r) (anchorOriginalCoreEquiv E Q K hinj hshallow hr q s x).val) =
      E s (original b (4*r) x.val) := by
  have h := congrArg (inclusion (b := b) (by linarith : 3*r ≤ 4*r))
    (anchorOriginalCoreEquiv_completed E Q K hinj hshallow hr q s x)
  rw [inclusion_original] at h
  rw [h,anchorCoreEquiv_anchor E]
  rfl

theorem anchorOriginalCoreEquiv_diagonal (q : P) (x : anchorOriginalCore E K q) :
    anchorOriginalCoreEquiv E Q K hinj hshallow hr q q x = x := by
  apply Subtype.ext
  apply original_injective b (4*r)
  exact hinj q (anchorOriginalCoreEquiv_anchor E Q K hinj hshallow hr q q x)

theorem anchorOriginalCoreEquiv_triangle (q s t : P) (x : anchorOriginalCore E K t) :
    anchorOriginalCoreEquiv E Q K hinj hshallow hr q s
        (anchorOriginalCoreEquiv E Q K hinj hshallow hr s t x) =
      anchorOriginalCoreEquiv E Q K hinj hshallow hr q t x := by
  apply Subtype.ext
  apply original_injective b (4*r)
  apply hinj q
  rw [anchorOriginalCoreEquiv_anchor E,anchorOriginalCoreEquiv_anchor E,
    anchorOriginalCoreEquiv_anchor E]

theorem original_anchorOriginalCoreEquiv_eq_anchoredTransition
    (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆ range (E q))
    (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)
    (q s : P) (x : anchorOriginalCore E K s) :
    original b (4*r) (anchorOriginalCoreEquiv E Q K hinj hshallow hr q s x).val =
      anchoredTransition E hr hcover hheight q s (original b (3*r) x.val) := by
  apply hinj q
  rw [anchorOriginalCoreEquiv_anchor E,anchoredTransition_right E,inclusion_original]

theorem anchorOriginalCoreEquiv_physical (p : TameParameterSpace.Point b R)
    (hphysical : ∀ q x, p.completedMap (8*r) (E q x) = (Q q).completedMap (4*r) x)
    (q s : P) (x : anchorOriginalCore E K s) :
    (Q q).f.map (anchorOriginalCoreEquiv E Q K hinj hshallow hr q s x).val =
      (Q s).f.map x.val := by
  have h := congrArg (p.completedMap (8*r))
    (anchorOriginalCoreEquiv_anchor E Q K hinj hshallow hr q s x)
  simpa only [hphysical,TameParameterSpace.Point.completedMap_original] using h

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCoreEquiv,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCoreEquiv_anchor,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCoreEquiv_diagonal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCoreEquiv_triangle,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_anchorOriginalCoreEquiv_eq_anchoredTransition,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCoreEquiv_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
