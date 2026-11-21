import ExtendibilityPaper.Geometry.WorkingCollarAnchoredTransition
import ExtendibilityPaper.Geometry.WorkingCollarDeepCut

/-!
# Protected source cores through a fixed reference core

All comparisons use the same subset of one actual reference completion.
Injectivity preserves the original source sheet when this core is pulled
back and when transitions are composed.
-/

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
variable (hdeep : ∀ q, E q '' (original b (4*r) '' deepOriginal (Q q).collar (5*r)) ⊆ K)
variable (hshallow : ∀ q, K ⊆ E q '' (original b (4*r) '' deepOriginal (Q q).collar (3*r)))

include hinj hdeep hshallow in
/-- Pulling back the common anchor core gives exactly the required two
depth bounds in each source completion. -/
theorem anchoredCore_preimage_sandwich (q : P) :
    original b (4*r) '' deepOriginal (Q q).collar (5*r) ⊆ E q ⁻¹' K ∧
      E q ⁻¹' K ⊆ original b (4*r) '' deepOriginal (Q q).collar (3*r) := by
  constructor
  · intro x hx
    exact hdeep q ⟨x,hx,rfl⟩
  · intro x hx
    obtain ⟨y,hy,hyx⟩ := hshallow q hx
    exact hinj q hyx ▸ hy

variable (hr : 0 < r)
variable (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆ range (E q))
variable (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)

include hinj hdeep hshallow in
/-- The actual anchored transition takes the deeper protected source core
into the shallower protected target core. -/
theorem anchoredTransition_deep_core (q s : P) :
    anchoredTransition E hr hcover hheight q s ''
        (original b (3*r) '' deepOriginal (Q s).collar (5*r)) ⊆
      original b (4*r) '' deepOriginal (Q q).collar (3*r) := by
  rintro z ⟨x,⟨m,hm,rfl⟩,rfl⟩
  apply (anchoredCore_preimage_sandwich E Q K hinj hdeep hshallow q).2
  change E q (anchoredTransition E hr hcover hheight q s (original b (3*r) m)) ∈ K
  rw [anchoredTransition_right E,inclusion_original]
  exact hdeep s ⟨original b (4*r) m,⟨m,hm,rfl⟩,rfl⟩

/-- The protected core retyped into the common transition domain. -/
def anchorCore (q : P) : Set (Completion b (3*r)) :=
  (fun x => E q (inclusion (by linarith : 3*r ≤ 4*r) x)) ⁻¹' K

/-- The same protected core in literal original-source coordinates. -/
def anchorOriginalCore (q : P) : Set M :=
  {m | E q (original b (4*r) m) ∈ K}

include hinj hdeep hshallow in
/-- The original-coordinate core lies between the genuine depth cuts. -/
theorem anchorOriginalCore_sandwich (q : P) :
    deepOriginal (Q q).collar (5*r) ⊆ anchorOriginalCore E K q ∧
      anchorOriginalCore E K q ⊆ deepOriginal (Q q).collar (3*r) := by
  constructor
  · intro m hm
    exact hdeep q ⟨original b (4*r) m,⟨m,hm,rfl⟩,rfl⟩
  · intro m hm
    obtain ⟨x,⟨n,hn,rfl⟩,hnm⟩ := hshallow q hm
    exact original_injective b (4*r) (hinj q hnm) ▸ hn

include hinj hshallow in
/-- Changing to the width-`3r` completion does not alter any original
protected source point. -/
theorem original_image_anchorOriginalCore (q : P) :
    original b (3*r) '' anchorOriginalCore E K q = anchorCore E K hr q := by
  ext x
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact hm
  · intro hx
    obtain ⟨z,⟨m,hm,rfl⟩,hmx⟩ := hshallow q hx
    have heq : original b (3*r) m = x :=
      inclusion_injective (by linarith : 3*r ≤ 4*r) (hinj q hmx)
    refine ⟨m,?_,heq⟩
    change E q (original b (4*r) m) ∈ K
    rw [hmx]
    exact hx

include hinj hdeep hshallow in
/-- The common-domain core has the same genuine depth sandwich. -/
theorem anchorCore_sandwich (q : P) :
    original b (3*r) '' deepOriginal (Q q).collar (5*r) ⊆ anchorCore E K hr q ∧
      anchorCore E K hr q ⊆ original b (3*r) '' deepOriginal (Q q).collar (3*r) := by
  constructor
  · rintro x ⟨m,hm,rfl⟩
    exact hdeep q ⟨original b (4*r) m,⟨m,hm,rfl⟩,rfl⟩
  · intro x hx
    have hp := (anchoredCore_preimage_sandwich E Q K hinj hdeep hshallow q).2 hx
    obtain ⟨m,hm,hmx⟩ := hp
    refine ⟨m,hm,?_⟩
    apply inclusion_injective (by linarith : 3*r ≤ 4*r)
    exact hmx

/-- The actual embedding of a protected source core into the fixed core. -/
def anchorCoreToFixed (q : P) (x : anchorCore E K hr q) : K :=
  ⟨E q (inclusion (by linarith : 3*r ≤ 4*r) x.val),x.property⟩

include hinj in
theorem anchorCoreToFixed_injective (q : P) :
    Function.Injective (anchorCoreToFixed E K hr q) := by
  intro x y hxy
  apply Subtype.ext
  apply inclusion_injective (by linarith : 3*r ≤ 4*r)
  exact hinj q (congrArg Subtype.val hxy)

include hshallow in
/-- Every fixed core point has an original source representative, hence
already has a representative in the smaller transition domain. -/
theorem anchorCoreToFixed_surjective (q : P) :
    Function.Surjective (anchorCoreToFixed E K hr q) := by
  intro z
  obtain ⟨x,⟨m,hm,rfl⟩,hmz⟩ := hshallow q z.property
  have hmem : original b (3*r) m ∈ anchorCore E K hr q := by
    change E q (original b (4*r) m) ∈ K
    rw [hmz]
    exact z.property
  refine ⟨⟨original b (3*r) m,hmem⟩,?_⟩
  exact Subtype.ext hmz

/-- Each source core is equivalent to the same fixed core, by its actual
embedding into the reference completion. -/
def anchorCoreEquivToFixed (q : P) : anchorCore E K hr q ≃ K :=
  Equiv.ofBijective (anchorCoreToFixed E K hr q)
    ⟨anchorCoreToFixed_injective E K hinj hr q,
      anchorCoreToFixed_surjective E Q K hshallow hr q⟩

/-- Protected-core transitions obtained through the single common anchor. -/
def anchorCoreEquiv (q s : P) : anchorCore E K hr s ≃ anchorCore E K hr q :=
  (anchorCoreEquivToFixed E Q K hinj hshallow hr s).trans
    (anchorCoreEquivToFixed E Q K hinj hshallow hr q).symm

/-- The equivalence preserves literal source positions in the common
reference completion, rather than just their physical images. -/
theorem anchorCoreEquiv_anchor (q s : P) (x : anchorCore E K hr s) :
    E q (inclusion (by linarith : 3*r ≤ 4*r)
        (anchorCoreEquiv E Q K hinj hshallow hr q s x).val) =
      E s (inclusion (by linarith : 3*r ≤ 4*r) x.val) := by
  have he := (anchorCoreEquivToFixed E Q K hinj hshallow hr q).apply_symm_apply
    (anchorCoreEquivToFixed E Q K hinj hshallow hr s x)
  exact congrArg Subtype.val he

/-- Identity on every actual protected source point. -/
theorem anchorCoreEquiv_diagonal (q : P) (x : anchorCore E K hr q) :
    anchorCoreEquiv E Q K hinj hshallow hr q q x = x := by
  apply Subtype.ext
  apply inclusion_injective (by linarith : 3*r ≤ 4*r)
  exact hinj q (anchorCoreEquiv_anchor E Q K hinj hshallow hr q q x)

/-- Exact composition on the whole protected core, without a further
working-width restriction or a physical sheet identification. -/
theorem anchorCoreEquiv_triangle (q s t : P) (x : anchorCore E K hr t) :
    anchorCoreEquiv E Q K hinj hshallow hr q s
        (anchorCoreEquiv E Q K hinj hshallow hr s t x) =
      anchorCoreEquiv E Q K hinj hshallow hr q t x := by
  apply Subtype.ext
  apply inclusion_injective (by linarith : 3*r ≤ 4*r)
  apply hinj q
  rw [anchorCoreEquiv_anchor E,anchorCoreEquiv_anchor E,anchorCoreEquiv_anchor E]

/-- The protected-core equivalence is exactly the actual anchored source
transition when both are viewed in the width-`4r` completion. -/
theorem inclusion_anchorCoreEquiv_eq_anchoredTransition
    (q s : P) (x : anchorCore E K hr s) :
    inclusion (by linarith : 3*r ≤ 4*r)
        (anchorCoreEquiv E Q K hinj hshallow hr q s x).val =
      anchoredTransition E hr hcover hheight q s x.val := by
  apply hinj q
  rw [anchorCoreEquiv_anchor E,anchoredTransition_right E]

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredCore_preimage_sandwich,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_deep_core,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorOriginalCore_sandwich,
      ``ExtendibilityPaper.Geometry.WorkingCollar.original_image_anchorOriginalCore,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCore_sandwich,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreToFixed_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreToFixed_surjective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreEquivToFixed,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreEquiv,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreEquiv_anchor,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreEquiv_diagonal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchorCoreEquiv_triangle,
      ``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_anchorCoreEquiv_eq_anchoredTransition] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
