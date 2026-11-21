import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! Restriction of an actual local homeomorphism to matching subsets.
The subsets need not be open: openness is relative to their subtype topologies. -/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A local homeomorphism restricts to subspaces whenever membership agrees
on its source. A source point supplies total-function defaults only. -/
def restrictMatchingSets (e : OpenPartialHomeomorph X Y) (S : Set X) (T : Set Y)
    (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T) (x₀ : S) (hx₀ : x₀.val ∈ e.source) :
    OpenPartialHomeomorph S T := by
  classical
  let y₀ : T := ⟨e x₀.val,(hST x₀.val hx₀).mp x₀.property⟩
  have hback {y : Y} (hy : y ∈ e.target) (hyT : y ∈ T) : e.symm y ∈ S := by
    apply (hST (e.symm y) (e.map_target hy)).mpr
    rwa [e.right_inv hy]
  let f : S → T := fun x => if hx : x.val ∈ e.source then
    ⟨e x.val,(hST x.val hx).mp x.property⟩ else y₀
  let g : T → S := fun y => if hy : y.val ∈ e.target then
    ⟨e.symm y.val,hback hy y.property⟩ else x₀
  have hf {x : S} (hx : x.val ∈ e.source) : (f x).val = e x.val := by
    simp only [f,dite_eq_left hx]
  have hg {y : T} (hy : y.val ∈ e.target) : (g y).val = e.symm y.val := by
    simp only [g,dite_eq_left hy]
  exact {
    toFun := f
    invFun := g
    source := Subtype.val ⁻¹' e.source
    target := Subtype.val ⁻¹' e.target
    map_source' := by
      intro x hx
      change (f x).val ∈ e.target
      rw [hf hx]
      exact e.map_source hx
    map_target' := by
      intro y hy
      change (g y).val ∈ e.source
      rw [hg hy]
      exact e.map_target hy
    left_inv' := by
      intro x hx
      apply Subtype.ext
      have hy : (f x).val ∈ e.target := by rw [hf hx]; exact e.map_source hx
      rw [hg hy,hf hx,e.left_inv hx]
    right_inv' := by
      intro y hy
      apply Subtype.ext
      have hx : (g y).val ∈ e.source := by rw [hg hy]; exact e.map_target hy
      rw [hf hx,hg hy,e.right_inv hy]
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (e.continuousOn_toFun.comp continuous_subtype_val.continuousOn (fun _ hx => hx)).congr
      intro x hx
      exact hf hx
    continuousOn_invFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      apply (e.continuousOn_invFun.comp continuous_subtype_val.continuousOn (fun _ hy => hy)).congr
      intro y hy
      exact hg hy }

@[simp] theorem restrictMatchingSets_source (e : OpenPartialHomeomorph X Y)
    (S : Set X) (T : Set Y) (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) :
    (restrictMatchingSets e S T hST x₀ hx₀).source = Subtype.val ⁻¹' e.source := rfl

@[simp] theorem restrictMatchingSets_target (e : OpenPartialHomeomorph X Y)
    (S : Set X) (T : Set Y) (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) :
    (restrictMatchingSets e S T hST x₀ hx₀).target = Subtype.val ⁻¹' e.target := rfl

theorem restrictMatchingSets_apply (e : OpenPartialHomeomorph X Y)
    (S : Set X) (T : Set Y) (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) (x : S) (hx : x.val ∈ e.source) :
    (restrictMatchingSets e S T hST x₀ hx₀ x).val = e x.val := by
  dsimp [restrictMatchingSets]
  simp only [dite_eq_left hx]

theorem restrictMatchingSets_symm_apply (e : OpenPartialHomeomorph X Y)
    (S : Set X) (T : Set Y) (hST : ∀ x ∈ e.source, x ∈ S ↔ e x ∈ T)
    (x₀ : S) (hx₀ : x₀.val ∈ e.source) (y : T) (hy : y.val ∈ e.target) :
    ((restrictMatchingSets e S T hST x₀ hx₀).symm y).val = e.symm y.val := by
  dsimp [restrictMatchingSets]
  simp only [dite_eq_left hy]

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.restrictMatchingSets,
      ``ExtendibilityPaper.Geometry.restrictMatchingSets_source,
      ``ExtendibilityPaper.Geometry.restrictMatchingSets_target,
      ``ExtendibilityPaper.Geometry.restrictMatchingSets_apply,
      ``ExtendibilityPaper.Geometry.restrictMatchingSets_symm_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
