import ExtendibilityPaper.Geometry.DoubledCompactSource
import Mathlib.Topology.SeparatedMap

/-!
# Local injectivity of the literal doubled source

Positive and negative source heights separate the two copies. At a shared
zero-height point, openness of the shared region within the physical
overlap prevents nearby distinct copies from colliding. These are purely
topological statements about the explicit source; no manifold structure is
asserted. Each physical fiber is finite even without the separation premise.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource

variable {E : Type*} [MetricSpace E] {A B G : Set E}

theorem exists_copy (z : Source A B G) :
    (∃ x : A, z = left A B G x) ∨ (∃ x : B, z = right A B G x) := by
  rcases z.property with ⟨x,hx,he⟩ | ⟨x,hx,he⟩
  · exact Or.inl ⟨⟨x,hx⟩,Subtype.ext he.symm⟩
  · exact Or.inr ⟨⟨x,hx⟩,Subtype.ext he.symm⟩

theorem height_eq_or (z : Source A B G) :
    z.val.2 = infDist (physical A B G z) G ∨
      z.val.2 = -infDist (physical A B G z) G := by
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem height_eq_of_nonneg (z : Source A B G) (hz : 0 ≤ z.val.2) :
    z.val.2 = infDist (physical A B G z) G := by
  rcases height_eq_or z with h | h
  · exact h
  · have hd := infDist_nonneg (x := physical A B G z) (s := G)
    linarith

theorem height_eq_of_nonpos (z : Source A B G) (hz : z.val.2 ≤ 0) :
    z.val.2 = -infDist (physical A B G z) G := by
  rcases height_eq_or z with h | h
  · have hd := infDist_nonneg (x := physical A B G z) (s := G)
    linarith
  · exact h

theorem physical_injOn_nonneg :
    InjOn (physical A B G) {z : Source A B G | 0 ≤ z.val.2} := by
  intro z hz w hw he
  apply Subtype.ext
  apply Prod.ext he
  rw [height_eq_of_nonneg z hz,height_eq_of_nonneg w hw,he]

theorem physical_injOn_nonpos :
    InjOn (physical A B G) {z : Source A B G | z.val.2 ≤ 0} := by
  intro z hz w hw he
  apply Subtype.ext
  apply Prod.ext he
  rw [height_eq_of_nonpos z hz,height_eq_of_nonpos w hw,he]

/-- Over a physical neighborhood containing no unshared overlap, the
projection is injective across both copies. -/
theorem physical_injOn_over {U : Set E} (hG : IsClosed G) (hne : G.Nonempty)
    (hU : ∀ x ∈ U, x ∈ A ∩ B → x ∈ G) :
    InjOn (physical A B G) (physical A B G ⁻¹' U) := by
  intro z hz w hw he
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩ <;>
    rcases exists_copy w with ⟨y,rfl⟩ | ⟨y,rfl⟩
  · exact congrArg (left A B G) (Subtype.ext he)
  · apply (left_eq_right_iff hG hne x y).mpr
    change x.val = y.val at he
    exact ⟨he,hU x.val hz ⟨x.property,he.symm ▸ y.property⟩⟩
  · apply Eq.symm
    apply (left_eq_right_iff hG hne y x).mpr
    change x.val = y.val at he
    exact ⟨he.symm,hU y.val hw ⟨y.property,he ▸ x.property⟩⟩
  · exact congrArg (right A B G) (Subtype.ext he)

/-- Relative openness of the shared part rules out adjacency to the
unshared double overlap, and gives local physical injectivity. -/
theorem physical_isLocallyInjective (hG : IsClosed G) (hne : G.Nonempty)
    (hGA : G ⊆ A) (hGB : G ⊆ B)
    (hrel : IsOpen ((Subtype.val : ↥(A ∩ B) → E) ⁻¹' G)) :
    IsLocallyInjective (physical A B G) := by
  have hh : Continuous (fun z : Source A B G => z.val.2) :=
    continuous_snd.comp continuous_subtype_val
  intro z
  rcases lt_trichotomy z.val.2 0 with hz | hz | hz
  · refine ⟨{w : Source A B G | w.val.2 < 0},
      isOpen_lt hh continuous_const,hz,?_⟩
    exact (physical_injOn_nonpos (A := A) (B := B) (G := G)).mono
      (fun w hw => show w.val.2 ≤ 0 from hw.le)
  · have hzG : physical A B G z ∈ G := by
      apply (hG.mem_iff_infDist_zero hne).mpr
      have he := height_eq_of_nonneg z (by linarith)
      linarith
    obtain ⟨U,hUo,hUeq⟩ := isOpen_induced_iff.mp hrel
    have hUG (x : ↥(A ∩ B)) : x.val ∈ U ↔ x.val ∈ G := by
      exact Set.ext_iff.mp hUeq x
    have hzU : physical A B G z ∈ U :=
      (hUG ⟨_,hGA hzG,hGB hzG⟩).mpr hzG
    refine ⟨physical A B G ⁻¹' U,hUo.preimage (continuous_physical A B G),hzU,?_⟩
    apply physical_injOn_over hG hne
    intro x hx hab
    exact (hUG ⟨x,hab⟩).mp hx
  · refine ⟨{w : Source A B G | 0 < w.val.2},
      isOpen_lt continuous_const hh,hz,?_⟩
    exact (physical_injOn_nonneg (A := A) (B := B) (G := G)).mono
      (fun w hw => show 0 ≤ w.val.2 from hw.le)

/-- A globally closed unshared overlap is a convenient sufficient
separation condition for the same local-injectivity conclusion. -/
theorem physical_isLocallyInjective_of_isClosed_difference
    (hG : IsClosed G) (hne : G.Nonempty) (hGA : G ⊆ A) (hGB : G ⊆ B)
    (hsep : IsClosed ((A ∩ B) \ G)) :
    IsLocallyInjective (physical A B G) := by
  apply physical_isLocallyInjective hG hne hGA hGB
  have heq : ((Subtype.val : ↥(A ∩ B) → E) ⁻¹' G) =
      (Subtype.val : ↥(A ∩ B) → E) ⁻¹' ((A ∩ B) \ G)ᶜ := by
    ext x
    simp only [mem_preimage,mem_compl_iff,mem_sdiff,x.property,true_and,not_not]
  rw [heq]
  exact hsep.isOpen_compl.preimage continuous_subtype_val

/-- The literal construction has at most two possible ambient source
representatives above any physical point. -/
theorem fiber_subset_pair (x : E) :
    {z : Source A B G | physical A B G z = x} ⊆
      Subtype.val ⁻¹' ({upper G x,lower G x} : Set (E × ℝ)) := by
  intro z hz
  change physical A B G z = x at hz
  rcases height_eq_or z with he | he
  · apply Or.inl
    apply Prod.ext hz
    simpa only [hz,upper] using he
  · apply Or.inr
    apply Prod.ext hz
    simpa only [hz,lower] using he

/-- Finite fibers require no compactness or local separation for this
explicit doubled source. -/
theorem finite_physical_fiber (x : E) :
    Finite {z : Source A B G // physical A B G z = x} := by
  have hp : (Subtype.val ⁻¹' ({upper G x,lower G x} : Set (E × ℝ)) :
      Set (Source A B G)).Finite :=
    ((Set.finite_singleton (lower G x)).insert (upper G x)).preimage
      Subtype.val_injective.injOn
  exact (hp.subset (fiber_subset_pair x)).to_subtype

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_injOn_nonneg,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_injOn_nonpos,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_injOn_over,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_isLocallyInjective,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.physical_isLocallyInjective_of_isClosed_difference,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.fiber_subset_pair,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.finite_physical_fiber] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
