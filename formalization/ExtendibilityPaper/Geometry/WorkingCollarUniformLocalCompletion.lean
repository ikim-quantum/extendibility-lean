import ExtendibilityPaper.Geometry.WorkingCollarUniformLocal

/-! Uniform local injectivity of the actual completed physical immersion.
One fixed open source neighborhood works for all sufficiently nearby tame
parameters, including the original seam and the new outer boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar WorkingCollar.InwardSmooth
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A fixed source chart uses the reference inward collar; its physical map
under a different parameter is the actual signed-source family. -/
theorem completedMap_reference_signedChart (p q : Point b R)
    (u : p.f.InnerNormalCollar p.normal R) (a c : ℝ)
    (z : N × Icc (-a) c) :
    q.completedMap a (p.boundary_eq ▸ signedChart u a c z) =
      signedSourceMap p u q (z.1,z.2.val) := by
  rcases p with ⟨f,h,normal,hR,hK,hu⟩
  cases h
  by_cases ht : z.2.val ≤ 0
  · rw [signedChart_of_nonpos u a c z ht, q.completedMap_outer]
    exact (signedSourceMap_of_nonpos _ u q (z.1,z.2.val) ht).symm
  · rw [signedChart_of_nonneg u a c z (le_of_not_ge ht), q.completedMap_original]
    exact (signedSourceMap_of_nonneg _ u q (z.1,z.2.val) (le_of_not_ge ht)).symm

/-- Actual uniform local injectivity, with a fixed open source neighborhood
and only the genuine tame-parameter hypotheses. -/
theorem exists_uniform_completed_local_injective (p : Point b R)
    (a : ℝ) (ha : 0 ≤ a) (haR : a < R) (z : Completion b a) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ᶠ q in 𝓝 p, InjOn (q.completedMap a) U := by
  rcases p with ⟨f,h,normal,hR,hK,hu⟩
  cases h
  let p : Point f.boundary R := ⟨f,rfl,normal,hR,hK,hu⟩
  let u := hu.some
  let : CompactSpace N := f.boundary.compactSpace
  let : T2Space N := f.boundary.embedding.t2Space
  have hb : 0 ≤ R / 2 := by positivity
  have hbR : R / 2 < R := by linarith
  have hc0 : 0 < R / 4 := by positivity
  have hcb : R / 4 ≤ R / 2 := by linarith
  have hz : z ∈ openBand u a (R / 4) ∪
      original f.boundary a '' (range f.boundary.inclusion)ᶜ := by
    rw [openBand_union_original_interior u a (R / 4) hc0]
    trivial
  rcases hz with hz | hz
  · rw [← signedChart_image_lt u a (R / 2) (R / 4) ha hc0 hcb] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    let x : {v : N × Icc (-a) (R / 2) // v.2.val < R / 4} := ⟨v,hv⟩
    let j : {v : N × Icc (-a) (R / 2) // v.2.val < R / 4} → N × ℝ :=
      fun y => (y.val.1,y.val.2.val)
    have hj : Continuous j :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hji : Function.Injective j := by
      intro v w h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : N × ℝ => z.1) h)
        (Subtype.ext (congrArg (fun z : N × ℝ => z.2) h))
    have ht : |v.2.val| < R := abs_lt.mpr
      ⟨by linarith [v.2.property.1], by linarith [v.2.property.2]⟩
    have hlocal := eventually_injOn_open_preimage hj hji (x := x)
      (exists_uniform_signedSource_injOn p u v.1 v.2.val ht)
    have hcomp : (fun q : Point f.boundary R => signedSourceMap p u q ∘ j) =
        (fun q => q.completedMap a ∘ openSignedChart u a (R / 2) (R / 4)) := by
      funext q y
      exact (completedMap_reference_signedChart p q u a (R / 2) y.val).symm
    simp_rw [show ∀ q, signedSourceMap p u q ∘ j =
      q.completedMap a ∘ openSignedChart u a (R / 2) (R / 4) from congrFun hcomp] at hlocal
    exact eventually_injOn_open_image
      (openSignedChart_isOpenEmbedding u a (R / 2) (R / 4) ha hc0 hcb hbR) hlocal
  · obtain ⟨x,hx,rfl⟩ := hz
    let e : {x : M // x ∉ range f.boundary.inclusion} → Completion f.boundary a :=
      fun x => original f.boundary a x.val
    have he : IsOpenEmbedding e := by
      refine ⟨(original_isClosedEmbedding f.boundary a).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
      have heq : range e = original f.boundary a '' (range f.boundary.inclusion)ᶜ := by
        ext z
        simp only [e, mem_range, mem_image, mem_compl_iff]
        exact ⟨fun ⟨v,hv⟩ => ⟨v.val,v.property,hv⟩,
          fun ⟨v,hv,heq⟩ => ⟨⟨v,hv⟩,heq⟩⟩
      rw [heq]
      exact isOpen_original_interior a
    have hlocal := eventually_injOn_open_preimage
      (e := fun x : {x : M // x ∉ range f.boundary.inclusion} => x.val)
      continuous_subtype_val Subtype.val_injective (x := ⟨x,hx⟩)
      (p.exists_uniform_local_injective x)
    have hcomp : (fun q : Point f.boundary R => (q.f.map : M → Ambient d) ∘ Subtype.val) =
        (fun q => q.completedMap a ∘ e) := by
      funext q y
      exact (q.completedMap_original a y.val).symm
    simp_rw [show ∀ q : Point f.boundary R, (q.f.map : M → Ambient d) ∘ Subtype.val =
      q.completedMap a ∘ e from congrFun hcomp] at hlocal
    exact eventually_injOn_open_image he hlocal

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_reference_signedChart,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_uniform_completed_local_injective] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
