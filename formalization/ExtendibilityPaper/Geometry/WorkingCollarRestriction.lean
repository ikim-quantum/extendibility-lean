import ExtendibilityPaper.Geometry.TameParameterCollar

/-!
# Literal inclusions between attached collars

Increasing the exterior width changes neither the source coordinates nor
their physical images. These inclusions preserve distinct source sheets and
provide the geometric maps for restrictions of positive outer witnesses.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.WorkingCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {a c e : ℝ}

/-- Literal inclusion of a narrower attached strip into a wider one. -/
def inclusion (hac : a ≤ c) (z : Completion b a) : Completion b c :=
  ⟨z.val, z.property.imp_right (fun h =>
    ⟨h.1, ⟨(neg_le_neg hac).trans h.2.1, h.2.2⟩⟩)⟩

@[simp] theorem inclusion_val (hac : a ≤ c) (z : Completion b a) :
    (inclusion hac z).val = z.val := rfl

theorem inclusion_injective (hac : a ≤ c) :
    Function.Injective (inclusion (b := b) hac) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : Completion b c => z.val) h)

theorem continuous_inclusion (hac : a ≤ c) : Continuous (inclusion (b := b) hac) :=
  continuous_subtype_val.subtype_mk _

@[simp] theorem inclusion_original (hac : a ≤ c) (x : M) :
    inclusion hac (original b a x) = original b c x := rfl

@[simp] theorem inclusion_outer (hac : a ≤ c) (p : N × Icc (-a) 0) :
    inclusion hac (outer b a p) =
      outer b c (p.1, ⟨p.2.val, (neg_le_neg hac).trans p.2.property.1, p.2.property.2⟩) := rfl

@[simp] theorem inclusion_trans (hac : a ≤ c) (hce : c ≤ e) (z : Completion b a) :
    inclusion hce (inclusion hac z) = inclusion (hac.trans hce) z := rfl

@[simp] theorem inclusion_self (z : Completion b a) : inclusion le_rfl z = z := rfl

theorem inclusion_isClosedEmbedding [IsManifold (𝓡∂ d) ∞ M]
    [CompactSpace M] [T2Space M] (hac : a ≤ c) :
    IsClosedEmbedding (inclusion (b := b) hac) :=
  (continuous_inclusion hac).isClosedEmbedding (inclusion_injective hac)

theorem extendedMap_inclusion (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (hac : a ≤ c) (z : Completion f.boundary a) :
    extendedMap f normal c (inclusion hac z) = extendedMap f normal a z := by
  obtain ⟨z, rfl⟩ := cover_surjective f.boundary a z
  cases z with
  | inl x => simp only [cover, Sum.elim_inl, inclusion_original, extendedMap_original]
  | inr x => simp only [cover, Sum.elim_inr, inclusion_outer, extendedMap_outer]

end ExtendibilityPaper.Geometry.WorkingCollar

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R a c : ℝ}

theorem completedMap_inclusion (p : Point b R) (hac : a ≤ c)
    (z : WorkingCollar.Completion b a) :
    p.completedMap c (WorkingCollar.inclusion hac z) = p.completedMap a z := by
  rcases p with ⟨f, h, normal, hr, hk, hc⟩
  cases h
  exact WorkingCollar.extendedMap_inclusion f normal hac z

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.WorkingCollar.inclusion_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.extendedMap_inclusion,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.completedMap_inclusion] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
