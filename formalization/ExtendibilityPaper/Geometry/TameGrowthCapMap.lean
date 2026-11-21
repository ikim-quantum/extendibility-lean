import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Projection as a local homeomorphism on the open normal cap

The open cap consists of boundary-source points whose normals differ from
the chosen base normal by less than one. The projected derivative is
invertible throughout this cap, so the actual projection restricted to its
subtype is a global local homeomorphism. The cap keeps source occurrences
distinct, including when the ambient immersion has self-intersections.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]

namespace ImmersedRegion

/-- The open unit normal cap in the actual boundary source. -/
def normalCap {f : ImmersedRegion d M N} (normal : f.UnitNormal) (y : N) : Set N :=
  {x | ‖normal.map x - normal.map y‖ < 1}

theorem normalCap_isOpen {f : ImmersedRegion d M N} (normal : f.UnitNormal) (y : N) :
    IsOpen (normalCap normal y) :=
  isOpen_lt ((normal.map.contMDiff.continuous).sub continuous_const).norm continuous_const

@[simp]
theorem mem_normalCap_self {f : ImmersedRegion d M N} (normal : f.UnitNormal) (y : N) :
    y ∈ normalCap normal y := by simp [normalCap]

/-- The chosen boundary point, now regarded as a point of its open cap. -/
def normalCapBasepoint {f : ImmersedRegion d M N} (normal : f.UnitNormal) (y : N) :
    normalCap normal y := ⟨y, mem_normalCap_self normal y⟩

@[simp]
theorem normalCapBasepoint_val {f : ImmersedRegion d M N} (normal : f.UnitNormal) (y : N) :
    (normalCapBasepoint normal y).val = y := rfl

theorem mem_normalCap_of_le_quarter {f : ImmersedRegion d M N}
    (normal : f.UnitNormal) {y x : N}
    (h : ‖normal.map x - normal.map y‖ ≤ (1 : ℝ) / 4) : x ∈ normalCap normal y := by
  change ‖normal.map x - normal.map y‖ < 1
  linarith

/-- The cap inclusion is an open embedding into the source manifold. -/
theorem normalCap_isOpenEmbedding {f : ImmersedRegion d M N}
    (normal : f.UnitNormal) (y : N) :
    IsOpenEmbedding (Subtype.val : normalCap normal y → N) :=
  (normalCap_isOpen normal y).isOpenEmbedding_subtypeVal

theorem normalCap_isEmbedding {f : ImmersedRegion d M N}
    (normal : f.UnitNormal) (y : N) :
    IsEmbedding (Subtype.val : normalCap normal y → N) :=
  (normalCap_isOpenEmbedding normal y).isEmbedding

/-- The actual boundary projection, with domain restricted to the cap. -/
def capProjection (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    normalCap normal y → normalHyperplane (normal.map y) :=
  fun x ↦ f.projectedBoundary normal y x.val

@[simp]
theorem capProjection_apply (f : ImmersedRegion d M N) (normal : f.UnitNormal)
    (y : N) (x : normalCap normal y) :
    f.capProjection normal y x = f.projectedBoundary normal y x.val := rfl

@[simp]
theorem capProjection_basepoint (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    f.capProjection normal y (normalCapBasepoint normal y) = f.projectedBoundary normal y y := rfl

/-- The inverse function theorem applies at each point of the entire cap. -/
theorem projectedBoundary_isLocalHomeomorphOn_normalCap
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    IsLocalHomeomorphOn (f.projectedBoundary normal y) (normalCap normal y) := by
  apply IsLocalHomeomorphOn.mk
  intro x hx
  obtain ⟨e, he, heq, _⟩ := f.exists_projectedBoundary_localHomeomorph normal y x hx
  exact ⟨e, he, heq.symm⟩

/-- Restricting projection to the open normal cap gives a genuine global
`IsLocalHomeomorph`, suitable for local-homeomorphism path lifting. -/
theorem capProjection_isLocalHomeomorph
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    IsLocalHomeomorph (f.capProjection normal y) := by
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact (f.projectedBoundary_isLocalHomeomorphOn_normalCap normal y).comp
    (normalCap_isOpenEmbedding normal y).isLocalHomeomorph.isLocalHomeomorphOn
    (fun x _ ↦ x.property)

theorem capProjection_continuous
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    Continuous (f.capProjection normal y) :=
  (f.capProjection_isLocalHomeomorph normal y).continuous

theorem capProjection_isOpenMap
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    IsOpenMap (f.capProjection normal y) :=
  (f.capProjection_isLocalHomeomorph normal y).isOpenMap

theorem capProjection_isLocallyInjective
    (f : ImmersedRegion d M N) (normal : f.UnitNormal) (y : N) :
    IsLocallyInjective (f.capProjection normal y) :=
  (f.capProjection_isLocalHomeomorph normal y).isLocallyInjective

end ImmersedRegion

end ExtendibilityPaper.Geometry
