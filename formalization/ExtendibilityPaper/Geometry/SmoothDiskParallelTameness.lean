import ExtendibilityPaper.Geometry.SmoothDiskInnerNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskNormalCollar
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches
import ExtendibilityPaper.Geometry.NormalOffsetCurvature

/-!
# Actual tameness of the parallel embedded disks

The boundary of the constructed smooth motion is the literal normal offset.
Its unit normal is the original outward field on the same source sphere.
The curvature radius and globally injective normal strip both lose exactly
the absolute offset. Consequently all signed offsets of size at most R/4
are tame, with genuine smooth inward collars, at the uniform radius R/2.
-/

noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d]

section ActualOffset
variable (F G : SmoothDiskEmbedding d) (normal : F.toImmersedRegion.UnitNormal)
variable (a : ℝ) (hboundary : ∀ x : RoundBall.Boundary d,
  G.boundaryMap x = F.boundaryMap x + a • normal.map x)

include hboundary in
/-- Equality of the actual boundary maps identifies their actual derivatives. -/
theorem parallelBoundary_derivative (x : RoundBall.Boundary d) :
    G.toImmersedRegion.boundaryDerivative x =
      F.toImmersedRegion.normalOffsetDerivative normal a x := by
  have he : (G.toImmersedRegion.boundaryMap : RoundBall.Boundary d → Ambient d) =
      F.toImmersedRegion.normalOffset normal a := funext hboundary
  change mfderiv (𝓡 (d-1)) (𝓡 d) G.toImmersedRegion.boundaryMap x = _
  rw [he]

/-- The original normal on the literal parallel boundary. -/
def parallelBoundaryNormal : G.toImmersedRegion.UnitNormal where
  map := normal.map
  norm_one := normal.norm_one
  orthogonal x v := by
    rw [F.parallelBoundary_derivative G normal a hboundary]
    exact F.toImmersedRegion.normalOffset_derivative_orthogonal normal a x v

@[simp] theorem parallelBoundaryNormal_apply (x : RoundBall.Boundary d) :
    (F.parallelBoundaryNormal G normal a hboundary).map x = normal.map x := rfl

@[simp] theorem parallelBoundaryNormal_derivative (x : RoundBall.Boundary d) :
    (F.parallelBoundaryNormal G normal a hboundary).derivative x = normal.derivative x := rfl

theorem parallelBoundaryNormal_curvature {R : ℝ}
    (hc : F.toImmersedRegion.CurvatureBound normal R) :
    G.toImmersedRegion.CurvatureBound (F.parallelBoundaryNormal G normal a hboundary) (R-|a|) := by
  intro x v
  rw [parallelBoundaryNormal_derivative,F.parallelBoundary_derivative G normal a hboundary]
  exact hc.normalOffset_curvature_estimate a x v

theorem parallelBoundaryNormal_tube (p : RoundBall.Boundary d × ℝ) :
    WorkingCollar.normalTube G.toImmersedRegion
      (F.parallelBoundaryNormal G normal a hboundary) p =
    WorkingCollar.normalTube F.toImmersedRegion normal (p.1,a+p.2) := by
  change G.boundaryMap p.1 + p.2 • normal.map p.1 =
    F.boundaryMap p.1 + (a+p.2) • normal.map p.1
  rw [hboundary,add_smul,add_assoc]

/-- The actual offset normal strip is a translated substrip of the original. -/
theorem parallelBoundaryNormal_tube_injOn {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) :
    InjOn (WorkingCollar.normalTube G.toImmersedRegion
      (F.parallelBoundaryNormal G normal a hboundary)) (univ ×ˢ Ioo (-(R-|a|)) (R-|a|)) := by
  rintro ⟨x,t⟩ ⟨_,ht⟩ ⟨y,s⟩ ⟨_,hs⟩ he
  have hxt : (x,a+t) ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) R := by
    refine ⟨mem_univ _,?_,?_⟩ <;> dsimp <;> linarith [ht.1,ht.2,neg_abs_le a,le_abs_self a]
  have hys : (y,a+s) ∈ (univ : Set (RoundBall.Boundary d)) ×ˢ Ioo (-R) R := by
    refine ⟨mem_univ _,?_,?_⟩ <;> dsimp <;> linarith [hs.1,hs.2,neg_abs_le a,le_abs_self a]
  rw [F.parallelBoundaryNormal_tube G normal a hboundary,
    F.parallelBoundaryNormal_tube G normal a hboundary] at he
  have h := hTube hxt hys he
  apply Prod.ext
  · have hx : x = y := congrArg (fun p : RoundBall.Boundary d × ℝ => p.1) h
    exact hx
  · have hh := congrArg (fun p : RoundBall.Boundary d × ℝ => p.2) h
    dsimp at hh
    linarith

include hboundary in
theorem isTameBoundary_of_parallelBoundary {R : ℝ} (ha : |a| < R)
    (hc : F.toImmersedRegion.CurvatureBound normal R)
    (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
      (univ ×ˢ Ioo (-R) R)) : G.IsTameBoundary (R-|a|) :=
  ⟨sub_pos.mpr ha,F.parallelBoundaryNormal G normal a hboundary,
    F.parallelBoundaryNormal_curvature G normal a hboundary hc,
    F.parallelBoundaryNormal_tube_injOn G normal a hboundary hTube⟩
end ActualOffset

variable (F : SmoothDiskEmbedding d) (normal : F.toImmersedRegion.UnitNormal)
variable {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable (a : ℝ) (ha : |a| ≤ R/4)
variable (hc : F.toImmersedRegion.CurvatureBound normal R)

/-- The same actual outward unit normal, along the shifted source boundary. -/
def smoothParallelNormal : (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion.UnitNormal :=
  F.parallelBoundaryNormal (F.smoothOuterDisk normal hR hTube a ha hc)
    (F.outwardNormal normal hR hTube) a (F.smoothOuterDisk_boundaryMap normal hR hTube a ha hc)

@[simp] theorem smoothParallelNormal_apply (x : RoundBall.Boundary d) :
    (F.smoothParallelNormal normal hR hTube a ha hc).map x =
      (F.outwardNormal normal hR hTube).map x := rfl

theorem smoothParallelNormal_curvature :
    (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion.CurvatureBound
      (F.smoothParallelNormal normal hR hTube a ha hc) (R-|a|) :=
  F.parallelBoundaryNormal_curvature _ _ _ _ (F.outwardNormal_curvatureBound normal hR hTube hc)

theorem smoothParallelNormal_tube_injOn :
    InjOn (WorkingCollar.normalTube (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion
      (F.smoothParallelNormal normal hR hTube a ha hc))
      (univ ×ˢ Ioo (-(R-|a|)) (R-|a|)) :=
  F.parallelBoundaryNormal_tube_injOn _ _ _ _ (F.outwardNormal_normalTube_injOn normal hR hTube)

theorem smoothOuterDisk_isTameBoundary :
    (F.smoothOuterDisk normal hR hTube a ha hc).IsTameBoundary (R-|a|) :=
  ⟨by linarith,F.smoothParallelNormal normal hR hTube a ha hc,
    F.smoothParallelNormal_curvature normal hR hTube a ha hc,
    F.smoothParallelNormal_tube_injOn normal hR hTube a ha hc⟩

theorem smoothOuterDisk_isTameBoundary_half :
    (F.smoothOuterDisk normal hR hTube a ha hc).IsTameBoundary (R/2) :=
  (F.smoothOuterDisk_isTameBoundary normal hR hTube a ha hc).mono (half_pos hR) (by linarith)

/-- Curvature control for the actual chosen normal at the uniform radius. -/
theorem smoothParallelNormal_curvature_half :
    (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion.CurvatureBound
      (F.smoothParallelNormal normal hR hTube a ha hc) (R/2) :=
  (F.smoothParallelNormal_curvature normal hR hTube a ha hc).mono (by linarith)

theorem smoothParallelNormal_tube_injOn_half :
    InjOn (WorkingCollar.normalTube (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion
      (F.smoothParallelNormal normal hR hTube a ha hc))
      (univ ×ˢ Ioo (-(R/2)) (R/2)) := by
  apply (F.smoothParallelNormal_tube_injOn normal hR hTube a ha hc).mono
  rintro ⟨x,t⟩ ⟨hx,ht⟩
  exact ⟨hx,by linarith [ht.1],by linarith [ht.2]⟩

/-- Full source tameness includes an actual smooth inward collar. -/
theorem smoothOuterDisk_isTame_half :
    (F.smoothOuterDisk normal hR hTube a ha hc).toImmersedRegion.IsTame (R/2) :=
  (F.smoothOuterDisk normal hR hTube a ha hc).isTame_of_normalTube
    (F.smoothParallelNormal normal hR hTube a ha hc) (half_pos hR)
    (F.smoothParallelNormal_curvature_half normal hR hTube a ha hc)
    (F.smoothParallelNormal_tube_injOn_half normal hR hTube a ha hc)

/-- A genuine parameter-space point, at one fixed uniform radius for all
signed offsets in the quarter-radius interval. -/
def smoothParallelPoint : TameParameterSpace.Point (RoundBall.boundary d) (R/2) :=
  (F.smoothOuterDisk normal hR hTube a ha hc).pointOfNormalTube
    (F.smoothParallelNormal normal hR hTube a ha hc) (half_pos hR)
    (F.smoothParallelNormal_curvature_half normal hR hTube a ha hc)
    (F.smoothParallelNormal_tube_injOn_half normal hR hTube a ha hc)

@[simp] theorem smoothParallelPoint_map :
    (F.smoothParallelPoint normal hR hTube a ha hc).f.map =
      (F.smoothOuterDisk normal hR hTube a ha hc).map := rfl


/-- The literal inward-core smooth disk inherits the sharp parallel radius. -/
theorem smoothInnerDisk_isTameBoundary {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/4) :
    (F.smoothInnerDisk normal hR hTube hs hsR hc).IsTameBoundary (R-s) := by
  have hneg : |-s| ≤ R/4 := by simpa [abs_of_pos hs] using hsR
  simpa only [smoothInnerDisk,abs_neg,abs_of_pos hs] using
    F.smoothOuterDisk_isTameBoundary normal hR hTube (-s) hneg hc

theorem smoothInnerDisk_isTameBoundary_half {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/4) :
    (F.smoothInnerDisk normal hR hTube hs hsR hc).IsTameBoundary (R/2) :=
  (F.smoothInnerDisk_isTameBoundary normal hR hTube hc hs hsR).mono (half_pos hR) (by linarith)

theorem smoothInnerDisk_isTame_half {s : ℝ} (hs : 0 < s) (hsR : s ≤ R/4) :
    (F.smoothInnerDisk normal hR hTube hs hsR hc).toImmersedRegion.IsTame (R/2) := by
  have hneg : |-s| ≤ R/4 := by simpa [abs_of_pos hs] using hsR
  exact F.smoothOuterDisk_isTame_half normal hR hTube (-s) hneg hc

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.parallelBoundaryNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.parallelBoundaryNormal_curvature,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.parallelBoundaryNormal_tube_injOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isTameBoundary_of_parallelBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelNormal,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk_isTameBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk_isTameBoundary_half,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothOuterDisk_isTame_half,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothParallelPoint,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_isTameBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_isTameBoundary_half,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.smoothInnerDisk_isTame_half] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
