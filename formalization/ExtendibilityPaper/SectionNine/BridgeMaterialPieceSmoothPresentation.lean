import ExtendibilityPaper.SectionNine.BridgeMaterialCorrectedMatch
import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramMaterial

/-! Test the physical formulas on the handle and annuli of the original
bridge. The pieces themselves give the homeomorphism to the punctured
attachment, and the given immersion supplies the smooth structure. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ThreeDiskReference MaterialReference
variable {m : ℕ} {W B : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m+1)) W]
  [TopologicalSpace B] [ChartedSpace (Ambient ((m+1)-1)) B]
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
variable {X : Bool → SmoothDiskEmbedding (m+1)} (P : PiecePresentation f h X W)
  (A : BallMatch f (refMiddle m) h (refEnd m))
  (inside : ∀ i, (X i).image ⊆ ball 0 1) (g : ImmersedRegion (m+1) W B)
local notation "V" => Ambient (m+1)

include inside in
/-- Agreement with the immersion can be checked before quotienting, by
evaluating the given middle parametrization and the two annular coordinates. -/
theorem PiecePresentation.physical_values (injf : ∀ i, Injective (f i))
    (raw : Option Bool → V → V)
    (middle : ∀ z : RoundBall.Source (m+1), raw none z.val = g.map (P.mid z))
    (ends : ∀ i x, x ∈ P.ann i → raw (some i) (P.coord i x) = g.map x)
    {x : W} {i : Option Bool} {v : V} (hv : v ∈ closedBall 0 1)
    (eq : includeDisk f h i v = P.point x) : raw i v = g.map x := by
  cases i with
  | none =>
    have id := P.injective_point injf ((P.point_mid ⟨v,hv⟩).trans eq)
    exact (middle ⟨v,hv⟩).trans (congrArg g.map id)
  | some i =>
    have belong : P.point x ∈ Attachment.punctured f h X :=
      (P.range_point inside).subset ⟨x,rfl⟩
    rw [←eq] at belong
    have out := (Attachment.tip_mem_punctured_iff inside hv).mp belong
    have vr : v ∈ P.coord i '' P.ann i := (P.image_coord i).symm ▸ ⟨hv,out⟩
    obtain ⟨y,hy,rfl⟩ := vr
    have id := P.injective_point injf ((P.point_ann hy).trans eq)
    exact (ends i y hy).trans (congrArg g.map id)

omit [ChartedSpace (EuclideanHalfSpace (m+1)) W] in
include inside in
/-- A shared material point is exactly a point on the handle and on an annulus. -/
theorem PiecePresentation.shared_iff_on_handle_and_annulus (injf : ∀ i, Injective (f i)) (x : W) :
    Shared f h (P.point x) ↔ x ∈ range P.mid ∧ ∃ i, x ∈ P.ann i := by
  constructor
  · rintro ⟨⟨v,hv,hm⟩,i,w,hw,he⟩
    have m := P.injective_point injf ((P.point_mid ⟨v,hv⟩).trans hm)
    have occ : P.point x ∈ Attachment.punctured f h X := (P.range_point inside).subset ⟨x,rfl⟩
    rw [←he] at occ
    have out := (Attachment.tip_mem_punctured_iff inside hw).mp occ
    have wt : w ∈ P.coord i '' P.ann i := (P.image_coord i).symm ▸ ⟨hw,out⟩
    obtain ⟨y,hy,rfl⟩ := wt
    have yx := P.injective_point injf ((P.point_ann hy).trans he)
    exact ⟨⟨_,m⟩,i,yx ▸ hy⟩
  · rintro ⟨⟨z,hz⟩,i,hi⟩
    exact ⟨⟨z.val,z.property,(P.point_mid z).symm.trans (congrArg P.point hz)⟩,
      i,P.coord i x,P.coord_mem i hi,(P.point_ann hi).symm⟩

variable [T2Space W]

/-- Construct a smooth presentation from the original three material pieces.
Only the occupied portions are tested. Across a cut the same regular
extension must serve both pieces. -/
def PiecePresentation.smoothPresentation (injf : ∀ i, Injective (f i))
    (Y : Bool → SmoothDiskEmbedding (m+1)) (insideY : ∀ i, (Y i).image⊆ball 0 1)
    (holes : ∀ i, A.C i '' (X i).image=(Y i).image)
    (raw : Option Bool → V → V)
    (middle : ∀ z : RoundBall.Source (m+1), raw none z.val = g.map (P.mid z))
    (ends : ∀ i x, x ∈ P.ann i → raw (some i) (P.coord i x) = g.map x)
    (single : ∀ i v, v ∈ closedBall 0 1 → includeDisk f h i v ∈ Attachment.punctured f h X →
      ¬Shared f h (includeDisk f h i v) → ContDiffAt ℝ ∞ (raw i) v ∧ RegularAt (raw i) v)
    (seams : ∀ x, x ∈ range P.mid → ∀ i, x ∈ P.ann i → CommonExtension A X raw (P.point x)) :
    PuncturedPresentation (m+1) W B := by
  letI : T2Space (Attachment f h) := A.isEmbedding_ballPoint.t2Space
  apply presentation_of_disk_maps A X (P.homeomorph injf inside) g Y inside insideY holes raw
    (fun _ _ _ hv eq => P.physical_values inside g injf raw middle ends hv eq) single
  intro q hq shared
  have hr : q ∈ range P.point := (P.range_point inside).symm ▸ hq
  obtain ⟨x,rfl⟩ := hr
  obtain ⟨hm,i,ha⟩ := (P.shared_iff_on_handle_and_annulus inside injf x).mp shared
  exact seams x hm i ha

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.smoothPresentation do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
