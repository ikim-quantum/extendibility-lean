import ExtendibilityPaper.SectionNine.BridgeCapReparameterizedBody
import ExtendibilityPaper.SectionNine.BridgePhysicalCappedDiagramMaterial
import ExtendibilityPaper.SectionNine.BridgeReferencePunctured

/-! Identify a material bridge whose two attaching disks are smoothly
embedded as sets, but whose supplied tube parametrization induces only
homeomorphic changes of parameter on the two attaching faces. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
local notation "D" => RoundBall.Source m
local notation "V" => Ambient (m+1)

/-- Absorb unrelated topological parameter choices on the two ends while
keeping the material handle and both annular source sets pointwise fixed. -/
theorem PiecePresentation.normalize_end_parameters
    (u : Bool → D ≃ₜ D) (rim : ∀ i (x : D), ‖x.val‖=1 ↔ ‖(u i x).val‖=1)
    (P : PiecePresentation f (fun i x => h i (u i x)) (fun _ => refModelHole m) W)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (h i)) (inj : ∀ i, Injective (h i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (h i) x)) :
    ∃ (L : Bool → V ≃ₜ V) (Q : PiecePresentation f h (fun _ => refModelHole m) W),
      (∀ i x, ‖L i x‖=‖x‖) ∧ Q.mid = P.mid ∧ Q.ann = P.ann ∧
      (∀ i, Q.coord i = L i ∘ P.coord i) ∧
      ∀ i r, Q.ann i ∩ (fun x => ‖Q.coord i x‖) ⁻¹' r = P.ann i ∩ (fun x => ‖P.coord i x‖) ⁻¹' r := by
  choose L norm face using fun i => CapHandle.undo_face_parameter (h i) (smooth i) (inj i) (regular i) (u i) (rim i)
  let X := closedBall (0:V) 1 \ interior (refModelHole m).image
  have keep (i : Bool) (v : V) : L i v ∈ X ↔ v ∈ X := by
    simp only [X,refModelHole,SmoothDiskEmbedding.round_image,interior_closedBall _ (by norm_num : (1/2:ℝ) ≠ 0),
      mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,norm]
  have image (i : Bool) : L i '' X = X := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (keep i v).mpr hv
    · intro hy
      obtain ⟨v,rfl⟩ := (L i).surjective y
      exact ⟨v,(keep i v).mp hy,rfl⟩
  let Q : PiecePresentation f h (fun _ => refModelHole m) W := {
    mid := P.mid
    ann := P.ann
    coord := fun i => L i ∘ P.coord i
    continuous_mid := P.continuous_mid
    injective_mid := P.injective_mid
    isCompact_ann := P.isCompact_ann
    continuousOn_coord := fun i => (L i).continuous.comp_continuousOn (P.continuousOn_coord i)
    injOn_coord := fun i _ hx _ hy eq => P.injOn_coord i hx hy ((L i).injective eq)
    image_coord := fun i => by rw [image_comp,P.image_coord]; exact image i
    disjoint := P.disjoint
    cover := P.cover
    meet := P.meet
    face := fun i x => (congrArg (L i) (P.face i x)).trans (face i x) }
  refine ⟨L,Q,norm,rfl,rfl,fun _ => rfl,fun i r => ?_⟩
  ext x
  change (_ ∧ ‖L i (P.coord i x)‖ ∈ r) ↔ (_ ∧ ‖P.coord i x‖ ∈ r)
  rw [norm]

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.PiecePresentation.normalize_end_parameters do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
