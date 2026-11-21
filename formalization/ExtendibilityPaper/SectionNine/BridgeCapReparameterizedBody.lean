import ExtendibilityPaper.SectionNine.BridgeRadialFaceExtension
import ExtendibilityPaper.SectionNine.BridgeCapReferenceBody

/-! The end labels of a topological product handle may be related to smooth
attaching disks by arbitrary homeomorphisms of the disk and rim. These
changes preserve the marked punctured body and the entire material handle. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "D" => RoundBall.Source m
local notation "B" => RoundBall.Source (m+1)
local notation "S" => RoundBall.Boundary (m+1)
local notation "V" => Ambient (m+1)

/-- A radial layer in a labeled end of the capped body. Open holes and their
boundary spheres are obtained by choosing the corresponding sets of radii. -/
def endLayer (f : Bool → D → S) (i : Bool) (radii : Set ℝ) : Set (Body f) :=
  (fun x : B => Quot.mk (Seam f) (endPiece i x)) '' {x | ‖x.val‖ ∈ radii}

private theorem image_endLayer {f g : Bool → D → S} (H : Body f ≃ₜ Body g)
    (L : Bool → B ≃ₜ B) (norm : ∀ i (z : B), ‖(L i z).val‖ = ‖z.val‖)
    (ends : ∀ i z, H (Quot.mk (Seam f) (endPiece i z)) = Quot.mk (Seam g) (endPiece i (L i z)))
    (i : Bool) (radii : Set ℝ) : H '' endLayer f i radii = endLayer g i radii := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨L i z,show ‖(L i z).val‖ ∈ radii by rw [norm]; exact hz,(ends i z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,rfl⟩ := (L i).surjective z
    exact ⟨_,⟨w,show ‖w.val‖ ∈ radii by rw [←norm i w]; exact hz,rfl⟩,ends i w⟩

/-- A change of parameter of one smooth embedded attaching disk is absorbed
on the end side by a norm-preserving ambient homeomorphism. No extension of
the disk parameter map as a diffeomorphism is required. -/
theorem undo_face_parameter [NeZero m] (f : D → S) (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f)
    (inj : Injective f) (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (u : D ≃ₜ D) (rim : ∀ x : D, ‖x.val‖=1 ↔ ‖(u x).val‖=1) :
    ∃ L : V ≃ₜ V, (∀ x, ‖L x‖=‖x‖) ∧ ∀ x, L (f (u x)).val = (f x).val := by
  let pole := RoundBall.boundaryBasepoint (m+1)
  obtain ⟨A,normA,label⟩ := match_attaching_face f smooth inj regular pole
  have atFace (x : D) : A (f x).val = (roundFace pole x).val := by
    simpa [roundFace] using label x (b:=1) (by norm_num)
  have back (x : D) : ‖x.val‖=1 ↔ ‖(u.symm x).val‖=1 := by
    simpa using (rim (u.symm x)).symm
  obtain ⟨R,normR,ray⟩ := extend_round_face_radially pole u.symm back
  refine ⟨(A.toHomeomorph.trans R).trans A.symm.toHomeomorph,fun x => ?_,fun x => ?_⟩
  · change ‖A.symm (R (A x))‖ = ‖x‖
    rw [←normA (A.symm _),A.apply_symm_apply,normR,normA]
  · change A.symm (R (A (f (u x)).val)) = _
    have atOne := ray (u x) 1 zero_le_one
    simp only [one_smul,Homeomorph.symm_apply_apply] at atOne
    rw [atFace,atOne,←atFace,A.symm_apply_apply]

theorem remove_end_parameter_changes [NeZero m] (f : Bool → D → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (u : Bool → D ≃ₜ D) (rim : ∀ i (x : D), ‖x.val‖=1 ↔ ‖(u i x).val‖=1) :
    let g := fun i x => f i (u i x)
    ∃ H : Body g ≃ₜ Body f,
      (∀ i r, H '' endLayer g i r = endLayer f i r) ∧
      ∀ p, H (Quot.mk (Seam g) (handlePiece p)) = Quot.mk (Seam f) (handlePiece p) := by
  choose L norm face using fun i => undo_face_parameter (f i) (smooth i) (inj i) (regular i) (u i) (rim i)
  let l (i : Bool) : B ≃ₜ B := (L i).subtype (fun x => by
    change x ∈ closedBall (0:V) 1 ↔ L i x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,norm])
  have matchFace (i : Bool) (x : D) :
      l i (RoundBall.boundaryInclusion _ (f i (u i x))) = RoundBall.boundaryInclusion _ (f i x) := by
    exact Subtype.ext (face i x)
  obtain ⟨H,ends,handle⟩ := glue_end_homeomorphs (fun i x => f i (u i x)) f l matchFace
  exact ⟨H,image_endLayer H l (fun i z => norm i z.val) ends,handle⟩

/-- In particular, the capped body is a closed ball even when the material
face parameters are only homeomorphic to the smooth parameters. -/
theorem reparameterized_capped_body_ball [NeZero m] (f : Bool → D → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (u : Bool → D ≃ₜ D) (rim : ∀ i (x : D), ‖x.val‖=1 ↔ ‖(u i x).val‖=1) :
    Nonempty (Body (fun i x => f i (u i x)) ≃ₜ B) := by
  obtain ⟨H,_,_⟩ := remove_end_parameter_changes f smooth inj regular u rim
  obtain ⟨J⟩ := capped_body_homeomorphic_ball f smooth inj regular
  exact ⟨H.trans J⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.remove_end_parameter_changes,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.reparameterized_capped_body_ball] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
