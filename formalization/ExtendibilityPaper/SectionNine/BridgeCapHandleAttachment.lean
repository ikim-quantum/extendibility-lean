import ExtendibilityPaper.SectionNine.BridgeCapMatchedAttachment
import Mathlib.Topology.Homeomorph.Quotient

/-! The quotient of the two filled ends and their material one-handle.
Normalizing the two faces gives a homeomorphism of actual quotients.
Its restrictions to the pieces come from smooth ambient diffeomorphisms. -/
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

abbrev Pieces (m : ℕ) :=
  (RoundBall.Source (m+1) ⊕ RoundBall.Source (m+1)) ⊕ (unitInterval × RoundBall.Source m)

def endPiece (i : Bool) (x : B) : Pieces m :=
  Sum.inl (if i then Sum.inr x else Sum.inl x)

def handlePiece (p : unitInterval × D) : Pieces m := Sum.inr p

/-- Only the indicated face of each labeled end is identified with the handle. -/
def Seam (f : Bool → D → S) (a b : Pieces m) : Prop :=
  ∃ (i : Bool) (x : D), a = endPiece i (RoundBall.boundaryInclusion _ (f i x)) ∧
    b = handlePiece ((if i then 1 else 0),x)

abbrev Body (f : Bool → D → S) := Quot (Seam f)

/-- Restrict a norm-preserving ambient map to the filled end. -/
def endHomeomorph (A : V ≃ₘ[ℝ] V) (normA : ∀ z, ‖A z‖ = ‖z‖) : B ≃ₜ B :=
  A.toHomeomorph.subtype (fun x => by
    change x ∈ closedBall (0:V) 1 ↔ A x ∈ closedBall 0 1
    rw [mem_closedBall_zero_iff,mem_closedBall_zero_iff,normA])

/-- Independent homeomorphisms of the filled ends descend to the attached
body when they agree with the handle on its two labeled faces. -/
theorem glue_end_homeomorphs (f g : Bool → D → S) (L : Bool → B ≃ₜ B)
    (matchFace : ∀ i x, L i (RoundBall.boundaryInclusion _ (f i x)) =
      RoundBall.boundaryInclusion _ (g i x)) :
    ∃ H : Body f ≃ₜ Body g,
      (∀ i x, H (Quot.mk (Seam f) (endPiece i x)) =
        Quot.mk (Seam g) (endPiece i (L i x))) ∧
      ∀ p, H (Quot.mk (Seam f) (handlePiece p)) = Quot.mk (Seam g) (handlePiece p) := by
  let P := ((L false).sumCongr (L true)).sumCongr (Homeomorph.refl (unitInterval × D))
  have ends (i : Bool) (x : B) : P (endPiece i x) = endPiece i (L i x) := by cases i <;> rfl
  have faces (i : Bool) (x : D) :
      P (endPiece i (RoundBall.boundaryInclusion _ (f i x))) =
        endPiece i (RoundBall.boundaryInclusion _ (g i x)) :=
    (ends i _).trans (congrArg (endPiece i) (matchFace i x))
  have handle (p : unitInterval × D) : P (handlePiece p) = handlePiece p := rfl
  have rel (a b : Pieces m) : Seam f a b ↔ Seam g (P a) (P b) := by
    constructor
    · rintro ⟨i,x,rfl,rfl⟩
      exact ⟨i,x,faces i x,handle _⟩
    · rintro ⟨i,x,ha,hb⟩
      exact ⟨i,x,P.injective (ha.trans (faces i x).symm),P.injective (hb.trans (handle _).symm)⟩
  exact ⟨Homeomorph.Quot.congr P rel,fun i x => congrArg (Quot.mk (Seam g)) (ends i x),
    fun _ => rfl⟩

/-- Descend the two independent smooth end maps to the identified space.
The material coordinates on the entire handle, including its rims, are fixed. -/
theorem glue_matched_ends (f g : Bool → D → S) (A : Bool → V ≃ₘ[ℝ] V)
    (normA : ∀ i z, ‖A i z‖ = ‖z‖) (matchFace : ∀ i x, A i (f i x).val = (g i x).val) :
    ∃ H : Body f ≃ₜ Body g,
      (∀ i x, H (Quot.mk (Seam f) (endPiece i x)) =
        Quot.mk (Seam g) (endPiece i (endHomeomorph (A i) (normA i) x))) ∧
      ∀ p, H (Quot.mk (Seam f) (handlePiece p)) = Quot.mk (Seam g) (handlePiece p) := by
  exact glue_end_homeomorphs f g (fun i => endHomeomorph (A i) (normA i))
    (fun i x => Subtype.ext (matchFace i x))

def roundFace (p : S) (x : D) : S := (chartAt (Ambient m) p).symm ((2:ℝ) • x.val)

/-- The capped attachment with the given material faces is homeomorphic
to the reference attachment at any two chosen poles. On each filled end
the change of coordinates is smooth and matches the entire radial collar. -/
theorem normalize_attachment [NeZero m] (f : Bool → D → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x))
    (pole : Bool → S) :
    ∃ (A : Bool → V ≃ₘ[ℝ] V) (normA : ∀ i z, ‖A i z‖ = ‖z‖)
      (H : Body f ≃ₜ Body (fun i => roundFace (pole i))),
      (∀ i (x : D) (b : ℝ), 3/4 ≤ b → A i (b • (f i x).val) = b • (roundFace (pole i) x).val) ∧
      (∀ i x, H (Quot.mk (Seam f) (endPiece i x)) =
        Quot.mk _ (endPiece i (endHomeomorph (A i) (normA i) x))) ∧
      ∀ p, H (Quot.mk (Seam f) (handlePiece p)) = Quot.mk _ (handlePiece p) := by
  choose A hA collar using fun i => match_attaching_face (f i) (smooth i) (inj i) (regular i) (pole i)
  obtain ⟨H,ends,handle⟩ := glue_matched_ends f (fun i => roundFace (pole i)) A hA
    (fun i x => by simpa [roundFace] using collar i x (b:=1) (by norm_num))
  exact ⟨A,hA,H,fun i x b hb => collar i x hb,ends,handle⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
