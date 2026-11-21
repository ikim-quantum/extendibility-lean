import ExtendibilityPaper.SectionNine.BridgeMaterialReferenceLift

/-! Recognize a material presentation using the given physical maps on
the three parameter disks. The possible ambiguity in choosing a disk
representative occurs exactly over the two reference cuts. -/
noncomputable section
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ThreeDiskReference
variable {m : ℕ}
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)

namespace MaterialReference

/-- The middle sheet is indexed by `none`; the two ends have their original labels. -/
def body (p : V) : Option Bool → Set V
  | none => mid p
  | some false => end0 p
  | some true => end1 p

def readDisk (p : V) : Option Bool → V → V
  | none => unfoldMid p
  | some false => unfoldEnd0 p
  | some true => unfoldEnd1 p

def placeDisk (p : V) : Option Bool → V → V
  | none => packMid p
  | some false => packEnd0 p
  | some true => packEnd1 p

theorem inverse_on_body (p : V) (hp : ‖p‖=1) (i : Option Bool) {z : V} (hz : z ∈ body p i) :
    readDisk p i z ∈ closedBall (0:V) 1 ∧ placeDisk p i (readDisk p i z)=z := by
  cases i with
  | none => exact ⟨(unfoldMid_bijOn hp).mapsTo hz,(packMid_invOn hp).1 hz⟩
  | some j =>
    cases j
    · exact ⟨(unfoldEnd0_bijOn hp).mapsTo hz,(packEnd0_invOn hp).1 hz⟩
    · exact ⟨(unfoldEnd1_bijOn hp).mapsTo hz,(packEnd1_invOn hp).1 hz⟩

variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
def includeDisk (f h : Bool → RoundBall.Source m → S) : Option Bool → V → Attachment f h
  | none => Attachment.middle f h
  | some i => Attachment.tip f h i

def diskMatch (A : BallMatch f (refMiddle m) h (refEnd m)) (i : Option Bool) : V ≃ₘ[ℝ] V :=
  match i with
  | none => A.A
  | some t => A.C t

theorem ball_change (A : BallMatch f (refMiddle m) h (refEnd m)) (i : Option Bool) :
    (diskMatch A i) '' closedBall (0:V) 1 = closedBall 0 1 := by
  cases i with
  | none => exact A.ballA
  | some i => exact A.ballC i

theorem place_representative (A : BallMatch f (refMiddle m) h (refEnd m))
    (i : Option Bool) {v : V} (hv : v∈closedBall (0:V) 1) :
    A.ballPoint (includeDisk f h i v) = placeDisk (refPole m).val i (diskMatch A i v) := by
  cases i with
  | none => exact A.ballPoint_middle hv
  | some j => cases j <;> exact A.ballPoint_tip _ hv

/-- Recover the original disk representative, including its actual label,
from any sheet containing the placed point. -/
theorem recover_representative (A : BallMatch f (refMiddle m) h (refEnd m)) (i : Option Bool)
    (q : Attachment f h) (hq : A.ballPoint q ∈ body (refPole m).val i) :
    let w := (diskMatch A i).symm (readDisk (refPole m).val i (A.ballPoint q))
    w ∈ closedBall (0:V) 1 ∧ includeDisk f h i w = q := by
  obtain ⟨hd,back⟩ := inverse_on_body _ norm_refPole i hq
  let e := diskMatch A i
  have mem : e.symm (readDisk (refPole m).val i (A.ballPoint q)) ∈ closedBall (0:V) 1 :=
    (symm_image_ball e (ball_change A i)).subset ⟨_,hd,rfl⟩
  refine ⟨mem,A.ballPoint_injective ?_⟩
  rw [place_representative A i mem]
  exact ((congrArg (placeDisk (refPole m).val i) (e.apply_symm_apply _))).trans back

theorem body_of_representative (A : BallMatch f (refMiddle m) h (refEnd m))
    (i : Option Bool) {v : V} (hv : v∈closedBall (0:V) 1) :
    A.ballPoint (includeDisk f h i v) ∈ body (refPole m).val i := by
  rw [place_representative A i hv]
  have mem := (ball_change A i).subset (mem_image_of_mem (diskMatch A i) hv)
  cases i with
  | none => exact (packMid_bijOn norm_refPole).mapsTo mem
  | some j =>
    cases j
    · exact (packEnd0_bijOn norm_refPole).mapsTo mem
    · exact (packEnd1_bijOn norm_refPole).mapsTo mem

def Shared (f h : Bool → RoundBall.Source m → S) (q : Attachment f h) : Prop :=
  q ∈ includeDisk f h none '' closedBall 0 1 ∧
    ∃ i : Bool, q ∈ includeDisk f h (some i) '' closedBall 0 1

theorem shared_iff (A : BallMatch f (refMiddle m) h (refEnd m)) (q : Attachment f h) :
    Shared f h q ↔ A.ballPoint q ∈ face0 (refPole m).val ∪ face1 (refPole m).val := by
  have inBody (i : Option Bool) : q ∈ includeDisk f h i '' closedBall 0 1 ↔
      A.ballPoint q ∈ body (refPole m).val i := by
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact body_of_representative A i hv
    · intro hz
      obtain ⟨hw,eq⟩ := recover_representative A i q hz
      exact ⟨_,hw,eq⟩
  rw [←mid_inter_end0 norm_refPole,←mid_inter_end1]
  constructor
  · rintro ⟨hm,i,ht⟩
    cases i
    · exact Or.inl ⟨(inBody none).mp hm,(inBody (some false)).mp ht⟩
    · exact Or.inr ⟨(inBody none).mp hm,(inBody (some true)).mp ht⟩
  · rintro (⟨hm,ht⟩|⟨hm,ht⟩)
    · exact ⟨(inBody none).mpr hm,false,(inBody (some false)).mpr ht⟩
    · exact ⟨(inBody none).mpr hm,true,(inBody (some true)).mpr ht⟩

private theorem regular_diffeomorph (e : V ≃ₘ[ℝ] V) (v : V) : RegularAt e v :=
  regularAt_of_leftInverse (e.contMDiff.contDiff.differentiable (by simp) _)
    (e.symm.contMDiff.contDiff.differentiable (by simp) _) (Eventually.of_forall e.symm_apply_apply)

section Material
variable {W B : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m+1)) W]
  [TopologicalSpace B] [ChartedSpace (Ambient ((m+1)-1)) B]
variable (A : BallMatch f (refMiddle m) h (refEnd m))
  (X : Bool → SmoothDiskEmbedding (m+1))
  (E : W ≃ₜ ↥(Attachment.punctured f h X)) (g : ImmersedRegion (m+1) W B)

/-- Test smooth physical readouts only on the original occupied disk
representatives. At a shared point a common expression in the two-sided
reference coordinates is required. Away from shared points the independently
parametrized disks may use different physical maps, and their images may overlap. -/
theorem physical_readouts (raw : Option Bool → V → V)
    (values : ∀ x i v, v ∈ closedBall 0 1 → includeDisk f h i v = (E x).val → raw i v = g.map x)
    (single : ∀ i v, v ∈ closedBall 0 1 → includeDisk f h i v ∈ Attachment.punctured f h X →
      ¬Shared f h (includeDisk f h i v) → ContDiffAt ℝ ∞ (raw i) v ∧ RegularAt (raw i) v)
    (seams : ∀ x, Shared f h (E x).val → HasPhysicalReadout g (A.puncturedPoint X ∘ E) x) :
    ∀ x, HasPhysicalReadout g (A.puncturedPoint X ∘ E) x := by
  let j := A.puncturedPoint X ∘ E
  let k (i : Option Bool) : V → V := raw i ∘ (diskMatch A i).symm
  have eq (i : Option Bool) (x : W) (hx : j x ∈ body (refPole m).val i) :
      k i (readDisk (refPole m).val i (j x)) = g.map x := by
    obtain ⟨hw,hq⟩ := recover_representative A i (E x).val hx
    exact values x i _ hw hq
  have reg (i : Option Bool) (x : W) (hx : j x ∈ body (refPole m).val i)
      (free : ¬Shared f h (E x).val) :
      ContDiffAt ℝ ∞ (k i) (readDisk (refPole m).val i (j x)) ∧
      RegularAt (k i) (readDisk (refPole m).val i (j x)) := by
    obtain ⟨hw,hq⟩ := recover_representative A i (E x).val hx
    have data := single i _ hw (hq.symm ▸ (E x).property) (hq.symm ▸ free)
    exact ⟨data.1.comp _ (diskMatch A i).symm.contMDiff.contDiff.contDiffAt,
      data.2.comp (regular_diffeomorph _ _)⟩
  have free (x : W) (h₀ : j x ∉ face0 (refPole m).val) (h₁ : j x ∉ face1 (refPole m).val) :
      ¬Shared f h (E x).val := fun h => ((shared_iff A _).mp h).elim h₀ h₁
  apply physical_readout_from_three_pieces g norm_refPole
    ((A.isEmbedding_puncturedPoint (X:=X)).continuous.comp E.continuous)
    (fun x => A.ballPoint_mem (E x).val) (k (some false)) (k none) (k (some true))
    (eq (some false)) (eq none) (eq (some true))
  · intro x h0 nf
    apply reg (some false) x h0 (free x nf ?_)
    intro h1
    exact Set.disjoint_left.mp (end0_disjoint_end1 norm_refPole) h0
      (show j x ∈ end1 (refPole m).val from ⟨h1.1,h1.2.le⟩)
  · exact fun x hm f0 f1 => reg none x hm (free x f0 f1)
  · intro x h1 nf
    apply reg (some true) x h1 (free x ?_ nf)
    intro h0
    exact Set.disjoint_left.mp (end0_disjoint_end1 norm_refPole)
      (show j x ∈ end0 (refPole m).val from ⟨h0.1,h0.2.le⟩) h1
  · exact fun x hx => seams x ((shared_iff A _).mpr hx)

end Material
end MaterialReference
end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference.recover_representative,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference.shared_iff,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.MaterialReference.physical_readouts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
