import ExtendibilityPaper.SectionNine.BridgeCapPhysicalPlacement
import ExtendibilityPaper.SectionNine.BridgeCapHandleAttachment

/-! The material quotient with its given attaching maps, realized by a
single embedded cap-and-handle body. All maps on the pieces are specified. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped unitInterval Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)
local notation "B" => RoundBall.Source (m+1)
local notation "T" => unitInterval × RoundBall.Source m

def portSign (i : Bool) : ℝ := if i then 1 else -1
private def endTime (i : Bool) : unitInterval := if i then 1 else 0
def handleCoords (p : T) : P := (2*p.1.val-1,p.2.val)
private def capForm (i : Bool) (p : P) := (p.1-3*portSign i)^2+‖p.2‖^2
private abbrev cylinder (m : ℕ) := Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1

private theorem endpoint (i : Bool) (x : RoundBall.Source m) :
    handleCoords (endTime i,x)=(portSign i,x.val) := by cases i <;> norm_num [handleCoords,endTime,portSign]

private theorem coords_mem (p : T) : handleCoords p ∈ cylinder m :=
  ⟨⟨by dsimp [handleCoords]; linarith [p.1.property.1],
    by dsimp [handleCoords]; linarith [p.1.property.2]⟩,p.2.property⟩

private theorem coords_inj : Injective (@handleCoords m) := by
  intro p q h
  have eq := congrArg Prod.fst h
  exact Prod.ext (Subtype.ext (by change 2*p.1.val-1=2*q.1.val-1 at eq; linarith))
    (Subtype.ext (congrArg Prod.snd h))

private theorem coords_onto {p : P} (h : p ∈ cylinder m) : ∃ q : T, handleCoords q=p := by
  refine ⟨(⟨(p.1+1)/2,by constructor <;> linarith [h.1.1,h.1.2]⟩,⟨p.2,h.2⟩),Prod.ext ?_ rfl⟩
  change 2*((p.1+1)/2)-1=p.1
  ring

private theorem cap_union (p : P) : ((|p.1|-3)^2+‖p.2‖^2≤1) ↔ ∃ i, capForm i p≤1 := by
  constructor
  · by_cases h : 0≤p.1
    · intro hp; exact ⟨true,by simpa [capForm,portSign,abs_of_nonneg h] using hp⟩
    · intro hp; refine ⟨false,?_⟩
      rw [abs_of_neg (lt_of_not_ge h)] at hp
      simp only [capForm,portSign,Bool.false_eq_true,ite_false,mul_neg,mul_one,sub_neg_eq_add]
      nlinarith only [hp]
  · rintro ⟨i,hi⟩
    cases i
    · change (p.1-3*(-1))^2+‖p.2‖^2≤1 at hi
      have neg : p.1≤0 := by nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
      rw [abs_of_nonpos neg]; nlinarith only [hi]
    · change (p.1-3*1)^2+‖p.2‖^2≤1 at hi
      have pos : 0≤p.1 := by nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
      simpa [abs_of_nonneg pos] using hi

private theorem caps_separate {p : P} (hl : capForm false p≤1) (hr : capForm true p≤1) : False := by
  change (p.1-3*(-1))^2+‖p.2‖^2≤1 at hl
  change (p.1-3*1)^2+‖p.2‖^2≤1 at hr
  nlinarith only [hl,hr,sq_nonneg p.1,sq_nonneg ‖p.2‖]

private theorem handle_hits_end (i : Bool) (p : T)
    (hit : capForm i (physicalHandle (handleCoords p))≤1) : p.1=endTime i := by
  have h := coords_mem p
  have meet := physicalHandle_meets_caps (abs_le.mpr h.1) (mem_closedBall_zero_iff.mp h.2)
  cases i
  · have eq := meet.2.mp (by simpa [capForm,portSign] using hit)
    apply Subtype.ext; change p.1.val=0
    change 2*p.1.val-1= -1 at eq; linarith
  · have eq := meet.1.mp (by simpa [capForm,portSign] using hit)
    apply Subtype.ext; change p.1.val=1
    change 2*p.1.val-1=1 at eq; linarith

/-- Compatible placements of the two filled caps descend to a homeomorphism
of the quotient. They need only carry the closed disks onto the respective
physical balls and match the attaching parametrizations. -/
theorem realize_placed_attachment (f : Bool → RoundBall.Source m → S) (A : Bool → V ≃ₘ[ℝ] P)
    (caps : ∀ i z, ((A i z).1-3*portSign i)^2+‖(A i z).2‖^2≤1 ↔ z∈closedBall 0 1)
    (ports : ∀ i (x : RoundBall.Source m), A i (f i x).val=physicalHandle (portSign i,x.val)) :
    ∃ H : Body f ≃ₜ handleBody m,
      (∀ i (x : B), (H (Quot.mk _ (endPiece i x))).val=A i x.val) ∧
      ∀ p : T, (H (Quot.mk _ (handlePiece p))).val=physicalHandle (handleCoords p) := by
  have capEq (i : Bool) (z : V) : capForm i (A i z)≤1 ↔ z∈closedBall 0 1 := caps i z
  have label (i : Bool) (x : RoundBall.Source m) : A i (f i x).val=physicalHandle (handleCoords (endTime i,x)) :=
    (ports i x).trans (congrArg physicalHandle (endpoint i x)).symm
  let into (i : Bool) (x : B) : handleBody m :=
    ⟨A i x.val,Or.inr ((cap_union _).mpr ⟨i,(capEq _ _).mpr x.property⟩)⟩
  let tube (p : T) : handleBody m := ⟨physicalHandle (handleCoords p),Or.inl ⟨_,coords_mem _,rfl⟩⟩
  let raw : Pieces m → handleBody m := Sum.elim (Sum.elim (into false) (into true)) tube
  have onEnd (i : Bool) (x : B) : raw (endPiece i x)=into i x := by cases i <;> rfl
  have seam (a b : Pieces m) (rel : Seam f a b) : raw a=raw b := by
    obtain ⟨i,x,rfl,rfl⟩ := rel
    rw [onEnd]
    exact Subtype.ext (label i x)
  let H : Body f → handleBody m := Quot.lift raw seam
  have cH : Continuous H := by
    have ce (i : Bool) : Continuous (into i) := ((A i).continuous.comp continuous_subtype_val).subtype_mk _
    have cc : Continuous (@handleCoords m) :=
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).prodMk
        (continuous_subtype_val.comp continuous_snd)
    apply continuous_quot_lift
    exact continuous_sum_dom.mpr ⟨continuous_sum_dom.mpr ⟨ce false,ce true⟩,
      (smooth_physicalHandle.continuous.comp cc).subtype_mk _⟩
  have ee (i j : Bool) (x y : B) (same : into i x=into j y) :
      Quot.mk (Seam f) (endPiece i x)=Quot.mk _ (endPiece j y) := by
    have eq : A i x.val=A j y.val := congrArg Subtype.val same
    have left : capForm i (A i x.val)≤1 := (capEq _ _).mpr x.property
    have right : capForm j (A i x.val)≤1 := eq ▸ (capEq _ _).mpr y.property
    have ij : i=j := by
      cases i <;> cases j <;> first | rfl | exact (caps_separate left right).elim | exact (caps_separate right left).elim
    subst j
    rw [show x=y from Subtype.ext ((A i).injective eq)]
  have et (i : Bool) (x : B) (p : T) (same : into i x=tube p) :
      Quot.mk (Seam f) (endPiece i x)=Quot.mk _ (handlePiece p) := by
    have eq : A i x.val=physicalHandle (handleCoords p) := congrArg Subtype.val same
    have atEnd := handle_hits_end i p (eq ▸ (capEq i x.val).mpr x.property)
    have ep : p=(endTime i,p.2) := Prod.ext atEnd rfl
    have face : x=RoundBall.boundaryInclusion _ (f i p.2) :=
      Subtype.ext ((A i).injective (eq.trans ((congrArg (physicalHandle ∘ handleCoords) ep).trans (label i p.2).symm)))
    exact Quot.sound ⟨i,p.2,congrArg (endPiece i) face,congrArg handlePiece ep⟩
  have tt (p q : T) (same : tube p=tube q) : p=q :=
    coords_inj (physicalHandle_injective (coords_mem _) (coords_mem _) (congrArg Subtype.val same))
  have inject : Injective H := by
    intro a b
    induction a using Quot.inductionOn with
    | h x =>
      induction b using Quot.inductionOn with
      | h y =>
        rcases x with (x|x)|x <;> rcases y with (y|y)|y <;> intro eq
        · exact ee false false x y eq
        · exact ee false true x y eq
        · exact et false x y eq
        · exact ee true false x y eq
        · exact ee true true x y eq
        · exact et true x y eq
        · exact (et false y x eq.symm).symm
        · exact (et true y x eq.symm).symm
        · exact congrArg (fun z => Quot.mk _ (handlePiece z)) (tt _ _ eq)
  have onto : Surjective H := by
    rintro ⟨y,hy⟩
    rcases hy with ⟨p,hp,rfl⟩|cap
    · obtain ⟨q,eq⟩ := coords_onto hp
      exact ⟨Quot.mk _ (handlePiece q),Subtype.ext (congrArg physicalHandle eq)⟩
    · obtain ⟨i,hi⟩ := (cap_union _).mp cap
      let z := (A i).symm y
      have back : A i z=y := (A i).apply_symm_apply _
      let x : B := ⟨z,(capEq i z).mp (back ▸ hi)⟩
      exact ⟨Quot.mk _ (endPiece i x),(onEnd i x).trans (Subtype.ext back)⟩
  let e := (Equiv.ofBijective H ⟨inject,onto⟩).toHomeomorphOfContinuousClosed cH cH.isClosedMap
  exact ⟨e,fun i x => congrArg Subtype.val (onEnd i x),fun _ => rfl⟩

/-- Realize the actual quotient, using the given parametrization pointwise
on both faces, including the rims. Away from the identifications the handle
retains its material coordinates and each cap is placed by an ambient
diffeomorphism. -/
theorem realize_handle_attachment [NeZero m] (f : Bool → RoundBall.Source m → S)
    (smooth : ∀ i, ContMDiff (𝓡∂ m) (𝓡 m) ∞ (f i)) (inj : ∀ i, Injective (f i))
    (regular : ∀ i x, Injective (mfderiv (𝓡∂ m) (𝓡 m) (f i) x)) :
    ∃ (A : Bool → V ≃ₘ[ℝ] P) (H : Body f ≃ₜ handleBody m),
      (∀ i z, ((A i z).1-3*portSign i)^2+‖(A i z).2‖^2=‖z‖^2) ∧
      (∀ i (x : B), (H (Quot.mk _ (endPiece i x))).val=A i x.val) ∧
      ∀ p : T, (H (Quot.mk _ (handlePiece p))).val=physicalHandle (handleCoords p) := by
  choose A r h hr sh ext shape place using fun i =>
    place_cap_at_physical_port (f i) (smooth i) (inj i) (regular i) (portSign i)
      (by cases i <;> norm_num [portSign])
  have label (i : Bool) (x : RoundBall.Source m) : A i (f i x).val=physicalHandle (handleCoords (endTime i,x)) := by
    rw [endpoint,←ext i x,place i _ (closedBall_subset_closedBall (hr i).le x.property)]
  have capEq (i : Bool) (z : V) : capForm i (A i z)≤1 ↔ z∈closedBall 0 1 := by
    rw [capForm,shape,mem_closedBall_zero_iff]
    simpa only [one_pow] using sq_le_sq₀ (norm_nonneg z) zero_le_one
  obtain ⟨H,onEnd,onTube⟩ := realize_placed_attachment f A capEq (fun i x =>
    (label i x).trans (congrArg physicalHandle (endpoint i x)))
  exact ⟨A,H,shape,onEnd,onTube⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
