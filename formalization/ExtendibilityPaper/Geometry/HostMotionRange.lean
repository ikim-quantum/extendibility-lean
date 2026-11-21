import ExtendibilityPaper.Geometry.DoubledCompactSourceDescend
import Mathlib.Topology.Constructions

/-! # Exact range of a paired motion of the actual labeled host

The complement description is an equality of the actual descended range.
It does not identify the intersection of the two moved holes as a ball.
On any window fixed by both ambient equivalences, the physical map and its
range remain literally unchanged, as does its frontier on an open window.
-/
noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry.DoubledCompactSource
variable {E Y : Type*} [MetricSpace E]
variable {A B G X U V W : Set E}

/-- The descended map retains both native images. Compatibility concerns
actual identified source points, not all physical intersections. -/
theorem range_descend (fA : A→Y) (fB : B→Y)
    (h : ∀x y,left A B G x=right A B G y→fA x=fB y) :
    range (descend (G:=G) fA fB)=range fA ∪ range fB := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    rcases exists_copy x with ⟨u,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inl ⟨u,(descend_left fA fB h u).symm⟩
    · exact Or.inr ⟨v,(descend_right fA fB h v).symm⟩
  · rintro (⟨u,rfl⟩ | ⟨v,rfl⟩)
    · exact ⟨left A B G u,descend_left fA fB h u⟩
    · exact ⟨right A B G v,descend_right fA fB h v⟩

/-- The same range formula expressed through the two ambient maps. -/
theorem range_descend_ambient (P Q : E→E)
    (h : ∀x:A,∀y:B,left A B G x=right A B G y→P x.val=Q y.val) :
    range (descend (G:=G) (fun x:A=>P x.val) (fun x:B=>Q x.val))=
      P '' A ∪ Q '' B := by
  rw [range_descend _ _ h]
  congr 1 <;> ext z <;> simp

/-- The actual missing region is the intersection of the two moved holes.
Neither connectedness nor ball topology of this intersection is asserted. -/
theorem range_descend_complements (P Q : E≃E)
    (hPX : P '' X=X) (hQX : Q '' X=X)
    (h : ∀x:↥(X\U),∀y:↥(X\V),
      left (X\U) (X\V) G x=right (X\U) (X\V) G y→P x.val=Q y.val) :
    range (descend (G:=G) (fun x:↥(X\U)=>P x.val) (fun x:↥(X\V)=>Q x.val))=
      X\(P '' U ∩ Q '' V) := by
  rw [range_descend_ambient _ _ h,Set.image_sdiff P.injective,Set.image_sdiff Q.injective,hPX,hQX]
  ext z
  simp only [mem_union,mem_sdiff,mem_inter_iff]
  tauto

/-- Native hole boundaries are retained; the removed set is the intersection
of the images of the actual open hole interiors. -/
theorem range_descend_hole_complements (P Q : E≃E) (Hplus Hminus : Set E)
    (hPX : P '' X=X) (hQX : Q '' X=X)
    (h : ∀x:↥(X\interior Hplus),∀y:↥(X\interior Hminus),
      left (X\interior Hplus) (X\interior Hminus) G x=
        right (X\interior Hplus) (X\interior Hminus) G y→P x.val=Q y.val) :
    range (descend (G:=G) (fun x:↥(X\interior Hplus)=>P x.val)
      (fun x:↥(X\interior Hminus)=>Q x.val))=
      X\(P '' interior Hplus ∩ Q '' interior Hminus) :=
  range_descend_complements P Q hPX hQX h

/-- For ambient homeomorphisms the same endpoint is the literal closed
outer region minus the interior of the actual moved closed-hole intersection. -/
theorem range_descend_closed_holes (P Q : E≃ₜE) (Hplus Hminus : Set E)
    (hPX : P '' X=X) (hQX : Q '' X=X)
    (h : ∀x:↥(X\interior Hplus),∀y:↥(X\interior Hminus),
      left (X\interior Hplus) (X\interior Hminus) G x=
        right (X\interior Hplus) (X\interior Hminus) G y→P x.val=Q y.val) :
    range (descend (G:=G) (fun x:↥(X\interior Hplus)=>P x.val)
      (fun x:↥(X\interior Hminus)=>Q x.val))=
      X\interior (P '' Hplus ∩ Q '' Hminus) := by
  calc
    _=X\(P '' interior Hplus ∩ Q '' interior Hminus) :=
      range_descend_hole_complements P.toEquiv Q.toEquiv Hplus Hminus hPX hQX h
    _=_ := by rw [interior_inter,←P.image_interior,←Q.image_interior]

/-- Compactness of the actual missing closed intersection requires no
unproved ball or annulus identification. -/
theorem isCompact_moved_hole_intersection (P Q : E≃ₜE) {Hplus Hminus : Set E}
    (hplus : IsCompact Hplus) (hminus : IsCompact Hminus) :
    IsCompact (P '' Hplus ∩ Q '' Hminus) :=
  (hplus.image P.continuous).inter_right (hminus.image Q.continuous).isClosed

/-- On a common fixed window the descended map is exactly the original
physical projection, including its source occurrences. -/
theorem descend_eq_physical_on_window (P Q : E→E)
    (h : ∀x:A,∀y:B,left A B G x=right A B G y→P x.val=Q y.val)
    (hP : ∀x∈W,P x=x) (hQ : ∀x∈W,Q x=x) :
    EqOn (descend (G:=G) (fun x:A=>P x.val) (fun x:B=>Q x.val))
      (physical A B G) ((physical A B G) ⁻¹' W) := by
  intro z hz
  rcases exists_copy z with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · rw [descend_left _ _ h,physical_left]
    exact hP x.val hz
  · rw [descend_right _ _ h,physical_right]
    exact hQ x.val hz

omit [MetricSpace E] in
private theorem image_inter_fixed_window (P : E≃E) (hP : ∀x∈W,P x=x) :
    (P '' A) ∩ W=A∩W := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,hxz⟩,hz⟩
    have he : x=z := P.injective (hxz.trans (hP z hz).symm)
    exact ⟨he ▸ hx,hz⟩
  · rintro ⟨hz,hW⟩
    exact ⟨⟨z,hz,hP z hW⟩,hW⟩

/-- Injectivity of the native ambient motions prevents points outside the
fixed window from entering it. Thus the range there is also unchanged. -/
theorem range_descend_inter_fixed_window (P Q : E≃E)
    (h : ∀x:A,∀y:B,left A B G x=right A B G y→P x.val=Q y.val)
    (hP : ∀x∈W,P x=x) (hQ : ∀x∈W,Q x=x) :
    range (descend (G:=G) (fun x:A=>P x.val) (fun x:B=>Q x.val)) ∩ W=
      (A∪B)∩W := by
  rw [range_descend_ambient _ _ h,union_inter_distrib_right,
    image_inter_fixed_window P hP,image_inter_fixed_window Q hQ,
    ←union_inter_distrib_right]

/-- In an open fixed exterior window the actual physical boundary is unchanged. -/
theorem frontier_range_descend_inter_fixed_window (P Q : E≃E)
    (h : ∀x:A,∀y:B,left A B G x=right A B G y→P x.val=Q y.val)
    (hP : ∀x∈W,P x=x) (hQ : ∀x∈W,Q x=x) (hW : IsOpen W) :
    frontier (range (descend (G:=G) (fun x:A=>P x.val) (fun x:B=>Q x.val))) ∩ W=
      frontier (A∪B)∩W := by
  rw [←frontier_inter_open_inter hW,range_descend_inter_fixed_window P Q h hP hQ,
    frontier_inter_open_inter hW]

/-- If the original native pieces fill the outer region on the fixed window,
the moved host has precisely the outer region's boundary on that window. -/
theorem frontier_range_descend_inter_outer_window (P Q : E≃E)
    (h : ∀x:A,∀y:B,left A B G x=right A B G y→P x.val=Q y.val)
    (hP : ∀x∈W,P x=x) (hQ : ∀x∈W,Q x=x) (hW : IsOpen W)
    (houter : (A∪B)∩W=X∩W) :
    frontier (range (descend (G:=G) (fun x:A=>P x.val) (fun x:B=>Q x.val))) ∩ W=
      frontier X∩W := by
  rw [frontier_range_descend_inter_fixed_window P Q h hP hQ hW,
    ←frontier_inter_open_inter hW,houter,frontier_inter_open_inter hW]

end ExtendibilityPaper.Geometry.DoubledCompactSource

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend_ambient,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend_complements,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend_hole_complements,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend_closed_holes,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.isCompact_moved_hole_intersection,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.descend_eq_physical_on_window,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.range_descend_inter_fixed_window,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.frontier_range_descend_inter_fixed_window,
      ``ExtendibilityPaper.Geometry.DoubledCompactSource.frontier_range_descend_inter_outer_window] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
