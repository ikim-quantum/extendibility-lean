import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-! Inverse source maps on a selected region cancel their literal occurrence
coordinate changes. The resulting identity is a partial trace on every
operator, with no state consistency premise. -/

noncomputable section
namespace ExtendibilityPaper.ImmersedConstraints.SourceEmbedding
open FiniteSystem

private theorem cast_basis_apply {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    {s t : Finset Ω} (h : s = t) (ψ : Basis H s) (i : t) :
    (Equiv.cast (congrArg (Basis H) h) ψ) i = ψ ⟨i.val, h ▸ i.property⟩ := by
  subst t
  rfl

private theorem reindex_cast_restriction {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀ i,Fintype (H i)] [∀ i,DecidableEq (H i)] {s t v : Finset Ω}
    (h : s = t) (hs : s ⊆ v) (ht : t ⊆ v) (X : Operator (Basis H v)) :
    (QChannel.reindex (Equiv.cast (congrArg (Basis H) h))).toLinearMap
        ((restriction hs).toLinearMap X) = (restriction ht).toLinearMap X := by
  subst t
  ext i j
  rfl

universe u v w w'
variable {E : Type u} [MetricSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {P : Type w} [TopologicalSpace P] [CompactSpace P]
variable {Q : Type w'} [TopologicalSpace Q] [CompactSpace Q]
variable {s : Source H P} {t : Source H Q}
variable (e : SourceEmbedding s t) (f : SourceEmbedding t s)

omit [CompactSpace P] [CompactSpace Q] in
theorem image_image_of_leftInverseOn (V : Set P)
    (hinv : ∀ x ∈ V, f.map (e.map x) = x) : f.map '' (e.map '' V) = V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simpa only [hinv x hx] using hx
  · intro x hx
    exact ⟨e.map x,⟨x,hx,rfl⟩,hinv x hx⟩

theorem basisEquiv_roundTrip (V : Set P)
    (hinv : ∀ x ∈ V, f.map (e.map x) = x) :
    (f.basisEquiv (e.map '' V)).symm.trans (e.basisEquiv V).symm =
      Equiv.cast (congrArg (Basis s.localBasis)
        (congrArg s.regionSites (image_image_of_leftInverseOn e f V hinv))) := by
  apply Equiv.ext
  intro ψ
  funext i
  rw [Equiv.trans_apply, e.basisEquiv_symm_apply, f.basisEquiv_symm_apply,
    cast_basis_apply (congrArg s.regionSites (image_image_of_leftInverseOn e f V hinv))]
  apply eq_of_heq
  apply congr_arg_heq ψ
  apply Subtype.ext
  apply Subtype.ext
  change (i.val.val.1, f.map (e.map i.val.val.2)) = (i.val.val.1, i.val.val.2)
  rw [hinv i.val.val.2 ((s.mem_regionSites V i.val).mp i.property)]

/-- Two actual inverse source-coordinate readouts on a selected region
equal its direct physical restriction, for every input operator. -/
theorem fromTarget_roundTrip (V W : Set P)
    (hinv : ∀ x ∈ V, f.map (e.map x) = x) (hVW : V ⊆ W)
    (himage : f.map '' (e.map '' V) ⊆ W)
    (X : Operator (s.RegionBasis W)) :
    (e.fromTarget V).toLinearMap
        ((f.fromTarget (e.map '' V)).toLinearMap
          ((s.restriction himage).toLinearMap X)) =
      (s.restriction hVW).toLinearMap X := by
  have hcomp : (e.fromTarget V).toLinearMap
      ((f.fromTarget (e.map '' V)).toLinearMap ((s.restriction himage).toLinearMap X)) =
      (QChannel.reindex
        ((f.basisEquiv (e.map '' V)).symm.trans (e.basisEquiv V).symm)).toLinearMap
        ((s.restriction himage).toLinearMap X) := by
    ext i j
    rfl
  rw [hcomp, basisEquiv_roundTrip e f V hinv]
  exact reindex_cast_restriction
    (congrArg s.regionSites (image_image_of_leftInverseOn e f V hinv))
    (s.regionSites_mono himage) (s.regionSites_mono hVW) X

theorem fromTarget_roundTrip_ancilla (V W : Set P)
    (hinv : ∀ x ∈ V, f.map (e.map x) = x) (hVW : V ⊆ W)
    (himage : f.map '' (e.map '' V) ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × s.RegionBasis W)) :
    ((e.fromTarget V).ancilla A).toLinearMap
        (((f.fromTarget (e.map '' V)).ancilla A).toLinearMap
          (((s.restriction himage).ancilla A).toLinearMap X)) =
      ((s.restriction hVW).ancilla A).toLinearMap X := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (fromTarget_roundTrip e f V W hinv hVW himage (Matrix.bipartiteBlock X i j)) x) y

section DifferentTarget
universe w''
variable {Z : Type w''} [TopologicalSpace Z] [CompactSpace Z]
variable {r : Source H Z} (g : SourceEmbedding t r) (k : SourceEmbedding s r)

omit [CompactSpace P] [CompactSpace Q] [CompactSpace Z] in
/-- The return source may use a different collar width. Only equality of
the actual point maps on the selected region is required. -/
theorem image_image_of_compOn (V : Set P)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x) :
    g.map '' (e.map '' V) = k.map '' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,(hcomp x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.map x,⟨x,hx,rfl⟩,hcomp x hx⟩

theorem basisEquiv_compOn (V : Set P)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x) :
    (g.basisEquiv (e.map '' V)).symm.trans (e.basisEquiv V).symm =
      (Equiv.cast (congrArg (Basis r.localBasis)
        (congrArg r.regionSites (image_image_of_compOn e g k V hcomp)))).trans
        (k.basisEquiv V).symm := by
  apply Equiv.ext
  intro ψ
  funext i
  rw [Equiv.trans_apply, e.basisEquiv_symm_apply, g.basisEquiv_symm_apply,
    Equiv.trans_apply, k.basisEquiv_symm_apply,
    cast_basis_apply (congrArg r.regionSites (image_image_of_compOn e g k V hcomp))]
  apply eq_of_heq
  apply congr_arg_heq ψ
  apply Subtype.ext
  apply Subtype.ext
  change (i.val.val.1, g.map (e.map i.val.val.2)) = (i.val.val.1, k.map i.val.val.2)
  rw [hcomp i.val.val.2 ((s.mem_regionSites V i.val).mp i.property)]

/-- Actual composition of inverse occurrence readouts equals the direct
embedding readout when the source maps compose on the selected subset.
This includes round trips between distinct working collar widths. -/
theorem fromTarget_compOn (V : Set P) (W : Set Z)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x)
    (himage : g.map '' (e.map '' V) ⊆ W) (hK : k.map '' V ⊆ W)
    (X : Operator (r.RegionBasis W)) :
    (e.fromTarget V).toLinearMap
        ((g.fromTarget (e.map '' V)).toLinearMap
          ((r.restriction himage).toLinearMap X)) =
      (k.fromTarget V).toLinearMap ((r.restriction hK).toLinearMap X) := by
  have hc : (e.fromTarget V).toLinearMap
      ((g.fromTarget (e.map '' V)).toLinearMap ((r.restriction himage).toLinearMap X)) =
      (QChannel.reindex
        ((g.basisEquiv (e.map '' V)).symm.trans (e.basisEquiv V).symm)).toLinearMap
        ((r.restriction himage).toLinearMap X) := by
    ext i j
    rfl
  rw [hc, basisEquiv_compOn e g k V hcomp]
  change (k.fromTarget V).toLinearMap
    ((QChannel.reindex (Equiv.cast (congrArg (Basis r.localBasis)
      (congrArg r.regionSites (image_image_of_compOn e g k V hcomp))))).toLinearMap
      ((r.restriction himage).toLinearMap X)) = _
  apply congrArg (k.fromTarget V).toLinearMap
  exact reindex_cast_restriction
    (congrArg r.regionSites (image_image_of_compOn e g k V hcomp))
    (r.regionSites_mono himage) (r.regionSites_mono hK) X

theorem fromTarget_compOn_ancilla (V : Set P) (W : Set Z)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x)
    (himage : g.map '' (e.map '' V) ⊆ W) (hK : k.map '' V ⊆ W)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × r.RegionBasis W)) :
    ((e.fromTarget V).ancilla A).toLinearMap
        (((g.fromTarget (e.map '' V)).ancilla A).toLinearMap
          (((r.restriction himage).ancilla A).toLinearMap X)) =
      ((k.fromTarget V).ancilla A).toLinearMap
        (((r.restriction hK).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (fromTarget_compOn e g k V W hcomp himage hK (Matrix.bipartiteBlock X i j)) x) y

/-- The same composition law with an intermediate physical restriction.
Thus larger host readouts cancel on a smaller region where the actual
source point maps compose, without a global inverse assumption. -/
theorem restriction_fromTarget_compOn (V : Set P) (W : Set Q) (D : Set Z)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x)
    (hVW : e.map '' V ⊆ W) (hWD : g.map '' W ⊆ D) (hK : k.map '' V ⊆ D)
    (X : Operator (r.RegionBasis D)) :
    (e.fromTarget V).toLinearMap
        ((t.restriction hVW).toLinearMap
          ((g.fromTarget W).toLinearMap ((r.restriction hWD).toLinearMap X))) =
      (k.fromTarget V).toLinearMap ((r.restriction hK).toLinearMap X) := by
  rw [g.restriction_fromTarget]
  have hrestrict : (r.restriction (Set.image_mono hVW)).toLinearMap
      ((r.restriction hWD).toLinearMap X) =
      (r.restriction ((Set.image_mono hVW).trans hWD)).toLinearMap X :=
    restriction_comp (H := r.localBasis) (r.regionSites_mono hWD)
      (r.regionSites_mono (Set.image_mono hVW)) X
  rw [hrestrict]
  exact fromTarget_compOn e g k V D hcomp _ hK X

theorem restriction_fromTarget_compOn_ancilla (V : Set P) (W : Set Q) (D : Set Z)
    (hcomp : ∀ x ∈ V, g.map (e.map x) = k.map x)
    (hVW : e.map '' V ⊆ W) (hWD : g.map '' W ⊆ D) (hK : k.map '' V ⊆ D)
    (A : Type*) [Fintype A] [DecidableEq A]
    (X : Operator (A × r.RegionBasis D)) :
    ((e.fromTarget V).ancilla A).toLinearMap
        (((t.restriction hVW).ancilla A).toLinearMap
          (((g.fromTarget W).ancilla A).toLinearMap
            (((r.restriction hWD).ancilla A).toLinearMap X))) =
      ((k.fromTarget V).ancilla A).toLinearMap
        (((r.restriction hK).ancilla A).toLinearMap X) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  exact congrFun (congrFun
    (restriction_fromTarget_compOn e g k V W D hcomp hVW hWD hK
      (Matrix.bipartiteBlock X i j)) x) y

end DifferentTarget

end ExtendibilityPaper.ImmersedConstraints.SourceEmbedding

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.basisEquiv_roundTrip,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_roundTrip,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_roundTrip_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.basisEquiv_compOn,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.fromTarget_compOn_ancilla,
      ``ExtendibilityPaper.ImmersedConstraints.SourceEmbedding.restriction_fromTarget_compOn_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
