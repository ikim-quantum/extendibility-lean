import ExtendibilityPaper.Geometry.CompactFiberShrink
import Mathlib.Topology.Homotopy.Basic

/-! # A smooth isotopy through compactly supported fiber shrinks

The time parameter changes the shrink factor smoothly from one to the
prescribed positive factor. Every time slice is an actual global smooth
diffeomorphism, and every slice fixes the same exterior region.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy

/-- The factor is constant before time zero and after time one. -/
def factor (k u : ℝ) : ℝ := 1-(1-k)*Real.smoothTransition u

theorem le_factor {k : ℝ} (hk1 : k≤1) (u : ℝ) : k≤factor k u := by
  have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one u)
    (sub_nonneg.mpr hk1)
  unfold factor
  nlinarith

theorem factor_le_one {k : ℝ} (hk1 : k≤1) (u : ℝ) : factor k u≤1 := by
  have h := mul_nonneg (sub_nonneg.mpr hk1) (Real.smoothTransition.nonneg u)
  unfold factor
  linarith

theorem factor_pos {k : ℝ} (hk : 0<k) (hk1 : k≤1) (u : ℝ) : 0<factor k u :=
  hk.trans_le (le_factor hk1 u)

theorem factor_of_nonpos (k : ℝ) {u : ℝ} (hu : u≤0) : factor k u=1 := by
  simp [factor,Real.smoothTransition.zero_of_nonpos hu]

theorem factor_of_one_le (k : ℝ) {u : ℝ} (hu : 1≤u) : factor k u=k := by
  simp [factor,Real.smoothTransition.one_of_one_le hu]

@[simp] theorem factor_zero (k : ℝ) : factor k 0=1 := factor_of_nonpos k le_rfl

@[simp] theorem factor_one (k : ℝ) : factor k 1=k := factor_of_one_le k le_rfl

theorem contDiff_factor (k : ℝ) : ContDiff ℝ ∞ (factor k) :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

theorem contDiff_factor_joint :
    ContDiff ℝ ∞ (fun p : ℝ×ℝ => factor p.1 p.2) :=
  contDiff_const.sub ((contDiff_const.sub contDiff_fst).mul
    (Real.smoothTransition.contDiff.comp contDiff_snd))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The joint forward formula is defined for all real times and factors. -/
def familyMap (k b u : ℝ) (p : E×ℝ) : E×ℝ :=
  CompactFiberShrink.fiberMap (factor k u) b p

theorem contDiff_familyMap_joint (k b : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ×(E×ℝ) => familyMap k b p.1 p.2) :=
  (CompactFiberShrink.contDiff_fiberMap_joint b).comp
    (((contDiff_factor k).comp contDiff_fst).prodMk contDiff_snd)

theorem familyMap_of_nonpos (k b : ℝ) {u : ℝ} (hu : u≤0) (p : E×ℝ) :
    familyMap k b u p=p := by
  simp [familyMap,factor_of_nonpos k hu]

theorem familyMap_of_one_le (k b : ℝ) {u : ℝ} (hu : 1≤u) (p : E×ℝ) :
    familyMap k b u p=CompactFiberShrink.fiberMap k b p := by
  rw [familyMap,factor_of_one_le k hu]

@[simp] theorem familyMap_zero (k b : ℝ) (p : E×ℝ) : familyMap k b 0 p=p := by
  simp [familyMap]

@[simp] theorem familyMap_one (k b : ℝ) (p : E×ℝ) :
    familyMap k b 1 p=CompactFiberShrink.fiberMap k b p := by simp [familyMap]

theorem familyMap_eq_of_not_mem (k u : ℝ) {b : ℝ} (hb : 0<b) {p : E×ℝ}
    (hp : p ∉ closedBall (0:E) 2 ×ˢ Icc (-b) b) : familyMap k b u p=p :=
  CompactFiberShrink.fiberMap_eq_of_not_mem (factor k u) hb hp

@[simp] theorem familyMap_snd (k b u : ℝ) (p : E×ℝ) :
    (familyMap k b u p).2=p.2 := rfl

variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {k : ℝ} (hk : 0<k) (hk1 : k≤1) (b : ℝ)

/-- Every real time has an actual global smooth inverse. -/
def diffeomorph (u : ℝ) :
    Diffeomorph 𝓘(ℝ,E×ℝ) 𝓘(ℝ,E×ℝ) (E×ℝ) (E×ℝ) ∞ :=
  CompactFiberShrink.diffeomorph (factor_pos hk hk1 u) (factor_le_one hk1 u) b

@[simp] theorem diffeomorph_apply (u : ℝ) (p : E×ℝ) :
    diffeomorph hk hk1 b u p=familyMap k b u p := rfl

/-- Joint smoothness of the actual time-indexed diffeomorphisms. -/
theorem contDiff_diffeomorph_joint :
    ContDiff ℝ ∞ (fun p : ℝ×(E×ℝ) => diffeomorph hk hk1 b p.1 p.2) :=
  contDiff_familyMap_joint k b

@[simp] theorem diffeomorph_zero (p : E×ℝ) : diffeomorph hk hk1 b 0 p=p :=
  familyMap_zero k b p

@[simp] theorem diffeomorph_one (p : E×ℝ) :
    diffeomorph hk hk1 b 1 p=CompactFiberShrink.diffeomorph hk hk1 b p :=
  familyMap_one k b p

theorem diffeomorph_eq_of_not_mem (hb : 0<b) (u : ℝ) {p : E×ℝ}
    (hp : p ∉ closedBall (0:E) 2 ×ˢ Icc (-b) b) : diffeomorph hk hk1 b u p=p :=
  familyMap_eq_of_not_mem k u hb hp

/-- Every intermediate central disk has precisely its stated radius. -/
theorem image_closedDisk (u : ℝ) :
    diffeomorph (E:=E) hk hk1 b u '' (closedBall (0:E) 1 ×ˢ ({0}:Set ℝ)) =
      closedBall (0:E) (factor k u) ×ˢ ({0}:Set ℝ) :=
  CompactFiberShrink.image_closedDisk (factor_pos hk hk1 u) (factor_le_one hk1 u) b

/-- A continuous homotopy with the same actual diffeomorphisms as time slices. -/
def homotopy : ContinuousMap.Homotopy (ContinuousMap.id (E×ℝ))
    ⟨CompactFiberShrink.fiberMap k b,(CompactFiberShrink.contDiff_fiberMap k b).continuous⟩ where
  toFun p := familyMap k b (p.1:ℝ) p.2
  continuous_toFun := by
    have hp : Continuous (fun p : unitInterval×(E×ℝ) => ((p.1:ℝ),p.2)) :=
      continuous_fst.subtype_val.prodMk continuous_snd
    exact Continuous.comp
      (g:=fun p : ℝ×(E×ℝ) => familyMap k b p.1 p.2)
      (f:=fun p : unitInterval×(E×ℝ) => ((p.1:ℝ),p.2))
      (contDiff_familyMap_joint (E:=E) k b).continuous hp
  map_zero_left := familyMap_zero k b
  map_one_left := familyMap_one k b

@[simp] theorem homotopy_apply (u : unitInterval) (p : E×ℝ) :
    homotopy (E:=E) (k:=k) b (u,p)=diffeomorph hk hk1 b (u:ℝ) p := rfl

end ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.le_factor,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.factor_le_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.factor_pos,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.factor_of_nonpos,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.factor_of_one_le,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.contDiff_factor_joint,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.contDiff_familyMap_joint,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.familyMap_zero,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.familyMap_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.familyMap_eq_of_not_mem,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.diffeomorph_apply,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.contDiff_diffeomorph_joint,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.diffeomorph_zero,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.diffeomorph_one,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.diffeomorph_eq_of_not_mem,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.image_closedDisk,
      ``ExtendibilityPaper.Geometry.CompactFiberShrinkIsotopy.homotopy_apply] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
