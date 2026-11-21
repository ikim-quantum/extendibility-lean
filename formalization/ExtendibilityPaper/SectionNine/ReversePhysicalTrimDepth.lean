import ExtendibilityPaper.Geometry.DiskVerticalCompression
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smoothly move a marked cut face to a prescribed depth. A whole
two-sided window translates rigidly, and all deeper material past the
chosen cutoff remains fixed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Metric Topology Function
open scoped ContDiff Manifold NNReal
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open Geometry

theorem exists_trim_depth {δ w b : ℝ} (hδ : 0<δ) (hw : 0<w) (hb : δ+w<b) :
    ∃ h : ℝ ≃ₘ[ℝ] ℝ, StrictMono h ∧ (∀ x∈Icc (-w) w, h x = x+δ) ∧
      (∀ x, b≤|x| → h x=x) ∧ h '' Ici 0=Ici δ := by
  let χ : ContDiffBump (0:ℝ) := ⟨δ+w,b,by linarith,hb⟩
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
    (χ.contDiff : ContDiff ℝ ∞ χ) (by simp)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*δ*(L:ℝ)+1)
  have hn₀ : 0<(n:ℝ) := by nlinarith [mul_nonneg hδ.le L.coe_nonneg]
  let s : ℝ := δ/(n:ℝ)
  have hs : 0<s := div_pos hδ hn₀
  let g (x:ℝ) := x+s*χ x
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul χ.contDiff)
  have hlip : LipschitzWith (1/2) (fun x => g x-x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [g,add_sub_cancel_left,Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hs]
    change s*|χ x-χ y| ≤ (1/2:ℝ)*|x-y|
    have coeff : s*(L:ℝ)≤1/2 := by
      dsimp only [s]
      rw [div_mul_eq_mul_div,div_le_iff₀ hn₀]
      linarith
    calc
      s*|χ x-χ y| ≤ s*((L:ℝ)*|x-y|) := mul_le_mul_of_nonneg_left (hL.dist_le_mul x y) hs.le
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right coeff (abs_nonneg _)
  let D := perturbationDiffeomorph g (by norm_num : (1/2:ℝ≥0)<1) hlip hg
  let h := DiskVerticalCompression.repeatFamily (fun _ => D) n 0
  have sn : (n:ℝ)*s=δ := by dsimp only [s]; field_simp
  have shift (x : ℝ) (hx : x∈Icc (-w) w) : h x=x+δ := by
    have iter (j : ℕ) (hj : j≤n) : (D^[j]) x=x+j*s := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj₀ := Nat.le_of_succ_le hj
        have ht : (j:ℝ)*s≤δ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj₀) hs.le).trans_eq sn
        have hz : x+(j:ℝ)*s∈closedBall (0:ℝ) (δ+w) := by
          rw [Real.closedBall_eq_Icc]
          constructor
          · linarith [hx.1,mul_nonneg (Nat.cast_nonneg j (α:=ℝ)) hs.le]
          · linarith [hx.2]
        rw [Function.iterate_succ_apply',ih hj₀]
        change x+j*s+s*χ (x+j*s)=_
        rw [χ.one_of_mem_closedBall hz,mul_one,Nat.cast_succ]
        ring
    dsimp only [h]
    rw [DiskVerticalCompression.repeatFamily_apply,iter n le_rfl,sn]
  have fix (x : ℝ) (hx : b≤|x|) : h x=x := by
    dsimp only [h]
    rw [DiskVerticalCompression.repeatFamily_apply]
    apply Function.iterate_fixed
    change x+s*χ x=x
    have hh : χ.rOut≤dist x 0 := by simpa [Real.dist_eq] using hx
    rw [χ.zero_of_le_dist hh,mul_zero,add_zero]
  have mono : StrictMono h := by
    rcases h.continuous.strictMono_of_inj h.injective with m|m
    · exact m
    · have hb₀ : 0<b := by linarith
      have := m (show b<b+1 by linarith)
      rw [fix b (le_abs_self _),fix (b+1) (by linarith [le_abs_self (b+1)])] at this
      linarith
  have hz := shift 0 (show (0:ℝ)∈Icc (-w) w from ⟨by linarith,hw.le⟩)
  simp only [zero_add] at hz
  refine ⟨h,mono,shift,fix,?_⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hz ▸ mono.monotone hx
  · intro hy
    obtain ⟨x,rfl⟩ := h.surjective y
    exact ⟨x,mono.le_iff_le.mp (hz.symm ▸ hy),rfl⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_trim_depth do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
