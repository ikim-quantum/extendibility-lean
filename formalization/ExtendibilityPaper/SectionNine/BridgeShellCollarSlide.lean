import ExtendibilityPaper.SectionNine.BridgeShellCompactRim
import ExtendibilityPaper.Geometry.SmoothNormalReparametrizationInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth motions of the actual rim across its signed normal cylinder -/
noncomputable section
set_option quotPrecheck false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry SmoothNormalReparametrization
variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient m) N]

/-- A single smooth diffeomorphism of the signed material collar, whose
vertical displacement at every zero-section point is the prescribed height. -/
def rimSlide {b : ℝ} (hb : 0 < b) (k : N → ℝ) (sk : ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ k)
    (bound : ∀ n, |k n|≤b/2) : Diffeomorph ((𝓡 m).prod 𝓘(ℝ,ℝ)) ((𝓡 m).prod 𝓘(ℝ,ℝ)) (N×ℝ) (N×ℝ) ∞ where
  toFun z := (z.1,reparametrize hb (k z.1) z.2)
  invFun z := (z.1,inverse hb (k z.1) z.2)
  left_inv z := by
    refine Prod.ext rfl ?_
    change inverse hb (k z.1) ((homeomorph hb (k z.1) (bound z.1)) z.2)=_
    rw [inverse_eq_homeomorph hb _ (bound _), Homeomorph.symm_apply_apply]
  right_inv z := by
    refine Prod.ext rfl ?_
    change (homeomorph hb (k z.1) (bound z.1)) (inverse hb (k z.1) z.2)=_
    rw [inverse_eq_homeomorph hb _ (bound _), Homeomorph.apply_symm_apply]
  contMDiff_toFun := by
    have kc : ContMDiff ((𝓡 m).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (fun z : N × ℝ => k z.1) := sk.comp contMDiff_fst
    exact contMDiff_fst.prodMk ((contDiff_reparametrize hb).contMDiff.comp
      (kc.prodMk_space contMDiff_snd))
  contMDiff_invFun := by
    apply contMDiff_fst.prodMk
    intro z
    exact (contDiffAt_inverse hb (bound z.1)).contMDiffAt.comp z
      (((sk.comp contMDiff_fst).prodMk_space contMDiff_snd) z)

variable [IsManifold (𝓡 m) ∞ N] [T2Space N] [CompactSpace N]

/-- A smooth height vanishing on a compact set may be extended with
arbitrarily small amplitude, supported inside a prescribed open region,
while agreeing with the original height on a neighborhood of the set. -/
theorem localize_rim_height {D U O : Set N} (compactD : IsCompact D) (openU : IsOpen U)
    (DU : D⊆U) (openO : IsOpen O) (DO : D⊆O) {h : N→ℝ}
    (smooth : ContMDiffOn (𝓡 m) 𝓘(ℝ,ℝ) ∞ h U) (zero : ∀ n∈D, h n=0)
    (nonpos : ∀ n, h n≤0) {a : ℝ} (ha : 0<a) :
    ∃ k : N→ℝ, ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ k ∧ (∀ n, |k n|≤a ∧ k n≤0) ∧
      (∀ n∉O, k n=0) ∧ k =ᶠ[𝓝ˢ D] h := by
  let V := U ∩ O ∩ interior {n | |h n|<a}
  have opV : IsOpen V := (openU.inter openO).inter isOpen_interior
  have DV : D⊆V := by
    intro n hn
    have cont := (smooth n (DU hn)).contMDiffAt (openU.mem_nhds (DU hn))
    exact ⟨⟨DU hn,DO hn⟩,mem_interior_iff_mem_nhds.mpr (cont.continuousAt.abs.eventually
      (Iio_mem_nhds (by simpa only [zero n hn,abs_zero] using ha : |h n|<a)))⟩
  obtain ⟨χ,off,equalsOne,rangeχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 m)
    opV.isClosed_compl compactD.isClosed (Set.disjoint_left.mpr (fun _ hn hd => hn (DV hd))) (n:=⊤)
  let k := fun n => χ n*h n
  have van {n : N} (hn : n∉V) : k =ᶠ[𝓝 n] fun _ => 0 := by
    filter_upwards [off.filter_mono (nhds_le_nhdsSet hn)] with x hx
    simp only [k,hx,zero_mul]
  refine ⟨k,?_,?_,?_,?_⟩
  · intro n
    by_cases hn : n∈V
    · exact (χ.contMDiff n).mul ((smooth n hn.1.1).contMDiffAt (openU.mem_nhds hn.1.1))
    · exact contMDiffAt_const.congr_of_eventuallyEq (van hn)
  · intro n
    by_cases hn : n∈V
    · have small : |h n|<a := interior_subset (s:={n | |h n|<a}) hn.2
      refine ⟨?_,mul_nonpos_of_nonneg_of_nonpos (rangeχ n).1 (nonpos n)⟩
      calc
        |k n| = χ n*|h n| := by simp only [k,abs_mul,abs_of_nonneg (rangeχ n).1]
        _ ≤ 1*|h n| := mul_le_mul_of_nonneg_right (rangeχ n).2 (abs_nonneg _)
        _ ≤ a := by simpa using small.le
    · simp only [(van hn).self_of_nhds,abs_zero,ha.le,le_refl,and_self]
  · exact fun n hn => (van (fun hv => hn hv.1.2)).self_of_nhds
  · filter_upwards [equalsOne] with n hn
    simp only [k,hn,one_mul]

end ExtendibilityPaper.SectionNine.BridgeSpine
