import ExtendibilityPaper.SectionNine.BridgeFrameLinearPath
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The derivative of a local diffeomorphism preserving an occupied
half-space preserves its tangent hyperplane and its inward normal side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Function
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem derivative_side {g : ℝ × V → ℝ × V} (L : (ℝ × V) ≃L[ℝ] (ℝ × V))
    (hD : HasFDerivAt g L.toContinuousLinearMap 0) (hg₀ : g 0=0)
    (hside : ∀ᶠ x in 𝓝 0, x.1≤0 → (g x).1≤0) (v : ℝ × V) (hv : v.1≤0) :
    (L v).1≤0 := by
  let ray := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hd := (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp 0
    ((show HasFDerivAt g L.toContinuousLinearMap (ray 0) by simpa [ray] using hD).comp 0 ray.hasFDerivAt)
  have hh : HasDerivAt (fun t : ℝ => (g (t • v)).1) (L v).1 0 := by
    convert hd.hasDerivAt using 1
    · rfl
    · simp [ray]
  apply le_of_tendsto hh.tendsto_slope_zero_right
  have hn : ∀ᶠ t in 𝓝 (0:ℝ), (t • v).1≤0 → (g (t • v)).1≤0 :=
    (show ContinuousAt ray 0 from ray.continuous.continuousAt) (by rwa [map_zero])
  filter_upwards [nhdsWithin_le_nhds hn,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)] with t ht hpos
  have h := ht (mul_nonpos_of_nonneg_of_nonpos hpos.le hv)
  simpa [hg₀] using mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le) h

/-- Read the positive normal factor and tangential equivalence directly
from a local spatial derivative at a side-preserving material port. -/
theorem derivative_blocks {g : ℝ × V → ℝ × V} (L : (ℝ × V) ≃L[ℝ] (ℝ × V))
    (hD : HasFDerivAt g L.toContinuousLinearMap 0) (hg₀ : g 0=0)
    (hside : ∀ᶠ x in 𝓝 0, x.1≤0 → (g x).1≤0) :
    ∃ (a : ℝ) (B : V ≃L[ℝ] V) (v : V), 0<a ∧
      ∀ x : ℝ × V, L x=(a*x.1,B x.2+x.1 • v) := by
  have hT (y : V) : (L (0,y)).1=0 := by
    apply le_antisymm (derivative_side L hD hg₀ hside (0,y) le_rfl)
    have hz := derivative_side L hD hg₀ hside (-((0:ℝ),y)) (by simp)
    rw [map_neg] at hz
    exact neg_nonpos.mp hz
  let T := (ContinuousLinearMap.snd ℝ ℝ V).comp (L.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ V))
  have hti : Injective T := by
    intro x y h
    exact congrArg Prod.snd (L.injective (Prod.ext ((hT x).trans (hT y).symm) h))
  let B := (LinearEquiv.ofInjectiveEndo T.toLinearMap hti).toContinuousLinearEquiv
  let a := (L (1,0)).1
  let v := (L (1,0)).2
  have he (x : ℝ × V) : L x=(a*x.1,B x.2+x.1 • v) := by
    have hz : x=x.1 • ((1:ℝ),(0:V))+(0,x.2) := by ext <;> simp
    calc L x = x.1 • L (1,0) + L (0,x.2) := by conv_lhs => rw [hz,map_add,map_smul]
         _ = _ := Prod.ext (by simp [hT,a,mul_comm]) (by change x.1 • v+T x.2 = T x.2+x.1 • v; abel)
  have hnn := derivative_side L hD hg₀ hside (-((1:ℝ),(0:V))) (by simp)
  rw [map_neg] at hnn
  have ha : 0≤a := neg_nonpos.mp hnn
  have ha' : a≠0 := by
    obtain ⟨x,hx⟩ := L.surjective (1,(0:V))
    have hx' := congrArg Prod.fst ((he x).symm.trans hx)
    change a*x.1=1 at hx'
    exact fun h => by simp [h] at hx'
  exact ⟨a,B,v,lt_of_le_of_ne ha ha'.symm,he⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
