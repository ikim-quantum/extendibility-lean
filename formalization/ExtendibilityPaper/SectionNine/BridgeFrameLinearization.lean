import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-! Reduction of a smooth material tube germ to its transverse first jet.
The core and its complete differential stay fixed pointwise. Compactness of
the parameter square supplies a single positive disk radius for all slices. -/
noncomputable section
open Set Metric
open scoped ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The affine transverse disk in the frame of the original tube at its core. -/
def transverseJet (g : ℝ × V → F) (x : ℝ × V) : F :=
  g (x.1,0) + fderiv ℝ g (x.1,0) (0,x.2)

theorem smooth_transverseJet {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (transverseJet g) := by
  have hP : ContDiff ℝ ∞ (fun x : ℝ × V => (x.1,(0:V))) := contDiff_fst.prodMk contDiff_const
  exact (hg.comp hP).add (((hg.fderiv_right (by simp)).comp hP).clm_apply
    (contDiff_const.prodMk contDiff_snd))

theorem transverseJet_core (g : ℝ × V → F) (s : ℝ) : transverseJet g (s,0)=g (s,0) := by
  change g (s,0) + fderiv ℝ g (s,0) 0 = _
  rw [map_zero,add_zero]

/-- The jet retains both the axial and transverse differential. -/
theorem derivative_transverseJet_core {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (s : ℝ) :
    HasFDerivAt (transverseJet g) (fderiv ℝ g (s,0)) (s,0) := by
  let P := (ContinuousLinearMap.fst ℝ ℝ V).prod (0 : ℝ × V →L[ℝ] V)
  let T := (0 : ℝ × V →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ V)
  have hP : P (s,0)=(s,0) := rfl
  have hT : T (s,0)=0 := rfl
  have hD := (((hg.fderiv_right (m := ∞) (by simp)).comp P.contDiff).differentiable
    (by simp) (s,0)).hasFDerivAt
  have h := (((hg.differentiable (by simp) (P (s,0))).hasFDerivAt.comp (s,0) P.hasFDerivAt).add
    (hD.clm_apply (T.hasFDerivAt (x := (s,0)))))
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp only [Function.comp_apply,hP,hT,map_zero,add_zero,add_apply,ContinuousLinearMap.comp_apply]
  rw [←map_add]
  exact congrArg (fderiv ℝ g (s,0)) (Prod.ext (by simp [P,T]) (by simp [P,T]))

/-- Straight interpolation with the transverse jet fixes every affine
attachment collar exactly, on its whole domain of agreement. -/
def linearize (g : ℝ × V → F) (t : ℝ) (x : ℝ × V) : F :=
  g x + t • (transverseJet g x-g x)

theorem smooth_linearize {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => linearize g z.1 z.2) :=
  (hg.comp contDiff_snd).add (contDiff_fst.smul
    (((smooth_transverseJet hg).comp contDiff_snd).sub (hg.comp contDiff_snd)))

@[simp] theorem linearize_zero (g : ℝ × V → F) (x : ℝ × V) : linearize g 0 x=g x := by
  simp [linearize]

@[simp] theorem linearize_one (g : ℝ × V → F) (x : ℝ × V) :
    linearize g 1 x=transverseJet g x := by simp [linearize]

theorem linearize_fixed {g : ℝ × V → F} {x : ℝ × V} (hx : transverseJet g x=g x) (t : ℝ) :
    linearize g t x=g x := by simp [linearize,hx]

theorem derivative_linearize_core {g : ℝ × V → F} (hg : ContDiff ℝ ∞ g) (t s : ℝ) :
    fderiv ℝ (linearize g t) (s,0)=fderiv ℝ g (s,0) := by
  have h := (hg.differentiable (by simp) (s,0)).hasFDerivAt
  change fderiv ℝ (g + t • (transverseJet g - g)) (s,0) = _
  simpa only [sub_self,smul_zero,add_zero] using
    (h.add (((derivative_transverseJet_core hg s).sub h).const_smul t)).fderiv

/-- Uniform thickening of a regular family of material cores. One radius
works across both the homotopy and the entire axial interval. -/
theorem exists_regular_width_of_continuous_derivative [FiniteDimensional ℝ V] {H : ℝ → ℝ × V → F}
    (hD : Continuous (fun z : ℝ × (ℝ × V) => fderiv ℝ (H z.1) z.2))
    (hcore : ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1,
      Function.Injective (fderiv ℝ (H t) (s,0))) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (H t) (s,y)) := by
  let D (z : ℝ × (ℝ × V)) := fderiv ℝ (H z.1) z.2
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ ({0} : Set V))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  obtain ⟨ε,hε,hsub⟩ := hK.exists_cthickening_subset_open
    (ContinuousLinearMap.isOpen_injective.preimage hD)
    (show K ⊆ D ⁻¹' {L | Function.Injective L} by
      rintro ⟨t,s,y⟩ ⟨ht,hs,hy⟩
      obtain rfl : y=0 := hy
      exact hcore t ht s hs)
  refine ⟨ε,hε,fun t ht s hs y hy => hsub (mem_cthickening_of_dist_le (t,s,y) (t,s,0) _ _
    ⟨ht,hs,rfl⟩ ?_)⟩
  simpa [Prod.dist_eq, max_eq_right (norm_nonneg y)] using hy

/-- Uniform thickening of a regular family of material cores. One radius
works across both the homotopy and the entire axial interval. -/
theorem exists_regular_width [FiniteDimensional ℝ V] {H : ℝ → ℝ × V → F}
    (hH : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => H z.1 z.2))
    (hcore : ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1,
      Function.Injective (fderiv ℝ (H t) (s,0))) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (H t) (s,y)) := by
  let D (z : ℝ × (ℝ × V)) := fderiv ℝ (H z.1) z.2
  have hsmooth : ContDiff ℝ ∞ (fun p : (ℝ × (ℝ × V)) × (ℝ × V) => H p.1.1 p.2) :=
    hH.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hD : ContDiff ℝ ∞ D := hsmooth.fderiv contDiff_snd (by simp)
  exact exists_regular_width_of_continuous_derivative hD.continuous hcore

/-- An arbitrary smooth immersion near its compact core deforms to its
actual framed first jet on a positive uniform tube, relative to any material
set on which it already equals that jet. -/
theorem regular_linearization [FiniteDimensional ℝ V] {g : ℝ × V → F}
    (hg : ContDiff ℝ ∞ g) (hreg : ∀ s∈Icc (0:ℝ) 1, Function.Injective (fderiv ℝ g (s,0))) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (linearize g t) (s,y)) :=
  exists_regular_width (smooth_linearize hg) (fun t _ s hs => by
    rw [derivative_linearize_core hg]; exact hreg s hs)

/-- Thicken a moving framed core by its transverse linear map at each point. -/
def framedTube (c : ℝ → ℝ → F) (L : ℝ → ℝ → V →L[ℝ] F) (t : ℝ) (x : ℝ × V) :=
  c t x.1 + L t x.1 x.2

theorem smooth_framedTube {c : ℝ → ℝ → F} {L : ℝ → ℝ → V →L[ℝ] F}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) (hL : ContDiff ℝ ∞ (Function.uncurry L)) :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => framedTube c L z.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × V) => (z.1,z.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact (hc.comp h).add ((hL.comp h).clm_apply (contDiff_snd.comp contDiff_snd))

/-- The complete frame on the core consists of its actual velocity and the
specified transverse map. Its injectivity is the dimension-free rank condition. -/
def coreFrame (c : ℝ → ℝ → F) (L : ℝ → ℝ → V →L[ℝ] F) (t s : ℝ) : ℝ × V →L[ℝ] F :=
  (fderiv ℝ (c t) s).comp (ContinuousLinearMap.fst ℝ ℝ V) +
    (L t s).comp (ContinuousLinearMap.snd ℝ ℝ V)

theorem derivative_framedTube_core {c : ℝ → ℝ → F} {L : ℝ → ℝ → V →L[ℝ] F}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) (hL : ContDiff ℝ ∞ (Function.uncurry L))
    (t s : ℝ) : fderiv ℝ (framedTube c L t) (s,0) = coreFrame c L t s := by
  have hct : ContDiff ℝ ∞ (c t) := hc.comp (contDiff_const.prodMk contDiff_id)
  have hLt : ContDiff ℝ ∞ (fun x : ℝ × V => L t x.1) :=
    hL.comp (contDiff_const.prodMk contDiff_fst)
  have h := (((hct.differentiable (by simp) s).hasFDerivAt.comp (s,(0:V)) hasFDerivAt_fst).add
    ((hLt.differentiable (by simp) (s,0)).hasFDerivAt.clm_apply hasFDerivAt_snd)).fderiv
  exact h.trans (by simp [coreFrame])

/-- Construct a full regular homotopy from positions and frames satisfying
the rank condition only on the core, with one disk width for every time and
axial coordinate. Boundary-disk maps are literally the affine lifts. -/
theorem regular_framedTube [FiniteDimensional ℝ V] {c : ℝ → ℝ → F} {L : ℝ → ℝ → V →L[ℝ] F}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) (hL : ContDiff ℝ ∞ (Function.uncurry L))
    (hframe : ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, Function.Injective (coreFrame c L t s)) :
    ∃ ε>0, ∀ t∈Icc (0:ℝ) 1, ∀ s∈Icc (0:ℝ) 1, ∀ y : V, ‖y‖≤ε →
      Function.Injective (fderiv ℝ (framedTube c L t) (s,y)) :=
  exists_regular_width (smooth_framedTube hc hL) (fun t ht s hs => by
    rw [derivative_framedTube_core hc hL]; exact hframe t ht s hs)

end ExtendibilityPaper.SectionNine.BridgeFrame
