import ExtendibilityPaper.SectionNine.BridgeCapPrescribedFace
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The normal derivative of a change of collared attaching coordinates.
Its sign follows from agreement of the chosen sides, including at rim
points, before applying a collar-germ extension theorem. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)

private theorem chart_derivative_inj (e : OpenPartialHomeomorph P P)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target)
    {p : P} (hp : p∈e.source) : Injective (fderiv ℝ e p) := by
  have forward := (se.contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)
  have back := (si.contDiffAt (e.open_target.mem_nhds (e.map_source hp))).differentiableAt (by simp)
  have idNear : e.symm ∘ e =ᶠ[𝓝 p] id := mem_of_superset (e.open_source.mem_nhds hp) (fun _ h => e.left_inv h)
  have D := (back.hasFDerivAt.comp p forward.hasFDerivAt).unique ((hasFDerivAt_id p).congr_of_eventuallyEq idNear)
  intro v w eq
  have action (z : P) := congrArg (fun L : P →L[ℝ] P => L z) D
  exact (action v).symm.trans ((congrArg (fderiv ℝ e.symm (e p)) eq).trans (action w))

private theorem collar_normal_pos {C : P → P} {U : Set P} (op : IsOpen U)
    (plane : ∀ x, (0,x)∈U → C (0,x)=(0,x)) (side : ∀ p∈U, 0<p.1 → 0<(C p).1)
    (x : E) (hx : (0,x)∈U) (sm : DifferentiableAt ℝ C (0,x))
    (inj : Injective (fderiv ℝ C (0,x))) : 0 < ((fderiv ℝ C (0,x)) (1,0)).1 := by
  let L := fderiv ℝ C (0,x)
  have tangent (v : E) : L (0,v)=(0,v) := by
    let ι (y : E) : P := (0,y)
    have hi : HasFDerivAt ι (ContinuousLinearMap.inr ℝ ℝ E) x := hasFDerivAt_prodMk_right 0 x
    have eqNear : C ∘ ι =ᶠ[𝓝 x] ι :=
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (op.mem_nhds hx)).mono (fun y h => plane y h)
    exact congrArg (fun D : E →L[ℝ] P => D v)
      ((sm.hasFDerivAt.comp x hi).unique (hi.congr_of_eventuallyEq eqNear))
  have pos : 0≤(L (1,0)).1 := by
    have ray : HasDerivAt (fun t : ℝ => (t,x)) ((1,0):P) 0 := (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
    have der := sm.hasFDerivAt.fst.comp_hasDerivAt (0:ℝ) ray
    apply ge_of_tendsto der.tendsto_slope_zero_right
    have near : ∀ᶠ t in 𝓝 (0:ℝ), (t,x)∈U :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (op.mem_nhds hx)
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0)]
      with t ht pt
    simp only [comp_apply,zero_add,plane x hx,sub_zero,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr pt.le) (side _ ht pt).le
  apply lt_of_le_of_ne pos
  intro zero
  have eq : L (1,0)=L (0,(L (1,0)).2) := by rw [tangent]; exact Prod.ext zero.symm rfl
  exact one_ne_zero (congrArg Prod.fst (inj eq))

/-- Two full-dimensional smooth charts agreeing on the zero section and
using the same material interior have an orientation-preserving collar
transition. Neither the derivative nor its sign is supplied. -/
theorem oriented_collar_transition (a b : OpenPartialHomeomorph P V)
    (sa : ContDiffOn ℝ ∞ a a.source) (sia : ContDiffOn ℝ ∞ a.symm a.target)
    (sb : ContDiffOn ℝ ∞ b b.source) (sib : ContDiffOn ℝ ∞ b.symm b.target)
    (K : Set E) (ca : {0} ×ˢ K ⊆ a.source) (cb : {0} ×ˢ K ⊆ b.source)
    (agree : ∀ x, (0,x)∈a.source → (0,x)∈b.source → a (0,x)=b (0,x))
    (interiorSide : Set V)
    (sideA : ∀ p∈a.source, a p ∈ interiorSide ↔ 0<p.1)
    (sideB : ∀ p∈b.source, b p ∈ interiorSide ↔ 0<p.1) :
    let C := a.trans b.symm
    ∃ U : Set P, IsOpen U ∧ {0} ×ˢ K ⊆ U ∧ U ⊆ C.source ∧
      ContDiffOn ℝ ∞ C U ∧ (∀ x, (0,x)∈U → C (0,x)=(0,x)) ∧
      (∀ x∈K, 0 < ((fderiv ℝ C (0,x)) (1,0)).1) ∧
      ∀ p∈U, b (C p)=a p := by
  dsimp only
  let C := a.trans b.symm
  let U := C.source ∩ b.source
  have sC : ContDiffOn ℝ ∞ C C.source := sib.comp (sa.mono (fun _ h => h.1)) (fun _ h => h.2)
  have iC : ContDiffOn ℝ ∞ C.symm C.target := sia.comp (sb.mono (fun _ h => h.1)) (fun _ h => h.2)
  have op : IsOpen U := C.open_source.inter b.open_source
  have cover : {0} ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t=0 at ht
    subst t
    have ha := ca (show ((0:ℝ),x) ∈ {0} ×ˢ K from ⟨rfl,hx⟩)
    have hb := cb (show ((0:ℝ),x) ∈ {0} ×ˢ K from ⟨rfl,hx⟩)
    exact ⟨⟨ha,show a (0,x) ∈ b.target by rw [agree x ha hb]; exact b.map_source hb⟩,hb⟩
  have plane (x : E) (h : (0,x)∈U) : C (0,x)=(0,x) := by
    change b.symm (a (0,x))=_
    rw [agree x h.1.1 h.2,b.left_inv h.2]
  have same (p : P) (h : p ∈ U) : b (C p)=a p := b.right_inv h.1.2
  have side (p : P) (hp : p∈U) (pos : 0<p.1) : 0<(C p).1 :=
    (sideB _ (b.symm.map_source hp.1.2)).mp ((same _ hp).symm ▸ (sideA _ hp.1.1).mpr pos)
  refine ⟨U,op,cover,inter_subset_left,sC.mono inter_subset_left,plane,?_,same⟩
  intro x hx
  have hp : (0,x)∈U := cover ⟨rfl,hx⟩
  exact collar_normal_pos op plane side x hp ((sC.contDiffAt (C.open_source.mem_nhds hp.1)).differentiableAt (by simp))
    (chart_derivative_inj C sC iC hp.1)

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
