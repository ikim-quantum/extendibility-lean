import ExtendibilityPaper.Geometry.OutwardNormalFamilyCollar
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Tactic

/-! Straight interpolation of two physical collar maps on a common marked face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry ImmersedRegion InnerNormalCollar OutwardNormalFamily

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f g : ImmersedRegion d M N} {ν : f.UnitNormal} {μ : g.UnitNormal} {R S : ℝ}

private theorem normal_component (u : f.InnerNormalCollar ν R) (hR : 0 < R)
    (bd : f.boundary = g.boundary) (w : g.InnerNormalCollar μ S) (hS : 0 < S)
    (x : N) (v : Ambient (d-1) × Ambient 1) :
    inner ℝ (μ.map x) (u.referenceDifferentialEquiv hR g x v) =
      -(‖dualConormal (u.referenceDifferentialEquiv hR g x) (depthCovector d)‖⁻¹)
        * depthCovector d v := by
  rw [u.normal_eq_referenceFormula hR bd w hS, inner_neg_left, real_inner_smul_left,
    dualConormal_inner, neg_mul]

/-- Two inward collars can have different normal speeds and tangential shear.
Pointwise agreement near a marked boundary point and a common outward normal
suffice for every convex interpolation to remain regular at that point. -/
theorem regular_interpolation_on_face (u : f.InnerNormalCollar ν R) (hR : 0 < R)
    (w : g.InnerNormalCollar μ S) (hS : 0 < S) (bd : f.boundary = g.boundary)
    (x : N) (agree : (f.boundaryMap : N → Ambient d) =ᶠ[𝓝 x] g.boundaryMap)
    (normal : ν.map x = μ.map x) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Injective (mfderiv (𝓡∂ d) (𝓡 d)
      (fun y => (1-t) • f.map y + t • g.map y) (f.boundary.inclusion x)) := by
  let A := u.referenceDifferentialEquiv hR f x
  let B := u.referenceDifferentialEquiv hR g x
  let ℓ := depthCovector d
  have hp (C : (Ambient (d-1) × Ambient 1) ≃L[ℝ] Ambient d) : 0 < ‖dualConormal C ℓ‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (dualConormal_ne_zero C ℓ (v₀ := inwardVector d) rfl))
  have tan (v : Ambient (d-1)) : A (v,0) = B (v,0) := by
    change u.referenceDifferentialEquiv hR f x _ = u.referenceDifferentialEquiv hR g x _
    rw [referenceDifferentialEquiv_apply, referenceDifferentialEquiv_apply,
      u.reference_physical_tangent hR rfl, u.reference_physical_tangent hR bd]
    exact DFunLike.congr_fun agree.mfderiv_eq v
  have inj : Injective ((1-t) • A.toContinuousLinearMap + t • B.toContinuousLinearMap) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have hn := congrArg (inner ℝ (ν.map x)) hv
    simp only [add_apply, smul_apply, ContinuousLinearEquiv.coe_coe, inner_add_right,
      real_inner_smul_right, inner_zero_right] at hn
    rw [normal_component u hR rfl u hR x, normal, normal_component u hR bd w hS x] at hn
    have pos : 0 < (1-t)*‖dualConormal A ℓ‖⁻¹ + t*‖dualConormal B ℓ‖⁻¹ := by
      rcases ht.1.eq_or_lt with he|he
      · subst t
        simpa using hp A
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp A).le) (mul_pos he (hp B))
    have hz : ℓ v = 0 := by
      apply (mul_eq_zero.mp (_ : ((1-t)*‖dualConormal A ℓ‖⁻¹+t*‖dualConormal B ℓ‖⁻¹)*ℓ v=0)).resolve_left pos.ne'
      change (1-t)*(-‖dualConormal A ℓ‖⁻¹ * ℓ v)+t*(-‖dualConormal B ℓ‖⁻¹ * ℓ v)=0 at hn
      linarith only [hn]
    have h₂ : v.2 = 0 := by
      ext i
      obtain rfl := Fin.eq_zero i
      exact hz
    have hab : A v = B v := by simpa [← h₂] using tan v.1
    have hAv : A v = 0 := by
      change (1-t) • A v + t • B v = 0 at hv
      rwa [← hab, ← add_smul, sub_add_cancel, one_smul] at hv
    exact A.injective (hAv.trans A.map_zero.symm)
  let C := mfderiv ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) u.chart (x,0)
  have hu : u.chart.MDifferentiable ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) :=
    ⟨u.smooth.mdifferentiableOn (by simp), u.smooth_symm.mdifferentiableOn (by simp)⟩
  have surj : Surjective C := (hu.mfderiv (u.boundary_mem_source hR x)).surjective
  have combo := (f.map.contMDiff.mdifferentiableAt (x := f.boundary.inclusion x) (by simp)).const_smul (1-t)
  have combo' := (g.map.contMDiff.mdifferentiableAt (x := f.boundary.inclusion x) (by simp)).const_smul t
  change Injective (mfderiv (𝓡∂ d) (𝓡 d) ((1-t) • (f.map : M → Ambient d) + t • (g.map : M → Ambient d)) _)
  rw [mfderiv_add combo combo', const_smul_mfderiv, const_smul_mfderiv] <;> try exact g.map.contMDiff.mdifferentiableAt (by simp)
  all_goals try exact f.map.contMDiff.mdifferentiableAt (by simp)
  intro a b eq
  obtain ⟨v,rfl⟩ := surj a
  obtain ⟨z,rfl⟩ := surj b
  have factor (k : ImmersedRegion d M N) (p : Ambient (d-1) × Ambient 1) :
      mfderiv (𝓡∂ d) (𝓡 d) k.map (f.boundary.inclusion x) (C p) =
        u.referenceDifferentialEquiv hR k x p := by
    rw [referenceDifferentialEquiv_apply, ← u.boundary_eq x]
    exact (DFunLike.congr_fun (mfderiv_comp (x,0) (k.map.contMDiff.mdifferentiableAt (by simp))
      (u.mdifferentiableAt_boundary hR x)) p).symm
  apply congrArg C
  apply inj
  change (1-t) • A v + t • B v = (1-t) • A z + t • B z
  rw [show A v = _ from (factor f v).symm, show B v = _ from (factor g v).symm,
    show A z = _ from (factor f z).symm, show B z = _ from (factor g z).symm]
  exact eq


variable [IsManifold (𝓡∂ d) ∞ M]

theorem open_regular_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Type*} [TopologicalSpace A] {IP : ModelWithCorners ℝ E A}
    {P : Type*} [TopologicalSpace P] [ChartedSpace A P] [IsManifold IP ∞ P]
    (H : P → M → Ambient d)
    (smooth : ContMDiff (IP.prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H)) :
    IsOpen {p : P × M | Injective (mfderiv (𝓡∂ d) (𝓡 d) (H p.1) p.2)} := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  let D (z : P × M) := mfderiv (𝓡∂ d) (𝓡 d) (H z.1) z.2
  let physical := uncurry H
  let L := inTangentCoordinates (𝓡∂ d) (𝓡 d) Prod.snd physical D p
  have smooth' : ContMDiff ((IP.prod (𝓡∂ d)).prod (𝓡∂ d)) (𝓡 d) ∞
      (uncurry (fun z : P × M => H z.1)) :=
    smooth.comp ((contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd)
  have hL : ContinuousAt L p :=
    (smooth'.contMDiffAt.mfderiv (fun z : P × M => H z.1) Prod.snd contMDiffAt_snd
      (show (0 : WithTop ℕ∞)+1 ≤ ∞ by simp)).continuousAt
  let U := trivializationAt (Ambient d) (TangentSpace (𝓡∂ d) (M := M)) p.2
  let V := trivializationAt (Ambient d) (TangentSpace (𝓡 d) (M := Ambient d)) (physical p)
  have hU : p.2 ∈ U.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hV : physical p ∈ V.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have equiv (z : P × M) (hu : z.2 ∈ U.baseSet) (hv : physical z ∈ V.baseSet) :
      Injective (L z) ↔ Injective (D z) := by
    dsimp only [L,inTangentCoordinates]
    rw [ContinuousLinearMap.inCoordinates_eq hu hv]
    let a := (U.continuousLinearEquivAt ℝ z.2 hu).symm
    let b := V.continuousLinearEquivAt ℝ (physical z) hv
    change Injective (b ∘ D z ∘ a) ↔ Injective (D z)
    exact ⟨fun h x y he => by
      obtain ⟨v,rfl⟩ := a.surjective x
      obtain ⟨w,rfl⟩ := a.surjective y
      exact congrArg a (h (congrArg b he)), fun h => b.injective.comp (h.comp a.injective)⟩
  have near := hL (ContinuousLinearMap.isOpen_injective.mem_nhds ((equiv p hU hV).mpr hp))
  filter_upwards [near, (U.open_baseSet.preimage continuous_snd).mem_nhds hU,
    (V.open_baseSet.preimage smooth.continuous).mem_nhds hV] with z hz hu hv
  exact (equiv z hu hv).mp hz

/-- A single open material neighborhood of the marked compact set works
at all interpolation times. The two maps need agree only on the face. -/
theorem regular_interpolation_near_face (u : f.InnerNormalCollar ν R) (hR : 0 < R)
    (w : g.InnerNormalCollar μ S) (hS : 0 < S) (bd : f.boundary = g.boundary)
    {K : Set N} (compact : IsCompact K)
    (agree : ∀ x ∈ K, (f.boundaryMap : N → Ambient d) =ᶠ[𝓝 x] g.boundaryMap)
    (normal : ∀ x ∈ K, ν.map x = μ.map x) :
    ∃ U : Set M, IsOpen U ∧ f.boundary.inclusion '' K ⊆ U ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U, Injective (mfderiv (𝓡∂ d) (𝓡 d)
        (fun z => (1-t) • f.map z + t • g.map z) y) := by
  let H (t : ℝ) (x : M) := (1-t) • f.map x + t • g.map x
  have smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (uncurry H) :=
    by
      have weight : ContDiff ℝ ∞ (fun t : ℝ => 1-t) := by fun_prop
      exact (((weight.contMDiff.comp contMDiff_fst).smul (f.map.contMDiff.comp contMDiff_snd)).add
        (contMDiff_fst.smul (g.map.contMDiff.comp contMDiff_snd)))
  obtain ⟨T,U,_,hU,hT,hK,sub⟩ := generalized_tube_lemma isCompact_Icc
    (compact.image f.boundary.inclusion.contMDiff.continuous) (open_regular_slices H smooth)
    (by
      rintro ⟨t,y⟩ ⟨ht,x,hx,rfl⟩
      exact regular_interpolation_on_face u hR w hS bd x (agree x hx) (normal x hx) ht)
  exact ⟨U,hU,hK,fun t ht y hy => sub (show (t,y) ∈ T ×ˢ U from ⟨hT ht,hy⟩)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
