import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse
import ExtendibilityPaper.Geometry.NormalOffsetCurvature
import ExtendibilityPaper.Geometry.TameParameterCollar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The signed normal coordinate on a single sheet of an immersed host
has speed at most the physical speed. A lifted exterior ray can therefore
be restricted to a host completion of exactly the same width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.MovingAnnuli
open Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {f : ImmersedRegion d M N} {ν : f.UnitNormal}

/-- Differentiate the actual signed normal formula along one material
curve. Projection onto the unit normal kills both tangential derivatives. -/
private theorem signed_height_velocity (J : ℝ → N × ℝ) {s : ℝ}
    (hJ : ContMDiffAt 𝓘(ℝ,ℝ) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞ J s)
    (v : Ambient d) (hφ : HasDerivAt
      (fun t => f.boundaryMap (J t).1 - (J t).2 • ν.map (J t).1) v s) :
    HasDerivAt (fun t => (J t).2) (-⟪ν.map (J s).1,v⟫_ℝ) s := by
  let n (t : ℝ) := (J t).1
  let k (t : ℝ) := (J t).2
  let a := mfderiv 𝓘(ℝ,ℝ) (𝓡 (d-1)) n s (1:ℝ)
  have hn := (hJ.fst.mdifferentiableAt (by simp)).hasMFDerivAt
  have hb : HasDerivAt (fun t => f.boundaryMap (n t)) (f.boundaryDerivative (n s) a) s :=
    (((f.boundaryMap.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hn).hasFDerivAt).hasDerivAt
  have hν : HasDerivAt (fun t => ν.map (n t)) (ν.derivative (n s) a) s :=
    (((ν.map.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp s hn).hasFDerivAt).hasDerivAt
  have hk : HasDerivAt k (deriv k s) s := (hJ.snd.contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hv := hφ.unique (hb.sub (hk.smul hν))
  change v = f.boundaryDerivative (n s) a - (k s • ν.derivative (n s) a + deriv k s • ν.map (n s)) at hv
  have h := congrArg (fun w => ⟪ν.map (n s),w⟫_ℝ) hv
  have ht : ⟪ν.map (n s),f.boundaryDerivative (n s) a⟫_ℝ=0 := by
    rw [real_inner_comm,ν.orthogonal]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,ht,ν.derivative_orthogonal,
    real_inner_self_eq_norm_sq,ν.norm_one,one_pow,mul_one,mul_zero,zero_add,add_zero,zero_sub] at h
  change HasDerivAt k (-⟪ν.map (n s),v⟫_ℝ) s
  rwa [h,neg_neg]

/-- A positive exterior height, initially zero, is bounded by elapsed
arclength whenever its velocity on each open positive component is at most one. -/
private theorem height_le_length (h : ℝ → ℝ) (b : ℝ) (hb : 0≤b)
    (hc : Continuous h) (h₀ : h 0=0)
    (hd : ∀ t∈Ioo 0 b, 0<h t → ∃ v, HasDerivAt h v t ∧ v≤1) : h b≤b := by
  by_cases hz : 0<h b
  · let S := Icc 0 b ∩ h ⁻¹' Iic 0
    have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.preimage hc)
    have h0S : (0:ℝ)∈S := ⟨⟨le_rfl,hb⟩,h₀.le⟩
    obtain ⟨a,ha,hmax⟩ := hS.exists_isMaxOn ⟨0,h0S⟩ continuous_id.continuousOn
    have hab : a<b := lt_of_le_of_ne ha.1.2 (fun he => (not_lt_of_ge (he ▸ ha.2)) hz)
    have hv (x : ℝ) (hx : x∈Ioo a b) : ∃ v, HasDerivAt h v x ∧ v≤1 := by
      apply hd x ⟨ha.1.1.trans_lt hx.1,hx.2⟩
      by_contra! hn
      exact (not_le_of_gt hx.1) (hmax (show x∈S from ⟨⟨ha.1.1.trans hx.1.le,hx.2.le⟩,hn⟩))
    choose v hv' hle using hv
    obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope h hab
      hc.continuousOn (fun x hx => (hv' x hx).differentiableAt.differentiableWithinAt)
    have hv₁ := hle x hx
    rw [←(hv' x hx).deriv,he] at hv₁
    have he' := (div_le_iff₀ (sub_pos.mpr hab)).mp hv₁
    have ha' : h a≤0 := ha.2
    linarith [ha.1.1]
  · exact (le_of_not_gt hz).trans hb

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A Euclidean line segment lifted to a particular completed host sheet,
starting on the original material, gains at most its own length in exterior
depth. Other immersed sheets may pass through the same physical segment. -/
theorem completed_line_height (p : Point b R) {a L : ℝ} (ha : 0≤a) (haR : a<R)
    (hL : 0≤L) (c : ℝ → Completion b a) (hc : Continuous c)
    (h₀ : (c 0).val.2=0) (z v : Ambient d) (hv : ‖v‖≤1)
    (hphys : ∀ t∈Icc 0 L, p.completedMap a (c t)=z+t • v) : -(c L).val.2 ≤ L := by
  let h (t : ℝ) := -(c t).val.2
  have hh : Continuous h := ((continuous_snd.comp continuous_subtype_val).comp hc).neg
  apply height_le_length h L hL hh (by simp [h,h₀])
  intro s hs hpos
  let U := {t : ℝ | 0<h t} ∩ Ioo 0 L
  have hU : IsOpen U := (isOpen_lt continuous_const hh).inter isOpen_Ioo
  have hsU : s∈U := ⟨hpos,hs⟩
  have houter (t : ℝ) (ht : t∈U) : c t ∈ range (outer b a) := by
    obtain ⟨m,hm⟩ := cover_surjective b a (c t)
    cases m with
    | inl x =>
      change original b a x = c t at hm
      have hp := ht.1
      change 0 < -(c t).val.2 at hp
      rw [←hm] at hp
      simpa [original] using hp
    | inr y => exact ⟨y,hm⟩
  obtain ⟨y,_⟩ := houter s hsU
  letI : Nonempty (N × Icc (-a) 0) := ⟨y⟩
  let E (t : ℝ) := Function.invFun (outer b a) (c t)
  have hE (t : ℝ) (ht : t∈U) : outer b a (E t) = c t := Function.invFun_eq (houter t ht)
  have hEc : ContinuousAt E s := (outer_isClosedEmbedding b a).isEmbedding.continuousAt_iff.mpr
    (hc.continuousAt.congr (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U,hU.mem_nhds hsU,hE⟩).symm)
  let J (t : ℝ) := ((E t).1,(E t).2.val)
  have hJc : ContinuousAt J s := hEc.fst.prodMk (continuous_subtype_val.continuousAt.comp hEc.snd)
  have hsJ (t : ℝ) (ht : t∈U) : p.f.boundaryMap (J t).1 - (J t).2 • p.normal.map (J t).1=z+t • v := by
    have he := hphys t ⟨ht.2.1.le,ht.2.2.le⟩
    rw [←hE t ht,p.completedMap_outer] at he
    change p.f.map (p.f.boundary.inclusion _) - _ • _=_
    rw [p.boundary_eq]
    exact he
  have harg : |(J s).2| < R := by
    rw [abs_of_nonpos (E s).2.property.2]
    linarith [(E s).2.property.1]
  letI : CompactSpace N := b.compactSpace
  letI : T2Space N := b.embedding.t2Space
  have hline : ContDiff ℝ ∞ (fun t : ℝ => z+t • v) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hsmooth := (WorkingCollar.contMDiffWithinAt_signedNormalTube_lift p.curvature
    (ha.trans_lt haR) hsU hJc.continuousWithinAt harg hline.contMDiff.contMDiffAt.contMDiffWithinAt
    hsJ).contMDiffAt (hU.mem_nhds hsU)
  have hD : HasDerivAt (fun t : ℝ => z+t • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add z
  have hPh := hD.congr_of_eventuallyEq (show (fun t => p.f.boundaryMap (J t).1 - (J t).2 • p.normal.map (J t).1) =ᶠ[𝓝 s] (fun t => z+t • v) by
    filter_upwards [hU.mem_nhds hsU] with t ht
    exact hsJ t ht)
  have hDk := signed_height_velocity J hsmooth v hPh
  have hEq : h =ᶠ[𝓝 s] fun t => -(J t).2 := by
    filter_upwards [hU.mem_nhds hsU] with t ht
    exact congrArg (fun u : Completion b a => -u.val.2) (hE t ht).symm
  refine ⟨_,hDk.neg.congr_of_eventuallyEq hEq,?_⟩
  rw [neg_neg]
  exact (real_inner_le_norm _ _).trans (by rw [p.normal.norm_one,one_mul]; exact hv)

end ExtendibilityPaper.SectionNine.MovingAnnuli
