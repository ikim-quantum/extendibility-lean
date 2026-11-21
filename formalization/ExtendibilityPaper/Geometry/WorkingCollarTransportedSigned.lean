import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward

/-! Joint continuity of the actual transported signed collar. The physical
normal formula and uniqueness of lifts determine the whole signed interval
from its boundary value; continuity of a chosen collar family is not assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- The actual collar over a smaller signed interval in the fixed completion. -/
def signedStrip (p : Point b R) (c s T : ℝ) (hsc : s ≤ c)
    (z : N × Icc (-s) T) : Completion b c :=
  ⟨(p.collar.chart (z.1,inwardHalf z.2.val), min z.2.val 0), by
    by_cases ht : z.2.val ≤ 0
    · right
      refine ⟨?_,?_⟩
      · rw [inwardHalf_eq_zero ht,p.collar.boundary_eq,p.boundary_eq]
        exact ⟨z.1,rfl⟩
      · rw [min_eq_left ht]
        exact ⟨(neg_le_neg hsc).trans z.2.property.1,ht⟩
    · exact Or.inl (min_eq_right (le_of_not_ge ht))⟩

@[simp] theorem signedStrip_val (p : Point b R) (c s T : ℝ) (hsc : s ≤ c)
    (z : N × Icc (-s) T) :
    (p.signedStrip c s T hsc z).val =
      (p.collar.chart (z.1,inwardHalf z.2.val),min z.2.val 0) := rfl

theorem signedStrip_of_nonpos (p : Point b R) (c s T : ℝ) (hsc : s ≤ c)
    (z : N × Icc (-s) T) (ht : z.2.val ≤ 0) :
    p.signedStrip c s T hsc z =
      outer b c (z.1,⟨z.2.val,(neg_le_neg hsc).trans z.2.property.1,ht⟩) := by
  apply Subtype.ext
  simp only [signedStrip_val,outer_val,inwardHalf_eq_zero ht,p.collar.boundary_eq,
    p.boundary_eq,min_eq_left ht]

theorem signedStrip_of_nonneg (p : Point b R) (c s T : ℝ) (hsc : s ≤ c)
    (z : N × Icc (-s) T) (ht : 0 ≤ z.2.val) :
    p.signedStrip c s T hsc z =
      original b c (p.collar.chart (z.1,inwardHalf z.2.val)) := by
  apply Subtype.ext
  simp only [signedStrip_val,original_val,min_eq_right ht]

@[simp] theorem signedStrip_zero (p : Point b R) (c s T : ℝ) (hsc : s ≤ c)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (n : N) :
    p.signedStrip c s T hsc (n,⟨0,neg_nonpos.mpr hs,hT⟩) =
      original b c (b.inclusion n) := by
  rw [p.signedStrip_of_nonneg c s T hsc _ le_rfl,inwardHalf_eq_zero le_rfl,
    p.collar.boundary_eq,p.boundary_eq]

@[simp] theorem inclusion_signedStrip (p : Point b R) {a c s T : ℝ}
    (hca : c ≤ a) (hsc : s ≤ c) (z : N × Icc (-s) T) :
    inclusion hca (p.signedStrip c s T hsc z) =
      p.signedStrip a s T (hsc.trans hca) z := by
  apply Subtype.ext
  rfl

theorem signedStrip_eq_of_coordinates (p : Point b R) {c s T s' T' : ℝ}
    (hsc : s ≤ c) (hs'c : s' ≤ c) (z : N × Icc (-s) T) (z' : N × Icc (-s') T')
    (hn : z.1 = z'.1) (ht : z.2.val = z'.2.val) :
    p.signedStrip c s T hsc z = p.signedStrip c s' T' hs'c z' := by
  apply Subtype.ext
  simp only [signedStrip_val,hn,ht]

theorem continuous_signedStrip (p : Point b R) {c s T : ℝ} (hsc : s ≤ c)
    (hT : 0 ≤ T) (hTR : T < R) : Continuous (p.signedStrip c s T hsc) := by
  have hi : Continuous (fun z : N × Icc (-s) T => (z.1,inwardHalf z.2.val)) :=
    continuous_fst.prodMk (continuous_inwardHalf.comp
      (continuous_subtype_val.comp continuous_snd))
  have hc := p.collar.chart.continuousOn.comp_continuous hi (fun z => by
    rw [p.collar.source_eq]
    exact (max_le hT z.2.property.2).trans_lt hTR)
  exact (hc.prodMk ((continuous_subtype_val.comp continuous_snd).min continuous_const)).subtype_mk _

theorem completedMap_signedStrip (p : Point b R) {c s T : ℝ} (hsc : s ≤ c)
    (hT : 0 ≤ T) (hTR : T < R) (z : N × Icc (-s) T) :
    p.completedMap c (p.signedStrip c s T hsc z) =
      p.f.map (b.inclusion z.1) - z.2.val • p.normal.map z.1 := by
  by_cases ht : z.2.val ≤ 0
  · rw [p.signedStrip_of_nonpos c s T hsc z ht,p.completedMap_outer]
  · have ht0 : 0 ≤ z.2.val := le_of_not_ge ht
    rw [p.signedStrip_of_nonneg c s T hsc z ht0,p.completedMap_original]
    exact p.map_inwardStrip hTR (z.1,⟨z.2.val,ht0,z.2.property.2⟩)

theorem continuous_signedPhysical_joint (s T : ℝ) :
    Continuous (fun qz : Point b R × (N × Icc (-s) T) =>
      qz.1.f.map (b.inclusion qz.2.1) - qz.2.2.val • qz.1.normal.map qz.2.1) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  exact ((continuous_mapContinuous.comp continuous_fst).eval
    (b.inclusion.contMDiff.continuous.comp (continuous_fst.comp continuous_snd))).sub
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
      ((continuous_normalContinuous.comp continuous_fst).eval (continuous_fst.comp continuous_snd)))

def signedPhysicalContinuous (p : Point b R) (s T : ℝ) : C(N × Icc (-s) T, Ambient d) :=
  ⟨fun z => p.f.map (b.inclusion z.1) - z.2.val • p.normal.map z.1,
    (continuous_signedPhysical_joint s T).comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_signedPhysicalContinuous (s T : ℝ) :
    Continuous (fun p : Point b R => p.signedPhysicalContinuous s T) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_signedPhysical_joint s T)

/-- A jointly continuous lift of the physical signed normal tube, with its
literal reference signed collar as initial source map. -/
theorem exists_open_signedPhysical_lift (p : Point b R)
    (a s T : ℝ) (hs : 0 ≤ s) (hsa : s < a) (haR : a < R)
    (hT : 0 ≤ T) (hTR : T < R) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (K : U × (N × Icc (-s) T) → Completion b a),
      Continuous K ∧
      (∀ q z, p.completedMap a (K (q,z)) =
        q.val.f.map (b.inclusion z.1) - z.2.val • q.val.normal.map z.1) ∧
      (∀ z, K (⟨p,hp⟩,z) = p.signedStrip a s T hsa.le z) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  have ha : 0 < a := hs.trans_lt hsa
  let initial : C(N × Icc (-s) T, Completion b a) :=
    ⟨p.signedStrip a s T hsa.le,p.continuous_signedStrip hsa.le hT hTR⟩
  obtain ⟨L⟩ := nonempty_nearbyMapLift (p.completedMap a) (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR) initial (p.signedPhysicalContinuous s T)
    (fun z => p.completedMap_signedStrip hsa.le hT hTR z)
    (fun z => p.exists_interior_openPartialHomeomorph a ha haR (initial z) (by
      change -a < min z.2.val 0
      exact lt_min ((neg_lt_neg hsa).trans_le z.2.property.1) (neg_neg_of_pos ha)))
    univ isOpen_univ (fun _ => mem_univ _)
  let U := (fun q : Point b R => q.signedPhysicalContinuous s T) ⁻¹' L.maps
  have hU : IsOpen U := L.open_maps.preimage (continuous_signedPhysicalContinuous s T)
  have hp : p ∈ U := L.base_mem
  let φ : U → L.maps := fun q => ⟨q.val.signedPhysicalContinuous s T,q.property⟩
  have hφ : Continuous φ :=
    ((continuous_signedPhysicalContinuous s T).comp continuous_subtype_val).subtype_mk _
  refine ⟨U,hU,hp,fun qz => L.lift (φ qz.1,qz.2),
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · exact fun q z => L.physical (φ q,z)
  · exact L.base_lift

/-- The actual transported signed collar is jointly continuous near the
reference parameter, by uniqueness along each connected signed interval. -/
theorem exists_open_continuous_transported_signed (p : Point b R)
    (a c s T : ℝ) (hs : 0 ≤ s) (hsc : s ≤ c) (hsa : s < a) (haR : a < R)
    (hca : c ≤ a) (hT : 0 ≤ T) (hTR : T < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ (V : Set (Point b R)), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      Continuous (fun qz : V × (N × Icc (-s) T) =>
        E (⟨qz.1.val,hVW qz.1.property⟩,qz.1.val.signedStrip c s T hsc qz.2)) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  have ha : 0 < a := hs.trans_lt hsa
  obtain ⟨U,hU,hpU,K,hK,hKphysical,hKbase⟩ :=
    p.exists_open_signedPhysical_lift a s T hs hsa haR hT hTR
  let O := W ∩ U
  let pO : O := ⟨p,hpW,hpU⟩
  let w : O → W := fun q => ⟨q.val,q.property.1⟩
  let u : O → U := fun q => ⟨q.val,q.property.2⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  let zero : Icc (-s) T := ⟨0,neg_nonpos.mpr hs,hT⟩
  let G : O → N → Completion b a := fun q n => E (w q,original b c (b.inclusion n))
  let J : O → N → Completion b a := fun q n => K (u q,(n,zero))
  have hG : Continuous (fun qn : O × N => G qn.1 qn.2) :=
    hE.comp ((hw.comp continuous_fst).prodMk
      ((continuous_original b c).comp (b.inclusion.contMDiff.continuous.comp continuous_snd)))
  have hJ : Continuous (fun qn : O × N => J qn.1 qn.2) :=
    hK.comp ((hu.comp continuous_fst).prodMk (continuous_snd.prodMk continuous_const))
  have hevent := eventually_eq_of_compact_lifts (p.completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR) G J hG hJ pO
    (fun n => by
      change E (⟨p,hpW⟩,original b c (b.inclusion n)) = K (⟨p,hpU⟩,(n,zero))
      rw [hbase,hKbase,p.signedStrip_zero a s T hsa.le hs hT]
      rfl)
    (fun q n => by
      change p.completedMap a (E (w q,original b c (b.inclusion n))) =
        p.completedMap a (K (u q,(n,zero)))
      rw [hphysical,hKphysical,(w q).val.completedMap_original]
      simp only [zero,zero_smul,sub_zero]
      rfl)
  obtain ⟨B,hBsub,hBo,hpB⟩ := mem_nhds_iff.mp hevent
  let V := Subtype.val '' B
  have hV : IsOpen V := (hW.inter hU).isOpenEmbedding_subtypeVal.isOpenMap _ hBo
  have hpV : p ∈ V := ⟨pO,hpB,rfl⟩
  have hVO : V ⊆ O := by rintro q ⟨qO,_,rfl⟩; exact qO.property
  let j : V → O := fun q => ⟨q.val,hVO q.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hjB (q : V) : j q ∈ B := by
    obtain ⟨qO,hqO,heq⟩ := q.property
    have he : j q = qO := Subtype.ext heq.symm
    exact he ▸ hqO
  let : PreconnectedSpace (Icc (-s) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq (q : V) (n : N) :
      (fun t : Icc (-s) T => E (w (j q),q.val.signedStrip c s T hsc (n,t))) =
      (fun t : Icc (-s) T => K (u (j q),(n,t))) := by
    refine (T2Space.isSeparatedMap (p.completedMap a)).eq_of_comp_eq
      (p.completedMap_isLocallyInjective a ha.le haR) ?_ ?_ ?_ zero ?_
    · exact hE.comp (continuous_const.prodMk
        ((q.val.continuous_signedStrip hsc hT hTR).comp (continuous_const.prodMk continuous_id)))
    · exact hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · funext t
      simp only [Function.comp_apply,hphysical,hKphysical]
      exact q.val.completedMap_signedStrip hsc hT hTR (n,t)
    · simpa only [G,J,zero,q.val.signedStrip_zero c s T hsc hs hT] using hBsub (hjB q) n
  refine ⟨V,hV,hpV,fun q hq => (hVO hq).1,?_⟩
  have hcont : Continuous (fun qz : V × (N × Icc (-s) T) => K (u (j qz.1),qz.2)) :=
    hK.comp (((hu.comp hj).comp continuous_fst).prodMk continuous_snd)
  apply hcont.congr
  intro qz
  exact (congrFun (heq qz.1 qz.2.1) qz.2.2).symm

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_signedPhysical_lift,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_continuous_transported_signed,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.inclusion_signedStrip,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.signedStrip_eq_of_coordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
