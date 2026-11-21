import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherence
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCompletion
import Mathlib.Topology.SeparatedMap

/-! Continuous transported inward collars, derived from actual normal formulas
and uniqueness of lifts. No continuity of the chosen collar in the tame
parameter is assumed. -/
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

/-- The actual chosen inward collar, restricted to a compact depth interval. -/
def inwardStrip (p : Point b R) (T : ℝ) (z : N × Icc (0:ℝ) T) : M :=
  p.collar.chart (z.1,inwardHalf z.2.val)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem continuous_inwardStrip (p : Point b R) {T : ℝ} (hTR : T < R) :
    Continuous (p.inwardStrip T) := by
  apply p.collar.chart.continuousOn.comp_continuous
    (continuous_fst.prodMk (continuous_inwardHalf.comp (continuous_subtype_val.comp continuous_snd)))
  intro z
  rw [p.collar.source_eq]
  change max 0 z.2.val < R
  rw [max_eq_right z.2.property.1]
  exact z.2.property.2.trans_lt hTR

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
@[simp] theorem inwardStrip_zero (p : Point b R) {T : ℝ} (hT : 0 ≤ T) (n : N) :
    p.inwardStrip T (n,⟨0,le_rfl,hT⟩) = b.inclusion n := by
  rw [inwardStrip,inwardHalf_eq_zero le_rfl,p.collar.boundary_eq,p.boundary_eq]

def inwardPhysical (p : Point b R) (T : ℝ) (z : N × Icc (0:ℝ) T) : Ambient d :=
  p.f.map (b.inclusion z.1) - z.2.val • p.normal.map z.1

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
theorem map_inwardStrip (p : Point b R) {T : ℝ} (hTR : T < R)
    (z : N × Icc (0:ℝ) T) : p.f.map (p.inwardStrip T z) = p.inwardPhysical T z := by
  have hz : (z.1,inwardHalf z.2.val) ∈ p.collar.chart.source := by
    rw [p.collar.source_eq]
    change max 0 z.2.val < R
    rw [max_eq_right z.2.property.1]
    exact z.2.property.2.trans_lt hTR
  rw [inwardStrip,p.collar.normal_formula _ hz]
  simp only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right z.2.property.1]
  change p.f.map (p.f.boundary.inclusion z.1) - _ = _
  rw [p.boundary_eq]
  rfl

theorem continuous_inwardPhysical_joint (T : ℝ) :
    Continuous (fun qz : Point b R × (N × Icc (0:ℝ) T) => qz.1.inwardPhysical T qz.2) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  exact ((continuous_mapContinuous.comp continuous_fst).eval
    (b.inclusion.contMDiff.continuous.comp (continuous_fst.comp continuous_snd))).sub
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
      ((continuous_normalContinuous.comp continuous_fst).eval (continuous_fst.comp continuous_snd)))

def inwardPhysicalContinuous (p : Point b R) (T : ℝ) : C(N × Icc (0:ℝ) T, Ambient d) :=
  ⟨p.inwardPhysical T,(continuous_inwardPhysical_joint T).comp
    (continuous_const.prodMk continuous_id)⟩

theorem continuous_inwardPhysicalContinuous (T : ℝ) :
    Continuous (fun p : Point b R => p.inwardPhysicalContinuous T) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_inwardPhysical_joint T)

/-- Construct a continuous lift of the varying physical inward tube into the
fixed reference completion, with the literal reference collar as base map. -/
theorem exists_open_inwardPhysical_lift (p : Point b R)
    (a T : ℝ) (ha : 0 < a) (haR : a < R) (hTR : T < R) :
    ∃ (U : Set (Point b R)) (_hU : IsOpen U) (hp : p ∈ U)
      (K : U × (N × Icc (0:ℝ) T) → Completion b a),
      Continuous K ∧
      (∀ q z, p.completedMap a (K (q,z)) = q.val.inwardPhysical T z) ∧
      (∀ z, K (⟨p,hp⟩,z) = original b a (p.inwardStrip T z)) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let initial : C(N × Icc (0:ℝ) T, Completion b a) :=
    ⟨original b a ∘ p.inwardStrip T,
      (continuous_original b a).comp (p.continuous_inwardStrip hTR)⟩
  obtain ⟨L⟩ := nonempty_nearbyMapLift (p.completedMap a) (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR) initial (p.inwardPhysicalContinuous T)
    (fun z => (p.completedMap_original a _).trans (p.map_inwardStrip hTR z))
    (fun z => p.exists_interior_openPartialHomeomorph a ha haR (initial z) (by
      change -a < (0:ℝ); linarith)) univ isOpen_univ (fun _ => mem_univ _)
  let U := (fun q : Point b R => q.inwardPhysicalContinuous T) ⁻¹' L.maps
  have hU : IsOpen U := L.open_maps.preimage (continuous_inwardPhysicalContinuous T)
  have hp : p ∈ U := L.base_mem
  let φ : U → L.maps := fun q => ⟨q.val.inwardPhysicalContinuous T,q.property⟩
  have hφ : Continuous φ :=
    ((continuous_inwardPhysicalContinuous T).comp continuous_subtype_val).subtype_mk _
  refine ⟨U,hU,hp,fun qz => L.lift (φ qz.1,qz.2),
    L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd),?_,?_⟩
  · exact fun q z => L.physical (φ q,z)
  · exact L.base_lift

/-- For any actual jointly continuous nearby lift, its image of the chosen
inward collar is jointly continuous after shrinking the parameter neighborhood.
Continuity of the collar choice itself is not a hypothesis. -/
theorem exists_open_continuous_transported_inward (p : Point b R)
    (a c T : ℝ) (ha : 0 < a) (haR : a < R) (hca : c ≤ a)
    (hT : 0 ≤ T) (hTR : T < R)
    (W : Set (Point b R)) (hW : IsOpen W) (hpW : p ∈ W)
    (E : W × Completion b c → Completion b a) (hE : Continuous E)
    (hphysical : ∀ q x, p.completedMap a (E (q,x)) = q.val.completedMap c x)
    (hbase : ∀ x, E (⟨p,hpW⟩,x) = inclusion hca x) :
    ∃ (V : Set (Point b R)), IsOpen V ∧ p ∈ V ∧ ∃ hVW : V ⊆ W,
      Continuous (fun qz : V × (N × Icc (0:ℝ) T) =>
        E (⟨qz.1.val,hVW qz.1.property⟩,
          original b c (qz.1.val.inwardStrip T qz.2))) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  obtain ⟨U,hU,hpU,K,hK,hKphysical,hKbase⟩ := p.exists_open_inwardPhysical_lift a T ha haR hTR
  let O := W ∩ U
  let pO : O := ⟨p,hpW,hpU⟩
  let w : O → W := fun q => ⟨q.val,q.property.1⟩
  let u : O → U := fun q => ⟨q.val,q.property.2⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  have hu : Continuous u := continuous_subtype_val.subtype_mk _
  let zero : Icc (0:ℝ) T := ⟨0,le_rfl,hT⟩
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
      rw [hbase,hKbase,p.inwardStrip_zero hT]
      rfl)
    (fun q n => by
      change p.completedMap a (E (w q,original b c (b.inclusion n))) =
        p.completedMap a (K (u q,(n,zero)))
      rw [hphysical,hKphysical,(w q).val.completedMap_original]
      simp only [inwardPhysical,zero,zero_smul,sub_zero]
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
  let : PreconnectedSpace (Icc (0:ℝ) T) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have heq (q : V) (n : N) :
      (fun t : Icc (0:ℝ) T => E (w (j q),original b c (q.val.inwardStrip T (n,t)))) =
      (fun t : Icc (0:ℝ) T => K (u (j q),(n,t))) := by
    refine (T2Space.isSeparatedMap (p.completedMap a)).eq_of_comp_eq
      (p.completedMap_isLocallyInjective a ha.le haR) ?_ ?_ ?_ zero ?_
    · exact hE.comp (continuous_const.prodMk ((continuous_original b c).comp
        ((q.val.continuous_inwardStrip hTR).comp (continuous_const.prodMk continuous_id))))
    · exact hK.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    · funext t
      simp only [Function.comp_apply,hphysical,hKphysical,
        (w (j q)).val.completedMap_original]
      exact q.val.map_inwardStrip hTR (n,t)
    · simpa only [G,J,zero,q.val.inwardStrip_zero hT] using hBsub (hjB q) n
  refine ⟨V,hV,hpV,fun q hq => (hVO hq).1,?_⟩
  have hcont : Continuous (fun qz : V × (N × Icc (0:ℝ) T) => K (u (j qz.1),qz.2)) :=
    hK.comp (((hu.comp hj).comp continuous_fst).prodMk continuous_snd)
  apply hcont.congr
  intro qz
  exact (congrFun (heq qz.1 qz.2.1) qz.2.2).symm

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_inwardPhysical_lift,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_continuous_transported_inward] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
