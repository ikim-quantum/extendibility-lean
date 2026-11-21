import ExtendibilityPaper.SectionEight.ShellPlacement
import ExtendibilityPaper.SectionEight.GluedExtensionSources

/-! The oriented recovery channel on the actual working completion of
either parent. Input and output registers are formed by a physical
placement of the selected source boundary shells. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar Geometry.TameParameterSpace
  Geometry.TameGrowth Geometry.MicroRecipe ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R a r : ℝ}
  (u : f.InnerNormalCollar n R)

def shellPlacement (ha : 0 < a) (p : N × ℝ) : Completion f.boundary a :=
  outwardPlacement u a a (p.1,projIcc (-a) a (by linarith) p.2)

theorem shellPlacement_on_band (ha : 0 < a) (p : N × ℝ) (hp : p.2 ∈ Icc (-a) a) :
    shellPlacement u ha p = outwardPlacement u a a (p.1,⟨p.2,hp⟩) := by
  unfold shellPlacement
  rw [projIcc_of_mem (show -a ≤ a by linarith) hp]

theorem shellPlacement_injective (ha : 0 < a) (haR : a < R) :
    InjOn (shellPlacement u ha) (univ ×ˢ Icc (-a) a) := by
  intro p hp q hq eq
  rw [shellPlacement_on_band u ha p hp.2,shellPlacement_on_band u ha q hq.2] at eq
  have h := outwardPlacement_injective u a a ha.le haR eq
  exact Prod.ext (congrArg (fun z : OutwardBand N a a => z.1) h) (congrArg (fun z : OutwardBand N a a => z.2.val) h)

theorem shellPlacement_physical (ha : 0 < a) (haR : a < R) (p : N × ℝ) (hp : p.2 ∈ Icc (-a) a) :
    extendedMap f n a (shellPlacement u ha p) = f.sourceOffsetMap n p := by
  rw [shellPlacement_on_band u ha p hp]
  exact extendedMap_outwardPlacement u a a ha.le haR _

variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

theorem shellPlacement_open (ha : 0 < a) (haR : a < R) {K : Set N} (hK : IsOpen K)
    (hr : 0 < r) (hra : 2*r < a) :
    IsOpenEmbedding (fun z : ↥(K ×ˢ Ioo (-r) (2*r)) => shellPlacement u ha z.val) := by
  let V := K ×ˢ Ioo (-r) (2*r)
  let S := {p : N × Icc (-a) a // p.2.val < a}
  let m : V → S := fun z => ⟨(z.val.1,⟨-z.val.2,
    by constructor <;> linarith [z.property.2.1,z.property.2.2]⟩),
    by linarith [z.property.2.1]⟩
  let e : S → N × ℝ := fun z => (z.val.1,z.val.2.val)
  have hei : IsEmbedding e := (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  let neg : N × ℝ ≃ₜ N × ℝ := (Homeomorph.refl N).prodCongr (Homeomorph.neg ℝ)
  have hmi : IsEmbedding m := (hei.of_comp_iff (f := m)).mp
    (show IsEmbedding (neg ∘ (Subtype.val : V → N × ℝ)) from neg.isEmbedding.comp IsEmbedding.subtypeVal)
  have hrange : range m = e ⁻¹' (K ×ˢ Ioo (-(2*r)) r) := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.property.1,by change -(2*r) < -w.val.2 ∧ -w.val.2 < r; constructor <;> linarith [w.property.2.1,w.property.2.2]⟩
    · rintro ⟨hz,h₁,h₂⟩
      let w : V := ⟨(z.val.1,-z.val.2.val),hz,by
        change -r < -z.val.2.val ∧ -z.val.2.val < 2*r
        change -(2*r) < z.val.2.val at h₁
        change z.val.2.val < r at h₂
        constructor <;> linarith⟩
      exact ⟨w,Subtype.ext (Prod.ext rfl (Subtype.ext (neg_neg _)))⟩
  have hm : IsOpenEmbedding m := ⟨hmi,hrange ▸ (hK.prod isOpen_Ioo).preimage hei.continuous⟩
  have hcomp := (openSignedChart_isOpenEmbedding u a a a ha.le ha le_rfl haR).comp hm
  convert hcomp using 1
  funext z
  rw [shellPlacement_on_band u ha z.val (by constructor <;> linarith [z.property.2.1,z.property.2.2])]
  rfl

variable [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
variable (hc : f.CurvatureBound n R)
variable (H : AmbientSpinSystem (Ambient d)) {U : Set (Ambient d)}
open TameStateFamily

theorem working_shell_recovery (ha : 0 < a) (haR : a < R) (hr : 0 < r) (hra : 2*r < a)
    (hscale : 256*r ≤ R) {micro : ℝ} (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (data : BallDataOn H U R)
    (buffer : (pointOfCollar u hc (ha.trans haR)).HasDataBuffer U a)
    (ref : Admission.IsReferenceExtendible data (standardScheduledConfigurations d micro r))
    {K : Set N} (hK : IsClopen K) (V : Set (N × ℝ))
    (inside : K ×ˢ Ioo (-r) (2*r) ⊆ V) (subset : V ⊆ K ×ˢ Icc (-a) a) :
    let s := workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
    let φ := shellPlacement u ha
    ∃ Φ : QChannel (s.RegionBasis (shellCut V φ 0)) (s.RegionBasis (shellCut V φ r)),
      ∀ (Q : Type*) [Fintype Q] [DecidableEq Q],
        Realizes ((constraints s data (φ '' V) r (by linarith)).witnessStatesWithAncilla Q)
          ((s.restriction (image_mono (inter_subset_left (s := V) (t := {p | p.2 ≤ 0})))).ancilla Q)
          ((s.restriction (image_mono (inter_subset_left (s := V) (t := {p | p.2 ≤ r})))).ancilla Q)
          (Φ.ancilla Q) := by
  intro s φ
  have ph (z) (hz : z ∈ V) : s.map (φ z) = f.sourceOffsetMap n z :=
    shellPlacement_physical u ha haR z (subset hz).2
  have hV : V ⊆ univ ×ˢ Icc (-a) a := fun _ hz => ⟨mem_univ _,(subset hz).2⟩
  obtain ⟨C,hC,hp⟩ := placed_shell_circuit s hc hr hscale hμ hmax hK V inside
    (fun z hz => (subset hz).1) φ ((shellPlacement_injective u ha haR).mono hV) (shellPlacement_open u ha haR hK.isOpen hr hra)
    ph U R (fun z hz => by rw [← ph z hz]; exact buffer _)
  exact exists_channel_of_admittedCircuit s data hC hp _ _ (by linarith) ref

end ExtendibilityPaper.SectionEight
