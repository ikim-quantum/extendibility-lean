import ExtendibilityPaper.SectionNine.BridgeTransportScaleMacro
import ExtendibilityPaper.Quantum.TameSelectedQuantumChartOverlap

/-! Every small-radius comparison chart restricts to an original-radius
chart whose local channels agree on all inputs, including outside the IC. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 950000
open Set
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily
open TameSelectedQuantumChart TameSelectedAnchoredChannel TameSelectedMacroRecovery TameSelectedNearbyChannel TameSelectedStateFamily ImmersedConstraints
universe u v w uA
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r : ℝ}
  (p : Point b R) (hQ : 0<Q) (hQR : Q≤R)
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
  (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (K : Set N) (hr : 0<r) (hw : 8*r<Q) (hrQ : r≤Q) (buf : p.HasDataBuffer U (8*r))
local notation "small" => p.restrictScale hQ hQR
local notation "Dq" => BallDataOn.ofFiniteState (R:=Q) hU σ
local notation "Dr" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "src" => workingSource H p (8*r) (by linarith only [hr]) (hw.trans_le hQR)



theorem restrictedBuffer {a : ℝ} (buffer : p.HasDataBuffer U a) :
    (small).HasDataBuffer U a := fun z => (Metric.ball_subset_ball hQR).trans (buffer z)

def lowerPoint {K : Set N} {f : Point b R} (x : BufferedRelativePoint f K (8*r) U) :
    BufferedRelativePoint (f.restrictScale hQ hQR) K (8*r) U :=
  ⟨x.val.restrictScale hQ hQR,x.property.1,restrictedBuffer x.val hQ hQR x.property.2⟩

theorem continuous_lowerPoint {f : Point b R} :
    Continuous (lowerPoint (f:=f) (K:=K) (r:=r) (U:=U) hQ hQR) :=
  ((Point.continuous_restrictScale hQ hQR).comp continuous_subtype_val).subtype_mk _

private theorem local_channel_congr {x y : Point b R} {a c : ℝ}
    {ha : 0≤a} {hc : 0≤c} {haR : a<R} {hcR : c<R}
    (e : SourceEmbedding (workingSource H y c hc hcR) (workingSource H x a ha haR))
    {X Y : Set (Completion b a)} (eq : X=Y)
    (hx : e.map '' visibleRegion b c ⊆ X) (hy : e.map '' visibleRegion b c ⊆ Y)
    (Ψ : QChannel (OriginalBasis (H:=H) x) ((workingSource H x a ha haR).RegionBasis X))
    (Φ : QChannel (OriginalBasis (H:=H) x) ((workingSource H x a ha haR).RegionBasis Y))
    (he : HEq Ψ Φ) :
    (TameNearbyWitnessRestriction.channel e hx).comp Ψ =
      (TameNearbyWitnessRestriction.channel e hy).comp Φ := by
  subst Y
  rw [eq_of_heq he]

theorem restore_chart {f : Point b R} (x : BufferedRelativePoint f K (8*r) U)
    (C : Chart.{u,v,w,uA} Dq (f.restrictScale hQ hQR) K hr hw hrQ (lowerPoint hQ hQR x)) :
    ∃ D : Chart.{u,v,w,uA} Dr f K hr (hw.trans_le hQR) (hrQ.trans hQR) x,
      ∃ eq : D.domain=(lowerPoint hQ hQR) ⁻¹' C.domain,
        ∀ y z (hy : y∈D.domain) (hz : z∈D.domain),
          D.channel hy hz=C.channel (q:=lowerPoint hQ hQR y) (s:=lowerPoint hQ hQR z)
            (eq.subset hy) (eq.subset hz) := by
  let A := pullAnchor x.val hQ hQR C.anchor
  let j (y : A.domain) : C.anchor.domain := ⟨y.val.restrictScale hQ hQR,y.property⟩
  have spec (y : A.domain) (hb : y.val.HasDataBuffer U (8*r)) :=
    restore_macro.{u,v,w,uA} y.val hQ hQR hU σ K hr hw hrQ hb
      (C.macroChannel (j y) (restrictedBuffer y.val hQ hQR hb))
      (C.preserves (j y) (restrictedBuffer y.val hQ hQR hb))
      (C.core (j y) (restrictedBuffer y.val hQ hQR hb))
  let D : Chart.{u,v,w,uA} Dr f K hr (hw.trans_le hQR) (hrQ.trans hQR) x :=
    ⟨A,fun y hb => (spec y hb).choose,fun y hb => (spec y hb).choose_spec.2.1,
      fun y hb => (spec y hb).choose_spec.2.2⟩
  refine ⟨D,rfl,?_⟩
  intro y z hy hz
  let e := A.embedding (H:=H) ⟨y.val,hy⟩ ⟨z.val,hz⟩
  symm
  exact local_channel_congr (x:=y.val) (y:=z.val) e
    (restricted_cut y.val hQ hQR (by linarith : 0≤8*r) hw K (3*r)) _ _
    (C.macroChannel (j ⟨y.val,hy⟩) _) (D.macroChannel ⟨y.val,hy⟩ _) (spec ⟨y.val,hy⟩ y.property.2).choose_spec.1

end ExtendibilityPaper.SectionNine.GeometricCollar
