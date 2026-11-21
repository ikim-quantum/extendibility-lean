import ExtendibilityPaper.SectionNine.BridgeTransportScaleChart
import ExtendibilityPaper.SectionNine.BridgeTransportAtlasComparison
import ExtendibilityPaper.Quantum.TameSelectedTransport

/-! The specified Section 7 path transport agrees on its admitted states
at two control radii for the same finite physical reference. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe
open TameSelectedNearbyChannel TameSelectedQuantumChart TameSelectedTransport Transport
universe u v w
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R Q r micro : ℝ}
  (f : Point b R) (hQ : 0<Q) (hQR : Q≤R)
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
  (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (K : Set N) (hK : IsClopen K) (hr : 0<r) (hm : 0<micro)
  (hsmall : micro≤(MainScales.constants d).microscopic*r)
  (sq : r≤(MainScales.constants d).macroscopic*Q) (sr : r≤(MainScales.constants d).macroscopic*R)
local notation "Dq" => BallDataOn.ofFiniteState (R:=Q) hU σ
local notation "Dr" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "sm" => lowerPoint (f:=f) (K:=K) (r:=r) (U:=U) hQ hQR
local notation "csm" => continuous_lowerPoint (f:=f) (K:=K) (r:=r) (U:=U) hQ hQR
local notation "cfg" => standardScheduledConfigurations d micro r

theorem buffered_transport_scale {x y : BufferedRelativePoint f K (8*r) U} (γ : Path x y)
    (dq : Admission.IsReferenceExtendible Dq cfg) (dr : Admission.IsReferenceExtendible Dr cfg)
    (ρ : states Dr K hr (MainScales.constants_working_width_lt hr sr) (MainScales.constants_reference_le_data hr sr) x.val) :
    (((bufferedTransport.{u,v,w,0} Dr f K hr hm hsmall sr hK dr).comparison γ).forward).mapState ρ.val =
      (((bufferedTransport.{u,v,w,0} Dq (f.restrictScale hQ hQR) K hr hm hsmall sq hK dq).comparison
        (γ.map csm)).forward).mapState ρ.val := by
  let L := TameSelectedQuantumChart.atlas.{u,v,w,0} Dr f K hr hm hsmall (MainScales.constants_transport_bound hr sr) hK dr
  let D := TameSelectedQuantumChart.atlas.{u,v,w,0} Dq (f.restrictScale hQ hQR) K hr hm hsmall (MainScales.constants_transport_bound hr sq) hK dq
  let P := D.pullback sm csm
  let e (z : BufferedRelativePoint f K (8*r) U)
      (a : states Dr K hr (MainScales.constants_working_width_lt hr sr) (MainScales.constants_reference_le_data hr sr) z.val) :
      states Dq K hr (MainScales.constants_working_width_lt hr sq) (MainScales.constants_reference_le_data hr sq) (sm z).val :=
    ⟨a.val,(original_states_scale z.val hQ hQR hU σ K hr (MainScales.constants_working_width_lt hr sq)
      (MainScales.constants_reference_le_data hr sq) z.property.2).symm ▸ a.property⟩
  have agree := path_actions_agree L P e (x:=x) (y:=y)
  have localEq : e y (L.pathAction γ ρ)=P.pathAction γ (e x ρ) := by
    apply agree _ γ ρ
    intro z
    let B := chosenChart.{u,v,w,0} Dr f K hr hm hsmall (MainScales.constants_transport_bound hr sr) hK dr z
    let C := chosenChart.{u,v,w,0} Dq (f.restrictScale hQ hQR) K hr hm hsmall (MainScales.constants_transport_bound hr sq) hK dq (sm z)
    obtain ⟨C',eq,channel⟩ := restore_chart hQ hQR hU σ K hr _ _ z C
    obtain ⟨V,op,mem,sub,loc⟩ := B.exists_open_channel_overlap C'
      (MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr sr)) hm
      (MainScales.microscopic_bound hsmall) hK dr z ⟨B.mem_domain,C'.mem_domain⟩
    refine ⟨z,sm z,V,op,mem,fun a ha => (sub ha).1,fun a ha => eq.subset (sub ha).2,?_⟩
    intro a b ha hb ψ
    apply Subtype.ext
    exact ((loc a b ha hb).1 ψ.property).trans
      (congrArg (fun c => QChannel.mapState c ψ.val) (channel a b (sub ha).2 (sub hb).2))
  have eq := congrArg Subtype.val localEq
  rw [show P.pathAction γ=D.pathAction (γ.map csm) from D.pullback_pathAction sm csm γ] at eq
  have large := bufferedTransport_toEquiv.{u,v,w,0} Dr f K hr hm hsmall sr hK dr γ
  have little := bufferedTransport_toEquiv.{u,v,w,0} Dq (f.restrictScale hQ hQR) K hr hm hsmall sq hK dq (γ.map csm)
  change (L.pathAction γ ρ).val=(D.pathAction (γ.map csm) (e x ρ)).val at eq
  rw [←show _=L.pathAction γ from large,←show _=D.pathAction (γ.map csm) from little] at eq
  exact eq

end ExtendibilityPaper.SectionNine.GeometricCollar
