import ExtendibilityPaper.SectionNine.BridgeSpineOverlappingEndpoints
import ExtendibilityPaper.SectionNine.BridgeSpineSmoothLabels
import ExtendibilityPaper.SectionNine.BridgeStandardOuterTransport
import ExtendibilityPaper.SectionNine.BridgeStandardTransportWindow

/-! Transport between charted endpoints with an extendible global reference. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
universe u
open ExtendibilityPaper.Geometry BridgeFrame BridgeSpine TameParameterSpace WorkingCollar
open TameStateFamily MicroRecipe MovingAnnuli
variable {d : ℕ} [NeZero d] {M N M' N' : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ r micro : ℝ}

/-- The two original labeled charts and their standard physical ends determine
a path for which the original Section 7 channel preserves the separate sector,
and also the joint sector at sufficient clearance. Compactness supplies the
data window and global extendibility supplies its reference tests. -/
theorem charted_outer_transport (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) :
    ∃ (e : SmoothBoundaryReparametrization b b') (P : unitInterval → Point b R)
      (sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2)),
      P 0=p ∧ P 1=e.point q ∧ (∀ i, e.boundary '' range (a.label i)=range (c.label i)) ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis)
        (_ : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
          (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ),
        ∃ (U : Set (Ambient d)) (hU : Bornology.IsBounded U) (buf : ∀ t, (P t).HasDataBuffer U (8*r))
          (adm : FiniteSource.IsExtendible hU (σ.state (H.regionSites U hU)) (standardScheduledConfigurations d micro r)),
          TransportsOuterSectors P sP (fun i => range (a.label i)) δ hr hm hsmall sq buf H hU _ adm := by
  obtain ⟨m,ranges,sm,reg⟩ := a.regular
  obtain ⟨e,marks,L,start,finish,sL,std⟩ := charted_bridge_deformation hd j k p q ij ik u v hu hv sep hs hl
    model model' F G ft gt m c hδ gap gap'
  let P (t : unitInterval) := L t.val
  have sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2) :=
    sL.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨e,P,sP,start,finish,fun i => ranges i ▸ marks i,?_⟩
  intro H σ admit
  let path : C(unitInterval,Point b R) := ⟨P,Point.continuous_of_jointly_smooth_immersion P sP⟩
  obtain ⟨U,hU,buf,adm⟩ := finite_reference_window path (a:=8*r) (by positivity)
    H σ (standardScheduledConfigurations d micro r) admit
  choose D face clear using fun t : unitInterval => std t.val
  let disk (i : Bool) (t : unitInterval) := D t i
  have tame (i : Bool) (t : unitInterval) := (face t i).1
  choose ν curv ht using fun i t => (tame i t).2
  refine ⟨U,hU,buf,adm,?_⟩
  rw [← show (fun i => range (m.label i))=(fun i => range (a.label i)) from funext ranges]
  exact standard_outer_transport P sP m.label sm reg m.open_range (m.disjoint sep hl) disk ν ht
    (fun i t => (face t i).2.1) (fun i t => (face t i).2.2.1) (fun i t => (face t i).2.2.2)
    clear hr hm hsmall sq buf H hU _ adm

end ExtendibilityPaper.SectionNine.GeometricCollar
