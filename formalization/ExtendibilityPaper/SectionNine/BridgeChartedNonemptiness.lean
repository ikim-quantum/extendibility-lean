import ExtendibilityPaper.SectionNine.BridgeChartedTransport
import ExtendibilityPaper.SectionNine.BridgeSectorRelabel

/-! Transfer of vacuum-sector nonemptiness in the two original bridge registers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
universe u
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame TameStateFamily MicroRecipe MovingAnnuli BridgeSpine
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R δ r micro : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

def SeparateSectorNonempty (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) (p : Point b R)
    {a : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (n : Bool → Set N) : Prop :=
  ∃ (hi : ∀ i, InjOn (workingSource H p a ha haR).map (occurrence p a (n i)))
    (wi : ∀ i, (workingSource H p a ha haR).map '' occurrence p a (n i)⊆U),
    (separateSector hU σ p ha haR hr hrR n hi wi).Nonempty

def JointSectorNonempty (hU : Bornology.IsBounded U) (σ : H.RegionState U hU) (p : Point b R)
    {a : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (n : Bool → Set N) : Prop :=
  let K := occurrence p a (n false) ∪ occurrence p a (n true)
  ∃ (hi : InjOn (workingSource H p a ha haR).map K) (wi : (workingSource H p a ha haR).map '' K⊆U),
    (jointSector hU σ p ha haR hr hrR n hi wi).Nonempty

variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] [IsManifold (𝓡∂ d) ∞ M']
  [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] {b' : SmoothBoundary d M' N'}

/-- A seed state on one charted bridge supplies a state on a second bridge,
in the latter's own source coordinates. The common finite window is chosen
from the deformation and the global reference, before the seed state. -/
theorem charted_sector_nonemptiness_transfer (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d) (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).IsTameBoundary R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R) (MainScales.constants d).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    ∃ (W : Set (Ambient d)) (hW : Bornology.IsBounded W),
      let finiteRef := σ.state (H.regionSites W hW)
      (SeparateSectorNonempty hW finiteRef p ha hw hr ref (fun i => range (a.label i)) →
        SeparateSectorNonempty hW finiteRef q ha hw hr ref (fun i => range (c.label i))) ∧
      (16*r<δ → JointSectorNonempty hW finiteRef p ha hw hr ref (fun i => range (a.label i)) →
        JointSectorNonempty hW finiteRef q ha hw hr ref (fun i => range (c.label i))) := by
  intro sr hw ref ha
  obtain ⟨e,P,sP,p₀,q₁,marks,action⟩ := charted_outer_transport hd j k p q ij ik u v hu hv sep hs hl model model'
    F G ft gt a c hδ gap gap' hr hm hsmall sq
  obtain ⟨W,hW,buf,adm,trans⟩ := action H σ admit
  let finiteRef := σ.state (H.regionSites W hW)
  let n (i) := range (a.label i)
  let m (i) := range (c.label i)
  let Φ := materialForward P (Point.continuous_of_jointly_smooth_immersion P sP) 0 1 readoutInterval W buf H hW finiteRef
    hr hm hsmall sr (adm.ofFiniteState R)
  obtain ⟨ei,wi,move,both⟩ := trans
  refine ⟨W,hW,?_,?_⟩
  · intro seed
    change SeparateSectorNonempty hW finiteRef p ha hw hr ref n at seed
    rw [←p₀] at seed
    obtain ⟨_,_,ρ,hρ⟩ := seed
    have placed : SeparateSectorNonempty hW finiteRef (P 1) ha hw hr ref n := ⟨ei 1,wi 1,Φ.mapState ρ,move hρ⟩
    rw [q₁] at placed
    obtain ⟨hi,win,η,hη⟩ := placed
    obtain ⟨hi',win',carry⟩ := relabel_separate_sector e q hW finiteRef ha hw hr ref n m marks hi win
    exact ⟨hi',win',_,(carry η).mp hη⟩
  · intro far seed
    change JointSectorNonempty hW finiteRef p ha hw hr ref n at seed
    rw [←p₀] at seed
    obtain ⟨_,_,ρ,hρ⟩ := seed
    obtain ⟨ej,wj,move'⟩ := both far
    have placed : JointSectorNonempty hW finiteRef (P 1) ha hw hr ref n := ⟨ej 1,wj 1,Φ.mapState ρ,move' hρ⟩
    rw [q₁] at placed
    obtain ⟨hi,win,η,hη⟩ := placed
    obtain ⟨hi',win',carry⟩ := relabel_joint_sector e q hW finiteRef ha hw hr ref n m marks hi win
    exact ⟨hi',win',_,(carry η).mp hη⟩

end ExtendibilityPaper.SectionNine.GeometricCollar
