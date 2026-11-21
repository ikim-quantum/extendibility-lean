import ExtendibilityPaper.SectionNine.BridgeGeometricCollarEndpoint
import ExtendibilityPaper.SectionNine.BridgeFrameReadoutChannels
import ExtendibilityPaper.SectionNine.BridgeTransportScaleChart

/-! The source-coordinate sectors of the Section 7 readout families are
the two geometric half-collar sectors on the original bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
open Set Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe MovingAnnuli
open TameSelectedTransportReadoutPath TameSelectedQuantumChart ImmersedConstraints FiniteEmbeddedWitness
universe u v w v' w'
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {M' : Type v'} {N' : Type w'} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R Q r : ℝ}
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] (p : P → Point b R) (hQ : 0<Q) (hQR : Q≤R)
  (t₀ t : P) {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hr : 0<r) (sq : r≤(MainScales.constants d).macroscopic*Q) (ends : Bool → Set N)
local notation "smallWidth" => MainScales.constants_working_width_lt hr sq
local notation "ref" => MainScales.constants_reference_le_data hr sq
local notation "smallHost" => materialHost (fun s => (p s).restrictScale hQ hQR) t₀ (fun s => restrictedBuffer (p s) hQ hQR (buf s))
local notation "readout" => Family (b:=b') (H:=H) (X₀:=U) (hr:=hr) (hw:=smallWidth) smallHost ∅
local notation "src" => workingSource H (p t) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR)
local notation "K" => (fun i => occurrence (p t) (8*r) (ends i))

private theorem self_reference : (H.restriction hU hU Subset.rfl).mapState σ=σ := by
  classical
  apply QState.ext
  exact FiniteSystem.restriction_self (H:=H.siteBasis) σ.val

theorem separate_readout_eq_sector (Y : Bool → readout)
    (hd : Disjoint ((Y false).visibleImage t) ((Y true).visibleImage t))
    (incl : ∀ i, (Y i).visibleImage t ⊆ K i)
    (sites : ∀ i, (src).regionSites ((Y i).visibleImage t)=(src).regionSites (K i))
    (emb : ∀ i, InjOn (src).map (K i)) (win : ∀ i, (src).map '' K i ⊆ U) :
    separateAt t sq hU σ (fun _ => hU) (fun _ => Subset.rfl) Y hd =
      separateSector hU σ (p t) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR) hr ((ref).trans hQR) ends emb win := by
  apply Set.ext
  intro ρ
  rw [separate_endpoint_iff (p t) hU σ (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR) hr ref hQR (buf t) ends
    (fun i => (Y i).visibleImage t) incl sites emb win]
  have marg := coordinateAnchor_marginal t sq hU σ (fun _ => hU) (fun _ => Subset.rfl) Y hd
  have self : (H.restriction hU hU Subset.rfl).mapState σ=σ := self_reference hU σ
  unfold annularReference at marg
  simp only [self] at marg
  unfold separateAt SigmaSeparate
  simp only [Set.mem_ofPred_eq]
  have cons := TameSelectedStateFamily.rawStateSet_empty (BallDataOn.ofFiniteState (R:=Q) hU σ) (8*r)
    (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) smallWidth hr ref (by linarith) ((p t).restrictScale hQ hQR)
  unfold TameSelectedStateFamily.rawStateSet TameStateFamily.rawStateSet at cons
  apply and_congr (Set.ext_iff.mp cons ρ)
  constructor
  · intro h i
    cases i
    · exact h.1.trans (marg false)
    · exact h.2.trans (marg true)
  · intro h
    exact ⟨(h false).trans (marg false).symm,(h true).trans (marg true).symm⟩

theorem joint_readout_eq_sector (Y : readout)
    (incl : Y.visibleImage t ⊆ K false ∪ K true)
    (sites : (src).regionSites (Y.visibleImage t)=(src).regionSites (K false ∪ K true))
    (emb : InjOn (src).map (K false ∪ K true)) (win : (src).map '' (K false ∪ K true) ⊆ U) :
    jointAt hU t sq hU σ Subset.rfl Y =
      jointSector hU σ (p t) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR) hr ((ref).trans hQR) ends emb win := by
  apply Set.ext
  intro ρ
  have marg := (exists_joint_anchor (src) (Y.visibleImage t) (jointReference hU t sq hU σ Subset.rfl Y)).choose_spec
  change ((src).readout (Y.visibleImage t)).mapState (jointAnchor hU t sq hU σ Subset.rfl Y)=_ at marg
  unfold jointReference at marg
  rw [show (H.restriction hU hU Subset.rfl).mapState σ=σ from self_reference hU σ] at marg
  unfold jointAt Sigma11 jointSector
  simp only [Set.mem_ofPred_eq]
  have cons := TameSelectedStateFamily.rawStateSet_empty (BallDataOn.ofFiniteState (R:=Q) hU σ) (8*r)
    (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) smallWidth hr ref (by linarith) ((p t).restrictScale hQ hQR)
  unfold TameSelectedStateFamily.rawStateSet TameStateFamily.rawStateSet at cons
  let vis := visibleRegion_subset_witnessRegion b (8*r) (mul_pos (by norm_num : (0:ℝ)<2) hr)
  apply and_congr (Set.ext_iff.mp (cons.trans (buffered_convex_scale (src) hU σ hr ref hQR (buf t) vis)) ρ)
  have vac := vacuum_iff_same_register (src) incl (union_subset (occurrence_visible _ _ _) (occurrence_visible _ _ _)) sites emb hU win ρ σ
  exact Iff.trans ⟨fun h => h.trans marg,fun h => h.trans marg.symm⟩ vac
end ExtendibilityPaper.SectionNine.GeometricCollar
