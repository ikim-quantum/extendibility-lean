import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow

/-! Transfer of global vacuum-sector nonemptiness between two charted
bridges. The finite window of the transport is internal: its data buffer at
both endpoints is retrieved from the transport, and the change of window is
the coherence of the global marginals. -/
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
  {b : SmoothBoundary d M N} {R δ r micro : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] {b' : SmoothBoundary d M' N'}

/-- The completed sources of a point and of its reparametrization have the
same physical image, hence the same data buffers. -/
theorem hasDataBuffer_of_reparametrized (e : SmoothBoundaryReparametrization b b') (q : Point b' R) {a : ℝ}
    (buf : (e.point q).HasDataBuffer U a) : q.HasDataBuffer U a := by
  intro z
  have h := buf ((completionHomeomorph e a).symm z)
  rwa [←completedMap_completionHomeomorph e a q,Homeomorph.apply_symm_apply] at h

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']

/-- The window of `charted_sector_nonemptiness_transfer` with its buffers:
all original-radius data balls around both completed endpoint sources lie
in the window. The buffers come from the transport path at its two ends. -/
theorem charted_sector_nonemptiness_transfer_buffered (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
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
      p.HasDataBuffer W (8*r) ∧ q.HasDataBuffer W (8*r) ∧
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
  refine ⟨W,hW,p₀ ▸ buf 0,hasDataBuffer_of_reparametrized e q (q₁ ▸ buf 1),?_,?_⟩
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

/-- A global seed on one charted bridge supplies a global state on a second
bridge in the latter's own material register. Both sectors refer only to
the global state; no finite window occurs in the statement. -/
theorem charted_global_sector_transfer (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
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
    (GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (a.label i)) →
      GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (c.label i))) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p ha hw hr ref (fun i => range (a.label i)) →
      GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (c.label i))) := by
  intro sr hw ref ha
  obtain ⟨W,hW,bp,bq,separate,joint⟩ := charted_sector_nonemptiness_transfer_buffered hd j k p q ij ik u v hu hv sep
    hs hl model model' F G ft gt a c hδ gap gap' hr hm hsmall sq σ admit
  constructor
  · intro seed
    exact (separateSectorNonempty_window_iff_global σ q ha hw hr ref _ hW bq).mp
      (separate ((separateSectorNonempty_window_iff_global σ p ha hw hr ref _ hW bp).mpr seed))
  · intro far seed
    exact (jointSectorNonempty_window_iff_global σ q ha hw hr ref _ hW bq).mp
      (joint far ((jointSectorNonempty_window_iff_global σ p ha hw hr ref _ hW bp).mpr seed))

end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.hasDataBuffer_of_reparametrized,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.charted_sector_nonemptiness_transfer_buffered,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.charted_global_sector_transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
