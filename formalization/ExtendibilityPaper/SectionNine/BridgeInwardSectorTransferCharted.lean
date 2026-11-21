import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferPropagation
import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransferPath
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorTransfer

/-! Transport of the two vacuum sectors between charted bridges whose outer
fillings are tame as regions at the radius `R` of the bridges. The exterior
tubes of the fillings have the separate radius `e`, with `8r<e≤R`. The
sectors are on the half-collars of depth `R/2` and the numerical hierarchy
is the one at `R/8`. -/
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
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R δ r micro e : ℝ}

/-- The deformation of Lemma 9.4 and the transport of Proposition 9.5 for
two charted endpoints with one-sided tame fillings. -/
theorem inward_charted_outer_transport (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).toImmersedRegion.IsTame R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (fe : ∀ i, (F i).IsTameBoundary e) (ge : ∀ i, (G i).IsTameBoundary e) (eR : e≤R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (he : 8*r<e) :
    ∃ (E : SmoothBoundaryReparametrization b b') (P : unitInterval → Point b R)
      (sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2)),
      P 0=p ∧ P 1=E.point q ∧ (∀ i, E.boundary '' range (a.label i)=range (c.label i)) ∧
      ∀ (H : AmbientSpinSystem.{0,u} (Ambient d)) (σ : GlobalState H.siteBasis)
        (_ : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
          (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ),
        ∃ (U : Set (Ambient d)) (hU : Bornology.IsBounded U) (buf : ∀ t, (P t).HasDataBuffer U (8*r))
          (adm : FiniteSource.IsExtendible hU (σ.state (H.regionSites U hU)) (standardScheduledConfigurations d micro r)),
          TransportsOuterSectors P sP (fun i => range (a.label i)) δ hr hm hsmall sq buf H hU _ adm := by
  obtain ⟨m,ranges,sm,reg⟩ := a.regular
  obtain ⟨E,marks,L,start,finish,sL,std⟩ := charted_inward_bridge_deformation hd j k p q ij ik u v hu hv sep hs hl
    model model' F G ft gt fe ge eR m c hδ gap gap'
  let P (t : unitInterval) := L t.val
  have sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2) :=
    sL.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨E,P,sP,start,finish,fun i => ranges i ▸ marks i,?_⟩
  intro H σ admit
  let path : C(unitInterval,Point b R) := ⟨P,Point.continuous_of_jointly_smooth_immersion P sP⟩
  obtain ⟨U,hU,buf,adm⟩ := finite_reference_window path (a:=8*r) (by positivity)
    H σ (standardScheduledConfigurations d micro r) admit
  choose D face clear using fun t : unitInterval => std t.val
  let disk (i : Bool) (t : unitInterval) := D t i
  have tame (i : Bool) (t : unitInterval) := (face t i).1
  choose ν curv col using fun i t => (tame i t).2
  refine ⟨U,hU,buf,adm,?_⟩
  rw [← show (fun i => range (m.label i))=(fun i => range (a.label i)) from funext ranges]
  exact inward_outer_transport P sP m.label sm reg m.open_range (m.disjoint sep hl) disk ν
    (fun i t => (col i t).some) (fun i t => (face t i).2.1)
    (fun i t => (face t i).2.2.1) (fun i t => (face t i).2.2.2.1) (fun i t => (face t i).2.2.2.2)
    clear hr hm hsmall sq he buf H hU _ adm

/-- Transfer of sector nonemptiness in a finite window that contains the
data buffers of both endpoints. -/
theorem inward_charted_sector_transfer_buffered (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).toImmersedRegion.IsTame R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (fe : ∀ i, (F i).IsTameBoundary e) (ge : ∀ i, (G i).IsTameBoundary e) (eR : e≤R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (he : 8*r<e)
    {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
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
  obtain ⟨E,P,sP,p₀,q₁,marks,action⟩ := inward_charted_outer_transport hd j k p q ij ik u v hu hv sep hs hl model model'
    F G ft gt fe ge eR a c hδ gap gap' hr hm hsmall sq he
  obtain ⟨W,hW,buf,adm,trans⟩ := action H σ admit
  let finiteRef := σ.state (H.regionSites W hW)
  let n (i) := range (a.label i)
  let m (i) := range (c.label i)
  let Φ := materialForward P (Point.continuous_of_jointly_smooth_immersion P sP) 0 1 readoutInterval W buf H hW finiteRef
    hr hm hsmall sr (adm.ofFiniteState R)
  obtain ⟨ei,wi,move,both⟩ := trans
  refine ⟨W,hW,p₀ ▸ buf 0,hasDataBuffer_of_reparametrized E q (q₁ ▸ buf 1),?_,?_⟩
  · intro seed
    change SeparateSectorNonempty hW finiteRef p ha hw hr ref n at seed
    rw [←p₀] at seed
    obtain ⟨_,_,ρ,hρ⟩ := seed
    have placed : SeparateSectorNonempty hW finiteRef (P 1) ha hw hr ref n := ⟨ei 1,wi 1,Φ.mapState ρ,move hρ⟩
    rw [q₁] at placed
    obtain ⟨hi,win,η,hη⟩ := placed
    obtain ⟨hi',win',carry⟩ := relabel_separate_sector E q hW finiteRef ha hw hr ref n m marks hi win
    exact ⟨hi',win',_,(carry η).mp hη⟩
  · intro far seed
    change JointSectorNonempty hW finiteRef p ha hw hr ref n at seed
    rw [←p₀] at seed
    obtain ⟨_,_,ρ,hρ⟩ := seed
    obtain ⟨ej,wj,move'⟩ := both far
    have placed : JointSectorNonempty hW finiteRef (P 1) ha hw hr ref n := ⟨ej 1,wj 1,Φ.mapState ρ,move' hρ⟩
    rw [q₁] at placed
    obtain ⟨hi,win,η,hη⟩ := placed
    obtain ⟨hi',win',carry⟩ := relabel_joint_sector E q hW finiteRef ha hw hr ref n m marks hi win
    exact ⟨hi',win',_,(carry η).mp hη⟩

/-- A global seed on a charted bridge gives a global state in the sectors
of a second charted bridge with one-sided tame fillings. -/
theorem inward_charted_global_sector_transfer (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).toImmersedRegion.IsTame R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (fe : ∀ i, (F i).IsTameBoundary e) (ge : ∀ i, (G i).IsTameBoundary e) (eR : e≤R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hδ : 0≤δ) (gap : ∀ x∈(F false).image, ∀ y∈(F true).image, δ≤dist x y)
    (gap' : ∀ x∈(G false).image, ∀ y∈(G true).image, δ≤dist x y)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (he : 8*r<e)
    {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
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
  obtain ⟨W,hW,bp,bq,separate,joint⟩ := inward_charted_sector_transfer_buffered hd j k p q ij ik u v hu hv sep
    hs hl model model' F G ft gt fe ge eR a c hδ gap gap' hr hm hsmall sq he σ admit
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
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.inward_charted_outer_transport,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_charted_sector_transfer_buffered,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.inward_charted_global_sector_transfer] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
