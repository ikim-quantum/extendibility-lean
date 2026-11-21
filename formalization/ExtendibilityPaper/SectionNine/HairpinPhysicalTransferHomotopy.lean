import ExtendibilityPaper.SectionNine.BridgeGlobalSectorTransfer
import ExtendibilityPaper.SectionNine.BridgeSpineStandardConnection
import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryRelabel

/-! Propagation of the two global vacuum sectors along a supplied regular
homotopy of bridges. The input is a `StandardConnection`: a jointly smooth
path of tame points, every slice of which has its two labeled outer faces
on the frontiers of tame disks at a common clearance. The labels are only
continuous with open disjoint ranges. Their smooth regular parameters are
derived from the disks of the initial slice, the finite window and its
buffers from compactness of the path, and the channel is the actual
Section 7 forward channel of the path. No transport channel, step chain or
window is assumed. A second step removes a change of source parameters
at the target. Both statements are for one spin system, one global state
and one reference radius, on the geometric half-collars of the labels. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Metric Filter Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer
universe u
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar BridgeFrame TameStateFamily MicroRecipe
open MovingAnnuli BridgeSpine GeometricCollar

section Labels
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {b : SmoothBoundary d M N} {R δ : ℝ}

/-- A continuous label of the frontier of a smooth disk, embedded by the
boundary immersion, has a smooth regular parameter: a bijection of the
round sphere after which the label is smooth with injective differential.
The range of the label is unchanged. -/
theorem exists_regular_reparameter [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
    (f : ImmersedRegion d M N) (ν : f.UnitNormal)
    (n : RoundBall.Boundary d → N) (cn : Continuous n) (D : SmoothDiskEmbedding d)
    (emb : Injective (f.boundaryMap ∘ n)) (face : range (f.boundaryMap ∘ n)=frontier D.image) :
    ∃ a : RoundBall.Boundary d → RoundBall.Boundary d, Bijective a ∧
      ContMDiff (𝓡 (d-1)) (𝓡 (d-1)) ∞ (n ∘ a) ∧
      ∀ x, Injective (mfderiv (𝓡 (d-1)) (𝓡 (d-1)) (n ∘ a) x) := by
  let : Nonempty (RoundBall.Boundary d) := ⟨RoundBall.boundaryBasepoint d⟩
  let g := f.boundaryMap ∘ n
  let a (x : RoundBall.Boundary d) := invFun g (D.boundaryMap x)
  have ranges : range g=range D.boundaryMap := face.trans D.boundaryMap_range_eq_frontier.symm
  have lift (x) : g (a x)=D.boundaryMap x :=
    invFun_eq (show D.boundaryMap x∈range g from ranges ▸ mem_range_self x)
  have ca : Continuous a :=
    ((f.boundaryMap.contMDiff.continuous.comp cn).isClosedEmbedding emb).isEmbedding.continuous_iff.mpr
      (show Continuous (g ∘ a) from (funext lift : g ∘ a=D.boundaryMap) ▸ D.boundaryMap.contMDiff.continuous)
  have onto : Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := ranges ▸ mem_range_self (f:=g) y
    exact ⟨x,emb ((lift x).trans hx)⟩
  have into : Injective a := by
    intro x y e
    apply D.boundaryMap_injective
    rw [←lift x,←lift y,e]
  have trace : f.boundaryMap ∘ (n ∘ a)=D.boundaryMap := funext lift
  have sm := smooth_boundary_parameter_lift f ν (n ∘ a) (cn.comp ca) (trace ▸ D.boundaryMap.contMDiff)
  refine ⟨a,⟨into,onto⟩,sm,?_⟩
  intro x
  have reg := D.toImmersedRegion.boundaryDerivative_injective x
  change Injective (mfderiv (𝓡 (d-1)) (𝓡 d) D.boundaryMap x) at reg
  rw [←trace,mfderiv_comp x (f.boundaryMap.contMDiff.mdifferentiableAt (by simp))
    (sm.mdifferentiableAt (by simp))] at reg
  intro y z hyz
  exact reg (congrArg (mfderiv (𝓡 (d-1)) (𝓡 d) f.boundaryMap ((n ∘ a) x)) hyz)

/-- A standard connection does not depend on the parameters of its labeled
faces: the labels may be precomposed with bijections of the sphere. -/
theorem standardConnection_precomp {n : Bool → RoundBall.Boundary d → N} {p q : Point b R}
    (h : StandardConnection n δ p q) (a : Bool → RoundBall.Boundary d → RoundBall.Boundary d)
    (ha : ∀ i, Bijective (a i)) : StandardConnection (fun i => n i ∘ a i) δ p q := by
  obtain ⟨L,l,r,s,slices⟩ := h
  refine ⟨L,l,r,s,fun t => ?_⟩
  obtain ⟨D,faces,clear⟩ := slices t
  refine ⟨D,fun i => ⟨(faces i).1,(faces i).2.1.comp (ha i).injective,?_,fun z => (faces i).2.2.2 (a i z)⟩,clear⟩
  change range (((L t).f.boundaryMap ∘ n i) ∘ a i)=_
  rw [(ha i).surjective.range_comp]
  exact (faces i).2.2.1

/-- At positive clearance the two labels of a standard outer slice have
disjoint ranges. -/
theorem disjoint_labels_of_slice {n : Bool → RoundBall.Boundary d → N} {p : Point b R}
    (h : StandardOuterSlice n δ p) (hδ : 0<δ) : Disjoint (range (n false)) (range (n true)) := by
  obtain ⟨D,faces,clear⟩ := h
  apply disjoint_left.mpr
  rintro z ⟨x,rfl⟩ ⟨y,hy⟩
  have h₀ : p.f.boundaryMap (n false x)∈(D false).image :=
    (D false).isClosed_image.frontier_subset ((faces false).2.2.1 ▸ mem_range_self x)
  have h₁ : p.f.boundaryMap (n false x)∈(D true).image := by
    rw [←hy]
    exact (D true).isClosed_image.frontier_subset ((faces true).2.2.1 ▸ mem_range_self y)
  have far := clear _ h₀ _ h₁
  rw [dist_self] at far
  linarith

end Labels

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R δ r micro : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)}
variable {M' N' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N'] {b' : SmoothBoundary d M' N'}
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']

omit [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M'] in
/-- **Transport of the global sectors along a regular homotopy.** Let the
tame points `p` and `q` be joined by a standard connection for labels that
are continuous with open disjoint ranges. Under the microscopic hypothesis
on the global state at thickness `micro` and radius `r`, a state in the
global separate sector of `p` gives one for `q`, and at clearance above
`16*r` a state in the global joint sector of `p` gives one for `q`. The
half-collars are those of the same labels, the working width is `8*r`, and
the channel is the Section 7 forward channel of the homotopy itself. -/
theorem standardConnection_global_sector_transfer (n : Bool → RoundBall.Boundary d → N)
    (cn : ∀ i, Continuous (n i)) (jo : ∀ i, IsOpen (range (n i)))
    (di : Disjoint (range (n false)) (range (n true)))
    {p q : Point b R} (conn : StandardConnection n δ p q)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R) (MainScales.constants d).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    (GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (n i)) →
      GlobalSeparateSectorNonempty σ q ha hw hr ref (fun i => range (n i))) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p ha hw hr ref (fun i => range (n i)) →
      GlobalJointSectorNonempty σ q ha hw hr ref (fun i => range (n i))) := by
  intro sr hw ref ha
  -- smooth regular parameters of the two labels, from the disks of the initial slice
  have slice₀ : StandardOuterSlice n δ p := by
    obtain ⟨L,l,_,_,slices⟩ := conn
    exact l ▸ slices 0
  obtain ⟨D₀,faces₀,_⟩ := slice₀
  choose a bij sm reg using fun i => exists_regular_reparameter p.f p.normal (n i) (cn i) (D₀ i)
    (faces₀ i).2.1 (faces₀ i).2.2.1
  let m (i : Bool) := n i ∘ a i
  have ranges (i : Bool) : range (m i)=range (n i) := (bij i).surjective.range_comp (n i)
  have ends : (fun i => range (m i))=(fun i => range (n i)) := funext ranges
  have conn' : StandardConnection m δ p q := standardConnection_precomp conn a bij
  have mo (i : Bool) : IsOpen (range (m i)) := (ranges i).symm ▸ jo i
  have md : Disjoint (range (m false)) (range (m true)) := by rw [ranges,ranges]; exact di
  -- the path, its finite window and the transport of both sectors
  obtain ⟨L,rfl,rfl,sL,std⟩ := conn'
  let P (t : unitInterval) := L t.val
  have sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2) :=
    sL.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  let path : C(unitInterval,Point b R) := ⟨P,Point.continuous_of_jointly_smooth_immersion P sP⟩
  obtain ⟨U,hU,buf,adm⟩ := finite_reference_window path (a:=8*r) (by positivity)
    H σ (standardScheduledConfigurations d micro r) admit
  choose D face clear using fun t : unitInterval => std t.val
  let disk (i : Bool) (t : unitInterval) := D t i
  have tame (i : Bool) (t : unitInterval) := (face t i).1
  choose ν curv ht using fun i t => (tame i t).2
  have trans : TransportsOuterSectors P sP (fun i => range (m i)) δ hr hm hsmall sq buf H hU _ adm :=
    standard_outer_transport P sP m sm reg mo md disk ν ht
      (fun i t => (face t i).2.1) (fun i t => (face t i).2.2.1) (fun i t => (face t i).2.2.2)
      clear hr hm hsmall sq buf H hU _ adm
  rw [ends] at trans
  obtain ⟨ei,wi,move,both⟩ := trans
  have b₀ : (L 0).HasDataBuffer U (8*r) := buf 0
  have b₁ : (L 1).HasDataBuffer U (8*r) := buf 1
  let finiteRef := σ.state (H.regionSites U hU)
  constructor
  · intro seed
    have win := (separateSectorNonempty_window_iff_global σ (L 0) ha hw hr ref _ hU b₀).mpr seed
    obtain ⟨_,_,ρ,hρ⟩ := win
    have placed : SeparateSectorNonempty hU finiteRef (P 1) ha hw hr ref (fun i => range (n i)) :=
      ⟨ei 1,wi 1,_,move hρ⟩
    have placed' : SeparateSectorNonempty hU finiteRef (L 1) ha hw hr ref (fun i => range (n i)) := by
      simpa [P] using placed
    exact (separateSectorNonempty_window_iff_global σ (L 1) ha hw hr ref _ hU b₁).mp placed'
  · intro far seed
    have win := (jointSectorNonempty_window_iff_global σ (L 0) ha hw hr ref _ hU b₀).mpr seed
    obtain ⟨_,_,ρ,hρ⟩ := win
    obtain ⟨ej,wj,move'⟩ := both far
    have placed : JointSectorNonempty hU finiteRef (P 1) ha hw hr ref (fun i => range (n i)) :=
      ⟨ej 1,wj 1,_,move' hρ⟩
    have placed' : JointSectorNonempty hU finiteRef (L 1) ha hw hr ref (fun i => range (n i)) := by
      simpa [P] using placed
    exact (jointSectorNonempty_window_iff_global σ (L 1) ha hw hr ref _ hU b₁).mp placed'

/-- **Removal of a change of source parameters, separate sector.** A state
in the global separate sector of the reparametrized target gives one for
the target in its own material register, on the half-collars of the
corresponding labels. -/
theorem globalSeparateSector_of_reparametrized (e : SmoothBoundaryReparametrization b b') (q : Point b' R)
    (σ : GlobalState H.siteBasis) {a : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R)
    (n : Bool → Set N) (m : Bool → Set N') (marks : ∀ i, e.boundary '' n i=m i)
    (seed : GlobalSeparateSectorNonempty σ (e.point q) ha haR hr hrR n) :
    GlobalSeparateSectorNonempty σ q ha haR hr hrR m := by
  obtain ⟨U,hU,buf,_⟩ := finite_reference_window (ContinuousMap.const unitInterval (e.point q)) ha H σ ∅
    (fun _ h => (notMem_empty _ h).elim)
  have be : (e.point q).HasDataBuffer U a := buf 0
  obtain ⟨hi,win,η,hη⟩ := (separateSectorNonempty_window_iff_global σ (e.point q) ha haR hr hrR n hU be).mpr seed
  obtain ⟨hi',win',carry⟩ := relabel_separate_sector e q hU (σ.state (H.regionSites U hU)) ha haR hr hrR
    n m marks hi win
  exact (separateSectorNonempty_window_iff_global σ q ha haR hr hrR m hU
    (hasDataBuffer_of_reparametrized e q be)).mp ⟨hi',win',_,(carry η).mp hη⟩

/-- **Removal of a change of source parameters, joint sector.** -/
theorem globalJointSector_of_reparametrized (e : SmoothBoundaryReparametrization b b') (q : Point b' R)
    (σ : GlobalState H.siteBasis) {a : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R)
    (n : Bool → Set N) (m : Bool → Set N') (marks : ∀ i, e.boundary '' n i=m i)
    (seed : GlobalJointSectorNonempty σ (e.point q) ha haR hr hrR n) :
    GlobalJointSectorNonempty σ q ha haR hr hrR m := by
  obtain ⟨U,hU,buf,_⟩ := finite_reference_window (ContinuousMap.const unitInterval (e.point q)) ha H σ ∅
    (fun _ h => (notMem_empty _ h).elim)
  have be : (e.point q).HasDataBuffer U a := buf 0
  obtain ⟨hi,win,η,hη⟩ := (jointSectorNonempty_window_iff_global σ (e.point q) ha haR hr hrR n hU be).mpr seed
  obtain ⟨hi',win',carry⟩ := relabel_joint_sector e q hU (σ.state (H.regionSites U hU)) ha haR hr hrR
    n m marks hi win
  exact (jointSectorNonempty_window_iff_global σ q ha haR hr hrR m hU
    (hasDataBuffer_of_reparametrized e q be)).mp ⟨hi',win',_,(carry η).mp hη⟩

/-- **A target reached through a change of source parameters.** The
standard connection ends at the reparametrization of the target `q`, as
produced by the whole-bridge deformation theorems. Both global sectors of
the seed `p` propagate to `q` in its own register and on its own labels. -/
theorem reparametrized_connection_global_sector_transfer (n : Bool → RoundBall.Boundary d → N)
    (cn : ∀ i, Continuous (n i)) (jo : ∀ i, IsOpen (range (n i)))
    (di : Disjoint (range (n false)) (range (n true)))
    {p : Point b R} {q : Point b' R} (e : SmoothBoundaryReparametrization b b') (m : Bool → Set N')
    (marks : ∀ i, e.boundary '' range (n i)=m i) (conn : StandardConnection n δ p (e.point q))
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8)) (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R) (MainScales.constants d).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    (GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (n i)) →
      GlobalSeparateSectorNonempty σ q ha hw hr ref m) ∧
    (16*r<δ → GlobalJointSectorNonempty σ p ha hw hr ref (fun i => range (n i)) →
      GlobalJointSectorNonempty σ q ha hw hr ref m) := by
  intro sr hw ref ha
  have move := standardConnection_global_sector_transfer n cn jo di conn hr hm hsmall sq σ admit
  exact ⟨fun seed => globalSeparateSector_of_reparametrized e q σ ha hw hr ref _ m marks (move.1 seed),
    fun far seed => globalJointSector_of_reparametrized e q σ ha hw hr ref _ m marks (move.2 far seed)⟩

end ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.exists_regular_reparameter,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.standardConnection_precomp,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.disjoint_labels_of_slice,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.standardConnection_global_sector_transfer,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.globalSeparateSector_of_reparametrized,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.globalJointSector_of_reparametrized,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalTransfer.reparametrized_connection_global_sector_transfer] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
