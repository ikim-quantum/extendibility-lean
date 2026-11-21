import ExtendibilityPaper.Geometry.RawFamilyGlobalNormalEmbedding
import ExtendibilityPaper.Geometry.RawNormalTubeSmoothInverse

/-! Assembly of the actual raw normal lift into a collar chart. Totalization
uses the reference inverse, so no nonempty-boundary premise is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

section PartialChart
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open embedding on an open source gives a partial homeomorphism with
the literal original forward function. A supplied fallback totalizes its
inverse, including when the source is empty. -/
def openPartialHomeomorphOfOpenEmbeddingOn (F:X→Y) (S:Set X) (hS:IsOpen S)
    (hF:IsOpenEmbedding (S.domRestrict F)) (fallback:Y→X) :
    OpenPartialHomeomorph X Y := by
  classical
  let e := hF.isEmbedding.toHomeomorph
  let B : Y→X := fun y => if hy:y∈range (S.domRestrict F) then (e.symm ⟨y,hy⟩).val else fallback y
  have hBc : ContinuousOn B (range (S.domRestrict F)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh := continuous_subtype_val.comp e.symm.continuous
    convert hh using 1
    funext p
    simp only [Set.domRestrict_apply,B,dite_eq_left p.property]
    rfl
  refine {
    toFun := F
    invFun := B
    source := S
    target := range (S.domRestrict F)
    map_source' := fun x hx => ⟨⟨x,hx⟩,rfl⟩
    map_target' := ?_
    left_inv' := ?_
    right_inv' := ?_
    open_source := hS
    open_target := hF.isOpen_range
    continuousOn_toFun := ?_
    continuousOn_invFun := hBc }
  · intro y hy
    dsimp only [B]
    rw [dite_eq_left hy]
    exact (e.symm ⟨y,hy⟩).property
  · intro x hx
    have hy : F x∈range (S.domRestrict F) := ⟨⟨x,hx⟩,rfl⟩
    dsimp only [B]
    rw [dite_eq_left hy]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  · intro y hy
    dsimp only [B]
    rw [dite_eq_left hy]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
  · exact continuousOn_iff_continuous_domRestrict.mpr hF.continuous

@[simp] theorem openPartialHomeomorphOfOpenEmbeddingOn_apply
    (F:X→Y) (S:Set X) (hS:IsOpen S)
    (hF:IsOpenEmbedding (S.domRestrict F)) (fallback:Y→X) (x:X) :
    openPartialHomeomorphOfOpenEmbeddingOn F S hS hF fallback x=F x := rfl

@[simp] theorem openPartialHomeomorphOfOpenEmbeddingOn_source
    (F:X→Y) (S:Set X) (hS:IsOpen S)
    (hF:IsOpenEmbedding (S.domRestrict F)) (fallback:Y→X) :
    (openPartialHomeomorphOfOpenEmbeddingOn F S hS hF fallback).source=S := rfl

end PartialChart

namespace ImmersedRegion.InnerNormalCollar

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {f:ImmersedRegion d M N} {normal:f.UnitNormal} {R:ℝ}

/-- Reinterpret the actual real-depth lift on the genuine half-space source. -/
def normalLiftForward (L:N×ℝ→M) (p:N×EuclideanHalfSpace 1) : M :=
  L (p.1,collarParameter p)

/-- The actual half-space strip, open in its manifold with boundary. -/
def normalLiftSource (ε:ℝ) : Set (N×EuclideanHalfSpace 1) :=
  {p | collarParameter p<ε}

theorem normalLiftSource_isOpen (ε:ℝ) : IsOpen (normalLiftSource (N:=N) ε) := by
  apply isOpen_lt _ continuous_const
  unfold collarParameter
  fun_prop

omit [NeZero d] in
theorem contMDiff_normalLiftParameters :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) ∞
      (fun p:N×EuclideanHalfSpace 1 => (p.1,collarParameter p)) := by
  apply contMDiff_fst.prodMk
  have hhalf : ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡 1) ∞
      (fun p:N×EuclideanHalfSpace 1 => p.2.val) :=
    (𝓡∂ 1).contMDiff.comp contMDiff_snd
  exact (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).contMDiff.comp hhalf

theorem normalLiftForward_contMDiffOn {ε:ℝ} {L:N×ℝ→M}
    (hL:ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε)) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (normalLiftForward L) (normalLiftSource ε) := by
  exact hL.comp contMDiff_normalLiftParameters.contMDiffOn
    (fun p hp => ⟨mem_univ _,collarParameter_nonneg p,hp⟩)

/-- The topological collar chart of the constructed lift. Its single openness
input is supplied by the separate half-space coverage theorem. -/
def normalLiftChart (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L))) :
    OpenPartialHomeomorph (N×EuclideanHalfSpace 1) M :=
  openPartialHomeomorphOfOpenEmbeddingOn (normalLiftForward L) (normalLiftSource ε)
    (normalLiftSource_isOpen ε) hopen u.chart.symm

@[simp] theorem normalLiftChart_apply (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (p:N×EuclideanHalfSpace 1) :
    u.normalLiftChart ε L hopen p=L (p.1,collarParameter p) := rfl

@[simp] theorem normalLiftChart_source (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L))) :
    (u.normalLiftChart ε L hopen).source={p | collarParameter p<ε} := rfl

theorem normalLiftChart_smooth (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (hL:ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε)) :
    ContMDiffOn ((𝓡 (d-1)).prod (𝓡∂ 1)) (𝓡∂ d) ∞
      (u.normalLiftChart ε L hopen) (u.normalLiftChart ε L hopen).source :=
  normalLiftForward_contMDiffOn hL

theorem normalLiftChart_boundary (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (g:ImmersedRegion d M N) (hzero:∀n,L (n,0)=g.boundary.inclusion n) (n:N) :
    u.normalLiftChart ε L hopen (n,0)=g.boundary.inclusion n := hzero n

theorem normalLiftChart_physical (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (g:ImmersedRegion d M N) (ν:g.UnitNormal)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n)
    (p:N×EuclideanHalfSpace 1) (hp:p∈(u.normalLiftChart ε L hopen).source) :
    g.map (u.normalLiftChart ε L hopen p)=g.boundaryMap p.1-collarParameter p • ν.map p.1 :=
  hphys p.1 (collarParameter p) ⟨collarParameter_nonneg p,hp⟩

variable [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]

/-- Inverse smoothness is forced by the actual physical normal equation and
the curvature bound. It is not an input to the collar construction. -/
theorem normalLiftChart_smooth_symm (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (g:ImmersedRegion d M N) (ν:g.UnitNormal) {κ:ℝ}
    (hc:g.CurvatureBound ν κ) (hκ:0<κ) (hεκ:ε≤κ)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n) :
    ContMDiffOn (𝓡∂ d) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (u.normalLiftChart ε L hopen).symm (u.normalLiftChart ε L hopen).target := by
  let e := u.normalLiftChart ε L hopen
  let J : M→N×ℝ := fun z => ((e.symm z).1,collarParameter (e.symm z))
  have hJ : ContinuousOn J e.target :=
    (contMDiff_normalLiftParameters (d:=d) (N:=N)).continuous.comp_continuousOn e.continuousOn_symm
  have hdepth (z:M) (hz:z∈e.target) : |(J z).2|<κ := by
    rw [abs_of_nonneg (collarParameter_nonneg (e.symm z))]
    exact (show collarParameter (e.symm z)<ε from e.map_target hz).trans_le hεκ
  have hphysical (z:M) (hz:z∈e.target) :
      g.boundaryMap (J z).1-(J z).2 • ν.map (J z).1=g.map z := by
    have hh := u.normalLiftChart_physical ε L hopen g ν hphys (e.symm z) (e.map_target hz)
    rw [e.right_inv hz] at hh
    exact hh.symm
  have hJs := WorkingCollar.contMDiffOn_signedNormalTube_lift hc hκ hJ hdepth
    g.map.contMDiff.contMDiffOn hphysical
  have hfst : ContMDiffOn (𝓡∂ d) (𝓡 (d-1)) ∞ (fun z => (e.symm z).1) e.target :=
    fun z hz => (hJs z hz).fst
  have hsnd : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,ℝ) ∞
      (fun z => collarParameter (e.symm z)) e.target :=
    fun z hz => (hJs z hz).snd
  have hpi : ContMDiffOn (𝓡∂ d) 𝓘(ℝ,Fin 1→ℝ) ∞
      (fun z => fun _:Fin 1 => collarParameter (e.symm z)) e.target :=
    contMDiffOn_pi_space.mpr (fun _ => hsnd)
  have hvec : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z => WithLp.toLp 2 (fun _:Fin 1 => collarParameter (e.symm z))) e.target :=
    PiLp.contDiff_toLp.contMDiff.comp_contMDiffOn hpi
  have hvec' : ContMDiffOn (𝓡∂ d) (𝓡 1) ∞
      (fun z => (e.symm z).2.val) e.target := by
    apply hvec.congr
    intro z _
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rfl
  have hhalf := (𝓡∂ 1).contMDiffOn_symm.comp hvec' (fun z _ => ⟨(e.symm z).2,rfl⟩)
  apply hfst.prodMk
  convert hhalf using 1
  funext z
  exact ((𝓡∂ 1).left_inv ((e.symm z).2)).symm

/-- The actual collar record; all inverse regularity is derived. The open
embedding argument is discharged by the raw-lift existence theorem. -/
def normalCollarOfOpenLift (u:f.InnerNormalCollar normal R) (ε:ℝ) (L:N×ℝ→M)
    (hopen:IsOpenEmbedding ((normalLiftSource ε).domRestrict (normalLiftForward L)))
    (g:ImmersedRegion d M N) (ν:g.UnitNormal) {κ:ℝ}
    (hc:g.CurvatureBound ν κ) (hκ:0<κ) (hεκ:ε≤κ)
    (hL:ContMDiffOn ((𝓡 (d-1)).prod 𝓘(ℝ,ℝ)) (𝓡∂ d) ∞ L (univ ×ˢ Ico 0 ε))
    (hzero:∀n,L (n,0)=g.boundary.inclusion n)
    (hphys:∀n,∀t∈Ico 0 ε,g.map (L (n,t))=g.boundaryMap n-t • ν.map n) :
    g.InnerNormalCollar ν ε where
  chart := u.normalLiftChart ε L hopen
  source_eq := rfl
  smooth := u.normalLiftChart_smooth ε L hopen hL
  smooth_symm := u.normalLiftChart_smooth_symm ε L hopen g ν hc hκ hεκ hphys
  boundary_eq := u.normalLiftChart_boundary ε L hopen g hzero
  normal_formula := u.normalLiftChart_physical ε L hopen g ν hphys

end ImmersedRegion.InnerNormalCollar
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.openPartialHomeomorphOfOpenEmbeddingOn,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_smooth,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_boundary,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_physical,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalLiftChart_smooth_symm,
      ``ExtendibilityPaper.Geometry.ImmersedRegion.InnerNormalCollar.normalCollarOfOpenLift] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
