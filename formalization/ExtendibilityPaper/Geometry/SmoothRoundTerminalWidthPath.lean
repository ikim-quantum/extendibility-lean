import ExtendibilityPaper.Geometry.SmoothRoundTerminalReparametrization
import ExtendibilityPaper.Geometry.RoundAnnulusRelativeWidthPath
import ExtendibilityPaper.Geometry.TameRelativeFamilyStart
import ExtendibilityPaper.Geometry.TameRelativeReparametrizationTopology

/-! # Appending the actual native annulus-width path

An actual smooth source reparameterization identifies a round endpoint.
The native radial width family is pulled back to the original source and
lifted into the same relative reference. Its fixed boundary and full closed
collar remain the original ones throughout.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath
open TameParameterSpace TameRelative
variable {d:ℕ} [NeZero d]
variable {M:Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N:Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable {b:SmoothBoundary d M N} {fixed:Set N}
variable (e:SmoothBoundaryReparametrization (RoundAnnulus.boundary d) b)
variable {Q L w:ℝ} {c:Ambient d} (hQ:0<Q) (hw:2*Q≤w) (hinner:Q≤L-w)
variable (hL:4*Q≤L) (ref:Reference b Q fixed)
variable (hfixed:e.boundary ⁻¹' fixed=RoundAnnulus.fixedOuter d)

include hw hinner hfixed in
/-- The same original relative reference contains the pulled native width
family, starting from the supplied literal round endpoint. -/
theorem exists_width_path (q₁:Region ref)
    (hq₁:∀x:RoundAnnulus.Source d,
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L w x) :
    ∃q₂:Region ref,
      e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL ∧
      ∃δ:Path q₁ q₂, ∀(u:unitInterval)(x:RoundAnnulus.Source d),
        (δ u).val.f.map (e.source x)=RoundAnnulus.physicalMap d c L
          (RoundAnnulus.interpolatedWidth Q w (1-u.val)) x := by
  let p:ℝ→Point b Q:=fun u=>e.symm.point (RoundAnnulus.widthPoint d c L Q w hQ hw hinner u)
  have hp:Continuous p:=e.symm.continuous_point.comp
    (RoundAnnulus.continuous_widthPoint d c L Q w hQ hw hinner)
  have hstart:p 1=q₁.val:=by
    apply Point.eq_of_map_eq
    intro z
    obtain ⟨x,rfl⟩:=e.source.surjective z
    change RoundAnnulus.physicalMap d c L (RoundAnnulus.interpolatedWidth Q w 1)
      (e.source.symm (e.source x))=q₁.val.f.map (e.source x)
    rw [e.source.symm_apply_apply,RoundAnnulus.interpolatedWidth_one]
    exact (hq₁ x).symm
  have hstationary:∀u n,n∈fixed→(p u).f.map (b.inclusion n)=ref.base.f.map (b.inclusion n):=by
    intro u n hn
    let n':RoundAnnulus.Boundary d:=e.boundary.symm n
    have hn':n'∈RoundAnnulus.fixedOuter d:=by
      rw [←hfixed]
      change e.boundary (e.boundary.symm n)∈fixed
      simpa only [e.boundary.apply_symm_apply] using hn
    obtain ⟨x,hx⟩:=hn'
    have hni:e.boundary (Sum.inl x)=n:=by
      rw [hx]
      exact e.boundary.apply_symm_apply n
    have hincl:b.inclusion n=e.source (RoundAnnulus.outerInclusion d x):=by
      rw [←hni,←e.commute]
      rfl
    rw [hincl]
    have heq:(p u).f.map (e.source (RoundAnnulus.outerInclusion d x))=
        q₁.val.f.map (e.source (RoundAnnulus.outerInclusion d x)):=by
      change RoundAnnulus.physicalMap d c L (RoundAnnulus.interpolatedWidth Q w u)
        (e.source.symm (e.source (RoundAnnulus.outerInclusion d x)))=_
      rw [e.source.symm_apply_apply,hq₁]
      simp only [RoundAnnulus.physicalMap_outer]
    exact heq.trans (by rw [←hincl]; exact q₁.property.1 n hn)
  obtain ⟨q,hq,heq,hqone⟩:=ref.covers_fixed_boundary_family_from_region q₁ p hp 1 hstart hstationary
  let δ:Path q₁ (q 0):={
    toFun:=fun u=>q (1-u.val)
    continuous_toFun:=hq.comp (continuous_const.sub continuous_subtype_val)
    source':=by simpa using hqone
    target':=by simp }
  refine ⟨q 0,?_,δ,?_⟩
  · rw [heq]
    change e.point (e.symm.point (RoundAnnulus.widthPoint d c L Q w hQ hw hinner 0))=_
    rw [e.point_point_symm,RoundAnnulus.widthPoint_zero d c L Q w hQ hw hinner hL]
    rfl
  · intro u x
    change (q (1-u.val)).val.f.map (e.source x)=_
    rw [heq]
    change RoundAnnulus.physicalMap d c L (RoundAnnulus.interpolatedWidth Q w (1-u.val))
      (e.source.symm (e.source x))=_
    rw [e.source.symm_apply_apply]

include hw hinner hfixed in
/-- Append the native shell deformation without changing the reference or
source labels of any point of the incoming relative path. -/
theorem exists_terminal_path (q₁:Region ref)
    (hq₁:∀x:RoundAnnulus.Source d,
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L w x)
    (γ:Path (Region.basePoint ref) q₁) :
    ∃q₂:Region ref, e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL ∧
      Nonempty (Path (Region.basePoint ref) q₂) := by
  obtain ⟨q₂,hq₂,δ,_⟩:=exists_width_path e hQ hw hinner hL ref hfixed q₁ hq₁
  exact ⟨q₂,hq₂,⟨γ.trans δ⟩⟩

/-- Once an actual terminal point is reached, every original relative
parameter is expressed in the native terminal reference by the same source map. -/
def nativeRegion (q₂:Region ref)
    (hq₂:e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL)
    (p:Region ref) : Region (RoundAnnulus.terminalReference d c L Q hQ hL) := by
  refine ⟨e.point p.val,?_,?_⟩
  · intro n hn
    have hn':e.boundary n∈fixed:=by
      change n∈e.boundary ⁻¹' fixed
      rw [hfixed]
      exact hn
    change (e.point p.val).f.map ((RoundAnnulus.boundary d).inclusion n)=_
    calc
      _ = p.val.f.map (b.inclusion (e.boundary n)) := by rw [e.point_map,e.commute]
      _ = q₂.val.f.map (b.inclusion (e.boundary n)) :=
        (p.property.1 _ hn').trans (q₂.property.1 _ hn').symm
      _ = (e.point q₂.val).f.map ((RoundAnnulus.boundary d).inclusion n) := by rw [e.point_map,e.commute]
      _ = _ := by rw [hq₂]; rfl
  · intro n hn
    have hn':e.boundary n∈fixed:=by
      change n∈e.boundary ⁻¹' fixed
      rw [hfixed]
      exact hn
    change (e.point p.val).normal.map n=_
    calc
      _ = p.val.normal.map (e.boundary n) := rfl
      _ = q₂.val.normal.map (e.boundary n) :=
        (p.property.2 hn').trans (q₂.property.2 hn').symm
      _ = (e.point q₂.val).normal.map n := rfl
      _ = _ := by rw [hq₂]; rfl

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem nativeRegion_val (q₂:Region ref)
    (hq₂:e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL) (p:Region ref) :
    (nativeRegion e hQ hL ref hfixed q₂ hq₂ p).val=e.point p.val := rfl

theorem continuous_nativeRegion (q₂:Region ref)
    (hq₂:e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL) :
    Continuous (nativeRegion e hQ hL ref hfixed q₂ hq₂) :=
  (e.continuous_point.comp continuous_subtype_val).subtype_mk _

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
@[simp] theorem nativeRegion_terminal (q₂:Region ref)
    (hq₂:e.point q₂.val=RoundAnnulus.terminalPoint d c L Q hQ hL) :
    nativeRegion e hQ hL ref hfixed q₂ hq₂ q₂=
      Region.basePoint (RoundAnnulus.terminalReference d c L Q hQ hL) :=
  Subtype.ext hq₂

include hw hinner hfixed in
/-- A native-terminal-reference path is obtained from the same original
path and the actual appended width deformation. Its starting immersion is
exactly the original one precomposed with the actual source diffeomorphism. -/
theorem exists_native_terminal_path (q₁:Region ref)
    (hq₁:∀x:RoundAnnulus.Source d,
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L w x)
    (γ:Path (Region.basePoint ref) q₁) :
    ∃p:Region (RoundAnnulus.terminalReference d c L Q hQ hL),
      p.val=e.point ref.base ∧
      Nonempty (Path p (Region.basePoint (RoundAnnulus.terminalReference d c L Q hQ hL))) := by
  obtain ⟨q₂,hq₂,δ⟩:=exists_terminal_path e hQ hw hinner hL ref hfixed q₁ hq₁ γ
  let p:=nativeRegion e hQ hL ref hfixed q₂ hq₂ (Region.basePoint ref)
  refine ⟨p,rfl,?_⟩
  let κ:=δ.some.map (continuous_nativeRegion e hQ hL ref hfixed q₂ hq₂)
  exact ⟨κ.cast rfl (nativeRegion_terminal e hQ hL ref hfixed q₂ hq₂).symm⟩

variable [T2Space M]

include hfixed in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] in
/-- Literal source-collar covariance at the initial native point. The full
closed interval, including its endpoint at Q, is preserved by lift uniqueness. -/
theorem initial_collar_image
    (p:Region (RoundAnnulus.terminalReference d c L Q hQ hL))
    (hp:p.val=e.point ref.base) :
    e.source '' (Region.collar (RoundAnnulus.terminalReference d c L Q hQ hL) p).region=
      ref.collar.region := by
  change e.source '' (p.val.closedFixedNormalCollar (RoundAnnulus.fixedOuter d)).region=_
  rw [hp,←hfixed]
  have he:(e.point ref.base).closedFixedNormalCollar (e.boundary ⁻¹' fixed)=
      e.closedFixedNormalCollar ref.collar:=Subsingleton.elim _ _
  rw [he,e.closedFixedNormalCollar_region,image_image]
  simp only [e.source.apply_symm_apply,image_id']

end ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath

namespace ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath
open TameParameterSpace TameRelative
variable {d:ℕ} [NeZero d]

/-- An actual round ambient endpoint gives the required native terminal
path and source-collar identity. The reparameterization is constructed from
the ambient diffeomorphism; no source-equivalence certificate is supplied. -/
theorem exists_native_terminal_path_of_round_endpoint
    (H:ℝ→Ambient d ≃ₘ[ℝ] Ambient d) (g:Ambient d→ℝ) (hg:ContDiff ℝ ∞ g)
    {a Q L:ℝ} {c:Ambient d} (hQ:0<Q) (hL:0<L) (hscale:4*Q≤L)
    (hhole:{z|g z≤a}⊆ball c L) (hreg:∀z,g z=a→0<‖fderiv ℝ g z‖)
    (hfix:∀t∈Icc (0:ℝ) 1,∀z,z∉ball c L→H t z=z)
    (hround:H 1 '' {z|g z≤a}=closedBall c Q) :
    let reg₀:=fun z:{z:Ambient d|g z=a}=>hreg z.val z.property
    letI:=SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
    letI:=SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
    letI:=SmoothHoledBall.source_isManifold hg hL hhole reg₀
    letI:=SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
    ∀ref:Reference (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary Q
        (SmoothHoledBall.outerBoundary g a c L),
      ∀q₁:Region ref,(∀x,q₁.val.f.map x=H 1 x.val)→
      Path (Region.basePoint ref) q₁→
      ∃e:SmoothBoundaryReparametrization (RoundAnnulus.boundary d)
          (SmoothHoledBall.immersedRegion hg hL hhole reg₀).boundary,
        e.boundary ⁻¹' SmoothHoledBall.outerBoundary g a c L=RoundAnnulus.fixedOuter d ∧
        ∃p:Region (RoundAnnulus.terminalReference d c L Q hQ hscale),
          p.val=e.point ref.base ∧
          Nonempty (Path p (Region.basePoint (RoundAnnulus.terminalReference d c L Q hQ hscale))) ∧
          e.source '' (Region.collar (RoundAnnulus.terminalReference d c L Q hQ hscale) p).region=
            ref.collar.region := by
  let reg₀:=fun z:{z:Ambient d|g z=a}=>hreg z.val z.property
  let :=SmoothHoledBall.sourceChartedSpace hg hL hhole reg₀
  let :=SmoothHoledBall.boundaryChartedSpace hg hL hhole reg₀
  let :=SmoothHoledBall.source_isManifold hg hL hhole reg₀
  let :=SmoothHoledBall.boundary_isManifold hg hL hhole reg₀
  dsimp only
  intro ref q₁ hq₁ γ
  have hQL:Q<L:=by linarith
  let e:=SmoothRoundTerminalReparametrization.boundaryReparametrization
    H g hg hL hhole hreg hfix 1 (by simp) hQ hQL hround
  have he:e.boundary ⁻¹' SmoothHoledBall.outerBoundary g a c L=RoundAnnulus.fixedOuter d:=
    SmoothRoundTerminalReparametrization.outer_preimage
      H g hg hL hhole hreg hfix 1 (by simp) hQ hQL hround
  have hphysical:∀x:RoundAnnulus.Source d,
      q₁.val.f.map (e.source x)=RoundAnnulus.physicalMap d c L (L-Q) x:=by
    intro x
    rw [hq₁]
    exact SmoothRoundTerminalReparametrization.source_physical
      H g hg hL hhole hreg hfix 1 (by simp) hQ hQL hround x
  obtain ⟨p,hp,δ⟩:=exists_native_terminal_path e hQ (by linarith:2*Q≤L-Q)
    (by linarith:Q≤L-(L-Q)) hscale ref he q₁ hphysical γ
  exact ⟨e,he,p,hp,δ,initial_collar_image e hQ hscale ref he p hp⟩

end ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_width_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_terminal_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion_val,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.continuous_nativeRegion,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.nativeRegion_terminal,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_native_terminal_path,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.initial_collar_image,
      ``ExtendibilityPaper.Geometry.SmoothRoundTerminalWidthPath.exists_native_terminal_path_of_round_endpoint] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
