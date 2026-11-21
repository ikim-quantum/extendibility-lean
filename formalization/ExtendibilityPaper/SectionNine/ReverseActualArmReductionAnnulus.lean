import ExtendibilityPaper.SectionNine.ReverseActualArmReduction
import ExtendibilityPaper.SectionNine.ReversePhysicalApplication
import ExtendibilityPaper.SectionNine.BridgeFrameSheetMatch
import ExtendibilityPaper.SectionNine.BridgeFrameBoundaryRelabel
import ExtendibilityPaper.Geometry.SmoothHoledBallTameness
import ExtendibilityPaper.Geometry.TamePointReparametrization

/-! Tameness of a round parametrization of a holed ball.

Let `T` be an injective round-annulus parametrization of the closed ball
of radius `L` about `c` minus the interior of a smooth disk `G`, whose
face `(n,1)` is the sphere. If `G` is tame as an embedded hypersurface at
radius `τ` and lies in the concentric ball of radius `L-2ρ` with `ρ≤τ` and
`ρ≤L`, then `T` is tame at radius `ρ`, with a unit normal whose tube over
the hole face is injective to depth `τ`.

The literal holed ball is tame by the level tube and shape bounds of the
disk. The parametrization `T` and the literal inclusion have the same
image, so they differ by a diffeomorphism of the sources. This
diffeomorphism transports the unit normal, the curvature bound and the
inward collar without change of radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function Filter
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseActualArmSource
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.ImmersedRegion
open ExtendibilityPaper.SectionNine.ReversePhysical

section General
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

/-- An immersed region is determined by its boundary and its map. -/
theorem immersedRegion_eq {f g : ImmersedRegion d M N} (hb : f.boundary=g.boundary)
    (hm : f.map=g.map) : f=g := by
  cases f
  cases g
  simp only at hb hm
  subst hb
  subst hm
  rfl

variable (T : ImmersedRegion d M N) {Φ : Ambient d → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
  (hlevel : ∀ n : N, Φ (T.boundaryMap n)=0) (hreg : ∀ x, Φ x=0 → 0 < ‖fderiv ℝ Φ x‖)

include hΦ hlevel in
theorem boundaryDerivative_level_kernel (x : N) (v : TangentSpace (𝓡 (d-1)) x) :
    fderiv ℝ Φ (T.boundaryMap x) (T.boundaryDerivative x v)=0 := by
  have hi := (T.boundaryMap.contMDiff.mdifferentiableAt (x:=x) (by simp)).hasMFDerivAt
  have hφ := (hΦ.differentiable (by simp) (T.boundaryMap x)).hasFDerivAt.hasMFDerivAt
  have hc := (hφ.comp x hi).mfderiv
  have he : Φ ∘ T.boundaryMap=fun _ => (0 : ℝ) := funext hlevel
  rw [he,mfderiv_const] at hc
  exact (congrArg (fun L : TangentSpace (𝓡 (d-1)) x →L[ℝ] ℝ => L v) hc).symm

/-- The normalized gradient of a regular defining function of the
boundary, pulled back along the boundary map. -/
def levelUnitNormal : T.UnitNormal where
  map := ⟨fun x => SmoothLevel.normal Φ (T.boundaryMap x),by
    intro x
    exact (SmoothLevel.contDiffAt_normal hΦ (hreg _ (hlevel x))).contMDiffAt.comp x
      (T.boundaryMap.contMDiff x)⟩
  norm_one x := SmoothLevel.norm_normal Φ (hreg _ (hlevel x))
  orthogonal x v := by
    rw [real_inner_comm]
    exact SmoothLevel.normal_orthogonal Φ (T.boundaryMap x)
      (boundaryDerivative_level_kernel T hΦ hlevel x v)

end General

variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d)

/-- A round parametrization of a ball minus a tame disk is tame, and
its normal tube over the hole face is injective to the tame depth of
the disk. -/
theorem holed_annulus_tame (T : Ann d) (hb : T.boundary=RoundAnnulus.boundary d)
    (inj : Injective T.map) {c : Ambient d} {L τ ρ : ℝ} (tame : G.IsTameBoundary τ)
    (hL : 0 < L) (hρ : 0 < ρ) (ρτ : ρ≤τ) (ρL : ρ≤L)
    (inside : G.image ⊆ closedBall c (L-2*ρ))
    (hrange : range T.map=closedBall c L \ interior G.image)
    (outer : range (fun n : RoundBall.Boundary d => T.map (n,1))=sphere c L) :
    ∃ ν : T.UnitNormal, T.CurvatureBound ν ρ ∧ Nonempty (T.InnerNormalCollar ν ρ) ∧
      InjOn (NormalTube.normalMap T.boundaryMap ν.map) (RoundAnnulus.fixedOuter d ×ˢ Ico 0 τ) := by
  obtain ⟨hτ,ν₀,curv,tube⟩ := tame
  have hg := (diskFunction_spec G).1
  have closed := (diskFunction_spec G).2.1
  have opened := (diskFunction_spec G).2.2.1
  have hreg : ∀ z : {z : Ambient d | diskFunction G z=1},
      0 < ‖fderiv ℝ (diskFunction G) z.val‖ := fun z => (diskFunction_spec G).2.2.2 z.val z.property
  have hhole : {z | diskFunction G z≤1} ⊆ ball c L := by
    rw [closed]
    intro z hz
    have h := inside hz
    rw [mem_closedBall] at h
    rw [mem_ball]
    linarith
  have hdepth : {z | diskFunction G z=1} ⊆ closedBall c (L-2*ρ) := by
    intro z hz
    apply inside
    rw [←closed]
    exact le_of_eq hz
  have hInnerTube : InjOn (NormalTube.normalMap
      (fun z : {z : Ambient d | diskFunction G z=1} => z.val)
      (fun z => SmoothLevel.normal (diskFunction G) z.val)) (univ ×ˢ Ioo (-ρ) ρ) :=
    (level_tube_injOn G ν₀ tube).mono (by
      rintro ⟨z,t⟩ ⟨hz,ht⟩
      exact ⟨hz,by linarith [ht.1],by linarith [ht.2]⟩)
  have hshape : ∀ z : Ambient d, diskFunction G z=1 → ∀ v : Ambient d,
      fderiv ℝ (diskFunction G) z v=0 →
        ρ*‖fderiv ℝ (SmoothLevel.normal (diskFunction G)) z v‖≤‖v‖ := by
    intro z hz v hv
    exact (mul_le_mul_of_nonneg_right ρτ (norm_nonneg _)).trans (level_shape G ν₀ curv z hz v hv)
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace (SmoothHoledBall.Source (diskFunction G) 1 c L) :=
    isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  let ι := SmoothHoledBall.immersedRegion hg hL hhole hreg
  have ιrange : range ι.map=closedBall c L \ interior G.image := by
    have h : range ι.map={z : Ambient d |
        SmoothHoledBall.definingFunction (diskFunction G) 1 c L z≤0} := Subtype.range_coe
    rw [h,SmoothHoledBall.sublevel_eq hL hhole,opened]
  -- The two parametrizations differ by a diffeomorphism of the sources.
  obtain ⟨A,hA,-⟩ := BridgeFrame.diffeomorph_of_matching_sheets T ι (fun _ : Unit => univ)
    (fun _ => univ) (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => ⟨(),mem_univ _⟩) (fun _ => inj.injOn)
    (fun _ => (Subtype.val_injective : Injective ι.map).injOn) (fun _ _ => by
      rw [inter_self,inter_self,image_univ,image_univ,hrange,ιrange])
  -- The boundary of the parametrization lies in the zero level.
  have hΦ := SmoothHoledBall.contDiff_definingFunction hg 1 c L
  have hlevel : ∀ n : RoundAnnulus.Boundary d,
      SmoothHoledBall.definingFunction (diskFunction G) 1 c L (T.boundaryMap n)=0 := by
    intro n
    have h : T.boundary.inclusion n ∈ (𝓡∂ d).boundary (RoundAnnulus.Source d) :=
      T.boundary.range_eq ▸ mem_range_self n
    have h' : T.boundary.inclusion n ∈
        A ⁻¹' (𝓡∂ d).boundary (SmoothHoledBall.Source (diskFunction G) 1 c L) := by
      rwa [A.preimage_boundary (by simp)]
    have h'' : A (T.boundary.inclusion n) ∈ range ι.boundary.inclusion := by
      rw [ι.boundary.range_eq]
      exact h'
    obtain ⟨z,hz⟩ := h''
    have eq : T.boundaryMap n=z.val := by
      change T.map (T.boundary.inclusion n)=_
      rw [←hA,←hz]
      rfl
    rw [eq]
    exact z.property
  have hregΦ : ∀ x, SmoothHoledBall.definingFunction (diskFunction G) 1 c L x=0 →
      0 < ‖fderiv ℝ (SmoothHoledBall.definingFunction (diskFunction G) 1 c L) x‖ :=
    fun x hx => SmoothHoledBall.norm_fderiv_pos_zero hg hL hhole hreg ⟨x,hx⟩
  -- The hole face lies on the level of the disk.
  have face : ∀ n : RoundBall.Boundary d, diskFunction G (T.boundaryMap (Sum.inl n))=1 := by
    intro n
    have value : T.boundaryMap (Sum.inl n)=T.map (n,0) := by
      change T.map (T.boundary.inclusion (Sum.inl n))=_
      rw [hb]
      rfl
    have zero : T.boundaryMap (Sum.inl n) ∈
        {z | SmoothHoledBall.definingFunction (diskFunction G) 1 c L z=0} := hlevel _
    rw [SmoothHoledBall.zero_level_eq hL] at zero
    rcases zero with h|h
    · exact h
    · rw [←outer,value] at h
      obtain ⟨n',hn'⟩ := h
      have same := inj hn'
      have bad : (1 : ℝ)=0 := congrArg (fun p : RoundAnnulus.Source d => p.2.val) same
      exact absurd bad one_ne_zero
  let n₀ := SmoothHoledBall.unitNormal hg hL hhole hreg
  obtain ⟨e,he⟩ := BridgeFrame.reparametrize_boundary_of_material ι T n₀
    (levelUnitNormal T hΦ hlevel hregΦ) A
  have eq : e.immersedRegion ι=T := by
    refine immersedRegion_eq (f:=e.immersedRegion ι) (g:=T) rfl ?_
    apply ContMDiffMap.ext
    intro x
    change ι.map (e.source x)=T.map x
    rw [he,hA]
  have key : ∃ ν : (e.immersedRegion ι).UnitNormal, (e.immersedRegion ι).CurvatureBound ν ρ ∧
      Nonempty ((e.immersedRegion ι).InnerNormalCollar ν ρ) ∧
      InjOn (NormalTube.normalMap (e.immersedRegion ι).boundaryMap ν.map)
        (RoundAnnulus.fixedOuter d ×ˢ Ico 0 τ) := by
    refine ⟨e.unitNormal ι rfl n₀,
      e.curvatureBound ι rfl n₀ (SmoothHoledBall.curvatureBound hg hL hhole hreg hρ.le ρL hshape),
      ⟨e.innerNormalCollar ι rfl n₀ ρ
        (SmoothHoledBall.normalCollar hg hL hhole hreg hρ ρL hdepth hInnerTube hshape)⟩,?_⟩
    have point (p : RoundAnnulus.Boundary d) :
        (e.immersedRegion ι).boundaryMap p=(e.boundary p).val := by
      rw [e.boundaryMap_eq ι rfl]
      rfl
    have onLevel (p : RoundAnnulus.Boundary d) (hp : p ∈ RoundAnnulus.fixedOuter d) :
        diskFunction G (e.boundary p).val=1 := by
      obtain ⟨n,rfl⟩ := hp
      rw [←point,eq]
      exact face n
    rintro ⟨p,s⟩ ⟨hp,hs⟩ ⟨p',s'⟩ ⟨hp',hs'⟩ same
    have hp : p ∈ RoundAnnulus.fixedOuter d := hp
    have hp' : p' ∈ RoundAnnulus.fixedOuter d := hp'
    have hs : s ∈ Ico (0 : ℝ) τ := hs
    have hs' : s' ∈ Ico (0 : ℝ) τ := hs'
    change (e.immersedRegion ι).boundaryMap p+
        s • SmoothLevel.normal (SmoothHoledBall.definingFunction (diskFunction G) 1 c L)
          (e.boundary p).val=
      (e.immersedRegion ι).boundaryMap p'+
        s' • SmoothLevel.normal (SmoothHoledBall.definingFunction (diskFunction G) 1 c L)
          (e.boundary p').val at same
    rw [point,point,SmoothHoledBall.normal_inner hg hL hhole (onLevel p hp),
      SmoothHoledBall.normal_inner hg hL hhole (onLevel p' hp'),smul_neg,smul_neg,
      ←neg_smul,←neg_smul] at same
    have both := level_tube_injOn G ν₀ tube
      (show ((⟨(e.boundary p).val,onLevel p hp⟩,-s) :
        {x : Ambient d // diskFunction G x=1} × ℝ) ∈ _ from
          ⟨mem_univ _,by linarith [hs.2],by linarith [hs.1]⟩)
      (show ((⟨(e.boundary p').val,onLevel p' hp'⟩,-s') :
        {x : Ambient d // diskFunction G x=1} × ℝ) ∈ _ from
          ⟨mem_univ _,by linarith [hs'.2],by linarith [hs'.1]⟩) same
    obtain ⟨foot,depth⟩ := Prod.mk.inj both
    have foot' : (e.boundary p).val=(e.boundary p').val := 
      congrArg (fun z : {x : Ambient d // diskFunction G x=1} => z.val) foot
    have pp : p=p' := e.boundary.injective (Subtype.ext foot')
    have ss : s=s' := neg_injective depth
    rw [pp,ss]
  rw [eq] at key
  exact key

/-- A round parametrization of a ball minus a tame disk is tame. -/
theorem holed_annulus_isTame (T : Ann d) (hb : T.boundary=RoundAnnulus.boundary d)
    (inj : Injective T.map) {c : Ambient d} {L τ ρ : ℝ} (tame : G.IsTameBoundary τ)
    (hL : 0 < L) (hρ : 0 < ρ) (ρτ : ρ≤τ) (ρL : ρ≤L)
    (inside : G.image ⊆ closedBall c (L-2*ρ))
    (hrange : range T.map=closedBall c L \ interior G.image)
    (outer : range (fun n : RoundBall.Boundary d => T.map (n,1))=sphere c L) : T.IsTame ρ := by
  obtain ⟨ν,curv,collar,-⟩ := holed_annulus_tame G T hb inj tame hL hρ ρτ ρL inside hrange outer
  exact ⟨hρ,ν,curv,collar⟩

/-- The hole face of a round parametrization of a ball minus a tame disk
has an embedded outer collar to the tame depth of the disk. -/
theorem holed_annulus_movingOuterCollar (T : Ann d) (hb : T.boundary=RoundAnnulus.boundary d)
    (inj : Injective T.map) {c : Ambient d} {L τ ρ w : ℝ} (tame : G.IsTameBoundary τ)
    (hL : 0 < L) (hρ : 0 < ρ) (ρτ : ρ≤τ) (ρL : ρ≤L) (wτ : w≤τ)
    (inside : G.image ⊆ closedBall c (L-2*ρ))
    (hrange : range T.map=closedBall c L \ interior G.image)
    (outer : range (fun n : RoundBall.Boundary d => T.map (n,1))=sphere c L) :
    MovingOuterCollar T ρ w := by
  obtain ⟨ν,-,collar,tube⟩ := holed_annulus_tame G T hb inj tame hL hρ ρτ ρL inside hrange outer
  refine ⟨ν,collar,tube.mono ?_⟩
  rintro ⟨p,s⟩ ⟨hp,hs⟩
  exact ⟨hp,hs.1,lt_of_lt_of_le hs.2 wτ⟩

end ExtendibilityPaper.SectionNine.ReverseActualArmSource

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseActualArmSource.holed_annulus_tame,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.holed_annulus_isTame,
      ``ExtendibilityPaper.SectionNine.ReverseActualArmSource.holed_annulus_movingOuterCollar] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseActualArmSource.holed_annulus_tame
