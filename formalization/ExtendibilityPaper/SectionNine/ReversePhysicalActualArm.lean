import ExtendibilityPaper.SectionNine.ReversePhysicalWindowMarginal
import ExtendibilityPaper.SectionNine.ReversePhysicalCutCap
import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedTrack
import ExtendibilityPaper.SectionNine.ReversePhysicalCutVacuum
import ExtendibilityPaper.SectionNine.ReversePhysicalApplication

/-! A single cap attached to the actual trimmed bridge recovers the physical
purification on the full enclosed arm. Only the original vacuum and its
marked inclusion in the readout arm enter the construction. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar SmoothHoledBall TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative MicroRecipe
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R r δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*(R/8))
local notation "Q" => (R/8)
local notation "a" => (8*r)
local notation "ha" => (show 0<a by positivity)
local notation "haQ" => (MainScales.constants_working_width_lt hr hs)
local notation "o" => workingSource H (pointOfCollar u hc hR) a (ha).le (show a<R by linarith only [haQ,hR])
local notation "ι" => WorkingCollar.original f.boundary a
local notation "W" => witnessRegion f.boundary a (2*r)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

theorem CutReadout.physical_arm.{z} (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
    (E : TrimmedBridgeEnd u hc H hR ha haQ j δ) (hd : δ∈Ioo (3*R/16) (5*R/16))
    (K : Set M) (F : SmoothDiskEmbedding d) {region : Set (Ambient d)} (S : ReadoutHole F.image region)
    (T : CutReadout u hc H hR ha haQ E K F S.disk)
    (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (ai : Injective A.map) (ta : A.IsTame R)
    (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (m : C(RoundAnnulus.Source d,M)) (phys : ∀z,f.map (m z)=A.map z)
    (rim : ∀n,f.boundary.inclusion (j n)=m (n,1)) (sub : range m⊆K)
    (c : Ambient d) (L guard : ℝ) (far : F.image⊆ball c (L-2*Q)) (coverOld : range f.map⊆closedBall c L)
    (reference : PhysicalReadout S c L Q (by positivity) r guard)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (guardU : closedBall 0 guard⊆U) (capU : ball c (L+a+Q)⊆U)
    (guardOld : (pointOfCollar u hc hR).HasDataBuffer U a) {micro : ℝ}
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    let D := ball c (L+2*r)
    let hD : Bornology.IsBounded D := isBounded_ball
    let OA := ι '' range m
    ∃ (hDU : D⊆U) (hOA : OA⊆W) (hi : InjOn (o).map OA) (hu : (o).map '' OA⊆U),
      ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z×H.RegionBasis D hD)),
        ImmersedConstraints.Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
        ∀ η : (o).RegionState W, IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
          (MainScales.constants_reference_le_data hr hs) η →
        ((o).restriction hOA).mapState η=(FiniteEmbeddedWitness.toSource (o) hi hU hu).mapState σ →
        SeamMarginal hD Z ψ (o) η (ι '' (range E.F ∩ K)) (ι '' range E.F)
          (ι '' (range m \ range (fun n : RoundBall.Boundary d => m (n,0)))) (D \ interior S.disk.image) := by
  intro D hD OA
  have hQ : 0<Q := by positivity
  obtain ⟨hL,scale,hole,ref,path,href,pguard,hw,hwd⟩ := reference
  let rreg := fun z : {z : Ambient d | S.defining z=1} => S.regular z.val z.property
  let := sourceChartedSpace S.smooth hL hole rreg
  let := boundaryChartedSpace S.smooth hL hole rreg
  let := source_isManifold S.smooth hL hole rreg
  let := boundary_isManifold S.smooth hL hole rreg
  let : CompactSpace (SmoothHoledBall.Source S.defining 1 c L) := isCompact_iff_compactSpace.mp (isCompact_source S.smooth hL hole)
  have hQL : Q<L := by linarith
  obtain ⟨hLc,inside,deep,jc,mk,hjc,point,opposite,away,round,radial,hci,im,windows,buf⟩ := T.exists_cap c L hQL far
  let reg := fun z : {z : Ambient d | T.g z=1} => T.regular z.val z.property
  let := sourceChartedSpace T.smooth hLc inside reg
  let := boundaryChartedSpace T.smooth hLc inside reg
  let := source_isManifold T.smooth hLc inside reg
  let := boundary_isManifold T.smooth hLc inside reg
  let : CompactSpace (SmoothHoledBall.Source T.g 1 c L) := isCompact_iff_compactSpace.mp (isCompact_source T.smooth hLc inside)
  let p := SmoothHoledBall.point T.smooth hLc inside reg hQ hQL.le deep T.tube T.shape
  let : CompactSpace (Boundary T.g 1 c L) := p.f.boundary.compactSpace
  let sR := workingSource H (pointOfCollar E.v E.cv hQ) a (ha).le haQ
  obtain ⟨acomp,inj,imA,toW,wits,rimA,signed,physA⟩ := E.vacuum_data u hc H hR ha haQ j hj hd hr (by linarith)
    A hb ai ta F out m phys rim
  have hDU : D⊆U := (ball_subset_ball (by linarith : L+2*r≤L+a+Q)).trans capU
  have hu : (o).map '' OA⊆U := (image_subset_range ..).trans guardOld.range_subset
  refine ⟨hDU,toW,inj,hu,?_⟩
  have free (z : RoundBall.Boundary d) (i : H.Site) : p.f.boundaryMap (jc z)≠H.position i := (point z) ▸ E.site_free z i
  have limg : range ref.base.f.map=closedBall c L \ interior S.disk.image := by
    rw [←S.open_eq]
    have eq : (ref.base.f.map : SmoothHoledBall.Source S.defining 1 c L→Ambient d)=Subtype.val := funext href
    rw [eq,Subtype.range_coe]; exact sublevel_eq hL hole
  have rr (z : Boundary S.defining 1 c L) (hz : z∈outerBoundary S.defining 1 c L) :
      dist (ref.base.f.boundaryMap z) c=L := by
    change dist (ref.base.f.map (ref.base.f.boundary.inclusion z)) c=L
    rw [href,ref.base.boundary_eq]; exact hz
  have cut : range (p.f.map ∘ boundaryMark (f:=p.f) jc)=range T.cut.boundaryMap :=
    (congrArg range (funext point)).trans T.marked
  have dc : T.cut.image⊆ball c (L-Q) := T.inside.trans (far.trans (ball_subset_ball (by linarith)))
  have tracks (q : Slab (RoundBall.Boundary d) a) (ht : -r≤q.2.val) (ht' : q.2.val<r) :
      E.e.map (rightCutPoint E.v j q)∈ι '' (range m \ range (fun n : RoundBall.Boundary d => m (n,0))) := by
    obtain ⟨_,μ,_,⟨v⟩⟩ := ta
    obtain ⟨eq,away'⟩ := marked_material_track u hc hR j hj A hb ai v F out m phys rim q.1
      (t:=δ+q.2.val) (by linarith only [hd.1,ht,haQ,hr]) (by linarith only [hd.2,ht',haQ,hr])
    exact ⟨_,⟨eq ▸ mem_range_self _,away'⟩,(E.track q).symm⟩
  have pos (z : RoundBall.Boundary d) (t : ℝ) (ht : t∈Icc 0 r) :
      E.g.map (E.v.chart (j z,inwardHalf t))∈E.g.map '' (E.F ⁻¹' K) := by
    let q : Slab (RoundBall.Boundary d) a := (z,⟨t,by linarith [ht.1],by linarith [ht.2]⟩)
    have here := signed (x:=q) (show q.2.val∈Icc (-r) r from ⟨by change -r≤t; linarith [ht.1],ht.2⟩)
    change E.e.map (rightCutPoint E.v j q)∈OA at here
    rw [rightCutPoint,dite_eq_left (show 0≤q.2.val from ht.1),E.original] at here
    obtain ⟨x,hx,he⟩ := here
    exact ⟨_,sub ((original_injective f.boundary a he) ▸ hx),rfl⟩
  have vis : sR.map '' visibleRegion E.g.boundary a⊆closedBall c L := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    change (pointOfCollar E.v E.cv hQ).completedMap a _∈closedBall c L
    rw [(pointOfCollar E.v E.cv hQ).completedMap_original]
    change E.g.map x∈closedBall c L
    rw [E.material]
    exact coverOld (mem_range_self _)
  have read : E.e.map '' (WorkingCollar.original E.g.boundary a '' (E.F ⁻¹' K))=ι '' (range E.F ∩ K) := by
    rw [image_image,show (fun x => E.e.map (WorkingCollar.original E.g.boundary a x))=(ι ∘ E.F) from funext E.original,
      image_comp,image_preimage_eq_inter_range,inter_comm]
  have arm : E.e.map '' visibleRegion E.g.boundary a=ι '' range E.F := by
    rw [visibleRegion,←range_comp,show E.e.map ∘ WorkingCollar.original E.g.boundary a=ι ∘ E.F from funext E.original,
      range_comp]
  obtain ⟨hLW,hLD⟩ := windows (2*r) (by positivity) (by linarith only [haQ,hr])
  rw [←read,←arm]
  exact marked_window_seam_marginal (h₂:=by linarith only [hr]) (hj:=hjc) (hj':=hj) (agree:=point) (opposite:=opposite) (siteFree:=free)
    (u:=p.collar) (v:=E.v) (hc:=p.curvature) (hc':=E.cv) (j:=jc) (j':=j) (H:=H) (old:=o) (hr:=hr) (hsmall:=hs) («ha»:=ha) (haR:=haQ) hU hD hDU σ rfl ref T.cut S.disk c L im cut _ T.retained_compact T.retained_image T.retained_mark
    hci T.retained_embedded limg T.hole_inside rr dc E.e E.embedded.isEmbedding wits toW inj hu acomp rimA physA tracks pos
    hLW hLD hw hwd rfl mk away round radial vis path hμ hmicro (buf.mono capU) (E.buffer U guardOld)
    ((closedBall_subset_closedBall pguard).trans guardU) hσ

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.CutReadout.physical_arm do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
