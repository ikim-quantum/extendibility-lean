import ExtendibilityPaper.SectionNine.ReversePhysicalActualArm
import ExtendibilityPaper.SectionNine.BridgeGeometricCollarSectors

/-! One cap of Proposition 9.12 from the vacuum on the material cut shell.

`CutReadout.physical_arm` reads the vacuum of the bridge witness on the entire marked
annulus. The Section 8 gluing only tests it on the signed seam about the cut. For a cut at
depth `δ` that seam is the closed parallel shell `collarShell u j (δ-r) (δ+r)` of the
original inward collar over the marked boundary component, and
`CutReadout.physical_arm_of_cut_shell` assumes the vacuum on that shell and on nothing
else. The shell is buried: it does not meet the original boundary, so a vacuum region that
omits the shallow depths `[0,δ-r)` still suffices.

`CutReadout.physical_arm_of_collar` is the earlier form on the strip `collarStrip u j (δ+r)`
of depths `[0,δ+r]`, obtained by restriction. For a cut depth `δ < 5R/16` this strip lies in
the labeled geometric half-collar (depths `< R/2`).

The marked annulus still enters, but only geometrically: it locates the seam inside the
free part of the annulus and the retained material inside the readout arm. No state is
assumed on it. -/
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
open ImmersedConstraints TameRelative MicroRecipe GeometricCollar

section Strip
variable {d : ℕ} [NeZero d] {M N A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}

/-- The closed parallel strip of the inward collar over a marked boundary component:
depths `[0,T]`. -/
def collarStrip (u : f.InnerNormalCollar ν R) (j : A → N) (T : ℝ) : Set M :=
  range (fun z : A × Icc (0:ℝ) T => u.chart (j z.1,inwardHalf z.2.val))

theorem mem_collarStrip (u : f.InnerNormalCollar ν R) (j : A → N) {T t : ℝ} (z : A)
    (ht : t∈Icc (0:ℝ) T) : u.chart (j z,inwardHalf t)∈collarStrip u j T :=
  ⟨(z,⟨t,ht⟩),rfl⟩

theorem isCompact_collarStrip [TopologicalSpace A] [CompactSpace A] (u : f.InnerNormalCollar ν R)
    {j : A → N} (hj : Continuous j) {T : ℝ} (hT : T<R) : IsCompact (collarStrip u j T) := by
  apply isCompact_range
  apply u.chart.continuousOn.comp_continuous
    ((hj.comp continuous_fst).prodMk (continuous_inwardHalf.comp (continuous_subtype_val.comp continuous_snd)))
  intro z
  rw [u.source_eq]
  exact (max_le (z.2.property.1.trans z.2.property.2) z.2.property.2).trans_lt hT

theorem boundary_mem_collarStrip (u : f.InnerNormalCollar ν R) (j : A → N) {T : ℝ} (hT : 0≤T)
    (z : A) : f.boundary.inclusion (j z)∈collarStrip u j T := by
  have h := mem_collarStrip u j z (show (0:ℝ)∈Icc (0:ℝ) T from ⟨le_rfl,hT⟩)
  rwa [inwardHalf_eq_zero le_rfl,u.boundary_eq] at h

theorem ray_mem_image_collarStrip (u : f.InnerNormalCollar ν R) (j : A → N) {T : ℝ} (hT : T<R)
    (z : A) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    f.boundaryMap (j z)-t • ν.map (j z)∈f.map '' collarStrip u j T := by
  let p : N×EuclideanHalfSpace 1 := (j z,inwardHalf t)
  have dep : ImmersedRegion.collarParameter p=t := max_eq_right ht.1
  exact ⟨u.chart p,mem_collarStrip u j z ht,
    (u.normal_formula p (by rw [u.source_eq]; exact dep.trans_lt (ht.2.trans_lt hT))).trans (by rw [dep])⟩

/-- The closed parallel shell of the inward collar over a marked boundary component:
depths `[lo,hi]`. -/
def collarShell (u : f.InnerNormalCollar ν R) (j : A → N) (lo hi : ℝ) : Set M :=
  range (fun z : A × Icc lo hi => u.chart (j z.1,inwardHalf z.2.val))

theorem mem_collarShell (u : f.InnerNormalCollar ν R) (j : A → N) {lo hi t : ℝ} (z : A)
    (ht : t ∈ Icc lo hi) : u.chart (j z,inwardHalf t) ∈ collarShell u j lo hi :=
  ⟨(z,⟨t,ht⟩),rfl⟩

theorem collarShell_mono (u : f.InnerNormalCollar ν R) (j : A → N) {lo lo' hi hi' : ℝ}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : collarShell u j lo hi ⊆ collarShell u j lo' hi' := by
  rintro _ ⟨z,rfl⟩
  exact mem_collarShell u j z.1 ⟨hlo.trans z.2.property.1,z.2.property.2.trans hhi⟩

theorem collarShell_subset_collarStrip (u : f.InnerNormalCollar ν R) (j : A → N) {lo hi : ℝ}
    (hlo : 0 ≤ lo) : collarShell u j lo hi ⊆ collarStrip u j hi := by
  rintro _ ⟨z,rfl⟩
  exact mem_collarStrip u j z.1 ⟨hlo.trans z.2.property.1,z.2.property.2⟩

theorem isCompact_collarShell [TopologicalSpace A] [CompactSpace A] (u : f.InnerNormalCollar ν R)
    {j : A → N} (hj : Continuous j) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : hi < R) :
    IsCompact (collarShell u j lo hi) := by
  apply isCompact_range
  apply u.chart.continuousOn.comp_continuous
    ((hj.comp continuous_fst).prodMk (continuous_inwardHalf.comp (continuous_subtype_val.comp continuous_snd)))
  intro z
  rw [u.source_eq]
  exact (max_le (hlo.trans (z.2.property.1.trans z.2.property.2)) z.2.property.2).trans_lt hhi

/-- The physical point of the shell at a given depth lies on the inward normal ray. -/
theorem ray_mem_image_collarShell (u : f.InnerNormalCollar ν R) (j : A → N) {lo hi : ℝ}
    (hlo : 0 ≤ lo) (hhi : hi < R) (z : A) {t : ℝ} (ht : t ∈ Icc lo hi) :
    f.boundaryMap (j z)-t • ν.map (j z) ∈ f.map '' collarShell u j lo hi := by
  let p : N×EuclideanHalfSpace 1 := (j z,inwardHalf t)
  have dep : ImmersedRegion.collarParameter p=t := max_eq_right (hlo.trans ht.1)
  exact ⟨u.chart p,mem_collarShell u j z ht,
    (u.normal_formula p (by rw [u.source_eq]; exact dep.trans_lt (ht.2.trans_lt hhi))).trans (by rw [dep])⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (hR : 0<R)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- The collar stored in the working point agrees with the given collar on inward rays. -/
theorem pointOfCollar_chart_agrees (n : N) {t : ℝ} (ht : 0≤t) (htR : t<R) :
    (pointOfCollar u hc hR).collar.chart (n,inwardHalf t)=u.chart (n,inwardHalf t) := by
  let I := Icc (0:ℝ) t
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g (s : I) := u.chart (n,inwardHalf s.val)
  have src (s : I) : (n,inwardHalf s.val) ∈u.chart.source := by
    rw [u.source_eq]
    exact (max_eq_right s.property.1).trans_lt (s.property.2.trans_lt htR)
  have eq : (fun s : I => (pointOfCollar u hc hR).inwardStrip t (n,s))=g := by
    apply (T2Space.isSeparatedMap f.map).eq_of_comp_eq f.isLocallyInjective
      (((pointOfCollar u hc hR).continuous_inwardStrip htR).comp (continuous_const.prodMk continuous_id))
      (u.chart.continuousOn.comp_continuous (continuous_const.prodMk
        (continuous_inwardHalf.comp continuous_subtype_val)) src) _ (⟨0,le_rfl,ht⟩ : I)
    · exact ((pointOfCollar u hc hR).inwardStrip_zero ht n).trans
        (by dsimp [g]; rw [inwardHalf_eq_zero le_rfl,u.boundary_eq])
    · funext s
      have a := (pointOfCollar u hc hR).map_inwardStrip htR (n,s)
      have e := u.normal_formula _ (src s)
      exact a.trans (by simpa only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right s.property.1] using! e.symm)
  exact congrFun eq ⟨t,ht,le_rfl⟩

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- A strip of depth below `R/2` lies in the labeled geometric half-collar. -/
theorem collarStrip_subset_halfCollar (j : A → N) {T : ℝ} (hT : T<R/2) :
    collarStrip u j T⊆halfCollar (pointOfCollar u hc hR) (range j) := by
  rintro _ ⟨z,rfl⟩
  change u.chart (j z.1,inwardHalf z.2.val)∈_
  rw [←pointOfCollar_chart_agrees u hc hR (j z.1) z.2.property.1
    ((z.2.property.2.trans_lt hT).trans (half_lt_self hR))]
  exact mem_materialBand (mem_range_self z.1) z.2.property.1 (z.2.property.2.trans_lt hT)

end Strip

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

omit [CompactSpace N] [T2Space N] in
/-- The marking of the cut and the physical signed band lie on the cut shell. Both are
read off the exact action `track` of the trimming embedding and the formula `marked` for
the cut boundary; no lift through shallower depths is used. -/
theorem TrimmedBridgeEnd.signed_on_cut_shell (j : RoundBall.Boundary d↪N)
    (E : TrimmedBridgeEnd u hc H hR ha haQ j δ) (hrδ : 0≤δ-r) (hδR : δ+r<R) :
    (∀z, E.e.map (WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j z)))∈
      ι '' collarShell u j (δ-r) (δ+r)) ∧
    ∀ z t, t∈Icc (-r) r →
      E.g.boundaryMap (j z)-t • E.ν.map (j z)∈f.map '' collarShell u j (δ-r) (δ+r) := by
  constructor
  · intro z
    let p : Slab (RoundBall.Boundary d) a := (z,⟨0,by linarith only [hr],by linarith only [hr]⟩)
    have eq : rightCutPoint E.v j p=WorkingCollar.original E.g.boundary a (E.g.boundary.inclusion (j z)) := by
      rw [rightCutPoint,dite_eq_left (show 0≤p.2.val from le_rfl)]
      change WorkingCollar.original E.g.boundary a (E.v.chart (j z,inwardHalf 0))=_
      rw [inwardHalf_eq_zero le_rfl,E.v.boundary_eq]
    rw [←eq,E.track]
    exact mem_image_of_mem _ (mem_collarShell u j z
      ⟨by change δ-r≤δ+0; linarith only [hr],by change δ+0≤δ+r; linarith only [hr]⟩)
  · intro z t ht
    rw [E.marked,E.normal_eq,sub_sub,←add_smul]
    exact ray_mem_image_collarShell u j hrδ hδR z ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

/-- **One cap from the material cut shell.** Same conclusion as `CutReadout.physical_arm`,
with the vacuum of the witness assumed only on the occurrence of the closed shell of depths
`[δ-r,δ+r]` of the original collar over the marked component. -/
theorem CutReadout.physical_arm_of_cut_shell.{z} (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
    (E : TrimmedBridgeEnd u hc H hR ha haQ j δ) (hd : δ∈Ioo (3*R/16) (5*R/16))
    (K : Set M) (F : SmoothDiskEmbedding d) {region : Set (Ambient d)} (S : ReadoutHole F.image region)
    (T : CutReadout u hc H hR ha haQ E K F S.disk)
    (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (ai : Injective A.map) (ta : A.IsTame R)
    (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (m : C(RoundAnnulus.Source d,M)) (phys : ∀z,f.map (m z)=A.map z)
    (rim : ∀n,f.boundary.inclusion (j n)=m (n,1)) (sub : range m⊆K)
    (shellInj : InjOn f.map (collarShell u j (δ-r) (δ+r)))
    (c : Ambient d) (L guard : ℝ) (far : F.image⊆ball c (L-2*Q)) (coverOld : range f.map⊆closedBall c L)
    (reference : PhysicalReadout S c L Q (by positivity) r guard)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (guardU : closedBall 0 guard⊆U) (capU : ball c (L+a+Q)⊆U)
    (guardOld : (pointOfCollar u hc hR).HasDataBuffer U a) {micro : ℝ}
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    let D := ball c (L+2*r)
    let hD : Bornology.IsBounded D := isBounded_ball
    let OS := ι '' collarShell u j (δ-r) (δ+r)
    ∃ (hDU : D⊆U) (hOS : OS⊆W) (hi : InjOn (o).map OS) (hu : (o).map '' OS⊆U),
      ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z×H.RegionBasis D hD)),
        ImmersedConstraints.Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
        ∀ η : (o).RegionState W, IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
          (MainScales.constants_reference_le_data hr hs) η →
        ((o).restriction hOS).mapState η=(FiniteEmbeddedWitness.toSource (o) hi hU hu).mapState σ →
        SeamMarginal hD Z ψ (o) η (ι '' (range E.F ∩ K)) (ι '' range E.F)
          (ι '' (range m \ range (fun n : RoundBall.Boundary d => m (n,0)))) (D \ interior S.disk.image) := by
  intro D hD OS
  have hQ : 0<Q := by positivity
  have hrQ : r<Q := by linarith only [haQ,hr]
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
  -- geometry of the marked annulus: only the location of the seam, no state
  obtain ⟨_,_,_,_,wits,_,signed,_⟩ := E.vacuum_data u hc H hR ha haQ j hj hd hr (by linarith)
    A hb ai ta F out m phys rim
  -- the cut shell of the collar: this is where the vacuum is read
  have hTR : δ+r<R := by linarith only [hd.2,hrQ,hR]
  have hT0 : 0≤δ-r := by linarith only [hd.1,hrQ,hR]
  have shellCompact : IsCompact (collarShell u j (δ-r) (δ+r)) :=
    isCompact_collarShell u hj.continuous hT0 hTR
  obtain ⟨mark,cover⟩ := E.signed_on_cut_shell u hc H hR hr hs j hT0 hTR
  have orig (x : M) : (o).map (ι x)=f.map x := (pointOfCollar u hc hR).completedMap_original a x
  have mat : (o).map '' OS=f.map '' collarShell u j (δ-r) (δ+r) := by
    change _ '' (ι '' _)=_
    rw [image_image]
    exact congrArg (fun h : M→Ambient d => h '' collarShell u j (δ-r) (δ+r)) (funext orig)
  have toW : OS⊆W := by
    rintro _ ⟨x,_,rfl⟩
    change -(2*r)<0
    linarith
  have inj : InjOn (o).map OS := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [orig,orig] at eq
    exact congrArg ι (shellInj hx hy eq)
  have physS : ∀ z t, t∈Icc (-r) r → E.g.boundaryMap (j z)-t • E.ν.map (j z)∈(o).map '' OS := by
    rw [mat]
    exact cover
  have hDU : D⊆U := (ball_subset_ball (by linarith : L+2*r≤L+a+Q)).trans capU
  have hu : (o).map '' OS⊆U := (image_subset_range ..).trans guardOld.range_subset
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
    change E.e.map (rightCutPoint E.v j q)∈ι '' range m at here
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
    hci T.retained_embedded limg T.hole_inside rr dc E.e E.embedded.isEmbedding wits toW inj hu
    (shellCompact.image (continuous_original f.boundary a)) mark physS tracks pos
    hLW hLD hw hwd rfl mk away round radial vis path hμ hmicro (buf.mono capU) (E.buffer U guardOld)
    ((closedBall_subset_closedBall pguard).trans guardU) hσ

/-- **One cap from the collar strip.** Same conclusion as `CutReadout.physical_arm`, with
the vacuum of the witness assumed only on the occurrence of the closed strip of depths
`[0,δ+r]` of the original collar over the marked component. The strip contains the cut
shell, and the vacuum is restricted to it. -/
theorem CutReadout.physical_arm_of_collar.{z} (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
    (E : TrimmedBridgeEnd u hc H hR ha haQ j δ) (hd : δ∈Ioo (3*R/16) (5*R/16))
    (K : Set M) (F : SmoothDiskEmbedding d) {region : Set (Ambient d)} (S : ReadoutHole F.image region)
    (T : CutReadout u hc H hR ha haQ E K F S.disk)
    (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (ai : Injective A.map) (ta : A.IsTame R)
    (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (m : C(RoundAnnulus.Source d,M)) (phys : ∀z,f.map (m z)=A.map z)
    (rim : ∀n,f.boundary.inclusion (j n)=m (n,1)) (sub : range m⊆K)
    (stripInj : InjOn f.map (collarStrip u j (δ+r)))
    (c : Ambient d) (L guard : ℝ) (far : F.image⊆ball c (L-2*Q)) (coverOld : range f.map⊆closedBall c L)
    (reference : PhysicalReadout S c L Q (by positivity) r guard)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (guardU : closedBall 0 guard⊆U) (capU : ball c (L+a+Q)⊆U)
    (guardOld : (pointOfCollar u hc hR).HasDataBuffer U a) {micro : ℝ}
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r)) :
    let D := ball c (L+2*r)
    let hD : Bornology.IsBounded D := isBounded_ball
    let OS := ι '' collarStrip u j (δ+r)
    ∃ (hDU : D⊆U) (hOS : OS⊆W) (hi : InjOn (o).map OS) (hu : (o).map '' OS⊆U),
      ∀ (Z : Type z) [Fintype Z] [DecidableEq Z] (ψ : QState (Z×H.RegionBasis D hD)),
        ImmersedConstraints.Source.ptQ Z ψ=(H.restriction hD hU hDU).mapState σ →
        ∀ η : (o).RegionState W, IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
          (MainScales.constants_reference_le_data hr hs) η →
        ((o).restriction hOS).mapState η=(FiniteEmbeddedWitness.toSource (o) hi hU hu).mapState σ →
        SeamMarginal hD Z ψ (o) η (ι '' (range E.F ∩ K)) (ι '' range E.F)
          (ι '' (range m \ range (fun n : RoundBall.Boundary d => m (n,0)))) (D \ interior S.disk.image) := by
  intro D hD OS
  have inside : collarShell u j (δ-r) (δ+r)⊆collarStrip u j (δ+r) :=
    collarShell_subset_collarStrip u j (by linarith only [hd.1,haQ,hr,hR])
  obtain ⟨hDU,_,_,_,cap⟩ := T.physical_arm_of_cut_shell u hc H hR hr hs j hj E hd K F S A hb ai ta out
    m phys rim sub (stripInj.mono inside) c L guard far coverOld reference hU σ guardU capU guardOld
    hμ hmicro hσ
  have orig (x : M) : (o).map (ι x)=f.map x := (pointOfCollar u hc hR).completedMap_original a x
  have toW : OS⊆W := by
    rintro _ ⟨x,_,rfl⟩
    change -(2*r)<0
    linarith
  have inj : InjOn (o).map OS := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [orig,orig] at eq
    exact congrArg ι (stripInj hx hy eq)
  have hu : (o).map '' OS⊆U := (image_subset_range ..).trans guardOld.range_subset
  refine ⟨hDU,toW,inj,hu,?_⟩
  intro Z _ _ ψ hψ η hη vacuum
  apply cap Z ψ hψ η hη
  have restricted := congrArg ((o).restriction (image_mono (f:=ι) inside)).mapState vacuum
  rw [(o).restriction_trans,FiniteEmbeddedWitness.restriction_toSource] at restricted
  exact restricted

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.collarStrip_subset_halfCollar,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.signed_on_cut_shell,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.CutReadout.physical_arm_of_cut_shell,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.CutReadout.physical_arm_of_collar] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax} in {decl}"
