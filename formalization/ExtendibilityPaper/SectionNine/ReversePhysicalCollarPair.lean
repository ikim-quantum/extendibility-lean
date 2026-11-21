import ExtendibilityPaper.SectionNine.ReverseCollarPropositionArm
import ExtendibilityPaper.SectionNine.ReversePhysicalFiniteRadius
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow
import ExtendibilityPaper.SectionNine.ReversePhysicalMergingReadouts
import ExtendibilityPaper.SectionNine.ReversePhysicalArmSites
import ExtendibilityPaper.SectionNine.ReversePhysicalArmIntersection
import ExtendibilityPaper.SectionNine.ReversePhysicalBridgeVacuum
import ExtendibilityPaper.SectionNine.ReversePhysicalCutRemark
import ExtendibilityPaper.SectionNine.ReversePhysicalReferenceInclusion

/-! Reverse extendibility from the two actual cut readouts at a common
site-free depth and a single positive witness on the original bridge.

The witness is tested only on the two material cut shells, depths `[δ-r,δ+r]` of the
original collar about the common cut depth `δ`. `reverse_from_cut_shells` asks the supplied
vacuum regions to contain those shells and nothing shallower; `reverse_from_collar_strips`
is the earlier form with the whole strips of depths `[0,δ+r]`. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1024
open Set Function Metric Topology
open scoped Manifold ContDiff ComplexOrder
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar SmoothHoledBall TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative MicroRecipe FiniteSystem FiniteLocalAxioms LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R r : ℝ}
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


/-- **The witness of the cut readouts.** A single consistent state on the witness region
of the original working source whose marginal on the occurrence of each supplied material
region `vacuumRegion i` is the pullback of the reference `σ`. The occurrence must lie in
the witness region, be embedded by the working source, and stay in the window `U`. -/
def CommonVacuumWitness {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (vacuumRegion : Bool → Set M) : Prop :=
  ∃ η : (o).RegionState W,
    IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
      (MainScales.constants_reference_le_data hr hs) η ∧
    ∀ i, ∃ (sub : ι '' vacuumRegion i ⊆ W) (inj : InjOn (o).map (ι '' vacuumRegion i))
      (within : (o).map '' (ι '' vacuumRegion i) ⊆ U),
      ((o).restriction sub).mapState η = (FiniteEmbeddedWitness.toSource (o) inj hU within).mapState σ

omit [CompactSpace N] [T2Space N] in
/-- The witness on larger regions restricts to smaller ones. -/
theorem CommonVacuumWitness.mono {U : Set (Ambient d)} {hU : Bornology.IsBounded U} {σ : H.RegionState U hU}
    {V V' : Bool → Set M} (witness : CommonVacuumWitness u hc H hR hr hs hU σ V)
    (smaller : ∀ i, V' i ⊆ V i) : CommonVacuumWitness u hc H hR hr hs hU σ V' := by
  obtain ⟨η,consistent,vacuum⟩ := witness
  refine ⟨η,consistent,fun i => ?_⟩
  obtain ⟨sub,inj,within,eq⟩ := vacuum i
  have inside := image_mono (f:=ι) (smaller i)
  refine ⟨inside.trans sub,inj.mono inside,(image_mono inside).trans within,?_⟩
  have restricted := congrArg ((o).restriction inside).mapState eq
  rw [(o).restriction_trans,FiniteEmbeddedWitness.restriction_toSource] at restricted
  exact restricted

/-- Two cuts can use a common witness on any pair of material subsets containing their
cut shells: every point of the original collar over the marked component `j i` at depth
`δ+s`, `-r ≤ s ≤ r`, about an admissible cut depth `δ`. Injectivity and compactness of the
shells are derived; the readout keeps their shared middle copy. -/
theorem reverse_from_cut_shells
    (F : SmoothDiskEmbedding d) (Kd : Set (Ambient d)) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (body : F.image=Kd∪range A.map)
    (outA : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (out : ∀i,range F.boundaryMap=range (fun n : RoundBall.Boundary d => (B i).map (n,1)))
    (j k : Bool→(RoundBall.Boundary d↪N)) (hj : ∀i,IsOpenEmbedding (j i))
    (hk : ∀i,IsOpenEmbedding (k i)) (eq : ∀i,range (k i)=range (j i))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (ra : ∀i z,f.boundary.inclusion (j i z)=m i (z,1))
    (rb : ∀i z,f.boundary.inclusion (k i z)=n i (z,1))
    (inc : ∀i,range (m i)⊆range (n i))
    (attach : ∀i,∀x∈range (m i),x∈range (n (!i)) → x∈range (fun z : RoundBall.Boundary d => m i (z,0)))
    (S : ∀i,ReadoutHole F.image (range (B i).map))
    (c : Ambient d) (L guard : ℝ) (far : F.image⊆ball c (L-2*Q)) (coverOld : range f.map⊆closedBall c L)
    (physical : ∀i,PhysicalReadout (S i) c L Q (by positivity) r guard)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈Kd)
    (central : ∀i,i∈p.C ↔ H.position i∈f.map '' (range (n false)∩range (n true)))
    (bcsites : ∀i∈p.B∪p.C,H.position i∈range (B false).map)
    (cdsites : ∀i∈p.C∪p.D,H.position i∈range (B true).map)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (guardU : closedBall 0 guard⊆U) (capU : ball c (L+a+Q)⊆U)
    (guardOld : (pointOfCollar u hc hR).HasDataBuffer U a) {micro : ℝ}
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    (vacuumRegion : Bool → Set M)
    (reaches : ∀ i δ, δ∈Ioo (3*R/16) (5*R/16) → ∀ z s, s∈Icc (-r) r →
      u.chart (j i z,inwardHalf (δ+s)) ∈ vacuumRegion i)
    (witness : CommonVacuumWitness u hc H hR hr hs hU σ vacuumRegion) :
    ∃ hsup : p.support⊆H.regionSites U hU,
      ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  let D := ball c (L+2*r)
  have hD : Bornology.IsBounded D := isBounded_ball
  have hDU : D⊆U := (ball_subset_ball (by linarith only [hr,hR] : L+2*r≤L+a+Q)).trans capU
  have cover : Kd⊆D := (show Kd⊆F.image by rw [body]; exact subset_union_left).trans
    (far.trans (ball_subset_ball (by linarith only [hr,hR])))
  have hsup : p.support⊆H.regionSites D hD := fun i h => (H.mem_regionSites _ hD i).mpr (cover ((disksites i).mp h))
  have hsupU := hsup.trans (H.regionSites_mono hD hU hDU)
  refine ⟨hsupU,?_⟩
  let σD := (H.restriction hD hU hDU).mapState σ
  apply reverse_extendible_from_window H hU hD hDU σ p hsup
  let ψ := σD.purification
  let P := H.RegionBasis D hD
  have pure : IsPure ψ := ⟨purificationVector (σD.positive.isHermitian.cfc Real.sqrt),rfl⟩
  have marginal : partialTraceLeft ψ.val=σD.val := canonicalPurification_marginal σD
  have marg : Source.ptQ P ψ=σD := QState.ext marginal
  have ready : ∃ (δ : ℝ) (E : ∀ i,TrimmedBridgeEnd u hc H hR ha haQ (j i) δ),
      δ∈Ioo (3*R/16) (5*R/16) ∧ ∀i,Nonempty (CutReadout u hc H hR ha haQ (E i) (range (n i)) F (S i).disk) := by
    obtain ⟨δ,hd,_,cuts⟩ := exists_two_cut_readouts_between_marks u hc H hR ha haQ k j hk hj eq B hb bi tb F S out n pb rb (show 0<R from hR)
    choose E T using cuts
    exact ⟨δ,E,hd,T⟩
  obtain ⟨δ,E,hd,T⟩ := ready
  let read := fun i => ι '' (range (E i).F∩range (n i))
  let arm := fun i => ι '' range (E i).F
  let ann := fun i => ι '' freeAnnulus (m i)
  have outside (i) := (E i).contains_outside_freeAnnulus u hc H hR ha haQ (j i) (hj i) (by linarith only [hd.2,hR])
    A haB injA tameA F outA (m i) (pa i) (ra i)
  obtain ⟨inter,away⟩ := old_arm_intersection (original_injective f.boundary a) (fun i => range (n i))
    (fun i => range (E i).F) m outside attach
  have center : ∀i,i∈p.C ↔ H.position i∈(o).map '' (read false∩read true) := by
    intro i
    change _ ↔ _∈(o).map '' ((ι '' _)∩(ι '' _))
    rw [inter,image_image,show (fun x => (o).map (ι x))=f.map from funext ((pointOfCollar u hc hR).completedMap_original a)]
    exact central i
  obtain ⟨η,hη,matchVacuum⟩ := witness
  choose sub inj within matchState using matchVacuum
  have shell (i) : collarShell u (j i) (δ-r) (δ+r) ⊆ vacuumRegion i := by
    rintro _ ⟨z,rfl⟩
    have at_depth := reaches i δ hd z.1 (z.2.val-δ)
      ⟨by linarith only [z.2.property.1],by linarith only [z.2.property.2]⟩
    rwa [add_sub_cancel] at at_depth
  have strip i := image_mono (f:=ι) (shell i)
  have shellInj (i) : InjOn f.map (collarShell u (j i) (δ-r) (δ+r)) := by
    intro x hx y hy he
    apply original_injective f.boundary a
    apply inj i (mem_image_of_mem ι (shell i hx)) (mem_image_of_mem ι (shell i hy))
    exact ((pointOfCollar u hc hR).completedMap_original a x).trans
      (he.trans ((pointOfCollar u hc hR).completedMap_original a y).symm)
  have caps (i) := (T i).some.physical_arm_of_cut_shell u hc H hR hr hs (j i) (hj i) (E i) hd _ F (S i)
    A haB injA tameA outA (m i) (pa i) (ra i) (inc i) (shellInj i) c L guard far coverOld (physical i)
    hU σ guardU capU guardOld hμ hmicro hσ
  choose hdu hsub hi hu cap using caps
  have vac i : ((o).restriction (hsub i)).mapState η =
      (FiniteEmbeddedWitness.toSource (o) (hi i) hU (hu i)).mapState σ := by
    have restricted := congrArg ((o).restriction (strip i)).mapState (matchState i)
    rw [(o).restriction_trans,FiniteEmbeddedWitness.restriction_toSource] at restricted
    exact restricted
  have siteA (i) : range A.map⊆range (B i).map := by
    rintro _ ⟨z,rfl⟩
    obtain ⟨q,hq⟩ := inc i (mem_range_self z)
    exact ⟨q,((pb i q).symm.trans (congrArg f.map hq)).trans (pa i z)⟩
  have cd : p.C∪p.D⊆p.support := by
    intro i h
    simp only [FiniteLocalAxioms.Configuration.support, Finset.mem_union] at h ⊢
    tauto
  have leftCap : SeamMarginal hD P ψ (o) η (read false) (arm false) (ann false) (D \ interior (S false).disk.image) :=
    cap false P ψ marg η hη (vac false)
  have rightCap : SeamMarginal hD P ψ (o) η (read true) (arm true) (ann true) (D \ interior (S true).disk.image) :=
    cap true P ψ marg η hη (vac true)
  have res := reverse_of_labeled_readouts (o) hD p hsup P σD ψ pure marginal η
    leftCap rightCap (away false) (away true) center
    (arm_sites H (S false) p hD body (siteA false) disksites hsup p.output_subset bcsites)
    (arm_sites H (S true) p hD body (siteA true) disksites hsup cd cdsites)
  exact res

/-- Two cuts can use a common witness on any pair of material subsets
containing their inward strips. The readout keeps their shared middle copy. -/
theorem reverse_from_collar_strips
    (F : SmoothDiskEmbedding d) (Kd : Set (Ambient d)) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (body : F.image=Kd∪range A.map)
    (outA : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (out : ∀i,range F.boundaryMap=range (fun n : RoundBall.Boundary d => (B i).map (n,1)))
    (j k : Bool→(RoundBall.Boundary d↪N)) (hj : ∀i,IsOpenEmbedding (j i))
    (hk : ∀i,IsOpenEmbedding (k i)) (eq : ∀i,range (k i)=range (j i))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (ra : ∀i z,f.boundary.inclusion (j i z)=m i (z,1))
    (rb : ∀i z,f.boundary.inclusion (k i z)=n i (z,1))
    (inc : ∀i,range (m i)⊆range (n i))
    (attach : ∀i,∀x∈range (m i),x∈range (n (!i)) → x∈range (fun z : RoundBall.Boundary d => m i (z,0)))
    (S : ∀i,ReadoutHole F.image (range (B i).map))
    (c : Ambient d) (L guard : ℝ) (far : F.image⊆ball c (L-2*Q)) (coverOld : range f.map⊆closedBall c L)
    (physical : ∀i,PhysicalReadout (S i) c L Q (by positivity) r guard)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈Kd)
    (central : ∀i,i∈p.C ↔ H.position i∈f.map '' (range (n false)∩range (n true)))
    (bcsites : ∀i∈p.B∪p.C,H.position i∈range (B false).map)
    (cdsites : ∀i∈p.C∪p.D,H.position i∈range (B true).map)
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (guardU : closedBall 0 guard⊆U) (capU : ball c (L+a+Q)⊆U)
    (guardOld : (pointOfCollar u hc hR).HasDataBuffer U a) {micro : ℝ}
    (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (hσ : FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r))
    (vacuumRegion : Bool → Set M)
    (reaches : ∀ i δ, δ∈Ioo (3*R/16) (5*R/16) →
      collarStrip u (j i) (δ+r) ⊆ vacuumRegion i)
    (witness : ∃ η : (o).RegionState W,
      IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
        (MainScales.constants_reference_le_data hr hs) η ∧
      ∀ i, ∃ (sub : ι '' vacuumRegion i ⊆ W) (inj : InjOn (o).map (ι '' vacuumRegion i))
        (within : (o).map '' (ι '' vacuumRegion i) ⊆ U),
        ((o).restriction sub).mapState η = (FiniteEmbeddedWitness.toSource (o) inj hU within).mapState σ) :
    ∃ hsup : p.support⊆H.regionSites U hU,
      ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  apply reverse_from_cut_shells u hc H hR hr hs F Kd A haB injA tameA body outA
    B hb bi tb out j k hj hk eq m n pa pb ra rb inc attach S c L guard far coverOld physical p
    disksites central bcsites cdsites hU σ guardU capU guardOld hμ hmicro hσ vacuumRegion
  · intro i δ hd z s within
    exact reaches i δ hd (mem_collarStrip u (j i) z
      ⟨by linarith only [hd.1,within.1,haQ,hR],by linarith only [within.2]⟩)
  · exact witness

open GeometricCollar

/-- The actual separate sector gives a single witness at the radius used
by both readout arms. Each marginal is on the original geometric half-collar. -/
theorem half_collar_pair_witness {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
    (σ : H.RegionState U hU) (buf : (pointOfCollar u hc hR).HasDataBuffer U a)
    (ends : Bool → Set N)
    (state : SeparateSectorNonempty hU σ (pointOfCollar u hc hR) (ha).le
      (show a<R by linarith only [haQ,hR]) hr
      ((MainScales.constants_reference_le_data hr hs).trans (by linarith only [hR])) ends) :
    ∃ η : (o).RegionState W, IsConsistentOn (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r
      (MainScales.constants_reference_le_data hr hs) η ∧
      ∀ i, let Z := occurrence (pointOfCollar u hc hR) a (ends i)
           ∃ (sub : Z⊆W) (inj : InjOn (o).map Z) (within : (o).map '' Z⊆U),
             ((o).restriction sub).mapState η = (FiniteEmbeddedWitness.toSource (o) inj hU within).mapState σ := by
  obtain ⟨inj,within,ρ,⟨η,consistent,restrict⟩,matchVacuum⟩ := state
  let v := visibleRegion_subset_witnessRegion f.boundary a (show 0<2*r by positivity)
  change ((o).restriction v).mapState η=ρ at restrict
  refine ⟨η,consistent_on_buffered_radius (o) hU σ hr (MainScales.constants_reference_le_data hr hs)
    (by linarith only [hR]) buf consistent,?_⟩
  intro i
  let sub := occurrence_visible (pointOfCollar u hc hR) a (ends i)
  refine ⟨sub.trans v,inj i,within i,?_⟩
  rw [←(o).restriction_trans sub v,restrict]
  exact matchVacuum i

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.CommonVacuumWitness.mono,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_from_cut_shells,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_from_collar_strips] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax} in {decl}"
