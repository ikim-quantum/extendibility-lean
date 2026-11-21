import ExtendibilityPaper.SectionNine.ReversePhysicalCollarPair
import ExtendibilityPaper.SectionNine.ReversePhysicalMergingReadouts
import ExtendibilityPaper.SectionNine.ReversePhysicalArmSites
import ExtendibilityPaper.SectionNine.ReversePhysicalArmIntersection
import ExtendibilityPaper.SectionNine.ReversePhysicalBridgeVacuum
import ExtendibilityPaper.SectionNine.ReversePhysicalCutRemark
import ExtendibilityPaper.SectionNine.ReversePhysicalReferenceInclusion

/-! Reverse extendibility from the two actual cut readouts at a common
site-free depth and a single positive witness on the original bridge. -/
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


include hc hR in
/-- Every closed inward strip of depth less than the annulus tame radius
stays on that marked annulus of the original material. -/
private theorem strip_in_marked_annulus
    (F : SmoothDiskEmbedding d) (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d)
    (hi : Injective A.map) (tame : A.IsTame R)
    (out : range F.boundaryMap=range (fun n => A.map (n,1)))
    (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j) (m : C(RoundAnnulus.Source d,M))
    (physical : ∀z, f.map (m z)=A.map z) (rim : ∀n, f.boundary.inclusion (j n)=m (n,1))
    {w : ℝ} (pos : 0≤w) (below : w<R) : collarStrip u j w ⊆ range m := by
  obtain ⟨_,μ,_,⟨v⟩⟩ := tame
  let K := range m
  have hk : IsCompact K := isCompact_range m.continuous
  have ik : InjOn f.map K := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    rw [physical,physical] at e
    exact congrArg m (hi e)
  have image : f.map '' K=range A.map := by
    rw [show K=range m from rfl,←range_comp]
    exact congrArg range (funext physical)
  have face (z : RoundBall.Boundary d) : f.boundary.inclusion (j z)∈K := rim z ▸ mem_range_self _
  have pt (z : RoundBall.Boundary d) : f.boundaryMap (j z)=A.boundaryMap (.inr z) := by
    change f.map (f.boundary.inclusion (j z))=A.map (A.boundary.inclusion (.inr z))
    rw [rim,physical,hb]; rfl
  have normal := normal_eq_on_marked_material u hc hR K hk ik A hb v F out j hj image face pt
  have contains (z : RoundBall.Boundary d) (t : ℝ) (ht : t∈Icc 0 w) :
      f.boundaryMap (j z)-t • ν.map (j z)∈f.map '' K := by
    rw [pt,normal,image]
    let p : RoundAnnulus.Boundary d×EuclideanHalfSpace 1 := (.inr z,inwardHalf t)
    have dep : ImmersedRegion.collarParameter p=t := max_eq_right ht.1
    exact ⟨v.chart p,(v.normal_formula p (by rw [v.source_eq]; exact dep.trans_lt (ht.2.trans_lt below))).trans (by rw [dep])⟩
  rintro _ ⟨⟨n,t⟩,rfl⟩
  exact ray_at_depth_from_original u j K hk ik face pos below contains n t.val t.property

/-- The bridge marginal on the original two annuli suffices.  The cut
parents, their marked caps, channels and passive-site relabelings are derived. -/
theorem reverse_from_marked_bridge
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
    (sep : Disjoint (ι '' range (m false)) (ι '' range (m true)))
    (bridge : ∀ (hA : ∀i,ι '' range (m i)⊆visibleRegion f.boundary a)
      (hi : ∀i,InjOn (o).map (ι '' range (m i))) (hu : ∀i,(o).map '' (ι '' range (m i))⊆U),
      ∃ rhoOld : (o).RegionState (visibleRegion f.boundary a), rhoOld∈SigmaSeparate (o) (BallDataOn.ofFiniteState (R:=Q) hU σ) (visibleRegion_subset_witnessRegion f.boundary a (by positivity : 0<2*r))
        (MainScales.constants_reference_le_data hr hs) (hA false) (hA true)
        (exists_separate_anchor (o) sep ((FiniteEmbeddedWitness.toSource (o) (hi false) hU (hu false)).mapState σ)
          ((FiniteEmbeddedWitness.toSource (o) (hi true) hU (hu true)).mapState σ)).choose) :
    ∃ hsup : p.support⊆H.regionSites U hU,
      ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  apply reverse_from_collar_strips u hc H hR hr hs F Kd A haB injA tameA body outA
    B hb bi tb out j k hj hk eq m n pa pb ra rb inc attach S c L guard far coverOld physical p
    disksites central bcsites cdsites hU σ guardU capU guardOld hμ hmicro hσ (fun i => range (m i))
  · intro i δ hd
    exact strip_in_marked_annulus u hc hR F A haB injA tameA outA (j i) (hj i) (m i) (pa i)
      (ra i) (by linarith only [hd.1,hr,hR]) (by linarith only [hd.2,haQ,hR])
  · have vis (i) : ι '' range (m i) ⊆ visibleRegion f.boundary a :=
      TameCoreReadout.original_image_subset_visible _ _
    have inj (i) : InjOn (o).map (ι '' range (m i)) := by
      rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ _ ⟨_,⟨y,rfl⟩,rfl⟩ he
      have phys (z) : (o).map (ι (m i z))=A.map z :=
        ((pointOfCollar u hc hR).completedMap_original a _).trans (pa i z)
      exact congrArg (fun z => ι (m i z)) (injA ((phys x).symm.trans (he.trans (phys y))))
    have within (i : Bool) : (o).map '' (ι '' range (m i)) ⊆ U :=
      (image_subset_range _ _).trans guardOld.range_subset
    obtain ⟨ρ,state⟩ := bridge vis inj within
    let v := visibleRegion_subset_witnessRegion f.boundary a (show 0<2*r by positivity)
    obtain ⟨η,consistent,_,vacuum⟩ := exists_common_bridge_witness (o) hU σ
      (MainScales.constants_reference_le_data hr hs) v (fun i => ι '' range (m i)) vis inj within sep ρ state
    exact ⟨η,consistent,fun i => ⟨(vis i).trans v,inj i,within i,vacuum i⟩⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_from_marked_bridge do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
