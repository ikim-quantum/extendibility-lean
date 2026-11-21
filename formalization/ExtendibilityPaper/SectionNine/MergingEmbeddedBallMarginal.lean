import ExtendibilityPaper.Geometry.SmoothDiskNormalCollar
import ExtendibilityPaper.SectionNine.MergingPhysicalBallSheet
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportEmbedded

/-! Reading the merging ball on a single physical branch. A host chart
covering the disk and its open two-microscopic-radius neighborhood
determines the actual lift and every retained submarginal. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe
open ReversePhysical ImmersedConstraints FiniteEmbeddedWitness
universe u
variable {d : ℕ} [NeZero d] {R r micro : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)}

private theorem witness_near_source {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
    [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] {b : SmoothBoundary d M N}
    (p : Point b R) (a : ℝ) {w : ℝ} (hw : 0<w) :
    p.completedMap a '' witnessRegion b a w ⊆ thickening w (range p.f.map) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨v,rfl⟩ := cover_surjective b a x
  cases v with
  | inl y =>
    rw [mem_thickening_iff]
    exact ⟨_,mem_range_self y,by change dist (p.completedMap a (original b a y)) (p.f.map y)<w; rw [Point.completedMap_original,dist_self]; exact hw⟩
  | inr z =>
    apply mem_thickening_iff.mpr
    refine ⟨_,⟨p.f.boundary.inclusion z.1,rfl⟩,?_⟩
    change -w<z.2.val at hx
    change dist (p.completedMap a (WorkingCollar.outer b a z)) (p.f.boundaryMap z.1)<w
    rw [Point.completedMap_outer]
    have base : p.f.map (b.inclusion z.1)=p.f.boundaryMap z.1 :=
      congrArg p.f.map (DFunLike.congr_fun (congrArg SmoothBoundary.inclusion p.boundary_eq) z.1).symm
    rw [base]
    change dist (p.f.boundaryMap z.1-z.2.val • p.normal.map z.1) (p.f.boundaryMap z.1)<w
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,p.normal.norm_one,mul_one,Real.norm_eq_abs,
      abs_of_nonpos z.2.property.2]
    linarith

/-- Every retained subset of the physical disk has the global reference
density. The comparison ball, its positive witness and the lift into the
glued host are constructed from the physical sheet. -/
theorem embedded_ball_marginal {T : Type*} [TopologicalSpace T] [CompactSpace T] (t : Source H T)
    {A B K : Set T} (hAB : A⊆B) (emb : IsEmbedding (fun z : K => t.map z.val))
    (F : SmoothDiskEmbedding d) (tame : F.IsTameBoundary R)
    (outer : thickening (2*r) F.image ⊆ t.map '' (K∩B)) (inner : F.image ⊆ t.map '' (K∩A))
    (σ : GlobalState H.siteBasis) (hr : 0<r) (hm : 0 < micro)
    (small : micro≤(MainScales.constants d).microscopic*r) (hs : r≤(MainScales.constants d).macroscopic*R)
    (admitData : Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
    (buffer : ∀ x∈thickening (2*r) F.image, ball x R⊆U)
    (γ : t.RegionState A) (consistent : γ∈informationConvexOn t
      (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) A B hAB r (MainScales.constants_reference_le_data hr hs))
    {J : Set T} (part : J⊆K) (visible : J⊆A) (inDisk : t.map '' J⊆F.image) :
    ∃ (inj : InjOn t.map J) (sub : t.map '' J⊆U),
      (t.restriction visible).mapState γ=(toSource t inj hU sub).mapState (σ.state (H.regionSites U hU)) := by
  obtain ⟨pos,n,curv,tube⟩ := tame
  let p := F.pointOfNormalTube n pos curv tube
  let a := 8*r
  have ha : 0≤a := by dsimp [a]; positivity
  have fit := MainScales.constants_working_width_lt hr hs
  let s := workingSource H p a ha fit
  let V := visibleRegion (RoundBall.boundary d) a
  let W := witnessRegion (RoundBall.boundary d) a (2*r)
  have vW : V⊆W := visibleRegion_subset_witnessRegion _ _ (by positivity)
  have inj : InjOn s.map W :=
    (MovingAnnuli.embedded_completion_of_normalTube p F.injective (F.outwardNormal_normalTube_injOn n pos tube) ha fit).injective.injOn
  have whole : s.map '' V=F.image := by
    change p.completedMap a '' range (original (RoundBall.boundary d) a)=F.image
    rw [←range_comp]
    exact congrArg range (funext (p.completedMap_original a))
  have near : s.map '' W⊆thickening (2*r) F.image := witness_near_source p a (by positivity)
  have ins {C : Set T} : K∩C ⊆ K∩(K∩C) := fun _ h => ⟨h.1,h⟩
  obtain ⟨j,hW,hV⟩ := SheetLift.exists_of_embedded_piece (s:=s) (t:=t) K emb vW
    ((near.trans outer).trans (image_mono ins)) (by rw [whole]; exact inner.trans (image_mono ins))
  have hA : range (j.restrict vW).lift⊆A := hV.trans inter_subset_right
  have hB : range j.lift⊆B := hW.trans inter_subset_right
  have buf (z) (hz : z∈W) := buffer (s.map z) (near (mem_image_of_mem _ hz))
  have Hγ := glued_ball_sheet_of_marked p hr hs t hAB j inj hB hA F rfl σ hm small admitData hU buf γ consistent
  have inLift : J⊆range (j.restrict vW).lift := by
    intro y hy
    have mem := inDisk (mem_image_of_mem _ hy)
    rw [←whole] at mem
    obtain ⟨x,hx,he⟩ := mem
    let k := j.restrict vW
    have hit : k.lift ⟨x,hx⟩∈K := (hV (mem_range_self _)).1
    have eq : (⟨k.lift ⟨x,hx⟩,hit⟩ : K)=⟨y,part hy⟩ := emb.injective ((k.physical _).trans he)
    exact ⟨⟨x,hx⟩,congrArg Subtype.val eq⟩
  have ref (j₀ : InjOn t.map (range (j.restrict vW).lift)) (su : t.map '' range (j.restrict vW).lift⊆U)
      (matchState : (t.restriction hA).mapState γ=(toSource t j₀ hU su).mapState (σ.state (H.regionSites U hU))) :
      (t.restriction visible).mapState γ=(toSource t (j₀.mono inLift) hU ((image_mono inLift).trans su)).mapState (σ.state (H.regionSites U hU)) := by
    calc
      _ = (t.restriction inLift).mapState ((t.restriction hA).mapState γ) :=
        QState.ext (FiniteSystem.restriction_comp (H:=t.localBasis) _ _ γ.val).symm
      _ = _ := by rw [matchState]; exact restriction_toSource t j₀ hU su inLift _
  exact ⟨_,_,ref _ _ Hγ⟩
end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.embedded_ball_marginal
