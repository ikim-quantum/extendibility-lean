import ExtendibilityPaper.SectionNine.ReversePhysicalSheetLabels
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow
import ExtendibilityPaper.SectionSeven.ArbitraryBall
import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient

/-! The ordinary ball marginal of a glued host is the physical reference.
A lift of the ball witness supplies both fiber memberships, and Section 7
uniqueness identifies the density on the literal host occurrences. -/
noncomputable section
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace MicroRecipe TameStateFamily
open ReversePhysical ImmersedConstraints FiniteEmbeddedWitness FiniteSystem
universe u
section Source
variable {E X T : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace T] [CompactSpace T]
  {s : Source H X} {t : Source H T} {V W : Set X} (j : SheetLift s t W) (inj : InjOn s.map W)

private theorem sheet_membership {A B : Set T} (hAB : A⊆B) (vW : V⊆W)
    (hy : range j.lift⊆B) (hx : range (j.restrict vW).lift⊆A) {U : Set E} {R r : ℝ}
    (data : BallDataOn H U R) (hr : r≤R) {ρ : t.RegionState A}
    (hρ : ρ∈informationConvexOn t data A B hAB r hr) :
    ((j.restrict vW).channel (inj.mono vW) hx).mapState ρ ∈ informationConvexOn s data V W vW r hr := by
  obtain ⟨η,hη,rfl⟩ := hρ
  exact ⟨(j.channel inj hy).mapState η,j.consistent inj hy data hr η hη,
    QState.ext (j.restriction_channel inj vW hAB hy hx η.val)⟩

set_option backward.isDefEq.respectTransparency true in
private theorem literal_sheet {A : Set T} (hx : range j.lift⊆A) {D : Set E}
    (hD : Bornology.IsBounded D) (sub : s.map '' W⊆D) (ρ : t.RegionState A) (σ : H.RegionState D hD)
    (same : (j.channel inj hx).mapState ρ=(toSource s inj hD sub).mapState σ) :
    (t.restriction hx).mapState ρ=(toSource t (j.injOn_image inj) hD (j.image_eq.symm.subset.trans sub)).mapState σ := by
  let ht := j.injOn_image inj
  let incl := j.image_eq.symm.subset.trans sub
  let hb := hD.subset incl
  have cancel : Injective ((H.restriction (hb.subset j.image_subset) hb j.image_subset).toLinearMap) := by
    have plain {A B : Set E} (hB : Bornology.IsBounded B) (hAB : A⊆B) (eq : A=B) :
        Injective ((H.restriction (hB.subset hAB) hB hAB).toLinearMap) := by
      subst B
      exact fun x y h => (restriction_self (H:=H.siteBasis) x).symm.trans (h.trans (restriction_self y))
    exact plain hb j.image_subset j.image_eq
  let q := (toSource s inj hb j.image_subset).comp (toPhysical t ht hb)
  have inverse : Injective q.toLinearMap := by
    intro x y eq
    apply reindex_injective (basisEquiv t ht hb)
    apply cancel
    exact reindex_injective (basisEquiv s inj (hb.subset j.image_subset)).symm eq
  have href := j.channel_toSource inj Subset.rfl ht hD incl σ.val
  apply QState.ext
  have hq : q.toLinearMap ((t.restriction hx).toLinearMap ρ.val)=
      q.toLinearMap ((t.restriction Subset.rfl).toLinearMap ((toSource t ht hD incl).toLinearMap σ.val)) :=
    (congrArg QState.val same).trans href.symm
  exact (inverse hq).trans (restriction_self _)
end Source

variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] {b : SmoothBoundary d M N}
  {R r micro : ℝ} {H : AmbientSpinSystem.{0,u} (Ambient d)} (p : Point b R)
  (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*R)
local notation "width" => (8*r)
local notation "fit" => MainScales.constants_working_width_lt hr hs
local notation "capR" => MainScales.constants_reference_le_data hr hs
local notation "s" => workingSource H p width (show 0≤8*r by linarith only [hr]) fit
local notation "V" => visibleRegion b width
local notation "W" => witnessRegion b width (2*r)
local notation "vW" => visibleRegion_subset_witnessRegion b width (by positivity : 0<2*r)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
private theorem roundify_sheet (F : SmoothDiskEmbedding d) (body : range p.f.map=F.image)
    (inj : Injective p.f.map) :
    ∃ g : unitInterval → ImmersedRegion d M N, g 0=p.f ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2) ∧
      Injective (g 1).map ∧ range (g 1).map=closedBall 0 1 := by
  obtain ⟨_,_,_,L,smooth,_,zero,_,round,_⟩ := ((FilledDiskExterior.roundifiable F).change_center 0).exists_prescribed_radius zero_lt_one
  let g (t : unitInterval) := p.f.postcompose (L t.val)
  refine ⟨g,?_,?_,(L 1).injective.comp inj,?_⟩
  · have ext (f k : ImmersedRegion d M N) (h : f.boundary=k.boundary)
        (maps : ∀ x, f.map x=k.map x) : f=k := by
      have eq : f.map=k.map := ContMDiffMap.ext maps
      cases f; cases k; cases h; cases eq; rfl
    exact ext _ _ rfl (fun x => zero (p.f.map x))
  · exact smooth.contMDiff.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space
      (p.f.map.contMDiff.comp contMDiff_snd))
  · change range (p.f.postcompose (L 1)).map=_
    rw [ImmersedRegion.postcompose_range,body,round]

/-- The restriction of a consistent glued state to the marked ball equals
the actual finite marginal of the global reference on that sheet. -/
theorem glued_ball_sheet_of_marked {T : Type*} [TopologicalSpace T] [CompactSpace T] (t : Source H T)
    {A B : Set T} (hAB : A⊆B) (j : SheetLift s t W) (inj : InjOn (s).map W)
    (hy : range j.lift⊆B) (hx : range (j.restrict vW).lift⊆A)
    (F : SmoothDiskEmbedding d) (body : range p.f.map=F.image)
    (σ : GlobalState H.siteBasis) (hm : 0 < micro) (small : micro≤(MainScales.constants d).microscopic*r)
    (admitData : Admission.IsReferenceExtendible (BallDataOn.ofGlobalState (U:=univ) (R:=R) σ)
      (standardScheduledConfigurations d micro r))
    {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (buffer : ∀ x∈W, ball ((s).map x) R⊆U)
    (γ : t.RegionState A) (consistent : γ ∈ informationConvexOn t
      (BallDataOn.ofFiniteState hU (σ.state (H.regionSites U hU))) A B hAB r capR) :
    let sub : (s).map '' W ⊆ U := fun _ ⟨x,hx,he⟩ => he ▸ buffer x hx (mem_ball_self p.positive)
    (t.restriction hx).mapState γ =
      (toSource t ((j.restrict vW).injOn_image (inj.mono vW)) hU
        ((j.restrict vW).image_eq.symm.subset.trans ((image_mono vW).trans sub))).mapState
          (σ.state (H.regionSites U hU)) := by
  intro sub
  let σU := σ.state (H.regionSites U hU)
  let ρ := ((j.restrict vW).channel (inj.mono vW) hx).mapState γ
  let τ := (toSource (s) (inj.mono vW) hU ((image_mono vW).trans sub)).mapState σU
  let data := BallDataOn.ofGlobalState (U:=univ) (R:=R) σ
  have eq := GeometricCollar.informationConvexOn_window_eq_global (s) σ hU vW buffer hr capR
  have hwidth : 0 ≤ 8*r := by linarith only [hr]
  have hwitness : 2*r < 8*r := by linarith only [hr]
  have hρ : ρ ∈ rawStateSet data width hwidth fit hr capR hwitness p := by
    change ρ ∈ informationConvexOn (s) (BallDataOn.ofGlobalState σ) V W vW r capR
    rw [← eq]
    exact sheet_membership j inj hAB vW hy hx _ capR consistent
  have hτ : τ ∈ rawStateSet data width hwidth fit hr capR hwitness p := by
    change τ ∈ informationConvexOn (s) (BallDataOn.ofGlobalState σ) V W vW r capR
    rw [← eq]
    exact toSource_mem_informationConvexOn (s) inj hU sub σU vW capR
  have rawInj : Injective p.f.map := by
    intro x y mapEq
    apply original_injective b width
    apply inj (vW (mem_range_self x)) (vW (mem_range_self y))
    change p.completedMap width (original b width x)=p.completedMap width (original b width y)
    rwa [p.completedMap_original,p.completedMap_original]
  obtain ⟨g,start,smooth,finish,round⟩ := roundify_sheet p F body rawInj
  have ⟨_,_,onlyState⟩ := SectionSeven.ArbitraryBall.existsUnique data hr hm small hs admitData p g start smooth finish 0 1 zero_lt_one round
  have member (ξ : (s).RegionState V) (hξ : ξ ∈ rawStateSet data width hwidth fit hr capR hwitness p) :
      (toOriginal width hwidth fit p).mapState ξ ∈ TameNearbyBidirectional.states data hr fit capR p := by
    change (fromOriginal (H:=H) width hwidth fit p).mapState ((toOriginal (H:=H) width hwidth fit p).mapState ξ) ∈ rawStateSet data width hwidth fit hr capR hwitness p
    rwa [fromOriginal_toOriginal]
  have h := (onlyState _ (member ρ hρ)).trans (onlyState _ (member τ hτ)).symm
  have native := congrArg (fromOriginal (H:=H) width hwidth fit p).mapState h
  rw [fromOriginal_toOriginal,fromOriginal_toOriginal] at native
  exact literal_sheet (j.restrict vW) (inj.mono vW) hx hU ((image_mono vW).trans sub) γ σU native

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.glued_ball_sheet_of_marked
