import ExtendibilityPaper.SectionNine.BridgeBuriedVacuumTransport
import ExtendibilityPaper.SectionNine.BridgeInwardSectorTransfer
import ExtendibilityPaper.SectionNine.ReverseCollarPropositionArm

/-! The vacuum on the buried bands of an arbitrary unmarked bridge whose
outer fillings are tame as regions at the original radius `R`, in the
manuscript's inward-collar sense. No exterior tube of any radius and no
separation of the two fillings is assumed. The bands are the material at
inward depths `[R/32,7R/16]` below the two outer faces, which contain every
gluing slab of Proposition 9.12. The numerical hierarchy is the original
one at `R/8`. The result is a single consistent witness on the working
completion whose marginals on both bands are those of the reference. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Set Function Metric Filter Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.SectionNine.GeometricCollar
universe u
open ExtendibilityPaper.Geometry BridgeFrame BridgeSpine TameParameterSpace WorkingCollar
open TameStateFamily MicroRecipe MovingAnnuli ImmersedConstraints FiniteEmbeddedWitness

section Charted
variable {d : ℕ} [NeZero d] {M N M' N' : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R r micro lo hi : ℝ}

/-- A state in the separate sector of a charted bridge with two-sided tame
fillings gives a state in the buried sector of any charted bridge whose
fillings are tame as regions. The window contains both data buffers. -/
theorem buried_charted_transfer_buffered (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    (low : 8*r<lo) (width : lo+R/4≤hi) (room : 2*hi≤7*R/8+lo) (half : hi<R/2)
    {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R) (MainScales.constants d).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    ∃ (W : Set (Ambient d)) (hW : Bornology.IsBounded W),
      p.HasDataBuffer W (8*r) ∧ q.HasDataBuffer W (8*r) ∧
      let finiteRef := σ.state (H.regionSites W hW)
      (SeparateSectorNonempty hW finiteRef p ha hw hr ref (fun i => range (a.label i)) →
        VacuumNonempty hW finiteRef q ha hw hr ref
          (fun i => buriedOccurrence q (8*r) (range (c.label i)) lo hi)
          (fun i => buriedOccurrence_visible q (8*r) (range (c.label i)) lo hi)) := by
  intro sr hw ref ha
  have hR := p.positive
  obtain ⟨e,he,ge⟩ := exists_exterior_radius G
  have pos : 0 < min e R := lt_min he hR
  have ftame (i) : (F i).toImmersedRegion.IsTame R := by
    obtain ⟨fp,norm,curv,inj⟩ := ft i
    exact (F i).isTame_of_normalTube norm fp curv inj
  obtain ⟨m,ranges,sm,reg⟩ := a.regular
  obtain ⟨E,marks,L,start,finish,sL,std⟩ := charted_inward_bridge_deformation hd j k p q ij ik u v hu hv sep hs hl
    model model' F G ftame gt (fun i => (ft i).mono pos (min_le_right e R))
    (fun i => (ge i).mono pos (min_le_left e R)) (min_le_right e R) m c (le_refl 0)
    (fun x _ y _ => dist_nonneg) (fun x _ y _ => dist_nonneg)
  let P (t : unitInterval) := L t.val
  have sP : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (P z.1).f.map z.2) :=
    sL.comp ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd)
  have p₀ : P 0=p := start
  have q₁ : P 1=E.point q := finish
  let path : C(unitInterval,Point b R) := ⟨P,Point.continuous_of_jointly_smooth_immersion P sP⟩
  obtain ⟨W,hW,buf,adm⟩ := finite_reference_window path (a:=8*r) (by positivity)
    H σ (standardScheduledConfigurations d micro r) admit
  choose D face clear using fun t : unitInterval => std t.val
  let disk (i : Bool) (t : unitInterval) := D t i
  have tame (i : Bool) (t : unitInterval) := (face t i).1
  choose ν curv col using fun i t => (tame i t).2
  have trans := buried_outer_transport P sP m.label sm reg m.open_range (m.disjoint sep hl) disk ν
    (fun i t => (col i t).some) (fun i t => (face t i).2.2.1) (fun i t => (face t i).2.2.2.1)
    (fun i t => (face t i).2.2.2.2) hr hm hsmall sq low width room half buf H hW _ adm
  obtain ⟨ei,wi,move⟩ := trans
  let finiteRef := σ.state (H.regionSites W hW)
  let n (i : Bool) := range (m.label i)
  have hhi : hi<R := by linarith
  refine ⟨W,hW,p₀ ▸ buf 0,hasDataBuffer_of_reparametrized E q (q₁ ▸ buf 1),?_⟩
  intro finiteRef' seed
  have seed' : SeparateSectorNonempty hW finiteRef p ha hw hr ref n := by
    have eq : n=(fun i => range (a.label i)) := funext ranges
    rw [eq]
    exact seed
  rw [←p₀] at seed'
  obtain ⟨_,_,ρ,hρ⟩ := separateNonempty_vacuum hW finiteRef (P 0) ha hw hr ref n
    (fun i => buriedOccurrence (P 0) (8*r) (n i) lo hi)
    (fun i => buriedOccurrence_subset_occurrence (P 0) (8*r) (n i) half) seed'
  have placed : VacuumNonempty hW finiteRef (P 1) ha hw hr ref
      (fun i => buriedOccurrence (P 1) (8*r) (n i) lo hi)
      (fun i => buriedOccurrence_visible (P 1) (8*r) (n i) lo hi) := ⟨ei 1,wi 1,_,move hρ⟩
  rw [q₁] at placed
  exact relabel_buried_nonempty E q hW finiteRef ha hw hr ref n (fun i => range (c.label i)) marks hhi placed

/-- The same transfer against the global reference, with no window. -/
theorem buried_charted_global_transfer (hd : 2≤d) (j : ImmersedRegion d M N) (k : ImmersedRegion d M' N')
    (p : Point b R) (q : Point b' R) (ij : Injective j.map) (ik : Injective k.map)
    (u v : Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {s : ℝ} (hs : 0<s) (hl : s<1/2) (model : range j.map=roundSource u v s)
    (model' : range k.map=roundSource u v s)
    (F G : Bool → SmoothDiskEmbedding d)
    (ft : ∀ i, (F i).IsTameBoundary R) (gt : ∀ i, (G i).toImmersedRegion.IsTame R)
    (a : OuterFaceLabels j p u v s F) (c : OuterFaceLabels k q u v s G)
    (hr : 0<r) (hm : 0 < micro) (hsmall : micro≤(MainScales.constants d).microscopic*r)
    (sq : r≤(MainScales.constants d).macroscopic*(R/8))
    (low : 8*r<lo) (width : lo+R/4≤hi) (room : 2*hi≤7*R/8+lo) (half : hi<R/2)
    {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
    (admit : ∀ Q∈standardScheduledConfigurations d micro r, ∀ hb : Bornology.IsBounded Q.support,
      (Q.ambientConfiguration H hb).GlobalReferenceExtendible H.siteBasis σ) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith [p.positive] : R/8≤R) (MainScales.constants d).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    GlobalSeparateSectorNonempty σ p ha hw hr ref (fun i => range (a.label i)) →
      GlobalVacuumNonempty σ q ha hw hr ref
        (fun i => buriedOccurrence q (8*r) (range (c.label i)) lo hi)
        (fun i => buriedOccurrence_visible q (8*r) (range (c.label i)) lo hi) := by
  intro sr hw ref ha seed
  obtain ⟨W,hW,bp,bq,move⟩ := buried_charted_transfer_buffered hd j k p q ij ik u v hu hv sep
    hs hl model model' F G ft gt a c hr hm hsmall sq low width room half σ admit
  exact (vacuumNonempty_window_iff_global σ q ha hw hr ref _ _ hW bq).mp
    (move ((separateSectorNonempty_window_iff_global σ p ha hw hr ref _ hW bp).mpr seed))

end Charted

section Witness
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
  (σ : H.RegionState U hU) (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R)
  (hr : 0<r) (hrR : r≤R)
local notation "host" => workingSource H p a ha haR
local notation "W" => witnessRegion b a (2*r)

/-- A state of a vacuum sector in a buffered window, as one consistent
witness on the working completion at any smaller data radius. -/
theorem vacuum_pair_witness (buf : p.HasDataBuffer U a)
    (K : Bool → Set (Completion b a)) (vis : ∀ i, K i⊆visibleRegion b a)
    (state : VacuumNonempty hU σ p ha haR hr hrR K vis) {Q : ℝ} (hrQ : r≤Q) (hQR : Q≤R) :
    ∃ η : (host).RegionState W, IsConsistentOn (host) (BallDataOn.ofFiniteState (R:=Q) hU σ) W r hrQ η ∧
      ∀ i, ∃ (sub : K i⊆W) (inj : InjOn (host).map (K i)) (within : (host).map '' K i⊆U),
        ((host).restriction sub).mapState η = (toSource (host) inj hU within).mapState σ := by
  obtain ⟨inj,within,ρ,⟨η,consistent,restrict⟩,matchVacuum⟩ := state
  let v := visibleRegion_subset_witnessRegion b a (show 0<2*r by positivity)
  change ((host).restriction v).mapState η=ρ at restrict
  refine ⟨η,ReversePhysical.consistent_on_buffered_radius (host) hU σ hr hrQ hQR buf consistent,?_⟩
  intro i
  refine ⟨(vis i).trans v,inj i,within i,?_⟩
  rw [←(host).restriction_trans (vis i) v,restrict]
  exact matchVacuum i

end Witness
end ExtendibilityPaper.SectionNine.GeometricCollar

namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar Hairpin HairpinJoin HairpinSeedGeometry.Shoulder
open Geometry.MicroRecipe ImmersedConstraints BridgeSpine HairpinPhysicalScale BridgeSpine.CapHandle
universe u

section Model
variable {d : ℕ}
local notation "V" => Hairpin.Ambient d
variable {Y B : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (d+2)) Y]
  [TopologicalSpace B] [ChartedSpace (Geometry.Ambient ((d+2)-1)) B]
  [IsManifold (𝓡∂ (d+2)) ∞ Y] [IsManifold (𝓡 ((d+2)-1)) ∞ B] [CompactSpace Y] [T2Space Y]
  {b : SmoothBoundary (d+2) Y B} {Q : ℝ} (q : Point b Q)
  (u v : Hairpin.Ambient d) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r) (small : r<1/2)
local notation "hg" => holeFunction_smooth u v r
private theorem buried_outer_three : (0:ℝ)<3 := by norm_num
local notation "hL" => buried_outer_three
local notation "hhole" => holeFunction_hole hu hv sep small hr
local notation "hreg" => holeFunction_regular sep small hr
local notation "X" => SmoothHoledBall.Source (holeFunction u v r) 0 (0:V) 3
local notation "j" => SmoothHoledBall.immersedRegion hg hL hhole hreg

include hu hv sep hr small in
/-- The buried sector of an independently charted bridge with one-sided
tame fillings, in physical units. The seed is the separate sector of the
fixed smooth model scaled to the radius of the target. -/
theorem buried_charted_bridge_nonempty (k : ImmersedRegion (d+2) Y B) (ik : Injective k.map)
    (model : range k.map=roundSource u v r) (G : Bool → SmoothDiskEmbedding (d+2))
    (gt : ∀ i, (G i).toImmersedRegion.IsTame Q) (c : OuterFaceLabels k q u v r G)
    {data micro lo hi : ℝ} (hd : 0<data) (hm : 0 < micro)
    (sq : data≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (low : 8*data<lo) (width : lo+Q/4≤hi) (room : 2*hi≤7*Q/8+lo) (half : hi<Q/2)
    (H : AmbientSpinSystem.{0,u} V) (g : GlobalState H.siteBasis) (ext : MicroExtendible H g micro data)
    (hsmall : micro≤(MainScales.constants (d+2)).microscopic*data)
    (hstep : micro≤data*(1/(294912*((2*depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [q.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hd sr
    let ref := MainScales.constants_reference_le_data hd sr
    let ha : 0≤8*data := by positivity
    GlobalVacuumNonempty (H:=H) g q ha hw hd ref
      (fun i => buriedOccurrence q (8*data) (range (c.label i)) lo hi)
      (fun i => buriedOccurrence_visible q (8*data) (range (c.label i)) lo hi) := by
  intro sr hw ref ha
  let := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  let := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  have := SmoothHoledBall.source_isManifold hg hL hhole hreg
  have := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  have : CompactSpace X := isCompact_iff_compactSpace.mp (SmoothHoledBall.isCompact_source hg hL hhole)
  obtain ⟨S,R,P,faces,inward,_⟩ := exists_fixed_smooth_joint_sector.{u} u v hu hv sep hr small
  obtain ⟨α,hα,tame⟩ := S.common_outer_radius
  let s := max (Q/R) (Q/α)
  have hs : 0<s := lt_max_of_lt_left (div_pos q.positive P.positive)
  have fit : Q ≤ s*R := (div_le_iff₀ P.positive).mp (le_max_left _ _)
  have fitF : Q ≤ s*α := (div_le_iff₀ hα).mp (le_max_right _ _)
  let L := LinearIsometryEquiv.refl ℝ V
  let p := (Point.similarity 0 s hs L P).restrictScale q.positive fit
  let F i := (S.outerDisk i).similarity 0 s hs L
  have ft (i) : (F i).IsTameBoundary Q :=
    (SmoothDiskEmbedding.IsTameBoundary.similarity (S.outerDisk i) 0 s hs L (tame i)).mono q.positive fitF
  obtain ⟨a,_⟩ := scaled_model_face_labels S u v hu hv sep hr small s hs q.positive fit P faces inward
  obtain ⟨ij,chart⟩ := roundChart_spec hu hv sep small hr
  have seed := (charted_bridge_physical_nonempty p u v hu hv sep hr small j ij chart F ft a (le_refl 0)
    (fun x _ y _ => dist_nonneg) hd hm sq H g ext hsmall hstep D dim).1
  exact buried_charted_global_transfer (by omega : 2≤d+2) j k p q ij ik u v hu hv sep
    hr small chart model F G ft gt a c hd hm hsmall sq low width room half g ext seed

end Model
end ExtendibilityPaper.SectionNine.GeometricCollar

namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry Geometry.MicroRecipe TameParameterSpace BridgeFrame GeometricCollar ImmersedConstraints
open WorkingCollar TameStateFamily FiniteEmbeddedWitness
universe u
variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (d+2)) M]
  [IsManifold (𝓡∂ (d+2)) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace N]
  [ChartedSpace (Geometry.Ambient ((d+2)-1)) N] [IsManifold (𝓡 ((d+2)-1)) ∞ N]
  {b : SmoothBoundary (d+2) M N} {Q : ℝ}

/-- The buried sector of an unmarked smooth source at general depths. The
outer fillings are tame as regions at the radius of the bridge. -/
theorem buried_unmarked_bridge_nonempty (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q)
    {r micro lo hi : ℝ} (hr : 0<r) (hm : 0 < micro)
    (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (low : 8*r<lo) (width : lo+Q/4≤hi) (room : 2*hi≤7*Q/8+lo) (half : hi<Q/2)
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D) :
    let sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
      (MainScales.constants (d+2)).macroscopic_pos.le)
    let hw := MainScales.constants_working_width_lt hr sr
    let ref := MainScales.constants_reference_le_data hr sr
    let ha : 0≤8*r := by positivity
    let marks := fun i => b.inclusion ⁻¹' (a i).outerSource
    GlobalVacuumNonempty (H:=H) σ p ha hw hr ref
      (fun i => buriedOccurrence p (8*r) (marks i) lo hi)
      (fun i => buriedOccurrence_visible p (8*r) (marks i) lo hi) := by
  intro sr hw ref ha marks
  let v := RoundBall.e0 (d+2)
  have unit : ‖v‖=1 := RoundBall.norm_e0 _
  have neg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,ik,image,L,eq⟩ := chart_from_unmarked_source (by omega) p P a apart near v (-v) unit.le neg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have h := buried_charted_bridge_nonempty p v (-v) unit.le neg sep (by norm_num : (0:ℝ)<1/4)
    (by norm_num) k ik image _ tame L hr hm sq low width room half H σ ext small step D dim
  have labels : (fun i => range (L.label i))=marks := funext eq
  have key : ∀ S : Bool → Set N, S=marks →
      GlobalVacuumNonempty (H:=H) σ p ha hw hr ref (fun i => buriedOccurrence p (8*r) (S i) lo hi)
        (fun i => buriedOccurrence_visible p (8*r) (S i) lo hi) →
      GlobalVacuumNonempty (H:=H) σ p ha hw hr ref (fun i => buriedOccurrence p (8*r) (marks i) lo hi)
        (fun i => buriedOccurrence_visible p (8*r) (marks i) lo hi) := by
    rintro S rfl state
    exact state
  exact key _ labels h

/-- The buried bands at depths `[Q/32,7Q/16]` satisfy the numerical
conditions for every data radius admitted at `Q/8`. -/
theorem buried_depths {n : ℕ} {Q r : ℝ} (hr : 0<r)
    (sq : r≤(MainScales.constants n).macroscopic*(Q/8)) :
    8*r<Q/32 ∧ Q/32+Q/4≤7*Q/16 ∧ 2*(7*Q/16)≤7*Q/8+Q/32 ∧ 7*Q/16<Q/2 := by
  have big := MainScales.reconstruction_bound hr (MainScales.constants_transport_bound hr sq)
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- **The buried witness.** For every bounded window containing the data
buffer of the bridge there is one consistent witness on the working
completion whose marginals on the two buried bands, at depths
`[Q/32,7Q/16]` below the labeled outer faces, are those of the reference.
The data radius of the consistency tests is `Q/8`. -/
theorem buried_unmarked_pair_witness (p : Point b Q) (P : PuncturedPresentation (d+2) M N)
    (a : Bool → MarkedAnnularEnd p.f) (apart : Disjoint (a false).source (a true).source)
    (near : ∀ i n, (a i).mark (n,1)∈interior (a i).source)
    (tame : ∀ i, (a i).outer.toImmersedRegion.IsTame Q)
    {r micro : ℝ} (hr : 0<r) (hm : 0 < micro)
    (sq : r≤(MainScales.constants (d+2)).macroscopic*(Q/8))
    (H : AmbientSpinSystem.{0,u} (Geometry.Ambient (d+2))) (σ : GlobalState H.siteBasis)
    (ext : MicroExtendible H σ micro r) (small : micro≤(MainScales.constants (d+2)).microscopic*r)
    (step : micro≤r*(1/(294912*((2*Hairpin.depth d : ℕ):ℝ)^2)))
    (D : ℕ) (dim : ∀ x,Fintype.card (H.RegionBasis (ball x 1) isBounded_ball)≤D)
    {U : Set (Geometry.Ambient (d+2))} (hU : Bornology.IsBounded U) (buf : p.HasDataBuffer U (8*r)) :
    let hw : 8*r<Q := by linarith only [MainScales.constants_working_width_lt hr sq,p.positive]
    let host := workingSource H p (8*r) (by positivity) hw
    let W := witnessRegion b (8*r) (2*r)
    let band := fun i => original b (8*r) '' buriedBand p (b.inclusion ⁻¹' (a i).outerSource) (Q/32) (7*Q/16)
    ∃ η : host.RegionState W,
      IsConsistentOn host (BallDataOn.ofFiniteState (R:=Q/8) hU (σ.state (H.regionSites U hU))) W r
        (MainScales.constants_reference_le_data hr sq) η ∧
      ∀ i, ∃ (sub : band i⊆W) (inj : InjOn host.map (band i)) (within : host.map '' band i⊆U),
        (host.restriction sub).mapState η =
          (toSource host inj hU within).mapState (σ.state (H.regionSites U hU)) := by
  intro hw host W band
  obtain ⟨low,width,room,half⟩ := buried_depths hr sq
  have state := buried_unmarked_bridge_nonempty p P a apart near tame hr hm sq low width room half
    H σ ext small step D dim
  have sr := sq.trans (mul_le_mul_of_nonneg_left (by linarith only [p.positive] : Q/8≤Q)
    (MainScales.constants (d+2)).macroscopic_pos.le)
  have window := (vacuumNonempty_window_iff_global σ p (by positivity : 0≤8*r) hw hr
    (MainScales.constants_reference_le_data hr sr) _ _ hU buf).mpr state
  exact vacuum_pair_witness hU (σ.state (H.regionSites U hU)) p (by positivity : 0≤8*r) hw hr
    (MainScales.constants_reference_le_data hr sr) buf _ _ window
    (MainScales.constants_reference_le_data hr sq) (by linarith only [p.positive])

end ExtendibilityPaper.SectionNine.BridgeSpine

namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace SectionEight GeometricCollar

section Slab
variable {d : ℕ} [NeZero d] {M N A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R : ℝ}
  (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (hR : 0<R)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
/-- A closed slab of the given collar at depths `[s,t]` lies in the buried
band whenever `lo≤s` and `t≤hi<R`. The band is in the coordinates of the
working point and the slab in those of the original collar. -/
theorem collarSlab_subset_buriedBand (j : A → N) {lo hi s t : ℝ} (hs : 0 ≤ s) (low : lo ≤ s) (high : t ≤ hi)
    (hhi : hi<R) :
    range (fun z : A × Icc s t => u.chart (j z.1,inwardHalf z.2.val))⊆
      buriedBand (pointOfCollar u hc hR) (range j) lo hi := by
  rintro _ ⟨z,rfl⟩
  have pos : 0≤z.2.val := hs.trans z.2.property.1
  have top : z.2.val≤hi := z.2.property.2.trans high
  change u.chart (j z.1,inwardHalf z.2.val)∈_
  rw [←pointOfCollar_chart_agrees u hc hR (j z.1) pos (top.trans_lt hhi)]
  exact mem_buriedBand (mem_range_self z.1) pos (low.trans z.2.property.1) top

end Slab
end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.buried_charted_transfer_buffered,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buried_charted_global_transfer,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.vacuum_pair_witness,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buried_charted_bridge_nonempty,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.buried_unmarked_bridge_nonempty,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.buried_depths,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.buried_unmarked_pair_witness,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.collarSlab_subset_buriedBand] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
