import ExtendibilityPaper.SectionNine.BridgeTransportSectorIdentification
import ExtendibilityPaper.SectionNine.BridgeSectorRelabel
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow

/-! Vacuum sectors on arbitrary embedded visible regions of a bridge, and
the buried band of a labeled outer face: the material at inward depths
`[lo,hi]`. The separate sector on the half-collars is contained in the
sector of every pair of subregions. For the readout families of Section 7
the sector is the one on their visible images, with no change of register. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
open Set Function Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily MicroRecipe MovingAnnuli
open TameSelectedTransportReadoutPath TameSelectedQuantumChart ImmersedConstraints FiniteEmbeddedWitness
universe u v w v' w'

section Band
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ}

/-- The material of the inward collar over `S` at depths `[lo,hi]`. -/
def buriedBand (p : Point b R) (S : Set N) (lo hi : ℝ) : Set M :=
  p.collar.chart '' {z | z.1∈S ∧ lo≤ImmersedRegion.collarParameter z ∧ ImmersedRegion.collarParameter z≤hi}

theorem buriedBand_subset_halfCollar (p : Point b R) (S : Set N) {lo hi : ℝ} (h : hi<R/2) :
    buriedBand p S lo hi⊆halfCollar p S := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨z,⟨hz.1,hz.2.2.trans_lt h⟩,rfl⟩

theorem mem_buriedBand {p : Point b R} {S : Set N} {lo hi t : ℝ} {n : N}
    (hn : n∈S) (ht : 0≤t) (low : lo≤t) (high : t≤hi) :
    p.collar.chart (n,inwardHalf t)∈buriedBand p S lo hi := by
  refine ⟨(n,inwardHalf t),⟨hn,?_,?_⟩,rfl⟩
  · change lo ≤ max 0 t
    rwa [max_eq_right ht]
  · change max 0 t≤hi
    rwa [max_eq_right ht]

/-- The occurrences of the buried band in the working completion. -/
def buriedOccurrence (p : Point b R) (a : ℝ) (S : Set N) (lo hi : ℝ) : Set (Completion b a) :=
  original b a '' buriedBand p S lo hi

theorem buriedOccurrence_subset_occurrence (p : Point b R) (a : ℝ) (S : Set N) {lo hi : ℝ} (h : hi<R/2) :
    buriedOccurrence p a S lo hi⊆occurrence p a S :=
  image_mono (buriedBand_subset_halfCollar p S h)

theorem buriedOccurrence_visible (p : Point b R) (a : ℝ) (S : Set N) (lo hi : ℝ) :
    buriedOccurrence p a S lo hi⊆visibleRegion b a := image_subset_range _ _

end Band

section Sector
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)} (hU : Bornology.IsBounded U)
  (σ : H.RegionState U hU) (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R)
  (hr : 0<r) (hrR : r≤R)
local notation "host" => workingSource H p a ha haR
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "data" => BallDataOn.ofFiniteState (R:=R) hU σ

/-- The states of the information convex set whose marginal on each of
the two embedded visible regions is the reference. -/
def vacuumSector (K : Bool → Set (Completion b a)) (vis : ∀ i, K i⊆V)
    (emb : ∀ i, InjOn (host).map (K i)) (inside : ∀ i, (host).map '' K i⊆U) : Set ((host).RegionState V) :=
  {ρ | ρ ∈ informationConvexOn host data V W VW r hrR ∧
    ∀ i, ((host).restriction (vis i)).mapState ρ = (toSource host (emb i) hU (inside i)).mapState σ}

def VacuumNonempty (K : Bool → Set (Completion b a)) (vis : ∀ i, K i⊆V) : Prop :=
  ∃ (emb : ∀ i, InjOn (host).map (K i)) (inside : ∀ i, (host).map '' K i⊆U),
    (vacuumSector hU σ p ha haR hr hrR K vis emb inside).Nonempty

/-- The separate sector on the half-collars restricts to the sector of any
pair of subregions of those half-collars. -/
theorem separate_subset_vacuum (ends : Bool → Set N) (K : Bool → Set (Completion b a))
    (sub : ∀ i, K i⊆occurrence p a (ends i))
    (emb : ∀ i, InjOn (host).map (occurrence p a (ends i)))
    (inside : ∀ i, (host).map '' occurrence p a (ends i)⊆U) :
    separateSector hU σ p ha haR hr hrR ends emb inside ⊆
      vacuumSector hU σ p ha haR hr hrR K (fun i => (sub i).trans (occurrence_visible p a (ends i)))
        (fun i => (emb i).mono (sub i)) (fun i => (image_mono (sub i)).trans (inside i)) := by
  rintro ρ ⟨consistent,eq⟩
  refine ⟨consistent,fun i => ?_⟩
  have h := congrArg ((host).restriction (sub i)).mapState (eq i)
  rw [(host).restriction_trans,restriction_toSource] at h
  exact h

theorem separateNonempty_vacuum (ends : Bool → Set N) (K : Bool → Set (Completion b a))
    (sub : ∀ i, K i⊆occurrence p a (ends i))
    (state : SeparateSectorNonempty hU σ p ha haR hr hrR ends) :
    VacuumNonempty hU σ p ha haR hr hrR K (fun i => (sub i).trans (occurrence_visible p a (ends i))) := by
  obtain ⟨emb,inside,ρ,hρ⟩ := state
  exact ⟨_,_,ρ,separate_subset_vacuum hU σ p ha haR hr hrR ends K sub emb inside hρ⟩

end Sector

section Global
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
  (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R)
  (K : Bool → Set (Completion b a)) (vis : ∀ i, K i⊆visibleRegion b a)
local notation "host" => workingSource H p a ha haR
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "global" => BallDataOn.ofGlobalState (H:=H) (U:=univ) (R:=R) σ

/-- The sector of two embedded visible regions against the global
reference, with the marginal equations in physical coordinates. -/
def globalVacuumSector (emb : ∀ i, InjOn (host).map (K i)) : Set ((host).RegionState V) :=
  {ρ | ρ∈informationConvexOn host global V W VW r hrR ∧
    ∀ i, (toPhysical host (emb i) (source_bounded_image host _)).mapState
        (((host).restriction (vis i)).mapState ρ)=
      σ.state (H.regionSites ((host).map '' K i) (source_bounded_image host _))}

def GlobalVacuumNonempty : Prop :=
  ∃ emb : ∀ i, InjOn (host).map (K i), (globalVacuumSector σ p ha haR hr hrR K vis emb).Nonempty

variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (buf : p.HasDataBuffer U a)

include buf in
theorem vacuumSector_window_eq_global (emb : ∀ i, InjOn (host).map (K i))
    (inside : ∀ i, (host).map '' K i⊆U) :
    vacuumSector hU (σ.state (H.regionSites U hU)) p ha haR hr hrR K vis emb inside=
      globalVacuumSector σ p ha haR hr hrR K vis emb := by
  ext ρ
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · rw [informationConvexOn_window_eq_global host σ hU VW (fun z _ => buf z) hr hrR]
  · exact window_density_iff_global host σ hU (emb i) (inside i) _ _

include buf in
/-- Change of window. The containment of the regions in the window comes
from the data buffer. -/
theorem vacuumNonempty_window_iff_global :
    VacuumNonempty hU (σ.state (H.regionSites U hU)) p ha haR hr hrR K vis ↔
      GlobalVacuumNonempty σ p ha haR hr hrR K vis := by
  constructor
  · rintro ⟨emb,inside,state⟩
    exact ⟨emb,vacuumSector_window_eq_global σ p ha haR hr hrR K vis hU buf emb inside ▸ state⟩
  · rintro ⟨emb,state⟩
    have inside (i : Bool) : (host).map '' K i⊆U := (image_subset_range _ _).trans buf.range_subset
    exact ⟨emb,inside,(vacuumSector_window_eq_global σ p ha haR hr hrR K vis hU buf emb inside).symm ▸ state⟩

end Global

section Readout
variable {d : ℕ} [NeZero d] {M : Type v} {N : Type w}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {M' : Type v'} {N' : Type w'} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R Q r : ℝ}
  {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P] (p : P → Point b R) (hQ : 0<Q) (hQR : Q≤R)
  (t₀ t : P) {U : Set (Ambient d)} (buf : ∀ t, (p t).HasDataBuffer U (8*r))
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (hr : 0<r) (sq : r≤(MainScales.constants d).macroscopic*Q)
local notation "smallWidth" => MainScales.constants_working_width_lt hr sq
local notation "ref" => MainScales.constants_reference_le_data hr sq
local notation "smallHost" => materialHost (fun s => (p s).restrictScale hQ hQR) t₀ (fun s => restrictedBuffer (p s) hQ hQR (buf s))
local notation "readout" => Family (b:=b') (H:=H) (X₀:=U) (hr:=hr) (hw:=smallWidth) smallHost ∅
local notation "src" => workingSource H (p t) (8*r) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR)

private theorem reference_self : (H.restriction hU hU Subset.rfl).mapState σ=σ := by
  classical
  apply QState.ext
  exact FiniteSystem.restriction_self (H:=H.siteBasis) σ.val

/-- The source-coordinate sector of two Section 7 readouts is the vacuum
sector on their visible images in the original bridge. -/
theorem separate_readout_eq_vacuum (Y : Bool → readout)
    (hd : Disjoint ((Y false).visibleImage t) ((Y true).visibleImage t))
    (K : Bool → Set (Completion b (8*r))) (same : ∀ i, (Y i).visibleImage t=K i)
    (vis : ∀ i, K i⊆visibleRegion b (8*r))
    (emb : ∀ i, InjOn (src).map (K i)) (win : ∀ i, (src).map '' K i ⊆ U) :
    separateAt t sq hU σ (fun _ => hU) (fun _ => Subset.rfl) Y hd =
      vacuumSector hU σ (p t) (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) ((smallWidth).trans_le hQR) hr
        ((ref).trans hQR) K vis emb win := by
  obtain rfl : K=fun i => (Y i).visibleImage t := funext fun i => (same i).symm
  apply Set.ext
  intro ρ
  have marg := coordinateAnchor_marginal t sq hU σ (fun _ => hU) (fun _ => Subset.rfl) Y hd
  have self : (H.restriction hU hU Subset.rfl).mapState σ=σ := reference_self hU σ
  unfold annularReference at marg
  simp only [self] at marg
  unfold separateAt SigmaSeparate vacuumSector
  simp only [Set.mem_ofPred_eq]
  have cons := TameSelectedStateFamily.rawStateSet_empty (BallDataOn.ofFiniteState (R:=Q) hU σ) (8*r)
    (le_of_lt (mul_pos (by norm_num : (0:ℝ)<8) hr)) smallWidth hr ref (by linarith) ((p t).restrictScale hQ hQR)
  unfold TameSelectedStateFamily.rawStateSet TameStateFamily.rawStateSet at cons
  let vw := visibleRegion_subset_witnessRegion b (8*r) (mul_pos (by norm_num : (0:ℝ)<2) hr)
  apply and_congr (Set.ext_iff.mp (cons.trans (buffered_convex_scale (src) hU σ hr ref hQR (buf t) vw)) ρ)
  constructor
  · intro h i
    cases i
    · exact h.1.trans (marg false)
    · exact h.2.trans (marg true)
  · intro h
    exact ⟨(h false).trans (marg false).symm,(h true).trans (marg true).symm⟩

end Readout

section Relabel
variable {E X Y : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {s : Source H X} {t : Source H Y} (e : SourceEmbedding s t) {U : Set E}

omit [ProperSpace E] [CompactSpace X] [CompactSpace Y] in
private theorem carried_tests {K : Set X} {L : Set Y} (h : e.map '' K=L)
    (emb : InjOn s.map K) (win : s.map '' K⊆U) : InjOn t.map L ∧ t.map '' L⊆U := by
  subst L
  constructor
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg e.map (emb hx hy (by simpa only [e.physical] using he))
  · rwa [FiniteEmbeddedSourceNaturality.physical_image]

private theorem carried_density_iff {K V : Set X} {K' V' : Set Y} (vk : e.map '' K=K') (vv : e.map '' V=V')
    (inc : K⊆V) (inc' : K'⊆V') (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
    (hi : InjOn s.map K) (hu : s.map '' K ⊆ U) (hj : InjOn t.map K') (hw : t.map '' K' ⊆ U)
    (ρ : s.RegionState V) :
    (s.restriction inc).mapState ρ=(toSource s hi hU hu).mapState σ ↔
    (t.restriction inc').mapState ((e.toRegion V V' vv).mapState ρ)=(toSource t hj hU hw).mapState σ := by
  subst K'; subst V'
  change _ ↔ (t.restriction _).mapState ((e.toTarget V).mapState ρ)=_
  rw [e.restriction_toTarget_state inc]
  have ref : (e.fromTarget K).mapState ((toSource t hj hU hw).mapState σ)=(toSource s hi hU hu).mapState σ :=
    QState.ext (FiniteEmbeddedSourceNaturality.fromTarget_toSource e K hj hU hw σ.val)
  constructor
  · intro eq
    rw [eq,←ref,e.toTarget_fromTarget_state]
  · intro eq
    have h := congrArg (e.fromTarget K).mapState eq
    rwa [e.fromTarget_toTarget_state,ref] at h

private theorem carried_consistency_iff {R r : ℝ} (eh : Topology.IsEmbedding e.map) (data : BallDataOn H U R)
    {V W : Set X} {V' W' : Set Y} (hv : e.map '' V=V') (hw : e.map '' W=W')
    (inc : V⊆W) (inc' : V'⊆W') (hr : r≤R) (ρ : s.RegionState V) :
    ρ∈informationConvexOn s data V W inc r hr ↔
      (e.toRegion V V' hv).mapState ρ∈informationConvexOn t data V' W' inc' r hr := by
  subst V'; subst W'
  exact e.informationConvexOn_toTarget_iff eh data _ _ inc hr ρ

end Relabel

section RelabelBridge
variable {d : ℕ} [NeZero d] {M N M' N' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] [T2Space M']
  {b : SmoothBoundary d M N} {b' : SmoothBoundary d M' N'} {R r a lo hi : ℝ}
  (e : SmoothBoundaryReparametrization b b') (q : Point b' R) {H : AmbientSpinSystem.{0,u} (Ambient d)}
  {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
  (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (n : Bool → Set N) (m : Bool → Set N')
  (marks : ∀ i, e.boundary '' n i=m i)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
    [IsManifold (𝓡∂ d) ∞ M'] [IsManifold (𝓡 (d-1)) ∞ N'] [CompactSpace M'] in
theorem image_buriedOccurrence (S : Set N) (hhi : hi<R) :
    completionHomeomorph e a '' buriedOccurrence (e.point q) a S lo hi =
      buriedOccurrence q a (e.boundary '' S) lo hi := by
  unfold buriedOccurrence
  rw [completionHomeomorph_image_original]
  apply congrArg (original b' a '' ·)
  have same (y : N) (t : EuclideanHalfSpace 1) (ht : t.val 0≤hi) :
      e.source ((e.point q).collar.chart (y,t))=q.collar.chart (e.boundary y,t) := by
    let τ : Icc (0:ℝ) hi := ⟨t.val 0,t.property,ht⟩
    have h := e.point_inwardStrip q hhi (y,τ)
    change (e.point q).collar.chart (y,inwardHalf (t.val 0)) =
      e.source.symm (q.collar.chart (e.boundary y,inwardHalf (t.val 0))) at h
    rw [inwardHalf_of_half] at h
    rw [h,e.source.apply_symm_apply]
  ext x
  constructor
  · rintro ⟨_,⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩,rfl⟩
    refine ⟨(e.boundary y,t),⟨mem_image_of_mem _ hy,ht⟩,?_⟩
    exact (same y t ht.2).symm
  · rintro ⟨⟨_,t⟩,⟨⟨y,hy,rfl⟩,ht⟩,rfl⟩
    exact ⟨_,⟨(y,t),⟨hy,ht⟩,rfl⟩,same y t ht.2⟩

local notation "S" => workingSource H (e.point q) a ha haR
local notation "T" => workingSource H q a ha haR
local notation "J" => TameReparametrization.workingEmbedding (H:=H) e q a ha haR
local notation "K" => fun i => buriedOccurrence (e.point q) a (n i) lo hi
local notation "L" => fun i => buriedOccurrence q a (m i) lo hi

include marks in
/-- A state in the buried sector of a reparametrized bridge gives a state
in the buried sector of the bridge in its own material labels. -/
theorem relabel_buried_nonempty (hhi : hi<R)
    (state : VacuumNonempty hU σ (e.point q) ha haR hr hrR K
      (fun i => buriedOccurrence_visible (e.point q) a (n i) lo hi)) :
    VacuumNonempty hU σ q ha haR hr hrR L (fun i => buriedOccurrence_visible q a (m i) lo hi) := by
  obtain ⟨hi',hw,ρ,consistent,vacuum⟩ := state
  have labels (i) : (J).map '' K i=L i :=
    (image_buriedOccurrence e q (n i) hhi).trans (congrArg (fun A => buriedOccurrence q a A lo hi) (marks i))
  have ret (i) := carried_tests J (labels i) (hi' i) (hw i)
  let hV := completionHomeomorph_image_visibleRegion e a
  let hW := completionHomeomorph_image_witnessRegion e a (2*r)
  refine ⟨fun i => (ret i).1,fun i => (ret i).2,
    (TameReparametrization.visibleToTarget (H:=H) e q a ha haR).mapState ρ,?_,fun i => ?_⟩
  · exact (carried_consistency_iff J (completionHomeomorph e a).isEmbedding _ hV hW _ _ hrR ρ).mp consistent
  · exact (carried_density_iff J (labels i) hV _ _ hU σ (hi' i) (hw i) (ret i).1 (ret i).2 ρ).mp (vacuum i)

end RelabelBridge
end ExtendibilityPaper.SectionNine.GeometricCollar

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.GeometricCollar.buriedBand,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.buriedOccurrence,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.vacuumSector,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.VacuumNonempty,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separate_subset_vacuum,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separateNonempty_vacuum,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.globalVacuumSector,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.GlobalVacuumNonempty,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.vacuumSector_window_eq_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.vacuumNonempty_window_iff_global,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.separate_readout_eq_vacuum,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.image_buriedOccurrence,
      ``ExtendibilityPaper.SectionNine.GeometricCollar.relabel_buried_nonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
