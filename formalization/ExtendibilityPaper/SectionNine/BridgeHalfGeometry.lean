import ExtendibilityPaper.SectionNine.FiberAnchors
import ExtendibilityPaper.Quantum.MergingFromBridge
import ExtendibilityPaper.Quantum.FiniteEmbeddedSourceNaturality
import ExtendibilityPaper.SectionEight.ShellGluedRegisters
import ExtendibilityPaper.SectionEight.GluedExtensionSources

/-! The vacuum on the two bridge annuli determines the physical state on
the entire positive half of the seam, including correlations between its
two components. The half-open convention of the working collar is handled
on the actual finite occurrence labels. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.BridgeAttachment
open Set Topology FiniteSystem ImmersedConstraints

section Sources
variable {E P Q : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q] [CompactSpace Q]
  {s : Source H P} {t : Source H Q} {U : Set E} (hU : Bornology.IsBounded U)

omit [ProperSpace E] [CompactSpace P] in
/-- The two embedded annuli are jointly embedded if their physical
images lie in separated enclosing balls. -/
theorem annuli_jointly_embedded {A₁ A₂ : Set P} (h₁ : InjOn s.map A₁) (h₂ : InjOn s.map A₂)
    {F₁ F₂ : Set E} (hF₁ : s.map '' A₁⊆F₁) (hF₂ : s.map '' A₂⊆F₂)
    {δ : ℝ} (hδ : 0<δ) (sep : ∀x∈F₁, ∀y∈F₂, δ≤dist x y) : InjOn s.map (A₁∪A₂) := by
  have ne {x y : P} (hx : x∈A₁) (hy : y∈A₂) : s.map x≠s.map y := by
    intro he
    have h := sep _ (hF₁ ⟨x,hx,rfl⟩) _ (hF₂ ⟨y,hy,rfl⟩)
    rw [he,dist_self] at h
    exact hδ.not_ge h
  rintro x (hx|hx) y (hy|hy) he
  · exact h₁ hx hy he
  · exact (ne hx hy he).elim
  · exact (ne hy hx he.symm).elim
  · exact h₂ hx hy he

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
theorem push_injective (e : SourceEmbedding s t) {A : Set P} (hA : InjOn s.map A) :
    InjOn t.map (e.map '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
  exact congrArg e.map (hA hx hy ((e.physical x).symm.trans (he.trans (e.physical y))))

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
theorem push_enclosed (e : SourceEmbedding s t) {A : Set P} (hA : s.map '' A ⊆ U) :
    t.map '' (e.map '' A) ⊆ U := by
  rw [FiniteEmbeddedSourceNaturality.physical_image]
  exact hA

/-- An embedded parent readout that equals the physical vacuum pushes to
the very same vacuum in the glued source occurrence labels. -/
theorem push_restriction_vacuum (e : SourceEmbedding s t) {A W : Set P}
    (hAW : A⊆W) (hA : InjOn s.map A) (hAU : s.map '' A ⊆ U)
    (σ : H.RegionState U hU) (ρ : s.RegionState W)
    (hv : (s.restriction hAW).mapState ρ = (FiniteEmbeddedWitness.toSource s hA hU hAU).mapState σ) :
    (t.restriction (image_mono hAW)).mapState ((e.toTarget W).mapState ρ) =
      (FiniteEmbeddedWitness.toSource t (push_injective e hA) hU (push_enclosed e hAU)).mapState σ := by
  rw [e.restriction_toTarget_state hAW,hv]
  have h : (e.fromTarget A).mapState ((FiniteEmbeddedWitness.toSource t (push_injective e hA) hU
      (push_enclosed e hAU)).mapState σ) = (FiniteEmbeddedWitness.toSource s hA hU hAU).mapState σ :=
    QState.ext (FiniteEmbeddedSourceNaturality.fromTarget_toSource e A
    (push_injective e hA) hU (push_enclosed e hAU) σ.val)
  exact (congrArg (e.toTarget A).mapState h.symm).trans (e.toTarget_fromTarget_state A _)

/-- A joint sector anchored on the physical union of the annuli implies the
vacuum equation for the bridge witness on that union after gluing.
The reference anchor always exists, including when the bridge overlaps
itself outside the two annuli. -/
theorem annular_witness_joint_vacuum (e : SourceEmbedding s t) {A₁ A₂ V W : Set P}
    (hA : A₁∪A₂ ⊆ V) (hV : V⊆W) (he : InjOn s.map (A₁∪A₂)) (hu : s.map '' (A₁∪A₂)⊆U)
    {R r : ℝ} {Udata : Set E} (data : BallDataOn H Udata R) (hr : r≤R) (σ : H.RegionState U hU)
    (ω : s.RegionState V) (ωhat : s.RegionState W) (extends_ω : (s.restriction hV).mapState ωhat=ω)
    (hω : ω ∈ Sigma11 s data V W (A₁∪A₂) hA hV
      (exists_joint_anchor s _ ((FiniteEmbeddedWitness.toSource s he hU hu).mapState σ)).choose r hr) :
    (t.restriction (image_mono (hA.trans hV))).mapState ((e.toTarget W).mapState ωhat) =
      (FiniteEmbeddedWitness.toSource t (push_injective e he) hU (push_enclosed e hu)).mapState σ := by
  apply push_restriction_vacuum hU e (hA.trans hV) he hu
  exact (s.restriction_trans hA hV ωhat).symm.trans ((congrArg (s.restriction hA).mapState extends_ω).trans (hω.2.trans (exists_joint_anchor s _ ((FiniteEmbeddedWitness.toSource s he hU hu).mapState σ)).choose_spec))

private theorem finite_agreement {Ω : Type*} [DecidableEq Ω] {H : Ω→Type*}
    [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] {C K F G : Finset Ω}
    (hCF : C⊆F) (hCG : C⊆G) (hKF : K⊆F) (hKG : K⊆G) (hCK : C⊆K)
    (ρ : QState (Basis H F)) (ω : QState (Basis H G))
    (h : restrictState hKF ρ = restrictState hKG ω) :
    restrictState hCF ρ = restrictState hCG ω := by
  have h' := congrArg (restrictState (H:=H) hCK) h
  exact (restrictState_trans hKF hCK ρ).symm.trans (h'.trans (restrictState_trans hKG hCK ω))

/-- Compare two embedded vacuum readouts inside the same glued source.
It suffices that the half register occurs in both; its sets can differ
from the physical vacuum intervals by endpoints containing no sites. -/
theorem half_agreement_from_embedded_readouts {F G C L A : Set P}
    (hCF : C⊆F) (hCG : C⊆G) (hLF : L⊆F) (hAG : A⊆G)
    (hl : s.regionSites C ⊆ s.regionSites L) (ha : s.regionSites C ⊆ s.regionSites A)
    (hel : InjOn s.map L) (hea : InjOn s.map A) (hlu : s.map '' L ⊆ U) (hau : s.map '' A ⊆ U)
    (σ : H.RegionState U hU) (ρ : s.RegionState F) (ω : s.RegionState G)
    (hρ : (s.restriction hLF).mapState ρ = (FiniteEmbeddedWitness.toSource s hel hU hlu).mapState σ)
    (hω : (s.restriction hAG).mapState ω = (FiniteEmbeddedWitness.toSource s hea hU hau).mapState σ) :
    (s.restriction hCF).mapState ρ = (s.restriction hCG).mapState ω := by
  let K := (C ∩ L) ∩ A
  have kl : K⊆L := inter_subset_left.trans inter_subset_right
  have ka : K⊆A := inter_subset_right
  have ck : s.regionSites C ⊆ s.regionSites K := by
    intro i hi
    simp only [K,s.regionSites_inter,Finset.mem_inter]
    exact ⟨⟨hi,hl hi⟩,ha hi⟩
  have left : (s.restriction kl).mapState ((s.restriction hLF).mapState ρ) =
      (FiniteEmbeddedWitness.toSource s (hel.mono kl) hU ((image_mono kl).trans hlu)).mapState σ := (congrArg (s.restriction kl).mapState hρ).trans
    (FiniteEmbeddedWitness.restriction_toSource s hel hU hlu kl σ)
  have right : (s.restriction ka).mapState ((s.restriction hAG).mapState ω) =
      (FiniteEmbeddedWitness.toSource s (hea.mono ka) hU ((image_mono ka).trans hau)).mapState σ := (congrArg (s.restriction ka).mapState hω).trans
    (FiniteEmbeddedWitness.restriction_toSource s hea hU hau ka σ)
  have h := left.trans right.symm
  simp only [s.restriction_trans] at h
  apply finite_agreement (H:=s.localBasis) (s.regionSites_mono hCF) (s.regionSites_mono hCG)
    (s.regionSites_mono (kl.trans hLF)) (s.regionSites_mono (ka.trans hAG)) ck ρ ω
  exact h

/-- Physical vacuum on the opposite parent and a single joint annular
vacuum sector on the bridge give agreement on every jointly covered half
register. Both witness states are pushed from their own occurrence spaces.
The output is in the common occurrence coordinates used by collar recovery. -/
theorem half_agreement_of_joint_sector {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {m : Source H M} (eb : SourceEmbedding s t) (em : SourceEmbedding m t)
    {A₁ A₂ V Wb : Set P} {D Wm : Set M} {C : Set Q}
    (hA : A₁∪A₂⊆V) (hV : V⊆Wb) (hD : D⊆Wm)
    (he : InjOn s.map (A₁∪A₂)) (hd : InjOn m.map D)
    (hu : s.map '' (A₁∪A₂)⊆U) (hdu : m.map '' D⊆U)
    (hCb : C⊆eb.map '' Wb) (hCm : C⊆em.map '' Wm)
    (hcA : t.regionSites C⊆t.regionSites (eb.map '' (A₁∪A₂)))
    (hcD : t.regionSites C⊆t.regionSites (em.map '' D))
    {R r : ℝ} {Udata : Set E} (data : BallDataOn H Udata R) (hr : r≤R) (σ : H.RegionState U hU)
    (ω : s.RegionState V) (ωhat : s.RegionState Wb) (extends_ω : (s.restriction hV).mapState ωhat=ω)
    (hω : ω ∈ Sigma11 s data V Wb (A₁∪A₂) hA hV
      (exists_joint_anchor s _ ((FiniteEmbeddedWitness.toSource s he hU hu).mapState σ)).choose r hr)
    (ρhat : m.RegionState Wm)
    (vac : (FiniteEmbeddedWitness.toPhysical m hd (hU.subset hdu)).mapState
      ((m.restriction hD).mapState ρhat) = (H.restriction (hU.subset hdu) hU hdu).mapState σ) :
    (t.restriction hCb).mapState ((eb.toTarget Wb).mapState ωhat) =
      (t.restriction hCm).mapState ((em.toTarget Wm).mapState ρhat) := by
  have hva : (m.restriction hD).mapState ρhat = (FiniteEmbeddedWitness.toSource m hd hU hdu).mapState σ := by
    apply QState.ext
    apply reindex_injective (FiniteEmbeddedWitness.basisEquiv m hd (hU.subset hdu))
    exact congrArg QState.val (vac.trans (FiniteEmbeddedWitness.toPhysical_toSource m hd hU hdu σ).symm)
  exact half_agreement_from_embedded_readouts hU hCb hCm (image_mono (hA.trans hV)) (image_mono hD)
    hcA hcD (push_injective eb he) (push_injective em hd) (push_enclosed eb hu) (push_enclosed em hdu)
    σ _ _ (annular_witness_joint_vacuum hU eb hA hV he hu data hr σ ω ωhat extends_ω hω)
    (push_restriction_vacuum hU em hD hd hdu σ ρhat hva)

theorem image_bounded (s : Source H P) (A : Set P) : Bornology.IsBounded (s.map '' A) :=
  (isCompact_range s.continuous_map).isBounded.subset (image_subset_range _ _)

/-- A global state supplies the joint anchor on the embedded annuli without
assigning a global physical pullback to any of the overlapping sheets. -/
def physicalJointAnchor (s : Source H P) (A : Set P) (hA : InjOn s.map A)
    (σ : GlobalState H.siteBasis) : s.State :=
  (exists_joint_anchor s A ((FiniteEmbeddedWitness.toSource s hA (image_bounded s A) Subset.rfl).mapState
    (σ.state (H.regionSites (s.map '' A) (image_bounded s A))))).choose

/-- Membership in the anchored sector is exactly membership in the
information convex together with the physical global vacuum on the joint
annulus image. This equivalence does not depend on the chosen extension
of the anchor away from the annuli. -/
theorem mem_physical_joint_iff {A V W : Set P} (hAV : A⊆V) (hVW : V⊆W)
    (he : InjOn s.map A) (σ : GlobalState H.siteBasis) {Udata : Set E} {r R : ℝ}
    (data : BallDataOn H Udata R) (hr : r≤R) (bridgeState : s.RegionState V) :
    bridgeState∈Sigma11 s data V W A hAV hVW (physicalJointAnchor s A he σ) r hr ↔
      bridgeState∈informationConvexOn s data V W hVW r hr ∧
      (FiniteEmbeddedWitness.toPhysical s he (image_bounded s A)).mapState
        ((s.restriction hAV).mapState bridgeState)=σ.state (H.regionSites (s.map '' A) (image_bounded s A)) := by
  let σA := σ.state (H.regionSites (s.map '' A) (image_bounded s A))
  let q := FiniteEmbeddedWitness.toSource s he (image_bounded s A) (Subset.rfl)
  have hanchor : (s.readout A).mapState (physicalJointAnchor s A he σ)=q.mapState σA :=
    (exists_joint_anchor s A (q.mapState σA)).choose_spec
  have hv : (FiniteEmbeddedWitness.toPhysical s he (image_bounded s A)).mapState (q.mapState σA)=σA :=
    (FiniteEmbeddedWitness.toPhysical_toSource s he (image_bounded s A) Subset.rfl σA).trans
      (σ.consistent (Finset.Subset.refl _))
  constructor
  · intro h
    exact ⟨h.1,(congrArg (FiniteEmbeddedWitness.toPhysical s he (image_bounded s A)).mapState
      (h.2.trans hanchor)).trans hv⟩
  · rintro ⟨hi,hv'⟩
    refine ⟨hi,Eq.trans ?_ hanchor.symm⟩
    apply QState.ext
    exact reindex_injective (FiniteEmbeddedWitness.basisEquiv s he (image_bounded s A))
      (congrArg QState.val (hv'.trans hv.symm))

section
variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {m : Source H M}
    (eb : SourceEmbedding s t) (em : SourceEmbedding m t) {A : Set P} {D : Set M}
    (hDA : em.map '' D ⊆ eb.map '' A)

include eb em hDA in
omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] [CompactSpace M] in
theorem physical_subreadout : m.map '' D ⊆ s.map '' A := by
  rw [← FiniteEmbeddedSourceNaturality.physical_image em D,
    ← FiniteEmbeddedSourceNaturality.physical_image eb A]
  exact image_mono hDA

include eb em hDA in
omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] [CompactSpace M] in
theorem embedded_subreadout (hA : InjOn s.map A) : InjOn m.map D :=
  FiniteEmbeddedSourceNaturality.source_injOn em D ((push_injective eb hA).mono hDA)

end

end Sources

open SectionEight
open Geometry Geometry.ImmersedRegion Geometry.WorkingCollar ExtensionSide
  ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a r : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "L" => ExtensionPair.left ha j j' c
local notation "Tᵣ" => ExtensionPair.right ha j j' c
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary Tᵣ

local notation "img" => shellImage u v hc hc' j j' hj hj' ha haR agree opposite
local notation "strip" => signedWorkingStrip u v hc hc' j j' hj hj' ha haR agree opposite
local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "ν" => retainedUnitNormal u v hc hc' j j' hj hj' ha haR agree opposite
local notation "Vₗ" => range j ×ˢ Ico (-r) (2*r)
local notation "Vᵣ" => range j' ×ˢ Ioo (-r) (2*r)
local notation "Wl" => truncated f.boundary (j := j) (a := a) (2*r) (fun t => -r < t)
local notation "Wr" => truncated g.boundary (j := j') (a := a) (2*r) (fun t => -r ≤ t)
variable (hr : 0 < r) (hra : 2*r < a)

open Geometry.TameParameterSpace Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "ML" => ιL '' Wl
local notation "MR" => ιR '' Wr

section NativeAnnuli
variable {MA NA : Type*} [TopologicalSpace MA] [ChartedSpace (EuclideanHalfSpace d) MA]
  [TopologicalSpace NA] [ChartedSpace (Ambient (d-1)) NA]
  {fA : ImmersedRegion d MA NA} {nA : fA.UnitNormal} {RA : ℝ}

private theorem inward_ray_continuous {M₀ N₀ : Type*} [TopologicalSpace M₀]
    [ChartedSpace (EuclideanHalfSpace d) M₀] [TopologicalSpace N₀] [ChartedSpace (Ambient (d-1)) N₀]
    {f₀ : ImmersedRegion d M₀ N₀} {n₀ : f₀.UnitNormal} {q H₀ : ℝ}
    (u₀ : f₀.InnerNormalCollar n₀ H₀) (x : N₀) (hq : q<H₀) :
    Continuous (fun t : Icc (0:ℝ) q => u₀.chart (x,inwardHalf t.val)) :=
  u₀.chart.continuousOn.comp_continuous
    (continuous_const.prodMk (continuous_inwardHalf.comp continuous_subtype_val)) (fun t => by
      rw [u₀.source_eq]
      exact (max_eq_right t.property.1).trans_lt (t.property.2.trans_lt hq))

private theorem inward_ray_map {M₀ N₀ : Type*} [TopologicalSpace M₀]
    [ChartedSpace (EuclideanHalfSpace d) M₀] [TopologicalSpace N₀] [ChartedSpace (Ambient (d-1)) N₀]
    {f₀ : ImmersedRegion d M₀ N₀} {n₀ : f₀.UnitNormal} {q H₀ : ℝ}
    (u₀ : f₀.InnerNormalCollar n₀ H₀) (x : N₀) (hq : q<H₀) (t : Icc (0:ℝ) q) :
    f₀.map (u₀.chart (x,inwardHalf t.val)) = f₀.boundaryMap x - t.val • n₀.map x := by
  have hm : (x,inwardHalf t.val)∈u₀.chart.source := by
    rw [u₀.source_eq]
    exact (max_eq_right t.property.1).trans_lt (t.property.2.trans_lt hq)
  simpa only [collarParameter,inwardHalf_coord,max_eq_right t.property.1] using u₀.normal_formula _ hm

/-- An annulus occurrence sends its whole marked inward normal segment
to the corresponding segment of the bridge. The two continuous lifts
agree at the marked boundary point, and local injectivity retains the
same sheet even when the bridge intersects itself. -/
theorem inward_ray_in_occurrence (uA : fA.InnerNormalCollar nA RA) (o : C(MA,M))
    (physical : ∀x, f.map (o x)=fA.map x) (x : S) (y : NA)
    (base : o (fA.boundary.inclusion y)=f.boundary.inclusion x)
    (normal : nA.map y=n.map x) {t : ℝ} (ht : 0≤t) (htR : t<R) (htA : t<RA) :
    o (uA.chart (y,inwardHalf t)) = u.chart (x,inwardHalf t) := by
  let T := Icc (0:ℝ) t
  let left (z : T) := o (uA.chart (y,inwardHalf z.val))
  let right (z : T) := u.chart (x,inwardHalf z.val)
  letI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hxy : fA.boundaryMap y = f.boundaryMap x :=
    (physical (fA.boundary.inclusion y)).symm.trans (congrArg f.map base)
  have he : left = right := by
    refine (T2Space.isSeparatedMap f.map).eq_of_comp_eq f.isLocallyInjective
      (o.continuous.comp (inward_ray_continuous uA y htA)) (inward_ray_continuous u x htR) ?_
      (⟨0,le_rfl,ht⟩ : T) ?_
    · funext z
      change f.map (o (uA.chart (y,inwardHalf z.val))) = f.map (u.chart (x,inwardHalf z.val))
      rw [physical,inward_ray_map uA y htA z,inward_ray_map u x htR z,hxy,normal]
    · change o (uA.chart (y,inwardHalf 0)) = u.chart (x,inwardHalf 0)
      rw [inwardHalf_eq_zero le_rfl,uA.boundary_eq,u.boundary_eq,base]
  exact congrFun he ⟨t,ht,le_rfl⟩

/-- Marking every seam point on one of the two annuli supplies the
geometric ray inclusion used in the joint-sector comparison. -/
theorem annuli_cover_inward_rays (fa : Bool→ImmersedRegion d MA NA)
    (na : ∀i,(fa i).UnitNormal) (ua : ∀i,(fa i).InnerNormalCollar (na i) RA)
    (occ : Bool→C(MA,M)) (phys : ∀i x, f.map (occ i x)=(fa i).map x)
    (mark : ∀z, ∃ (i : Bool) (y : NA), occ i ((fa i).boundary.inclusion y)=f.boundary.inclusion (j z) ∧
      (na i).map y=n.map (j z)) (hrR : r<R) (hrA : r<RA)
    {A₁ A₂ : Set (Completion f.boundary a)}
    (inside : ∀i x, original f.boundary a (occ i x)∈A₁∪A₂) :
    ∀z (t:ℝ), 0<t → t≤r → original f.boundary a (u.chart (j z,inwardHalf t))∈A₁∪A₂ := by
  intro z t ht htr
  obtain ⟨i,y,base,normal⟩ := mark z
  rw [←inward_ray_in_occurrence u (ua i) (occ i) (phys i) (j z) y base normal ht.le
    (htr.trans_lt hrR) (htr.trans_lt hrA)]
  exact inside i _

end NativeAnnuli

include hr hra in
/-- In the quotient orientation with the bridge as left parent, the bridge
half is at heights [-r,0). These are heights (0,r] of the other parent's
outer normal, exactly the physical interval in the vacuum hypothesis. -/
theorem manuscript_half_image :
    letI := (A).chartedSpace
    ιR '' (shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)) = strip (-r) 0 := by
  letI := (A).chartedSpace
  rw [right_shell_image u v hc hc' j j' hj hj' ha haR agree opposite (Ioc 0 r) (by
    intro t ht; constructor <;> linarith [ht.1,ht.2])]
  apply congrArg ((original B₀ a ∘ (c).chart) '' ·)
  ext x
  change (0 < -x.2.val ∧ -x.2.val ≤ r) ↔ -r ≤ x.2.val ∧ x.2.val < 0
  constructor <;> rintro ⟨hlo,hhi⟩ <;> constructor <;> linarith

include hr hra in
/-- Each marked inward normal segment of the bridge is a material original
occurrence. When those segments lie in the annuli, the opposite parent's
outward half embeds into their joint image in the quotient. -/
theorem manuscript_half_in_annuli
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t))∈A₁∪A₂) :
    letI := (A).chartedSpace
    ιR '' (shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)) ⊆ ιL '' (A₁∪A₂) := by
  letI := (A).chartedSpace
  rw [manuscript_half_image u v hc hc' j j' hj hj' ha haR agree opposite hr hra]
  rintro _ ⟨p,⟨hp,hneg⟩,rfl⟩
  refine ⟨original f.boundary a (u.chart (j p.1,inwardHalf (-p.2.val))),
    hann p.1 _ (neg_pos.mpr hneg) (by linarith),?_⟩
  change ιL (parentPoint f.boundary j a (.inl (u.chart (j p.1,inwardHalf (-p.2.val))))) = _
  exact (embedding_parentPoint (B:=B₀) f.boundary L (.inl _)).trans
    (congrArg (original B₀ a) ((c).chart_lower ⟨p,hneg.le⟩).symm)

include hr hra in
/-- The input register of left-oriented collar recovery contains no spin
at the seam and equals the manuscript's physical half register. -/
theorem half_input_registers {H : AmbientSpinSystem (Ambient d)}
    (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
    (A₁ A₂ : Set (Completion f.boundary a))
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t))∈A₁∪A₂) :
    letI := (A).chartedSpace
    ∀ [CompactSpace (Completion B₀ a)] (s : Source H (Completion B₀ a)),
      (∀x, s.map x = extendedMap G₀ ν a x) →
      s.regionSites (ιL '' shellCut Vₗ (shellPlacement u ha) 0) ⊆ s.regionSites (ιL '' (A₁∪A₂)) ∧
      s.regionSites (ιL '' shellCut Vₗ (shellPlacement u ha) 0) =
        s.regionSites (ιR '' (shellPlacement v ha '' (range j' ×ˢ Ioc 0 r))) := by
  letI := (A).chartedSpace
  intro _ s hs
  rw [left_shell_input_sites u v hc hc' j j' hj hj' ha haR agree opposite hr hra s hs hseam,
    ←manuscript_half_image u v hc hc' j j' hj hj' ha haR agree opposite hr hra]
  exact ⟨s.regionSites_mono (manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR
    agree opposite hr hra A₁ A₂ hann),rfl⟩

include hr hra in
theorem manuscript_half_in_witness :
    shellPlacement v ha '' (range j' ×ˢ Ioc 0 r) ⊆ witnessRegion g.boundary a (2*r) := by
  rintro _ ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
  have band : t ∈ Icc (-a) a := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [shellPlacement_on_band v ha _ band,mem_witnessRegion,outwardPlacement_height,lt_min_iff]
  constructor <;> linarith [ht.2]

local notation "Wb" => witnessRegion f.boundary a (2*r)
local notation "Wm" => witnessRegion g.boundary a (2*r)
local notation "Vis" => visibleRegion f.boundary a
local notation "D₊" => shellPlacement v ha '' (range j' ×ˢ Ioc 0 r)
local notation "IS" => ιL '' shellCut Vₗ (shellPlacement u ha) 0

include hr hra in
/-- The physical hypothesis of Theorem 9.15 and the joint annular sector
give the very half-marginal equality used by the bridge-left seam circuit.
All densities are literal witness states. The physical reference is an
arbitrary coherent global state on the underlying spin system. -/
theorem bridge_half_vacuum_agreement
    (hseam : ∀ z i, f.boundaryMap (j z) ≠ H.position i)
    (A₁ A₂ : Set (Completion f.boundary a)) (hAV : A₁∪A₂⊆Vis)
    (hann : ∀ z (t : ℝ), 0<t → t≤r →
      original f.boundary a (u.chart (j z,inwardHalf t))∈A₁∪A₂)
    (hA : InjOn (sL).map (A₁∪A₂)) (σ : GlobalState H.siteBasis)
    {Udata : Set (Ambient d)} (data : BallDataOn H Udata R) (hrR : r≤R)
    (bridgeState : (sL).RegionState Vis) (ωhat : (sL).RegionState Wb) (ρhat : (sR).RegionState Wm)
    (hVW : Vis⊆Wb) (extends_ω : ((sL).restriction hVW).mapState ωhat=bridgeState)
    (hω : bridgeState∈Sigma11 sL data Vis Wb (A₁∪A₂) hAV hVW (physicalJointAnchor sL _ hA σ) r hrR) :
    letI := (A).chartedSpace
    letI := (A).isManifold
    let hDA := manuscript_half_in_annuli u v hc hc' j j' hj hj' ha haR agree opposite hr hra A₁ A₂ hann
    let hd := embedded_subreadout eL eR hDA hA
    let hD := manuscript_half_in_witness v j' ha hr hra
    (FiniteEmbeddedWitness.toPhysical sR hd (image_bounded sR D₊)).mapState
      (((sR).restriction hD).mapState ρhat) = σ.state (H.regionSites ((sR).map '' D₊) (image_bounded sR D₊)) →
    ∀ (hb : IS ⊆ ιL '' Wb) (hm : IS ⊆ ιR '' Wm),
      ((sG).restriction hb).mapState (((eL).toTarget Wb).mapState ωhat) =
      ((sG).restriction hm).mapState (((eR).toTarget Wm).mapState ρhat) := by
  letI := (A).chartedSpace
  letI := (A).isManifold
  intro hDA hd hD vac hb hm
  let Z := (sL).map '' (A₁∪A₂)
  let hZ := image_bounded sL (A₁∪A₂)
  let σZ := σ.state (H.regionSites Z hZ)
  have hsub := physical_subreadout eL eR hDA
  obtain ⟨hCA,hCD⟩ := half_input_registers u v hc hc' j j' hj hj' ha haR agree opposite hr hra
    hseam A₁ A₂ hann sG (fun _ => rfl)
  refine half_agreement_of_joint_sector hZ eL eR hAV hVW hD hA hd Subset.rfl hsub hb hm
    hCA hCD.subset data hrR σZ bridgeState ωhat extends_ω hω ρhat ?_
  exact vac.trans (σ.consistent (H.regionSites_mono _ _ hsub)).symm

end ExtendibilityPaper.SectionNine.BridgeAttachment
