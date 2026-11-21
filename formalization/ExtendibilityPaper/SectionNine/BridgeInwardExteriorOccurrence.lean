import ExtendibilityPaper.SectionNine.BridgeInwardExteriorObstruction
import ExtendibilityPaper.SectionNine.BridgeInwardExteriorDimer
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeed

/-! Emptiness of the physical sector from two occurrences of one site.

A tested ball branch of the witness region lifts the site `ix` to a point of
an embedded labeled region `L` and lifts the site `iy` to a point outside
`L`, while `L` also contains an occurrence of `iy`. If the global reference
makes `iy` a perfect record of a label of `ix` and is coherent between two
labels, no consistent witness restricts to the global marginal on `L`.

The two reduced densities are derived from the consistency equation of the
branch and from the sector equation. All other occurrences in the branch
and in `L` are traced out or kept as spectators. The state hypotheses are
on one finite set of sites carrying `ix` and `iy`. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionNine.ExteriorObstruction
open ImmersedConstraints FiniteSystem FiniteEmbeddedWitness
universe u v w

section Entry
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private theorem reindex_entry (e : A ≃ B) (ρ : QState A) (i j : B) :
    ((QChannel.reindex e).mapState ρ).val i j = ρ.val (e.symm i) (e.symm j) := by
  change (QChannel.reindex e).toLinearMap ρ.val i j = _
  simp [QChannel.reindex, Matrix.equivReindexMap, Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply]

end Entry

section Source
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
  {P : Type w} [TopologicalSpace P] [CompactSpace P]

/-- The reference of a global state on a tested ball is its marginal on the
sites of that ball. -/
theorem global_reference (σ : GlobalState H.siteBasis) {R r : ℝ} (hr : r ≤ R) (c : E)
    (hc : ball c R ⊆ (univ : Set E)) :
    (BallDataOn.ofGlobalState (U := univ) (R := R) σ).reference r hr c hc =
      σ.state (H.regionSites (ball c r) isBounded_ball) := by
  simpa only [BallDataOn.reference, BallDataOn.regionReference, BallDataOn.ofGlobalState,
    AmbientSpinSystem.restriction, FiniteSystem.restrictState] using
    σ.consistent (H.regionSites_mono isBounded_ball isBounded_ball (ball_subset_ball hr))

set_option maxHeartbeats 800000 in
/-- No visible state of the information convex set has the global marginal
on an embedded region `L`, when one tested branch lifts `ix` into `L` and
`iy` outside `L`, the region `L` carries both sites, and the reference on a
set `T` of sites records a label of `ix` at `iy` and is coherent between
two labels. -/
theorem sector_false_of_copy (s : Source H P) (σ : GlobalState H.siteBasis)
    {V W L : Set P} (hVW : V ⊆ W) (hLV : L ⊆ V) (hi : InjOn s.map L)
    (hb : Bornology.IsBounded (s.map '' L)) {R r : ℝ} (hr : r ≤ R)
    (q : ReferenceQuery s univ W R r)
    {T : Finset H.Site} {ix iy : H.Site} (hx : ix ∈ T) (hy : iy ∈ T)
    (inBall : ∀ i ∈ T, H.position i ∈ ball q.center r)
    (inL : ∀ i ∈ T, H.position i ∈ s.map '' L)
    (original : q.branch.section ⟨H.position ix, inBall ix hx⟩ ∈ L)
    (copy : q.branch.section ⟨H.position iy, inBall iy hy⟩ ∉ L)
    (φ : H.siteBasis ix → H.siteBasis iy)
    (record : ∀ c : Basis H.siteBasis T, c ⟨iy, hy⟩ ≠ φ (c ⟨ix, hx⟩) → (σ.state T).val c c = 0)
    (a b : Basis H.siteBasis T) (hab : φ (a ⟨ix, hx⟩) ≠ φ (b ⟨ix, hx⟩))
    (coherent : (σ.state T).val a b ≠ 0)
    (ρ : s.RegionState V)
    (hρ : ρ ∈ informationConvexOn s (BallDataOn.ofGlobalState (U := univ) (R := R) σ) V W hVW r hr)
    (sector : (toPhysical s hi hb).mapState ((s.restriction hLV).mapState ρ) =
      σ.state (H.regionSites (s.map '' L) hb)) : False := by
  obtain ⟨η, consistent, rfl⟩ := hρ
  have TB : T ⊆ H.regionSites (ball q.center r) isBounded_ball :=
    fun i hi => (H.mem_regionSites _ _ i).mpr (inBall i hi)
  have TL : T ⊆ H.regionSites (s.map '' L) hb :=
    fun i hi => (H.mem_regionSites _ _ i).mpr (inL i hi)
  let ox := q.branch.liftPhysical ⟨ix, TB hx⟩
  let oy := q.branch.liftPhysical ⟨iy, TB hy⟩
  have oxL : ox.val ∈ s.regionSites L := (s.mem_regionSites L _).mpr original
  have oyL : oy.val ∉ s.regionSites L := fun h => copy ((s.mem_regionSites L _).mp h)
  have patchEq : (s.restriction q.patch_subset).mapState η =
      q.branch.fromPhysical.mapState (σ.state (H.regionSites (ball q.center r) isBounded_ball)) := by
    have h : (s.restriction q.patch_subset).mapState η =
        q.branch.reference _ hr q.data_admitted := consistent q
    rw [h, BallSection.reference, global_reference]
  have record' : ∀ c : Basis s.localBasis (s.regionSites q.branch.patch),
      c ⟨oy.val, oy.property⟩ ≠ φ (c ⟨ox.val, ox.property⟩) →
        (restrictState (s.regionSites_mono q.patch_subset) η).val c c = 0 := by
    intro c hc
    change ((s.restriction q.patch_subset).mapState η).val c c = 0
    rw [patchEq, BallSection.fromPhysical, reindex_entry, Equiv.symm_symm]
    refine diag_eq_zero_of_marginal (H := H.siteBasis) (σ.state _) TB (q.branch.basisEquiv c) ?_
    rw [σ.consistent TB]
    exact record _ hc
  have zero := marginal_entry_eq_zero_of_record (H := s.localBasis) η
    (s.regionSites_mono (hLV.trans hVW)) (s.regionSites_mono q.patch_subset)
    oxL ox.property oy.property oyL φ record'
  have LEq : (s.restriction (hLV.trans hVW)).mapState η =
      (fromPhysical s hi hb).mapState (σ.state (H.regionSites (s.map '' L) hb)) := by
    rw [← s.restriction_trans hLV hVW, ← sector]
    exact (GeometricCollar.fromPhysical_toPhysical s hi hb _).symm
  have coh : (restrictState TL (σ.state (H.regionSites (s.map '' L) hb))).val a b ≠ 0 := by
    rw [σ.consistent TL]
    exact coherent
  change (restriction TL).toLinearMap (σ.state (H.regionSites (s.map '' L) hb)).val a b ≠ 0 at coh
  rw [restriction_apply] at coh
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero coh
  have label (c : Basis H.siteBasis T) :
      (basisEquiv s hi hb).symm (paste TL c z) ⟨ox.val, oxL⟩ = c ⟨ix, hx⟩ := by
    rw [basisEquiv_symm_apply]
    change paste TL c z ⟨ix, _⟩ = c ⟨ix, hx⟩
    simp [paste, hx]
  apply hz
  have entry : ((s.restriction (hLV.trans hVW)).mapState η).val
      ((basisEquiv s hi hb).symm (paste TL a z)) ((basisEquiv s hi hb).symm (paste TL b z)) =
      (σ.state (H.regionSites (s.map '' L) hb)).val (paste TL a z) (paste TL b z) := by
    rw [LEq, fromPhysical, reindex_entry, Equiv.symm_symm, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have vanish : ((s.restriction (hLV.trans hVW)).mapState η).val
      ((basisEquiv s hi hb).symm (paste TL a z)) ((basisEquiv s hi hb).symm (paste TL b z)) = 0 :=
    zero _ _ fun h => hab ((congrArg φ (label a)).symm.trans (h.trans (congrArg φ (label b))))
  exact entry.symm.trans vanish

end Source

/-! ### The labeled half-collars of a bridge -/
section Bridge
open _root_.ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar TameStateFamily GeometricCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ}
  {H : AmbientSpinSystem.{0,u} (Ambient d)} (σ : GlobalState H.siteBasis)
  (p : Point b R) {a r : ℝ} (ha : 0≤a) (haR : a<R) (hr : 0<r) (hrR : r≤R) (ends : Bool → Set N)
local notation "host" => workingSource H p a ha haR
local notation "K" => occurrence p a
local notation "V" => visibleRegion b a
local notation "W" => witnessRegion b a (2*r)

/-- The separate sector against the global reference is empty when one
tested branch of the witness collar lifts `ix` to the labeled half-collar
`i` and lifts `iy` outside the original source, while that half-collar also
carries `iy`. -/
theorem not_globalSeparateSectorNonempty (i : Bool) (q : ReferenceQuery host univ W R r)
    {T : Finset H.Site} {ix iy : H.Site} (hx : ix ∈ T) (hy : iy ∈ T)
    (inBall : ∀ j ∈ T, H.position j ∈ ball q.center r)
    (inK : ∀ j ∈ T, H.position j ∈ (host).map '' K (ends i))
    (original : q.branch.section ⟨H.position ix, inBall ix hx⟩ ∈ K (ends i))
    (copy : q.branch.section ⟨H.position iy, inBall iy hy⟩ ∉ V)
    (φ : H.siteBasis ix → H.siteBasis iy)
    (record : ∀ c : Basis H.siteBasis T, c ⟨iy, hy⟩ ≠ φ (c ⟨ix, hx⟩) → (σ.state T).val c c = 0)
    (c₀ c₁ : Basis H.siteBasis T) (differ : φ (c₀ ⟨ix, hx⟩) ≠ φ (c₁ ⟨ix, hx⟩))
    (coherent : (σ.state T).val c₀ c₁ ≠ 0) :
    ¬GlobalSeparateSectorNonempty σ p ha haR hr hrR ends := by
  rintro ⟨emb, ρ, convex, densities⟩
  exact sector_false_of_copy host σ
    (visibleRegion_subset_witnessRegion b a (mul_pos (by norm_num : (0:ℝ)<2) hr))
    (occurrence_visible p a (ends i)) (emb i) (source_bounded_image host _) hrR q hx hy inBall inK
    original (fun h => copy (occurrence_visible p a (ends i) h)) φ record c₀ c₁ differ coherent ρ
    convex (densities i)

/-- Under the same occurrence data the joint sector is empty as well. -/
theorem not_globalJointSectorNonempty (i : Bool) (q : ReferenceQuery host univ W R r)
    {T : Finset H.Site} {ix iy : H.Site} (hx : ix ∈ T) (hy : iy ∈ T)
    (inBall : ∀ j ∈ T, H.position j ∈ ball q.center r)
    (inK : ∀ j ∈ T, H.position j ∈ (host).map '' K (ends i))
    (original : q.branch.section ⟨H.position ix, inBall ix hx⟩ ∈ K (ends i))
    (copy : q.branch.section ⟨H.position iy, inBall iy hy⟩ ∉ V)
    (φ : H.siteBasis ix → H.siteBasis iy)
    (record : ∀ c : Basis H.siteBasis T, c ⟨iy, hy⟩ ≠ φ (c ⟨ix, hx⟩) → (σ.state T).val c c = 0)
    (c₀ c₁ : Basis H.siteBasis T) (differ : φ (c₀ ⟨ix, hx⟩) ≠ φ (c₁ ⟨ix, hx⟩))
    (coherent : (σ.state T).val c₀ c₁ ≠ 0) :
    ¬GlobalJointSectorNonempty σ p ha haR hr hrR ends := fun joint =>
  not_globalSeparateSectorNonempty σ p ha haR hr hrR ends i q hx hy inBall inK original copy φ
    record c₀ c₁ differ coherent joint.separate

end Bridge

end ExtendibilityPaper.SectionNine.ExteriorObstruction

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ExteriorObstruction.global_reference,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.sector_false_of_copy,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.not_globalSeparateSectorNonempty,
      ``ExtendibilityPaper.SectionNine.ExteriorObstruction.not_globalJointSectorNonempty] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
