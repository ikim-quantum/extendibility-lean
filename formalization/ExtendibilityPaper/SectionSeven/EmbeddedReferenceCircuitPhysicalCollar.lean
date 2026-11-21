import ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

/-!
# Uniqueness for the information convex set on the original occurrences

Manuscript reference: Proposition `prop:ball-unique-0`, for `IC(M, f₁)` of
Definition `def:ICS` on the spin occurrences of the source `M`.

`TameStateFamily.stateSet` is the library's `IC(M, f)`: densities on the
original occurrences of `M` that extend to a state on the open outer
`2r`-collar of the completed source, consistent on every embedded `r`-ball
section in that collar. When the collar is embedded, its image is
`Y⁺ = B_{2r}(f(M))`, every reference ball inside `Y⁺` lifts to a section, and
the set is identified with the domain information convex set of `Y ⊆ Y⁺`.
Hence the embedded isotopy of Proposition `prop:ball-unique-0`, with gates at
the reference radius, gives at most one state in `IC(M, f₁)`.

The completed source of width `a` is a legitimate finite source only for `a`
below a tame radius of the endpoint, and the open `2r`-collar needs `2r ≤ a`.
The statement for `TameStateFamily.stateSet` therefore takes an endpoint
presentation that is tame at the data radius. The slices of the isotopy are
only assumed tame at `r`. The statement for an arbitrary extension source
makes no such assumption.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open Geometry Geometry.TameParameterSpace Geometry.MicroRecipe Geometry.TameGrowth
open TameStateFamily ImmersedConstraints
open EmbeddedIsotopyUniqueness (range_isBounded completed_image_eq_thickening
  completed_image_subset_thickening thickening_subset_completed_image AsymmetricCurvatureBound)
open EmbeddedReferenceCircuit (informationConvexOn_subsingleton_of_embedded_isotopy)

universe u v w w'

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N}

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The visible region of the completed source maps onto the original image. -/
theorem completedMap_image_visibleRegion {R : ℝ} (p : Point b R) (a : ℝ) :
    p.completedMap a '' WorkingCollar.visibleRegion b a = range p.f.map := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (p.completedMap_original a x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, p.completedMap_original a x⟩

/-- **Compact exhaustion of the open outer collar.** Each point of the image
of the open `w`-collar has a neighbourhood inside the image of a closed
collar of smaller width. -/
theorem witnessRegion_exhaustion {R : ℝ} (p : Point b R) {a w : ℝ} (hwa : w ≤ a) :
    ∀ x ∈ p.completedMap a '' WorkingCollar.witnessRegion b a w,
      ∃ K ⊆ WorkingCollar.witnessRegion b a w, IsCompact K ∧ p.completedMap a '' K ∈ 𝓝 x := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (completed_image_subset_thickening p a w hx)
  have hδw : (dist x y + w)/2 < w := by linarith
  have hδ : dist x y < (dist x y + w)/2 := by linarith
  refine ⟨{z : WorkingCollar.Completion b a | -((dist x y + w)/2) ≤ z.val.2}, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : -((dist x y + w)/2) ≤ z.val.2 := hz
    change -w < z.val.2
    linarith
  · have hcl : IsClosed {z : WorkingCollar.Completion b a |
        -((dist x y + w)/2) ≤ z.val.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val)
    exact hcl.isCompact
  · have hsub : thickening ((dist x y + w)/2) (range p.f.map) ⊆
        p.completedMap a '' {z : WorkingCollar.Completion b a |
          -((dist x y + w)/2) ≤ z.val.2} :=
      (thickening_subset_completed_image p (by linarith : (dist x y + w)/2 ≤ a)).trans
        (image_mono (fun z hz =>
          show -((dist x y + w)/2) ≤ z.val.2 from le_of_lt hz))
    exact Filter.mem_of_superset
      (isOpen_thickening.mem_nhds (mem_thickening_iff.mpr ⟨y, hy, hδ⟩)) hsub

section Collar

variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}
variable {dataR r micro : ℝ}

/-- **The library's `IC(M, f)` in physical coordinates.** For an endpoint
whose open outer `2r`-collar is embedded, uniqueness in the domain
information convex set of `Y ⊆ Y⁺ = B_{2r}(Y)` gives uniqueness in the
visible coordinates of the completed source. -/
theorem rawStateSet_subsingleton_of_physical (data : BallDataOn H U dataR)
    (p : Point b dataR) {a : ℝ} (ha : 0 ≤ a) (haR : a < dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) (hw : 2*r < a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a (2*r)))
    (hphys : (data.informationConvexOn (range p.f.map) (thickening (2*r) (range p.f.map))
      (range_isBounded p) (range_isBounded p).thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton) :
    (rawStateSet data a ha haR hr hrR hw p).Subsingleton :=
  informationConvexOn_subsingleton_of_image (workingSource H p a ha haR) data hrR hemb
    (WorkingCollar.visibleRegion_subset_witnessRegion b a (by positivity))
    (WorkingCollar.witnessRegion_isOpen b a (2*r)) (witnessRegion_exhaustion p hw.le)
    (range_isBounded p) (range_isBounded p).thickening
    (self_subset_thickening (by positivity) _)
    (completedMap_image_visibleRegion p a) (completed_image_eq_thickening p hw.le) hphys

/-- The same on the original occurrences of `M`. -/
theorem stateSet_subsingleton_of_physical (data : BallDataOn H U dataR)
    (p : Point b dataR) {a : ℝ} (ha : 0 ≤ a) (haR : a < dataR) (hr : 0 < r)
    (hrR : r ≤ dataR) (hw : 2*r < a)
    (hemb : InjOn (p.completedMap a) (WorkingCollar.witnessRegion b a (2*r)))
    (hphys : (data.informationConvexOn (range p.f.map) (thickening (2*r) (range p.f.map))
      (range_isBounded p) (range_isBounded p).thickening
      (self_subset_thickening (by positivity) _) r hrR).Subsingleton) :
    (stateSet data a ha haR hr hrR hw p).Subsingleton :=
  (coordinateIso data a ha haR hr hrR hw p).subsingleton_iff.mp
    (rawStateSet_subsingleton_of_physical data p ha haR hr hrR hw hemb hphys)

/-- **Uniqueness on balls for an arbitrary extension source** (manuscript
Proposition `prop:ball-unique-0`). `s` is any finite source with regions
`V ⊆ W` whose images are `Y = f₁(M)` and `Y⁺ = B_{2r}(Y)`. `W` is open, the
source map is injective on it, and its image is exhausted by images of
compact subsets. Under the hypotheses of the embedded isotopy, with gates at
the reference radius `r`, the information convex set of `V` with witnesses on
`W` has at most one state. No slice is assumed tame at a radius above `r`. -/
theorem extensionSource_subsingleton_of_embedded_isotopy
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (F : unitInterval → ImmersedRegion d M N)
    (hcont : Continuous (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : ∀ t, Function.Injective (F t).map)
    (hemb : ∀ t, InjOn (WorkingCollar.extendedMap (F t) (normal t) (2*r))
      (WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r)))
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U)
    {P : Type w'} [TopologicalSpace P] [CompactSpace P] (s : Source H P) {V W : Set P}
    (hVW : V ⊆ W) (hWo : IsOpen W) (hW : InjOn s.map W)
    (hexh : ∀ x ∈ s.map '' W, ∃ K ⊆ W, IsCompact K ∧ s.map '' K ∈ 𝓝 x)
    (hV : s.map '' V = range (F 1).map)
    (hWimage : s.map '' W = thickening (2*r) (range (F 1).map)) :
    (informationConvexOn s data V W hVW r hrR).Subsingleton :=
  informationConvexOn_subsingleton_of_image s data hrR hW hVW hWo hexh
    (isCompact_range (F 1).map.contMDiff.continuous).isBounded
    (isCompact_range (F 1).map.contMDiff.continuous).isBounded.thickening
    (self_subset_thickening (by positivity) _) hV hWimage
    (informationConvexOn_subsingleton_of_embedded_isotopy data hr hrR hmicro hmicroMax hΓ hD F
      hcont normal hcurv hcollar center hround hinj hemb hcontain hadm)

/-- **Uniqueness on balls for `IC(M, f₁)` on the original occurrences**
(manuscript Proposition `prop:ball-unique-0`). The isotopy satisfies the
hypotheses of `informationConvexOn_subsingleton_of_embedded_isotopy` at the
reference radius `r`. `p₁` presents the endpoint as a region tame at the data
radius, so that its completed source of width `a > 2r` is a finite source.
Then `TameStateFamily.stateSet`, the set of densities on the original
occurrences of `M` with an `r`-consistent extension to the open outer
`2r`-collar, has at most one state. -/
theorem stateSet_subsingleton_of_embedded_isotopy
    (data : BallDataOn H U dataR)
    (hr : 0 < r) (hrR : r ≤ dataR) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    {Γ : Set (Configuration (Ambient d))}
    (hΓ : standardScheduledConfigurations d micro r ⊆ Γ)
    (hD : Admission.IsReferenceExtendible data Γ)
    (F : unitInterval → ImmersedRegion d M N)
    (hcont : Continuous (fun x : unitInterval × M => (F x.1).map x.2))
    (normal : ∀ t, (F t).UnitNormal)
    (hcurv : ∀ t, AsymmetricCurvatureBound (F t) (normal t) r)
    (hcollar : ∀ t, Nonempty ((F t).InnerNormalCollar (normal t) r))
    (center : Ambient d) (hround : range (F 0).map = closedBall center r)
    (hinj : ∀ t, Function.Injective (F t).map)
    (hemb : ∀ t, InjOn (WorkingCollar.extendedMap (F t) (normal t) (2*r))
      (WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r)))
    (hcontain : ∀ t, WorkingCollar.extendedMap (F t) (normal t) (2*r) ''
        WorkingCollar.witnessRegion (F t).boundary (2*r) (2*r) ⊆
      WorkingCollar.extendedMap (F 1) (normal 1) (2*r) ''
        WorkingCollar.witnessRegion (F 1).boundary (2*r) (2*r))
    (hadm : ∀ c, ball c r ⊆ thickening (2*r) (range (F 1).map) → ball c dataR ⊆ U)
    (p₁ : Point b dataR) (hp₁ : p₁.f = F 1) {a : ℝ} (ha : 0 ≤ a) (haR : a < dataR)
    (hw : 2*r < a) :
    (stateSet data a ha haR hr hrR hw p₁).Subsingleton := by
  have hb : (F 1).boundary = b := by
    rw [← hp₁]
    exact p₁.boundary_eq
  subst hb
  have hphys := informationConvexOn_subsingleton_of_embedded_isotopy data hr hrR hmicro
    hmicroMax hΓ hD F hcont normal hcurv hcollar center hround hinj hemb hcontain hadm
  let q : Point (F 1).boundary r :=
    { f := F 1
      boundary_eq := rfl
      normal := normal 1
      positive := hr
      curvature := (hcurv 1).curvatureBound hr
      collar_exists := hcollar 1 }
  have hq : p₁.restrictScale hr hrR = q := Point.eq_of_immersion_eq _ _ hp₁
  have hmap : p₁.completedMap (2*r) = q.completedMap (2*r) := by
    rw [← hq]
    rfl
  have hemb₁ : InjOn (p₁.completedMap a)
      (WorkingCollar.witnessRegion (F 1).boundary a (2*r)) := by
    rw [← WorkingCollar.inclusion_image_witnessRegion (F 1).boundary hw.le le_rfl]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [p₁.completedMap_inclusion hw.le, p₁.completedMap_inclusion hw.le, hmap] at hxy
    exact congrArg _ (hemb 1 hx hy hxy)
  apply stateSet_subsingleton_of_physical data p₁ ha haR hr hrR hw hemb₁
  exact domain_subsingleton_congr data hrR (by rw [hp₁]) (by rw [hp₁]) _ _ _ _ _ _ hphys

end Collar

end ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.witnessRegion_exhaustion,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.rawStateSet_subsingleton_of_physical,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.stateSet_subsingleton_of_physical,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.extensionSource_subsingleton_of_embedded_isotopy,
      ``ExtendibilityPaper.SectionSeven.EmbeddedReferenceCircuitPhysical.stateSet_subsingleton_of_embedded_isotopy] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
