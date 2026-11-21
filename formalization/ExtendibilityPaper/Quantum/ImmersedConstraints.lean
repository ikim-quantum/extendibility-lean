import ExtendibilityPaper.Quantum.ImmersedConstraintsReference

/-!
# Local quantum constraints on immersed source regions

Every admitted embedded ball section is tested as its own source branch.
Visible states arise from one positive normalized witness on the specified
outer source region. Neither an outer witness nor a pure witness is assumed
to exist merely because local data were supplied.
-/

noncomputable section

namespace ExtendibilityPaper.ImmersedConstraints

universe u v w

variable {E : Type u} [MetricSpace E] [ProperSpace E]
variable {H : AmbientSpinSystem.{u,v} E} {P : Type w}
  [TopologicalSpace P] [CompactSpace P]

/-- A reference test remembers its embedded source branch, full geometric
containment in the witness region, and original physical data-ball admission. -/
structure ReferenceQuery (s : Source H P) (U : Set E) (W : Set P) (R r : ℝ) where
  center : E
  branch : BallSection s center r
  patch_subset : branch.patch ⊆ W
  data_admitted : Metric.ball center R ⊆ U

variable (s : Source H P) {U : Set E} {R r : ℝ} (data : BallDataOn H U R)

/-- Actual finite occurrence constraints, one for every admitted source section. -/
def constraints (W : Set P) (r : ℝ) (hr : r ≤ R) :
    LocalConstraints s.localBasis (s.regionSites W) (ReferenceQuery s U W R r) where
  patch q := s.regionSites q.branch.patch
  patch_subset q := s.regionSites_mono q.patch_subset
  reference q := q.branch.reference data hr q.data_admitted

def IsConsistentOn (W : Set P) (r : ℝ) (hr : r ≤ R) (ρ : s.RegionState W) : Prop :=
  (constraints s data W r hr).IsConsistent ρ

/-- The local equation is exactly the supplied physical reference density
after taking the source partial trace and the explicit branch coordinate change. -/
theorem IsConsistentOn.reference_equation {W : Set P} {hr : r ≤ R}
    {ρ : s.RegionState W} (hρ : IsConsistentOn s data W r hr ρ)
    (q : ReferenceQuery s U W R r) :
    q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState ρ) =
      data.reference r hr q.center q.data_admitted := by
  have h : (s.restriction q.patch_subset).mapState ρ =
      q.branch.reference data hr q.data_admitted := hρ q
  rw [h, q.branch.toPhysical_reference]

/-- These are the physical reference equations themselves, not weaker
coordinate-free consistency conditions. -/
theorem isConsistentOn_iff_reference_equations (W : Set P) (hr : r ≤ R)
    (ρ : s.RegionState W) :
    IsConsistentOn s data W r hr ρ ↔
      ∀ q : ReferenceQuery s U W R r,
        q.branch.toPhysical.mapState ((s.restriction q.patch_subset).mapState ρ) =
          data.reference r hr q.center q.data_admitted := by
  constructor
  · exact fun h q => h.reference_equation s data q
  · intro h q
    have hh := congrArg q.branch.fromPhysical.mapState (h q)
    rw [q.branch.fromPhysical_toPhysical] at hh
    exact hh

/-- Restricting the witness retains every test whose entire source branch
remains in the smaller source region. -/
theorem IsConsistentOn.restrict {V W : Set P} {hr : r ≤ R} {ρ : s.RegionState W}
    (hρ : IsConsistentOn s data W r hr ρ) (hVW : V ⊆ W) :
    IsConsistentOn s data V r hr ((s.restriction hVW).mapState ρ) := by
  intro q
  let q' : ReferenceQuery s U W R r :=
    ⟨q.center, q.branch, q.patch_subset.trans hVW, q.data_admitted⟩
  have hq := hρ q'
  change (s.restriction q.patch_subset).mapState ((s.restriction hVW).mapState ρ) = _
  rw [s.restriction_trans]
  exact hq

/-- A visible occurrence state needs one actual positive outer witness. -/
def informationConvexOn (V W : Set P) (hVW : V ⊆ W) (r : ℝ) (hr : r ≤ R) :
    StateSet (s.RegionBasis V) :=
  (constraints s data W r hr).informationConvex (s.regionSites_mono hVW)

theorem mem_informationConvexOn_iff (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R)
    (ρ : s.RegionState V) :
    ρ ∈ informationConvexOn s data V W hVW r hr ↔
      ∃ σ : s.RegionState W,
        IsConsistentOn s data W r hr σ ∧ (s.restriction hVW).mapState σ = ρ := Iff.rfl

theorem informationConvexOn_convex (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R) :
    (informationConvexOn s data V W hVW r hr).IsConvex :=
  (constraints s data W r hr).informationConvex_convex (s.regionSites_mono hVW)

/-- Nonemptiness is equivalent to existence of a positive consistent witness;
it is not inferred from the local data or the reference list. -/
theorem informationConvexOn_nonempty_iff (V W : Set P) (hVW : V ⊆ W) (hr : r ≤ R) :
    (informationConvexOn s data V W hVW r hr).Nonempty ↔
      ∃ σ : s.RegionState W, IsConsistentOn s data W r hr σ :=
  (constraints s data W r hr).informationConvex_nonempty_iff (s.regionSites_mono hVW)

theorem informationConvexOn_restrict_visible {V W Z : Set P}
    (hVW : V ⊆ W) (hZV : Z ⊆ V) (hr : r ≤ R) (ρ : s.RegionState V)
    (hρ : ρ ∈ informationConvexOn s data V W hVW r hr) :
    (s.restriction hZV).mapState ρ ∈
      informationConvexOn s data Z W (hZV.trans hVW) r hr := by
  obtain ⟨σ, hσ, rfl⟩ := hρ
  exact ⟨σ, hσ, (s.restriction_trans hZV hVW σ).symm⟩

/-- A larger outer source witness can be restricted to a smaller one while
retaining its full remaining geometric reference family. -/
theorem informationConvexOn_mono_host {V W Z : Set P}
    (hVW : V ⊆ W) (hWZ : W ⊆ Z) (hr : r ≤ R) :
    informationConvexOn s data V Z (hVW.trans hWZ) r hr ⊆
      informationConvexOn s data V W hVW r hr := by
  rintro ρ ⟨σ, hσ, rfl⟩
  exact ⟨(s.restriction hWZ).mapState σ, IsConsistentOn.restrict s data hσ hWZ,
    s.restriction_trans hVW hWZ σ⟩

/-- A reference branch has at most one visible state, even when there is no
consistent positive outer witness at all. -/
theorem reference_informationConvexOn_subsingleton {W : Set P} (hr : r ≤ R)
    (q : ReferenceQuery s U W R r) :
    (informationConvexOn s data q.branch.patch W q.patch_subset r hr).Subsingleton :=
  (constraints s data W r hr).reference_informationConvex_subsingleton q

/-- The full compact source as the literal complete occurrence system. -/
def fullConstraints (r : ℝ) (hr : r ≤ R) :
    LocalConstraints s.localBasis s.allSites (ReferenceQuery s U Set.univ R r) where
  patch q := s.regionSites q.branch.patch
  patch_subset q := s.regionSites_subset_all q.branch.patch
  reference q := q.branch.reference data hr q.data_admitted

def IsConsistent (r : ℝ) (hr : r ≤ R) (ρ : s.State) : Prop :=
  (fullConstraints s data r hr).IsConsistent ρ

/-- Information convex readout from one full positive occurrence witness. -/
def informationConvex (V : Set P) (r : ℝ) (hr : r ≤ R) : StateSet (s.RegionBasis V) :=
  (fullConstraints s data r hr).informationConvex (s.regionSites_subset_all V)

theorem mem_informationConvex_iff (V : Set P) (hr : r ≤ R) (ρ : s.RegionState V) :
    ρ ∈ informationConvex s data V r hr ↔
      ∃ σ : s.State, IsConsistent s data r hr σ ∧ (s.readout V).mapState σ = ρ := Iff.rfl

theorem informationConvex_convex (V : Set P) (hr : r ≤ R) :
    (informationConvex s data V r hr).IsConvex :=
  (fullConstraints s data r hr).informationConvex_convex (s.regionSites_subset_all V)

theorem informationConvex_nonempty_iff (V : Set P) (hr : r ≤ R) :
    (informationConvex s data V r hr).Nonempty ↔ ∃ σ : s.State, IsConsistent s data r hr σ :=
  (fullConstraints s data r hr).informationConvex_nonempty_iff (s.regionSites_subset_all V)

end ExtendibilityPaper.ImmersedConstraints
