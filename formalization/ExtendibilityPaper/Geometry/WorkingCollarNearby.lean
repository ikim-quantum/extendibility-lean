import ExtendibilityPaper.Geometry.WorkingCollarNearbySupport

/-!
# Jointly continuous lifts of nearby physical maps

The product with the original source remembers the source sheet. Compactness
then gives one inverse neighborhood of the whole original graph and one open
neighborhood in the compact-open space of physical maps.
-/

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry

/-- A constructed inverse family near a compact source map, including the
open source neighborhood on which the choice of sheet is unique. -/
structure NearbyMapLift
    {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Y) (initial : C(A, X)) (base : C(A, Y)) (margin : Set X) where
  maps : Set C(A, Y)
  open_maps : IsOpen maps
  base_mem : base ∈ maps
  source : Set (A × X)
  open_source : IsOpen source
  original_mem : ∀ x, (x, initial x) ∈ source
  source_margin : ∀ p ∈ source, p.2 ∈ margin
  source_injective : ∀ x, InjOn F {z | (x, z) ∈ source}
  lift : maps × A → X
  continuous_lift : Continuous lift
  lift_mem : ∀ p, (p.2, lift p) ∈ source
  physical : ∀ p, F (lift p) = p.1.val p.2
  base_lift : ∀ x, lift (⟨base, base_mem⟩, x) = initial x

namespace NearbyMapLift

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
variable {F : X → Y} {initial : C(A, X)} {base : C(A, Y)} {margin : Set X}

theorem unique (L : NearbyMapLift F initial base margin) (q : L.maps) (x : A)
    (z : X) (hz : (x, z) ∈ L.source) (hFz : F z = q.val x) :
    z = L.lift (q, x) :=
  L.source_injective x hz (L.lift_mem (q, x)) (hFz.trans (L.physical (q, x)).symm)

def map (L : NearbyMapLift F initial base margin) (q : L.maps) : C(A, X) :=
  ⟨fun x => L.lift (q, x), L.continuous_lift.comp (continuous_const.prodMk continuous_id)⟩

theorem continuous_map (L : NearbyMapLift F initial base margin) : Continuous L.map :=
  ContinuousMap.continuous_of_continuous_uncurry _ L.continuous_lift

@[simp] theorem map_base (L : NearbyMapLift F initial base margin) :
    L.map ⟨base, L.base_mem⟩ = initial := by
  ext x
  exact L.base_lift x

theorem map_margin (L : NearbyMapLift F initial base margin) (q : L.maps) (x : A) :
    L.map q x ∈ margin := L.source_margin _ (L.lift_mem (q, x))

end NearbyMapLift

/-- The compact-source inverse construction uses only genuine local charts
and local injectivity, and supplies a jointly continuous family of lifts. -/
theorem nonempty_nearbyMapLift
    {A X Y : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (F : X → Y) (hF : Continuous F) (hloc : IsLocallyInjective F)
    (initial : C(A, X)) (base : C(A, Y)) (hbase : ∀ x, F (initial x) = base x)
    (hchart : ∀ x, ∃ e : OpenPartialHomeomorph X Y,
      initial x ∈ e.source ∧ (F : X → Y) = e)
    (margin : Set X) (hmargin : IsOpen margin) (himargin : ∀ x, initial x ∈ margin) :
    Nonempty (NearbyMapLift F initial base margin) := by
  classical
  cases isEmpty_or_nonempty A with
  | inl h =>
    let := h
    exact ⟨{
      maps := univ
      open_maps := isOpen_univ
      base_mem := mem_univ _
      source := univ
      open_source := isOpen_univ
      original_mem := fun x => isEmptyElim x
      source_margin := fun p => isEmptyElim p.1
      source_injective := fun x => isEmptyElim x
      lift := fun p => isEmptyElim p.2
      continuous_lift := continuous_of_discreteTopology
      lift_mem := fun p => isEmptyElim p.2
      physical := fun p => isEmptyElim p.2
      base_lift := fun x => isEmptyElim x }⟩
  | inr h =>
    let := h
    let : Nonempty X := Nonempty.map initial h
    let Ψ : A × X → A × Y := fun p => (p.1, F p.2)
    have hΨ : Continuous Ψ := continuous_fst.prodMk (hF.comp continuous_snd)
    have hiΨ : IsLocallyInjective Ψ := by
      rintro ⟨x, z⟩
      obtain ⟨U, hU, hzU, hiU⟩ := hloc z
      refine ⟨univ ×ˢ U, isOpen_univ.prod hU, ⟨mem_univ _, hzU⟩, ?_⟩
      intro p hp q hq hpq
      have hpair : (p.1, F p.2) = (q.1, F q.2) := hpq
      exact Prod.ext (Prod.mk.inj hpair).1 (hiU hp.2 hq.2 (Prod.mk.inj hpair).2)
    let K := range (fun x : A => (x, initial x))
    have hK : IsCompact K := isCompact_range (continuous_id.prodMk initial.continuous)
    have hKi : InjOn Ψ K := by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      have he : x = y := congrArg Prod.fst hxy
      subst y
      rfl
    have hKchart : ∀ p ∈ K, ∃ e : OpenPartialHomeomorph (A × X) (A × Y),
        p ∈ e.source ∧ (Ψ : A × X → A × Y) = e := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨e, hx, he⟩ := hchart x
      refine ⟨(OpenPartialHomeomorph.refl A).prod e, ⟨mem_univ _, hx⟩, ?_⟩
      funext p
      exact Prod.ext rfl (congrFun he p.2)
    obtain ⟨e, hKe, he, heS⟩ := exists_openPartialHomeomorph_near_compact hΨ hiΨ hK hKi
      hKchart (isOpen_univ.prod hmargin)
      (show K ⊆ univ ×ˢ margin from by rintro _ ⟨x, rfl⟩; exact ⟨mem_univ _, himargin x⟩)
    let V : Set (C(A, Y) × A) := {p | (p.2, p.1 p.2) ∈ e.target}
    have hV : IsOpen V := e.open_target.preimage (continuous_snd.prodMk continuous_eval)
    have hbaseV : ({base} : Set C(A, Y)) ×ˢ univ ⊆ V := by
      rintro ⟨q, x⟩ ⟨hq, _⟩
      obtain rfl := mem_singleton_iff.mp hq
      have hx := e.map_source (hKe (mem_range_self x))
      change e (x, initial x) ∈ e.target at hx
      rw [← he] at hx
      change (x, q x) ∈ e.target
      simpa only [Ψ, hbase] using hx
    obtain ⟨Ω, T, hΩ, _, hbaseΩ, hT, hΩT⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hV hbaseV
    have hΩtarget (q : Ω) (x : A) : (x, q.val x) ∈ e.target := by
      change (q.val, x) ∈ V
      exact hΩT ⟨q.property, hT (mem_univ x)⟩
    let L : Ω × A → X := fun p => (e.symm (p.2, p.1.val p.2)).2
    have hLc : Continuous L := by
      apply continuous_snd.comp
      apply e.continuousOn_symm.comp_continuous
        (continuous_snd.prodMk (continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      exact fun p => hΩtarget p.1 p.2
    have hright (p : Ω × A) :
        (e.symm (p.2, p.1.val p.2)).1 = p.2 ∧ F (L p) = p.1.val p.2 := by
      have hh := e.right_inv (hΩtarget p.1 p.2)
      rw [← he] at hh
      exact Prod.mk.inj hh
    have hLmem (p : Ω × A) : (p.2, L p) ∈ e.source := by
      have hh := e.map_target (hΩtarget p.1 p.2)
      change ((e.symm (p.2, p.1.val p.2)).1, L p) ∈ e.source at hh
      rw [(hright p).1] at hh
      exact hh
    have hbase_mem : base ∈ Ω := hbaseΩ (mem_singleton base)
    refine ⟨{
      maps := Ω
      open_maps := hΩ
      base_mem := hbase_mem
      source := e.source
      open_source := e.open_source
      original_mem := fun x => hKe (mem_range_self x)
      source_margin := fun p hp => (heS hp).2
      source_injective := ?_
      lift := L
      continuous_lift := hLc
      lift_mem := hLmem
      physical := fun p => (hright p).2
      base_lift := ?_ }⟩
    · intro x z hz w hw hzw
      have hh : e (x, z) = e (x, w) := by rw [← he]; exact Prod.ext rfl hzw
      exact congrArg Prod.snd (e.injOn hz hw hh)
    · intro x
      have hx := e.left_inv (hKe (mem_range_self x))
      have hb : e (x, initial x) = (x, base x) := by
        rw [← he]
        exact Prod.ext rfl (hbase x)
      rw [hb] at hx
      exact congrArg Prod.snd hx

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

namespace WorkingCollar

/-- The original source as a bundled continuous map into its completion. -/
def originalContinuous (b : SmoothBoundary d M N) (a : ℝ) : C(M, Completion b a) :=
  ⟨original b a, continuous_original b a⟩

end WorkingCollar

namespace TameParameterSpace.Point

variable [IsManifold (𝓡 (d - 1)) ∞ N]
variable [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]

/-- The actual compact working completion lifts every sufficiently close
continuous physical map, jointly continuously and with a fixed choice of sheet. -/
theorem nonempty_nearbyLift (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R) (δ : ℝ) (hδ : 0 < δ) :
    Nonempty (NearbyMapLift (p.completedMap a) (WorkingCollar.originalContinuous b a)
      p.mapContinuous {z | -δ < z.val.2}) := by
  apply nonempty_nearbyMapLift (p.completedMap a) (p.continuous_completedMap a)
    (p.completedMap_isLocallyInjective a ha.le haR)
    (WorkingCollar.originalContinuous b a) p.mapContinuous
  · intro x
    exact p.completedMap_original a x
  · intro x
    obtain ⟨r, hr, e, hx, he, ht, hsource⟩ := p.exists_original_ball_chart a ha haR δ hδ x
    exact ⟨e, hx, he⟩
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · intro x
    change -δ < 0
    linarith

/-- A chosen nearby inverse family, whose neighborhood and continuity are
proved by `nonempty_nearbyLift`. -/
def nearbyLift (p : Point b R)
    (a : ℝ) (ha : 0 < a) (haR : a < R) (δ : ℝ) (hδ : 0 < δ) :
    NearbyMapLift (p.completedMap a) (WorkingCollar.originalContinuous b a)
      p.mapContinuous {z | -δ < z.val.2} :=
  Classical.choice (p.nonempty_nearbyLift a ha haR δ hδ)

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry
