import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic

/-!
# Linking interiors of embedded spheres

The manuscript defines the interior of an embedded sphere `f : S^{d-1} → ℝ^d` as the set of
points off `f(S)` with nonzero linking number, i.e. nonzero Brouwer degree of the Gauss map
`y ↦ (f y - x)/‖f y - x‖`. Mathlib has no integer degree, so we formalize this in two ways:

* `SphereDegree F`: an abstract degree interface (homotopy invariance, constants have degree
  `0`, homeomorphisms have nonzero degree). All results hold for any such degree theory; the
  true Brouwer degree is one (homeomorphisms of the sphere have degree `±1`).
  `linkingInterior` is the resulting interior.
* `homotopyInterior`: the surrogate "the Gauss map is not nullhomotopic".

We prove that nullhomotopic Gauss maps lie outside both sets, that Gauss maps homotopic to a
homeomorphism lie inside both, a dichotomy lemma identifying the two sets, invariance under
reparametrization, and that the Gauss map is nullhomotopic whenever the component of the
complement of the image containing `x` is unbounded.
-/

noncomputable section
open Set Topology unitInterval

namespace ExtendibilityPaper.Geometry.MicroRecipe

/-- The unit sphere of a normed space. -/
abbrev Sph (F : Type*) [NormedAddCommGroup F] : Type _ := {v : F // ‖v‖ = 1}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The underlying continuous map of a homeomorphism. -/
def _root_.Homeomorph.toContinuousMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : C(A, B) :=
  ⟨e, e.continuous⟩

@[simp] theorem _root_.Homeomorph.toContinuousMap_apply {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (a : A) : e.toContinuousMap a = e a := rfl

/-- An abstract integer degree for self-maps of the unit sphere of `F`. The true Brouwer
degree has all these properties: it is a homotopy invariant, constant maps have degree `0`,
and homeomorphisms of the sphere have degree `±1`, hence nonzero. -/
structure SphereDegree (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- The degree of a self-map of the sphere. -/
  deg : C(Sph F, Sph F) → ℤ
  homotopy_inv : ∀ {f g : C(Sph F, Sph F)}, f.Homotopic g → deg f = deg g
  const_zero : ∀ v : Sph F, deg (ContinuousMap.const _ v) = 0
  homeo_ne_zero : ∀ h : Sph F ≃ₜ Sph F, deg h.toContinuousMap ≠ 0

section Interior

variable {X : Type*} [TopologicalSpace X]

/-- Linking interior relative to an abstract degree `D` and a parametrization `κ : X ≃ₜ Sph F`:
points off the image whose Gauss map has nonzero degree. -/
def linkingInterior (D : SphereDegree F) (f : C(X, F)) (κ : X ≃ₜ Sph F) : Set F :=
  {x | ∃ h : ∀ p, f p ≠ x, D.deg ((gaussMap f x h).comp κ.symm.toContinuousMap) ≠ 0}

/-- Homotopy surrogate for the interior: points off the image whose Gauss map is not
nullhomotopic. -/
def homotopyInterior (f : C(X, F)) : Set F :=
  {x | ∃ h : ∀ p, f p ≠ x, ¬ (gaussMap f x h).Nullhomotopic}

/-- A homeomorphism of the sphere is not nullhomotopic. -/
theorem homeo_not_nullhomotopic [FiniteDimensional ℝ F] (e : Sph F ≃ₜ Sph F) :
    ¬ e.toContinuousMap.Nullhomotopic := by
  intro h
  apply not_nullhomotopic_id_sphere (F := F)
  have h2 := h.comp_right e.symm.toContinuousMap
  have : e.symm.toContinuousMap.comp e.toContinuousMap = ContinuousMap.id _ := by
    ext p; simp
  rwa [this] at h2

/-- The degree of a nullhomotopic map is zero. -/
theorem SphereDegree.deg_eq_zero_of_nullhomotopic (D : SphereDegree F)
    {g : C(Sph F, Sph F)} (hg : g.Nullhomotopic) : D.deg g = 0 := by
  obtain ⟨v, hv⟩ := hg
  rw [D.homotopy_inv hv, D.const_zero]

variable (D : SphereDegree F) (f : C(X, F)) (κ : X ≃ₜ Sph F)

/-- If the Gauss map is nullhomotopic, `x` is not in the linking interior. -/
theorem not_mem_linkingInterior_of_nullhomotopic {x : F} (h : ∀ p, f p ≠ x)
    (hn : (gaussMap f x h).Nullhomotopic) : x ∉ linkingInterior D f κ := by
  rintro ⟨h', hne⟩
  exact hne (D.deg_eq_zero_of_nullhomotopic (hn.comp_left _))

/-- If the Gauss map is nullhomotopic, `x` is not in the homotopy interior. -/
theorem not_mem_homotopyInterior_of_nullhomotopic {x : F} (h : ∀ p, f p ≠ x)
    (hn : (gaussMap f x h).Nullhomotopic) : x ∉ homotopyInterior f := by
  rintro ⟨h', hne⟩
  exact hne hn

/-- If the (reparametrized) Gauss map is homotopic to a homeomorphism, `x` is in the linking
interior for every degree. -/
theorem mem_linkingInterior_of_homotopic_homeo {x : F} (h : ∀ p, f p ≠ x)
    (e : Sph F ≃ₜ Sph F)
    (he : ((gaussMap f x h).comp κ.symm.toContinuousMap).Homotopic e.toContinuousMap) :
    x ∈ linkingInterior D f κ :=
  ⟨h, by rw [D.homotopy_inv he]; exact D.homeo_ne_zero e⟩

/-- If the (reparametrized) Gauss map is homotopic to a homeomorphism, `x` is in the homotopy
interior. -/
theorem mem_homotopyInterior_of_homotopic_homeo [FiniteDimensional ℝ F] {x : F}
    (h : ∀ p, f p ≠ x) (e : Sph F ≃ₜ Sph F)
    (he : ((gaussMap f x h).comp κ.symm.toContinuousMap).Homotopic e.toContinuousMap) :
    x ∈ homotopyInterior f := by
  refine ⟨h, fun hn => homeo_not_nullhomotopic e ?_⟩
  obtain ⟨v, hv⟩ := hn.comp_left κ.symm.toContinuousMap
  exact ⟨v, he.symm.trans hv⟩

/-- Dichotomy: if at every point off the image the Gauss map is either nullhomotopic or
homotopic (after `κ`) to a homeomorphism, then the linking interior (for any degree) equals
the homotopy interior, and both equal the set where the second alternative holds. -/
theorem linkingInterior_eq_homotopyInterior_of_dichotomy [FiniteDimensional ℝ F]
    (hd : ∀ (x : F) (h : ∀ p, f p ≠ x), (gaussMap f x h).Nullhomotopic ∨
      ∃ e : Sph F ≃ₜ Sph F,
        ((gaussMap f x h).comp κ.symm.toContinuousMap).Homotopic e.toContinuousMap) :
    linkingInterior D f κ = homotopyInterior f ∧
    homotopyInterior f = {x | ∃ h : ∀ p, f p ≠ x, ∃ e : Sph F ≃ₜ Sph F,
        ((gaussMap f x h).comp κ.symm.toContinuousMap).Homotopic e.toContinuousMap} := by
  have key : homotopyInterior f = {x | ∃ h : ∀ p, f p ≠ x, ∃ e : Sph F ≃ₜ Sph F,
        ((gaussMap f x h).comp κ.symm.toContinuousMap).Homotopic e.toContinuousMap} := by
    ext x
    constructor
    · rintro ⟨h, hn⟩
      rcases hd x h with h1 | ⟨e, he⟩
      · exact absurd h1 hn
      · exact ⟨h, e, he⟩
    · rintro ⟨h, e, he⟩
      exact mem_homotopyInterior_of_homotopic_homeo f κ h e he
  refine ⟨?_, key⟩
  ext x
  constructor
  · rintro ⟨h, hne⟩
    rcases hd x h with h1 | ⟨e, he⟩
    · exact absurd (D.deg_eq_zero_of_nullhomotopic (h1.comp_left _)) hne
    · exact mem_homotopyInterior_of_homotopic_homeo f κ h e he
  · intro hx
    rw [key] at hx
    obtain ⟨h, e, he⟩ := hx
    exact mem_linkingInterior_of_homotopic_homeo D f κ h e he

/-- The Gauss map of a precomposition is the precomposition of the Gauss map. -/
theorem gaussMap_comp_continuousMap {X' : Type*} [TopologicalSpace X'] (f : C(X, F)) (ρ : C(X', X)) (x : F)
    (h : ∀ p, f p ≠ x) :
    gaussMap (f.comp ρ) x (fun p => h (ρ p)) = (gaussMap f x h).comp ρ := rfl

/-- `homotopyInterior` is invariant under reparametrization by a homeomorphism. -/
theorem homotopyInterior_comp_homeo {X' : Type*} [TopologicalSpace X'] (f : C(X, F))
    (ρ : X' ≃ₜ X) : homotopyInterior (f.comp ρ.toContinuousMap) = homotopyInterior f := by
  ext x
  constructor
  · rintro ⟨h, hn⟩
    have h' : ∀ p, f p ≠ x := fun p => by
      simpa using h (ρ.symm p)
    refine ⟨h', fun hn' => hn ?_⟩
    exact hn'.comp_left ρ.toContinuousMap
  · rintro ⟨h, hn⟩
    refine ⟨fun p => h (ρ p), fun hn' => hn ?_⟩
    have := hn'.comp_left ρ.symm.toContinuousMap
    have e : (gaussMap (f.comp ρ.toContinuousMap) x (fun p => h (ρ p))).comp
        ρ.symm.toContinuousMap = gaussMap f x h := by
      ext p
      change ‖f (ρ (ρ.symm p)) - x‖⁻¹ • (f (ρ (ρ.symm p)) - x) = ‖f p - x‖⁻¹ • (f p - x)
      simp
    rwa [e] at this

end Interior

section E1

variable {X : Type*} [TopologicalSpace X]

/-- Shrinking the sphere map towards the origin, with observation point `y` far away. -/
def gaussMapShrinkHomotopy (f : C(X, F)) {R : ℝ} (hR : ∀ p, ‖f p‖ ≤ R) {y : F}
    (hy : R < ‖y‖) (hR0 : 0 ≤ R) :
    ContinuousMap.Homotopy
      (gaussMap f y (fun p hp => by
        have := hR p; rw [hp] at this; linarith))
      (ContinuousMap.const X
        (⟨NormedSpace.normalize (-y), NormedSpace.norm_normalize
          (neg_ne_zero.mpr (norm_ne_zero_iff.mp (by linarith)))⟩ : Sph F)) where
  toFun q :=
    have hne : ∀ (t : I) (p : X), ((1 - (t : ℝ)) • f p - y) ≠ 0 := by
      intro t p hz
      have h1 : ‖(1 - (t : ℝ)) • f p‖ ≤ R := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr t.2.2)]
        have : 0 ≤ (t : ℝ) := t.2.1
        calc (1 - (t : ℝ)) * ‖f p‖ ≤ 1 * ‖f p‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ R := by rw [one_mul]; exact hR p
      rw [sub_eq_zero] at hz
      rw [hz] at h1
      linarith
    ⟨NormedSpace.normalize ((1 - (q.1 : ℝ)) • f q.2 - y),
      NormedSpace.norm_normalize (hne q.1 q.2)⟩
  continuous_toFun := by
    have hd : Continuous (fun q : I × X => (1 - (q.1 : ℝ)) • f q.2 - y) := by
      have := f.continuous.comp continuous_snd (X := I × X)
      fun_prop
    refine Continuous.subtype_mk ?_ _
    refine (hd.norm.inv₀ (fun q => norm_ne_zero_iff.mpr ?_)).smul hd
    intro hz
    have h1 : ‖(1 - (q.1 : ℝ)) • f q.2‖ ≤ R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr q.1.2.2)]
      have : 0 ≤ (q.1 : ℝ) := q.1.2.1
      calc (1 - (q.1 : ℝ)) * ‖f q.2‖ ≤ 1 * ‖f q.2‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ R := by rw [one_mul]; exact hR q.2
    rw [sub_eq_zero] at hz
    rw [hz] at h1
    linarith
  map_zero_left p := by
    apply Subtype.ext
    simp [NormedSpace.normalize]
  map_one_left p := by
    apply Subtype.ext
    simp [NormedSpace.normalize]

/-- If the image of `f` lies in the closed ball of radius `R` and `‖y‖ > R`, the Gauss map at
`y` is nullhomotopic. -/
theorem gaussMap_nullhomotopic_of_norm_lt (f : C(X, F)) {R : ℝ} (hR : ∀ p, ‖f p‖ ≤ R) {y : F}
    (hy : R < ‖y‖) (hR0 : 0 ≤ R) :
    (gaussMap f y (fun p hp => by
        have := hR p; rw [hp] at this; linarith)).Nullhomotopic :=
  ⟨_, ⟨gaussMapShrinkHomotopy f hR hy hR0⟩⟩

/-- **E1.** If `x` is off the compact image of `f` and the connected component of `x` in the
complement of the image is unbounded, then the Gauss map at `x` is nullhomotopic. -/
theorem gaussMap_nullhomotopic_of_unbounded_component (f : C(X, F))
    (hK : IsCompact (Set.range f)) (x : F) (h : ∀ p, f p ≠ x)
    (hunb : ¬ Bornology.IsBounded (connectedComponentIn (Set.range f)ᶜ x)) :
    (gaussMap f x h).Nullhomotopic := by
  have hxK : x ∈ (Set.range f)ᶜ := fun ⟨p, hp⟩ => h p hp
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : F)
  set R := max R0 0 with hRdef
  have hRnn : 0 ≤ R := le_max_right _ _
  have hR : ∀ p, ‖f p‖ ≤ R := fun p => by
    have := hR0 ⟨p, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hopen : IsOpen (Set.range f)ᶜ := hK.isClosed.isOpen_compl
  set C := connectedComponentIn (Set.range f)ᶜ x with hC
  have hCopen : IsOpen C := hopen.connectedComponentIn
  have hCconn : IsConnected C := by
    refine ⟨⟨x, mem_connectedComponentIn hxK⟩, isPreconnected_connectedComponentIn⟩
  have hCpath : IsPathConnected C := (hCopen.isConnected_iff_isPathConnected).mp hCconn
  have hCsub : C ⊆ (Set.range f)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨y, hyC, hy⟩ : ∃ y ∈ C, R < ‖y‖ := by
    by_contra hcon
    push Not at hcon
    apply hunb
    exact (Metric.isBounded_closedBall (x := (0 : F)) (r := R)).subset (fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hcon z hz)
  have hyne : ∀ p, f p ≠ y := fun p hp => hCsub hyC ⟨p, hp⟩
  obtain ⟨γ, hγ⟩ := hCpath.joinedIn x (mem_connectedComponentIn hxK) y hyC
  have hH : (gaussMap f x h).Homotopic (gaussMap f y hyne) :=
    ⟨gaussMapPathHomotopy f γ h hyne (fun t p hp => hCsub (hγ t) ⟨p, hp⟩)⟩
  obtain ⟨v, hv⟩ := gaussMap_nullhomotopic_of_norm_lt f hR hy hRnn
  exact ⟨v, hH.trans hv⟩

/-- Corollary of E1: if the Gauss map at `x` is not nullhomotopic, the component of `x` in the
complement of the (compact) image is bounded. -/
theorem isBounded_component_of_not_nullhomotopic (f : C(X, F))
    (hK : IsCompact (Set.range f)) (x : F) (h : ∀ p, f p ≠ x)
    (hn : ¬ (gaussMap f x h).Nullhomotopic) :
    Bornology.IsBounded (connectedComponentIn (Set.range f)ᶜ x) := by
  by_contra hb
  exact hn (gaussMap_nullhomotopic_of_unbounded_component f hK x h hb)

end E1

section Inhabited

/-- Nullhomotopy is invariant under homotopy. -/
theorem nullhomotopic_iff_of_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f g : C(Y, Z)} (h : f.Homotopic g) : f.Nullhomotopic ↔ g.Nullhomotopic :=
  ⟨fun ⟨y, hy⟩ => ⟨y, h.symm.trans hy⟩, fun ⟨y, hy⟩ => ⟨y, h.trans hy⟩⟩

/-- The `SphereDegree` interface is satisfiable, so statements quantified over
every degree are not vacuous: the nullhomotopy indicator (`0` on nullhomotopic
maps, `1` otherwise) is an instance. It is not the Brouwer degree; the results
hold for every instance, including the genuine degree. -/
noncomputable def SphereDegree.nullhomotopyIndicator [FiniteDimensional ℝ F] :
    SphereDegree F := by
  classical
  exact
  { deg := fun f => if f.Nullhomotopic then 0 else 1
    homotopy_inv := fun h => by simp only [nullhomotopic_iff_of_homotopic h]
    const_zero := fun v => by simp [ContinuousMap.nullhomotopic_of_constant]
    homeo_ne_zero := fun e => by simp [homeo_not_nullhomotopic e] }

instance [FiniteDimensional ℝ F] : Nonempty (SphereDegree F) :=
  ⟨SphereDegree.nullhomotopyIndicator⟩

end Inhabited

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.homeo_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.MicroRecipe.linkingInterior_eq_homotopyInterior_of_dichotomy,
      ``ExtendibilityPaper.Geometry.MicroRecipe.homotopyInterior_comp_homeo,
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap_nullhomotopic_of_unbounded_component] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
