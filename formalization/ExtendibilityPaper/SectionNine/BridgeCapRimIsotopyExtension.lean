import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Connected.PathConnected
import ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse

/-! Supported ambient extension of a local diffeomorphism.

A smooth self-map of a finite-dimensional real normed space which is the
identity off a compact set and has injective derivative at every point of
that set is a diffeomorphism of the whole space. Neither injectivity nor
surjectivity is assumed. The map is closed because it is the identity off
a compact set, so its image is open and closed. The points with exactly
one preimage form an open and closed set containing every point far from
the compact set.

Consequently a smooth map defined only on an open neighborhood of a
compact set, with injective derivative on the compact set and equal to
the identity on the rest of the neighborhood, extends by the identity to
a diffeomorphism of the whole space, and this diffeomorphism preserves
the compact set. No global chart, isotopy or injectivity is supplied.

A jointly smooth family of such maps with a common compact support is a
family of diffeomorphisms with jointly smooth inverse. A path of local
corrections is therefore an ambient isotopy with that support, and no
vector field is integrated. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimIsotopy
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- A map which is the identity off a compact set is closed. -/
private theorem closed_image {Θ : P → P} (cont : Continuous Θ) {K : Set P}
    (compact : IsCompact K) (off : ∀ x, x∉K → Θ x=x) {C : Set P} (closed : IsClosed C) :
    IsClosed (Θ '' C) := by
  have eq : Θ '' C=Θ '' (C ∩ K) ∪ (C ∩ {x | Θ x=x}) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases mem : x∈K
      · exact Or.inl ⟨x,⟨hx,mem⟩,rfl⟩
      · rw [off x mem]
        exact Or.inr ⟨hx,off x mem⟩
    · rintro (⟨x,hx,rfl⟩|⟨hy,fix⟩)
      · exact ⟨x,hx.1,rfl⟩
      · exact ⟨y,hy,fix⟩
  rw [eq]
  exact ((compact.inter_left closed).image cont).isClosed.union
    (closed.inter (isClosed_eq cont continuous_id))

omit [FiniteDimensional ℝ P] in
/-- The derivative of a map which is the identity off a compact set is
injective off that set. -/
private theorem regular_everywhere {Θ : P → P} {K : Set P} (compact : IsCompact K)
    (off : ∀ x, x∉K → Θ x=x) (regular : ∀ x∈K, Injective (fderiv ℝ Θ x)) (x : P) :
    Injective (fderiv ℝ Θ x) := by
  by_cases mem : x∈K
  · exact regular x mem
  · have germ : Θ =ᶠ[𝓝 x] id :=
      mem_of_superset (compact.isClosed.isOpen_compl.mem_nhds mem) fun y hy => off y hy
    rw [germ.fderiv_eq,fderiv_id]
    exact injective_id

private def derivativeEquiv {Θ : P → P} (regular : ∀ x, Injective (fderiv ℝ Θ x)) (x : P) :
    P ≃L[ℝ] P :=
  (LinearEquiv.ofBijective (fderiv ℝ Θ x).toLinearMap
    ⟨regular x,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ Θ x).toLinearMap)).mp
      (regular x)⟩).toContinuousLinearEquivOfContinuous (fderiv ℝ Θ x).continuous

private theorem strict {Θ : P → P} (smooth : ContDiff ℝ ∞ Θ)
    (regular : ∀ x, Injective (fderiv ℝ Θ x)) (x : P) :
    HasStrictFDerivAt Θ (derivativeEquiv regular x : P →L[ℝ] P) x :=
  smooth.contDiffAt.hasStrictFDerivAt' (smooth.differentiable (by simp) x).hasFDerivAt (by simp)

private theorem open_map {Θ : P → P} (smooth : ContDiff ℝ ∞ Θ)
    (regular : ∀ x, Injective (fderiv ℝ Θ x)) : IsOpenMap Θ :=
  isOpenMap_of_hasStrictFDerivAt_equiv (f':=derivativeEquiv regular) (strict smooth regular)

/-- A regular smooth map is injective near every point. -/
private theorem locally_injective {Θ : P → P} (smooth : ContDiff ℝ ∞ Θ)
    (regular : ∀ x, Injective (fderiv ℝ Θ x)) (x : P) :
    ∃ U : Set P, IsOpen U ∧ x∈U ∧ InjOn Θ U := by
  let e := (strict smooth regular x).toOpenPartialHomeomorph Θ
  refine ⟨e.source,e.open_source,(strict smooth regular x).mem_toOpenPartialHomeomorph_source,?_⟩
  have coe : (e : P → P)=Θ := (strict smooth regular x).toOpenPartialHomeomorph_coe
  rw [←coe]
  exact e.injOn

/-- A smooth map which is the identity off a compact set and regular on it
is a bijection. -/
theorem supported_regular_bijective {Θ : P → P} (smooth : ContDiff ℝ ∞ Θ) {K : Set P}
    (compact : IsCompact K) (off : ∀ x, x∉K → Θ x=x)
    (regular : ∀ x∈K, Injective (fderiv ℝ Θ x)) : Bijective Θ := by
  have reg := regular_everywhere compact off regular
  have cont := smooth.continuous
  have op := open_map smooth reg
  have surj : Surjective Θ := by
    have clopen : IsClopen (range Θ) := by
      refine ⟨?_,op.isOpen_range⟩
      rw [←image_univ]
      exact closed_image cont compact off isClosed_univ
    exact range_eq_univ.mp (clopen.eq_univ (range_nonempty Θ))
  refine ⟨?_,surj⟩
  rcases subsingleton_or_nontrivial P with trivial|nontrivial
  · exact fun a b _ => Subsingleton.elim a b
  let B := {y : P | ∀ a b, Θ a=y → Θ b=y → a=b}
  have openB : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨x,rfl⟩ := surj y
    obtain ⟨U,openU,hx,inj⟩ := locally_injective smooth reg x
    have closed := closed_image cont compact off openU.isClosed_compl
    have away : Θ x∉Θ '' Uᶜ := by
      rintro ⟨z,hz,eq⟩
      exact hz (hy z x eq rfl ▸ hx)
    filter_upwards [closed.isOpen_compl.mem_nhds away] with y' hy' a b ha hb
    have inside (c : P) (hc : Θ c=y') : c∈U := by
      by_contra out
      exact hy' ⟨c,out,hc⟩
    exact inj (inside a ha) (inside b hb) (ha.trans hb.symm)
  have closedB : IsClosed B := by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro y hy
    have two : ∃ a b, Θ a=y ∧ Θ b=y ∧ a≠b := by
      by_contra none
      apply hy
      intro a b ha hb
      by_contra ne
      exact none ⟨a,b,ha,hb,ne⟩
    obtain ⟨a,b,ha,hb,ne⟩ := two
    obtain ⟨Ua,Ub,openA,openB',memA,memB,disjoint⟩ := t2_separation ne
    have nb : Θ '' Ua ∩ Θ '' Ub∈𝓝 y :=
      inter_mem ((op Ua openA).mem_nhds ⟨a,memA,ha⟩) ((op Ub openB').mem_nhds ⟨b,memB,hb⟩)
    filter_upwards [nb] with y' hy' unique
    obtain ⟨⟨a',ha',ea⟩,⟨b',hb',eb⟩⟩ := hy'
    have same := unique a' b' ea eb
    exact disjoint_left.mp disjoint ha' (same ▸ hb')
  have nonempty : B.Nonempty := by
    obtain ⟨R,bound⟩ := (compact.union (compact.image cont)).isBounded.subset_closedBall (0:P)
    obtain ⟨y,hy⟩ := NormedSpace.exists_lt_norm ℝ P R
    have far : y∉K ∪ Θ '' K := fun mem => by
      have := mem_closedBall_zero_iff.mp (bound mem)
      linarith
    have fixed (a : P) (ha : Θ a=y) : a=y := by
      have out : a∉K := fun mem => far (Or.inr ⟨a,mem,ha⟩)
      rw [←ha,off a out]
    exact ⟨y,fun a b ha hb => (fixed a ha).trans (fixed b hb).symm⟩
  have all : B=univ := IsClopen.eq_univ ⟨closedB,openB⟩ nonempty
  intro a b eq
  exact (all ▸ mem_univ (Θ b) : Θ b∈B) a b eq rfl

/-- A smooth map which is the identity off a compact set and regular on it
is a diffeomorphism of the whole space. -/
theorem supported_regular_diffeomorph {Θ : P → P} (smooth : ContDiff ℝ ∞ Θ) {K : Set P}
    (compact : IsCompact K) (off : ∀ x, x∉K → Θ x=x)
    (regular : ∀ x∈K, Injective (fderiv ℝ Θ x)) : ∃ D : P ≃ₘ[ℝ] P, ⇑D=Θ := by
  have reg := regular_everywhere compact off regular
  let e : P ≃ₜ P := (Equiv.ofBijective Θ
    (supported_regular_bijective smooth compact off regular)).toHomeomorphOfContinuousOpen
      smooth.continuous (open_map smooth reg)
  have inverse : ContDiff ℝ ∞ e.symm := by
    rw [contDiff_iff_contDiffAt]
    intro y
    apply e.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=derivativeEquiv reg (e.symm y))
      (by trivial)
    · exact (smooth.differentiable (by simp) (e.symm y)).hasFDerivAt
    · exact smooth.contDiffAt
  exact ⟨⟨e.toEquiv,smooth.contMDiff,inverse.contMDiff⟩,rfl⟩

omit [FiniteDimensional ℝ P] in
/-- A diffeomorphism which is the identity off a set preserves that set. -/
theorem supported_mem_iff (D : P ≃ₘ[ℝ] P) {K : Set P} (off : ∀ x, x∉K → D x=x) (x : P) :
    D x∈K ↔ x∈K := by
  constructor
  · intro image
    by_contra out
    exact out (off x out ▸ image)
  · intro mem
    by_contra out
    have fixed := off (D x) out
    exact out ((D.injective fixed).symm ▸ mem)

/-- Supported ambient extension. A smooth map on an open neighborhood of a
compact set which is the identity on the neighborhood off the compact set,
and is regular on the compact set, extends by the identity to a
diffeomorphism of the whole space. The extension preserves the compact set.
The local map is not assumed injective. -/
theorem ambient_extension {U K : Set P} (openU : IsOpen U) (compact : IsCompact K) (sub : K⊆U)
    {ψ : P → P} (smooth : ContDiffOn ℝ ∞ ψ U) (collar : ∀ x∈U, x∉K → ψ x=x)
    (regular : ∀ x∈K, Injective (fderiv ℝ ψ x)) :
    ∃ D : P ≃ₘ[ℝ] P, (∀ x∈U, D x=ψ x) ∧ (∀ x, x∉K → D x=x) ∧ ∀ x, D x∈K ↔ x∈K := by
  classical
  let Θ (x : P) := if x∈K then ψ x else x
  have onU (x : P) (hx : x∈U) : Θ x=ψ x := by
    by_cases mem : x∈K
    · exact ite_eq_left mem
    · rw [show Θ x=x from ite_eq_right mem,collar x hx mem]
  have off (x : P) (hx : x∉K) : Θ x=x := ite_eq_right hx
  have germ (x : P) (hx : x∈U) : Θ =ᶠ[𝓝 x] ψ :=
    mem_of_superset (openU.mem_nhds hx) onU
  have smoothΘ : ContDiff ℝ ∞ Θ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x∈U
    · exact (smooth.contDiffAt (openU.mem_nhds hx)).congr_of_eventuallyEq (germ x hx)
    · have out : x∉K := fun mem => hx (sub mem)
      exact contDiffAt_id.congr_of_eventuallyEq
        (mem_of_superset (compact.isClosed.isOpen_compl.mem_nhds out) fun y hy => off y hy)
  have reg (x : P) (hx : x∈K) : Injective (fderiv ℝ Θ x) := by
    rw [(germ x (sub hx)).fderiv_eq]
    exact regular x hx
  obtain ⟨D,eq⟩ := supported_regular_diffeomorph smoothΘ compact off reg
  have offD (x : P) (hx : x∉K) : D x=x := by rw [eq]; exact off x hx
  exact ⟨D,fun x hx => by rw [eq]; exact onU x hx,offD,supported_mem_iff D offD⟩

/-- Supported ambient isotopy from a family of regular maps. A jointly
smooth family of self-maps, each the identity off a common compact set and
regular on it, consists of diffeomorphisms whose inverses are jointly
smooth. The parameter space is arbitrary, and for a real parameter this is
an ambient isotopy supported in the compact set. -/
theorem supported_regular_isotopy {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {Ψ : T × P → P} (smooth : ContDiff ℝ ∞ Ψ) {K : Set P}
    (compact : IsCompact K) (off : ∀ τ x, x∉K → Ψ (τ,x)=x)
    (regular : ∀ τ, ∀ x∈K, Injective (fderiv ℝ (fun y => Ψ (τ,y)) x)) :
    ∃ I : T → P ≃ₘ[ℝ] P, (∀ τ x, I τ x=Ψ (τ,x)) ∧
      ContDiff ℝ ∞ (fun z : T × P => I z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : T × P => (I z.1).symm z.2) ∧ ∀ τ x, x∉K → I τ x=x := by
  have slice (τ : T) : ContDiff ℝ ∞ (fun y => Ψ (τ,y)) :=
    smooth.comp (contDiff_const.prodMk contDiff_id)
  choose I hI using fun τ => supported_regular_diffeomorph (slice τ) compact (off τ) (regular τ)
  have value (τ : T) (x : P) : I τ x=Ψ (τ,x) := congrFun (hI τ) x
  have joint : ContDiff ℝ ∞ (fun z : T × P => I z.1 z.2) := by
    have eq : (fun z : T × P => I z.1 z.2)=Ψ := funext fun z => value z.1 z.2
    rw [eq]
    exact smooth
  exact ⟨I,value,joint,
    ExtendibilityPaper.Geometry.SmoothDiffeomorphFamilyInverse.contDiff_inverse_family I joint,
    fun τ x hx => (value τ x).trans (off τ x hx)⟩

omit [FiniteDimensional ℝ P] in
/-- Two closed descriptions related by a supported diffeomorphism. If the
bodies agree off the support and correspond under the map on the support,
then the diffeomorphism carries one body onto the other. -/
theorem image_eq_of_supported (D : P ≃ₘ[ℝ] P) {K Ω₀ Ω : Set P} (off : ∀ x, x∉K → D x=x)
    (same : ∀ x, x∉K → (x∈Ω ↔ x∈Ω₀)) (local_mem : ∀ x∈K, (D x∈Ω ↔ x∈Ω₀)) :
    D '' Ω₀=Ω := by
  have iff (x : P) : D x∈Ω ↔ x∈Ω₀ := by
    by_cases mem : x∈K
    · exact local_mem x mem
    · rw [off x mem]
      exact same x mem
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (iff x).mpr hx
  · intro hy
    exact ⟨D.symm y,(iff _).mp (by rwa [D.apply_symm_apply]),D.apply_symm_apply y⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimIsotopy
