import ExtendibilityPaper.SectionNine.BridgeCapRimIsotopyExtension

/-! Pushing a displacement through a chart.

A smooth map `T` between finite-dimensional spaces of equal dimension which
is injective and regular on a compact set is injective and regular on an
open neighborhood of it. Let `δ` be a smooth displacement which vanishes off
a compact subset `A` of such a neighborhood, with `T+δ` regular on `A`. Then
the map `T z ↦ T z+δ z`, defined only on the image of the chart, extends by
the identity to a diffeomorphism of the whole target.

No smallness of `δ` and no injectivity of `T+δ` is assumed. The inverse of
the chart is produced by the inverse function theorem, and global
bijectivity by `RimIsotopy.ambient_extension`. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Z X : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- An injective linear map between spaces of equal finite dimension is
onto. -/
theorem surjective_of_injective (rank : Module.finrank ℝ Z=Module.finrank ℝ X) {L : Z →L[ℝ] X}
    (inj : Injective L) : Surjective L :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rank).mp inj

private def derivativeEquiv (rank : Module.finrank ℝ Z=Module.finrank ℝ X) {L : Z →L[ℝ] X}
    (inj : Injective L) : Z ≃L[ℝ] X :=
  (LinearEquiv.ofBijective L.toLinearMap
    ⟨inj,surjective_of_injective rank inj⟩).toContinuousLinearEquivOfContinuous L.continuous

/-- Injectivity and regularity on a compact set persist on an open
neighborhood. -/
theorem exists_open_injOn_regular (rank : Module.finrank ℝ Z=Module.finrank ℝ X) {T : Z → X}
    (sT : ContDiff ℝ ∞ T) {A : Set Z} (compact : IsCompact A) (inj : InjOn T A)
    (reg : ∀ z∈A, Injective (fderiv ℝ T z)) :
    ∃ W : Set Z, IsOpen W ∧ A⊆W ∧ InjOn T W ∧ ∀ z∈W, Injective (fderiv ℝ T z) := by
  have regOpen : IsOpen {z | Injective (fderiv ℝ T z)} :=
    ContinuousLinearMap.isOpen_injective.preimage (sT.continuous_fderiv (by simp))
  obtain ⟨t,ht,injT⟩ := inj.exists_mem_nhdsSet compact (fun z _ => sT.continuous.continuousAt)
    (fun z hz => by
      have strict : HasStrictFDerivAt T (derivativeEquiv rank (reg z hz) : Z →L[ℝ] X) z :=
        sT.contDiffAt.hasStrictFDerivAt' (sT.differentiable (by simp) z).hasFDerivAt (by simp)
      let φ := strict.toOpenPartialHomeomorph T
      have coe : (φ : Z → X)=T := strict.toOpenPartialHomeomorph_coe
      refine ⟨φ.source,φ.open_source.mem_nhds strict.mem_toOpenPartialHomeomorph_source,?_⟩
      rw [←coe]
      exact φ.injOn)
  exact ⟨interior t ∩ {z | Injective (fderiv ℝ T z)},isOpen_interior.inter regOpen,
    fun z hz => ⟨subset_interior_iff_mem_nhdsSet.mpr ht hz,reg z hz⟩,
    injT.mono (inter_subset_left.trans interior_subset),fun z hz => hz.2⟩

/-- Push a displacement through a chart. `T` is injective and regular on
the open set `W`, the displacement `δ` vanishes off a compact subset `A` of
`W`, and `T+δ` is regular on `A`. Then a diffeomorphism of the target sends
`T z` to `T z+δ z` for every `z` in `W`, is the identity off the image of
`A`, and preserves that image. -/
theorem push_along_chart (rank : Module.finrank ℝ Z=Module.finrank ℝ X) {T : Z → X}
    (sT : ContDiff ℝ ∞ T) {W : Set Z} (openW : IsOpen W) (inj : InjOn T W)
    (reg : ∀ z∈W, Injective (fderiv ℝ T z)) {A : Set Z} (compact : IsCompact A) (sub : A⊆W)
    {δ : Z → X} (sδ : ContDiff ℝ ∞ δ) (off : ∀ z, z∉A → δ z=0)
    (regular : ∀ z∈A, Injective (fderiv ℝ (fun z => T z+δ z) z)) :
    ∃ D : X ≃ₘ[ℝ] X, (∀ z∈W, D (T z)=T z+δ z) ∧ (∀ x, x∉T '' A → D x=x) ∧
      ∀ x, D x∈T '' A ↔ x∈T '' A := by
  classical
  have dT (z : Z) : HasFDerivAt T (fderiv ℝ T z) z :=
    (sT.differentiable (by simp) z).hasFDerivAt
  have strict (z : Z) (hz : z∈W) :
      HasStrictFDerivAt T (derivativeEquiv rank (reg z hz) : Z →L[ℝ] X) z :=
    sT.contDiffAt.hasStrictFDerivAt' (dT z) (by simp)
  have openU : IsOpen (T '' W) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z,hz,rfl⟩
    rw [←(strict z hz).map_nhds_eq_of_equiv]
    exact image_mem_map (openW.mem_nhds hz)
  let g : X → Z := invFunOn T W
  have gT (z : Z) (hz : z∈W) : g (T z)=z := inj.leftInvOn_invFunOn hz
  let ψ (x : X) := T (g x)+δ (g x)
  have ψT (z : Z) (hz : z∈W) : ψ (T z)=T z+δ z := by
    change T (g (T z))+δ (g (T z))=_
    rw [gT z hz]
  have smoothAt (z : Z) (hz : z∈W) : ContDiffAt ℝ ∞ ψ (T z) := by
    have hf' : HasFDerivAt T (derivativeEquiv rank (reg z hz) : Z →L[ℝ] X) z := dT z
    let φ := sT.contDiffAt.toOpenPartialHomeomorph T hf' (by simp)
    have src : z∈φ.source := sT.contDiffAt.mem_toOpenPartialHomeomorph_source hf' (by simp)
    have sinv : ContDiffAt ℝ ∞ φ.symm (T z) := sT.contDiffAt.to_localInverse hf' (by simp)
    have back : φ.symm (T z)=z := φ.left_inv src
    have tend : Tendsto φ.symm (𝓝 (T z)) (𝓝 z) := by
      have h := sinv.continuousAt
      rwa [ContinuousAt,back] at h
    have target : φ.target∈𝓝 (T z) := φ.open_target.mem_nhds (φ.map_source src)
    have eq : ψ =ᶠ[𝓝 (T z)] fun x => T (φ.symm x)+δ (φ.symm x) := by
      filter_upwards [tend.eventually (openW.mem_nhds hz),target] with x hW ht
      have right : T (φ.symm x)=x := φ.right_inv ht
      have gx : g x=φ.symm x := by
        have h := gT (φ.symm x) hW
        rwa [right] at h
      change T (g x)+δ (g x)=_
      rw [gx]
    have sT' : ContDiffAt ℝ ∞ T (φ.symm (T z)) := sT.contDiffAt
    have sδ' : ContDiffAt ℝ ∞ δ (φ.symm (T z)) := sδ.contDiffAt
    exact ((sT'.comp (T z) sinv).add (sδ'.comp (T z) sinv)).congr_of_eventuallyEq eq
  have smoothU : ContDiffOn ℝ ∞ ψ (T '' W) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (smoothAt z hz).contDiffWithinAt
  have collar : ∀ x∈T '' W, x∉T '' A → ψ x=x := by
    rintro _ ⟨z,hz,rfl⟩ out
    rw [ψT z hz,off z (fun h => out ⟨z,h,rfl⟩),add_zero]
  have regK : ∀ x∈T '' A, Injective (fderiv ℝ ψ x) := by
    rintro _ ⟨z,hz,rfl⟩
    have hW := sub hz
    have dψ : HasFDerivAt ψ (fderiv ℝ ψ (T z)) (T z) :=
      ((smoothAt z hW).differentiableAt (by simp)).hasFDerivAt
    have germ : (ψ ∘ T) =ᶠ[𝓝 z] fun z => T z+δ z :=
      mem_of_superset (openW.mem_nhds hW) fun y hy => ψT y hy
    have eq : fderiv ℝ (fun z => T z+δ z) z=(fderiv ℝ ψ (T z)).comp (fderiv ℝ T z) := by
      rw [←germ.fderiv_eq]
      exact (dψ.comp z (dT z)).fderiv
    have surj := surjective_of_injective rank (reg z hW)
    intro v w h
    obtain ⟨a,rfl⟩ := surj v
    obtain ⟨b,rfl⟩ := surj w
    have same : a=b := regular z hz (by
      rw [eq]
      exact h)
    rw [same]
  obtain ⟨D,onU,offK,preserve⟩ := RimIsotopy.ambient_extension openU (compact.image sT.continuous)
    (image_mono sub) smoothU collar regK
  exact ⟨D,fun z hz => (onU _ ⟨z,hz,rfl⟩).trans (ψT z hz),offK,preserve⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
