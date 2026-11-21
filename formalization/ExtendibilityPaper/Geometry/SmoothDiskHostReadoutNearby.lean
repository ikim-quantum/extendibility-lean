import ExtendibilityPaper.Geometry.WorkingCollarNearbyDeepReverse
import ExtendibilityPaper.Geometry.WorkingCollarStationaryInward
import ExtendibilityPaper.Geometry.WorkingCollarSelectedDeepCut
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherence

/-! # Nearby readout lifts and their actual host occurrences

The readout reverse-depth comparison is constructed from the actual nearby
lift theorem. Stationary boundary positions and normals retain the full
fixed collar. Compact local uniqueness then identifies the readout lift
with an independently constructed host lift; no global physical injectivity
or desired containment of that host lift is assumed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameParameterSpace.Point
open WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A single constructed neighborhood gives the selected reverse-deep
comparison for every stationary boundary set, including the entire fixed
closed collar. The comparison map is an actual physical source embedding. -/
theorem exists_open_completed_selected_reverse_deep (p : Point b R)
    (r : ℝ) (hr : 0<r) (hR : 8*r<R) :
    ∃ (V : Set (Point b R)) (_hV : IsOpen V) (hp : p∈V)
      (E : V × Completion b (4*r) → Completion b (8*r)),
      Continuous E ∧
      (∀q:V,IsClosedEmbedding (fun x=>E (q,x))) ∧
      (∀q:V,∀x,p.completedMap (8*r) (E (q,x))=q.val.completedMap (4*r) x) ∧
      (∀x,E (⟨p,hp⟩,x)=inclusion (by linarith : 4*r≤8*r) x) ∧
      ∀q:V,∀K:Set N,
        (∀n∈K,q.val.f.map (b.inclusion n)=p.f.map (b.inclusion n) ∧
          q.val.normal.map n=p.normal.map n) →
        (fun x=>E (q,x)) '' (original b (4*r) '' selectedDeepOriginal q.val.collar K (5*r)) ⊆
          original b (8*r) '' selectedDeepOriginal p.collar K (3*r) := by
  obtain ⟨W,hW,hpW,E,hE,hemb,hphys,hbase,_,hdeep⟩ :=
    p.exists_open_completed_embedded_reverse_deep r hr hR
  obtain ⟨V,hV,hpV,hVW,hfixed⟩ := p.exists_open_stationary_inward
    (8*r) (4*r) (by positivity) (by linarith) hR W hW hpW E hE hphys hbase
  let j : V→W := fun q=>⟨q.val,hVW q.property⟩
  let D : V×Completion b (4*r)→Completion b (8*r) := fun qx=>E (j qx.1,qx.2)
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨V,hV,hpV,D,hE.comp ((hj.comp continuous_fst).prodMk continuous_snd),
    fun q=>hemb (j q),fun q x=>hphys (j q) x,hbase,?_⟩
  intro q K hK
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  by_cases hd : x∈deepOriginal q.val.collar (5*r)
  · obtain ⟨y,hy,he⟩ := hdeep (j q) ⟨_,⟨x,hd,rfl⟩,rfl⟩
    exact ⟨y,deepOriginal_subset_selectedDeepOriginal p.collar K (3*r) hy,he⟩
  · obtain ⟨z,hz,rfl⟩ := Classical.not_not.mp hd
    have hzK : z.1∈K := by
      by_contra hn
      exact hx ⟨z,⟨hn,hz⟩,rfl⟩
    let t : Icc (0:ℝ) (5*r) :=
      ⟨ImmersedRegion.collarParameter z,ImmersedRegion.collarParameter_nonneg z,hz.le⟩
    have hzq : q.val.inwardStrip (5*r) (z.1,t)=q.val.collar.chart z := by
      change q.val.collar.chart (z.1,inwardHalf (z.2.val 0))=q.val.collar.chart z
      rw [inwardHalf_of_half]
    have hzp : p.inwardStrip (5*r) (z.1,t)=p.collar.chart z := by
      change p.collar.chart (z.1,inwardHalf (z.2.val 0))=p.collar.chart z
      rw [inwardHalf_of_half]
    have he := hfixed q z.1 (hK z.1 hzK).1 (hK z.1 hzK).2
      (5*r) (by positivity) (by linarith) t
    rw [hzq,hzp] at he
    refine ⟨p.collar.chart z,?_,he.symm⟩
    exact fixed_chart_mem_selectedDeepOriginal p.collar K (3*r) (by linarith) z hzK
      (hz.trans (by linarith))

end ExtendibilityPaper.Geometry.TameParameterSpace.Point

namespace ExtendibilityPaper.Geometry.HostReadoutNearby
open WorkingCollar TameParameterSpace

variable {d : ℕ} [NeZero d]
variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {bH : SmoothBoundary d MH NH} {RH : ℝ}
variable {MY : Type*} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY : Type*} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [CompactSpace MY]
variable {bY : SmoothBoundary d MY NY} {RY : ℝ}
variable {P : Type*} [TopologicalSpace P]

/-- Exact occurrence alignment on the whole compact original readout.
The direct map may be the host comparison composed with the native inclusion.
The other map is the independently constructed readout comparison followed by
its base completed inclusion. Local physical injectivity identifies them. -/
theorem eventually_original_lift_eq
    (pH : Point bH RH) (pY : Point bY RY)
    {aH aY cY : ℝ} (haH : 0≤aH) (haHR : aH<RH) (hcY : cY≤aY)
    (qY : P→Point bY RY) (p₀ : P)
    (J : Completion bY aY→Completion bH aH) (hJ : Continuous J)
    (hJphys : ∀z,pH.completedMap aH (J z)=pY.completedMap aY z)
    (D : P×Completion bY cY→Completion bY aY) (hD : Continuous D)
    (hDphys : ∀q z,pY.completedMap aY (D (q,z))=(qY q).completedMap cY z)
    (hDbase : ∀z,D (p₀,z)=inclusion hcY z)
    (direct : P×MY→Completion bH aH) (hdirect : Continuous direct)
    (hdirectphys : ∀q x,pH.completedMap aH (direct (q,x))=(qY q).f.map x)
    (hdirectbase : ∀x,direct (p₀,x)=J (original bY aY x)) :
    ∀ᶠ q in 𝓝 p₀,∀x:MY,
      direct (q,x)=J (D (q,original bY cY x)) := by
  apply eventually_eq_of_compact_lifts (pH.completedMap aH)
    (pH.completedMap_isLocallyInjective aH haH haHR)
    (fun q x=>direct (q,x)) (fun q x=>J (D (q,original bY cY x)))
    hdirect (hJ.comp (hD.comp (continuous_fst.prodMk
      ((continuous_original bY cY).comp continuous_snd)))) p₀
  · intro x
    rw [hDbase]
    exact hdirectbase x
  · intro q x
    rw [hdirectphys,hJphys,hDphys,(qY q).completedMap_original]

/-- The same local uniqueness identifies complete readout lifts, when the
actual completed native inclusions vary continuously. -/
theorem eventually_completed_lift_eq
    [IsManifold (𝓡∂ d) ∞ MY]
    (pH : Point bH RH) (pY : Point bY RY)
    {aH aY cY : ℝ} (haH : 0≤aH) (haHR : aH<RH) (hcY : cY≤aY)
    (qY : P→Point bY RY) (p₀ : P)
    (J : Completion bY aY→Completion bH aH) (hJ : Continuous J)
    (hJphys : ∀z,pH.completedMap aH (J z)=pY.completedMap aY z)
    (D : P×Completion bY cY→Completion bY aY) (hD : Continuous D)
    (hDphys : ∀q z,pY.completedMap aY (D (q,z))=(qY q).completedMap cY z)
    (hDbase : ∀z,D (p₀,z)=inclusion hcY z)
    (direct : P×Completion bY cY→Completion bH aH) (hdirect : Continuous direct)
    (hdirectphys : ∀q z,pH.completedMap aH (direct (q,z))=(qY q).completedMap cY z)
    (hdirectbase : ∀z,direct (p₀,z)=J (inclusion hcY z)) :
    ∀ᶠ q in 𝓝 p₀,∀z,
      direct (q,z)=J (D (q,z)) := by
  apply eventually_eq_of_compact_lifts (pH.completedMap aH)
    (pH.completedMap_isLocallyInjective aH haH haHR)
    (fun q z=>direct (q,z)) (fun q z=>J (D (q,z)))
    hdirect (hJ.comp hD) p₀
  · intro z
    rw [hDbase]
    exact hdirectbase z
  · intro q z
    rw [hdirectphys,hJphys,hDphys]

end ExtendibilityPaper.Geometry.HostReadoutNearby

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.exists_open_completed_selected_reverse_deep,
      ``ExtendibilityPaper.Geometry.HostReadoutNearby.eventually_original_lift_eq,
      ``ExtendibilityPaper.Geometry.HostReadoutNearby.eventually_completed_lift_eq] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
