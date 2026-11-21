import ExtendibilityPaper.Quantum.TameSelectedAnchoredChoice
import ExtendibilityPaper.Geometry.WorkingCollarNearbyCoherence

/-! Actual host and readout transitions agree on a neighborhood of each
parameter pair. Compact local uniqueness retains the original occurrence;
global injectivity of the host physical map is not required. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.TameSelectedReadoutLiftAlignment
open Geometry Geometry.TameParameterSpace WorkingCollar TameSelectedAnchoredChannel
variable {d : ℕ} [NeZero d]
variable {MH : Type*} [TopologicalSpace MH] [ChartedSpace (EuclideanHalfSpace d) MH]
variable {NH : Type*} [TopologicalSpace NH] [ChartedSpace (Ambient (d-1)) NH]
variable [IsManifold (𝓡∂ d) ∞ MH] [IsManifold (𝓡 (d-1)) ∞ NH]
variable [CompactSpace MH] [T2Space MH]
variable {MY : Type*} [TopologicalSpace MY] [ChartedSpace (EuclideanHalfSpace d) MY]
variable {NY : Type*} [TopologicalSpace NY] [ChartedSpace (Ambient (d-1)) NY]
variable [IsManifold (𝓡∂ d) ∞ MY] [IsManifold (𝓡 (d-1)) ∞ NY]
variable [CompactSpace MY] [T2Space MY]
variable {bH : SmoothBoundary d MH NH} {bY : SmoothBoundary d MY NY}
variable {R r : ℝ} {hr : 0<r} {hw : 8*r<R}
variable {pH : Point bH R} {pY : Point bY R} {KH : Set NH} {KY : Set NY}
variable (aH : Anchor pH KH hr hw) (aY : Anchor pY KY hr hw)
variable {P : Type*} [TopologicalSpace P]

/-- A square of actual anchored transitions commutes on every original
readout point after shrinking the parameter neighborhood. -/
theorem exists_open_transition_square
    (h : P→aH.domain) (y : P→aY.domain) (hh : Continuous h) (hy : Continuous y)
    (J : P×Completion bY (4*r)→Completion bH (4*r)) (hJ : Continuous J)
    (j : P×MY→MH) (hj : Continuous j)
    (hphysical : ∀t z,(h t).val.completedMap (4*r) (J (t,z))=
      (y t).val.completedMap (4*r) z)
    (horiginal : ∀t x,J (t,original bY (4*r) x)=original bH (4*r) (j (t,x)))
    (t₀ : P) :
    ∃V:Set P, IsOpen V ∧ t₀∈V ∧ ∀q∈V,∀s∈V,∀x:MY,
      anchoredTransition aH.map hr aH.cover aH.height (h q) (h s)
        (original bH (3*r) (j (s,x))) =
      J (q,anchoredTransition aY.map hr aY.cover aY.height (y q) (y s)
        (original bY (3*r) x)) := by
  let DH := anchoredTransition aH.map hr aH.cover aH.height
  let DY := anchoredTransition aY.map hr aY.cover aY.height
  have hDH := continuous_anchoredTransition aH.map hr aH.cover aH.height
    aH.continuous_map (fun q=>(aH.closed_map q).injective)
  have hDY := continuous_anchoredTransition aY.map hr aY.cover aY.height
    aY.continuous_map (fun q=>(aY.closed_map q).injective)
  let g : (P×P)→MY→Completion bH (8*r) :=
    fun qs x=>aH.map (h qs.1) (DH (h qs.1) (h qs.2)
      (original bH (3*r) (j (qs.2,x))))
  let k : (P×P)→MY→Completion bH (8*r) :=
    fun qs x=>aH.map (h qs.1) (J (qs.1,DY (y qs.1) (y qs.2)
      (original bY (3*r) x)))
  have hg : Continuous (fun qx:(P×P)×MY=>g qx.1 qx.2) := by
    exact aH.continuous_map.comp
      ((hh.comp (continuous_fst.comp continuous_fst)).prodMk
        (hDH.comp (((hh.comp (continuous_fst.comp continuous_fst)).prodMk
          (hh.comp (continuous_snd.comp continuous_fst))).prodMk
            ((continuous_original bH (3*r)).comp
              (hj.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))))
  have hk : Continuous (fun qx:(P×P)×MY=>k qx.1 qx.2) := by
    exact aH.continuous_map.comp
      ((hh.comp (continuous_fst.comp continuous_fst)).prodMk
        (hJ.comp ((continuous_fst.comp continuous_fst).prodMk
          (hDY.comp (((hy.comp (continuous_fst.comp continuous_fst)).prodMk
            (hy.comp (continuous_snd.comp continuous_fst))).prodMk
              ((continuous_original bY (3*r)).comp continuous_snd))))))
  have hbase : ∀x,g (t₀,t₀) x=k (t₀,t₀) x := by
    intro x
    dsimp [g,k,DH,DY]
    rw [anchoredTransition_diagonal aH.map hr aH.cover aH.height
      (fun q=>(aH.closed_map q).injective),
      anchoredTransition_diagonal aY.map hr aY.cover aY.height
        (fun q=>(aY.closed_map q).injective)]
    change aH.map (h t₀) (original bH (4*r) (j (t₀,x)))=
      aH.map (h t₀) (J (t₀,original bY (4*r) x))
    rw [horiginal]
  have hphys : ∀qs x,pH.completedMap (8*r) (g qs x)=pH.completedMap (8*r) (k qs x) := by
    intro qs x
    dsimp [g,k]
    rw [aH.physical,aH.physical,hphysical]
    rw [anchoredTransition_physical aH.map hr aH.cover aH.height pH Subtype.val aH.physical,
      anchoredTransition_physical aY.map hr aY.cover aY.height pY Subtype.val aY.physical]
    have he := hphysical qs.2 (original bY (4*r) x)
    rw [horiginal] at he
    simpa only [Point.completedMap_original] using he
  have he := eventually_eq_of_compact_lifts (pH.completedMap (8*r))
    (pH.completedMap_isLocallyInjective (8*r) (by positivity) hw) g k hg hk (t₀,t₀) hbase hphys
  obtain ⟨O,hOsub,hOo,htO⟩ := mem_nhds_iff.mp he
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hOo.mem_nhds htO)
  obtain ⟨V',hV'sub,hV'o,htV'⟩ := mem_nhds_iff.mp hV
  obtain ⟨W',hW'sub,hW'o,htW'⟩ := mem_nhds_iff.mp hW
  refine ⟨V'∩W',hV'o.inter hW'o,⟨htV',htW'⟩,?_⟩
  intro q hq s hs x
  have hqs : (q,s)∈O := hVW ⟨hV'sub hq.1,hW'sub hs.2⟩
  exact (aH.closed_map (h q)).injective (hOsub hqs x)

/-- The image of each new depth-five readout point has an actual old
depth-three readout representative, uniformly for all nearby ordered pairs. -/
theorem exists_open_original_core_containment
    (h : P→aH.domain) (y : P→aY.domain) (hh : Continuous h) (hy : Continuous y)
    (J : P×Completion bY (4*r)→Completion bH (4*r)) (hJ : Continuous J)
    (j : P×MY→MH) (hj : Continuous j)
    (hphysical : ∀t z,(h t).val.completedMap (4*r) (J (t,z))=
      (y t).val.completedMap (4*r) z)
    (horiginal : ∀t x,J (t,original bY (4*r) x)=original bH (4*r) (j (t,x)))
    (t₀ : P) :
    ∃V:Set P, IsOpen V ∧ t₀∈V ∧ ∀q∈V,∀s∈V,∀x,
      x∈selectedDeepOriginal (y s).val.collar KY (5*r) →
      ∃z∈selectedDeepOriginal (y q).val.collar KY (3*r),
        anchoredTransition aH.map hr aH.cover aH.height (h q) (h s)
          (original bH (3*r) (j (s,x))) = original bH (4*r) (j (q,z)) := by
  obtain ⟨V,hVo,htV,hV⟩ := exists_open_transition_square aH aY h y hh hy
    J hJ j hj hphysical horiginal t₀
  refine ⟨V,hVo,htV,?_⟩
  intro q hq s hs x hx
  have hi := aY.deep_inside (y s) ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := aY.deep_cover (y q) hi
  have htrans : anchoredTransition aY.map hr aY.cover aY.height (y q) (y s)
      (original bY (3*r) x)=original bY (4*r) z := by
    apply (aY.closed_map (y q)).injective
    exact (anchoredTransition_right aY.map hr aY.cover aY.height (y q) (y s)
      (original bY (3*r) x)).trans he.symm
  refine ⟨z,hz,?_⟩
  rw [hV q hq s hs x,htrans,horiginal]

end ExtendibilityPaper.TameSelectedReadoutLiftAlignment

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.TameSelectedReadoutLiftAlignment.exists_open_transition_square,
      ``ExtendibilityPaper.TameSelectedReadoutLiftAlignment.exists_open_original_core_containment] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in readout transition square"
