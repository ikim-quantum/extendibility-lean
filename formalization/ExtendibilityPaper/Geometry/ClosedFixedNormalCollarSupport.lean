import ExtendibilityPaper.Geometry.WorkingCollarNearby
import Mathlib.Topology.SeparatedMap

/-! Joint continuity of individually constructed compact connected lifts.
The starting point selects the sheet; genuine inverse charts give continuity
in the external parameter without assuming continuity of the chosen lifts. -/

noncomputable section
open Set Topology

namespace ExtendibilityPaper.Geometry

theorem continuous_joint_compact_lifts
    {P T X Y : Type*} [TopologicalSpace P]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [PreconnectedSpace T]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    (F : X → Y) (hF : Continuous F) (hloc : IsLocallyInjective F)
    (g : P → C(T, X)) (base : P → C(T, Y)) (hb : Continuous base)
    (hphysical : ∀ p t, F (g p t) = base p t)
    (hcharts : ∀ p t, ∃ e : OpenPartialHomeomorph X Y,
      g p t ∈ e.source ∧ (F : X → Y) = e)
    (t₀ : T) (hstart : Continuous (fun p => g p t₀)) :
    Continuous (fun pt : P × T => g pt.1 pt.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨p₀,t⟩
  obtain ⟨L⟩ := nonempty_nearbyMapLift F hF hloc (g p₀) (base p₀)
    (hphysical p₀) (hcharts p₀) univ isOpen_univ (fun _ => mem_univ _)
  let U : Set P := base ⁻¹' L.maps ∩ (fun p => (t₀,g p t₀)) ⁻¹' L.source
  have hU : IsOpen U := (L.open_maps.preimage hb).inter
    (L.open_source.preimage (continuous_const.prodMk hstart))
  have hp : p₀ ∈ U := ⟨L.base_mem,L.original_mem t₀⟩
  let φ : U → L.maps := fun q => ⟨base q.val,q.property.1⟩
  have hφ : Continuous φ := (hb.comp continuous_subtype_val).subtype_mk _
  have heq (q : U) : (g q.val : T → X) = fun t => L.lift (φ q,t) := by
    refine (T2Space.isSeparatedMap F).eq_of_comp_eq hloc (g q.val).continuous
      (L.continuous_lift.comp (continuous_const.prodMk continuous_id)) ?_ t₀ ?_
    · funext t
      exact (hphysical q.val t).trans (L.physical (φ q,t)).symm
    · exact L.unique (φ q) t₀ (g q.val t₀) q.property.2 (hphysical q.val t₀)
  have hc : Continuous (fun qt : U × T => g qt.1.val qt.2) := by
    have hh := L.continuous_lift.comp ((hφ.comp continuous_fst).prodMk continuous_snd)
    exact hh.congr (fun qt => (congrFun (heq qt.1) qt.2).symm)
  have he : IsOpenEmbedding (fun qt : U × T => (qt.1.val,qt.2)) :=
    hU.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  exact (he.continuousAt_iff (g := fun pt : P × T => g pt.1 pt.2)
    (x := ((⟨p₀,hp⟩ : U),t))).mp hc.continuousAt

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.Geometry.continuous_joint_compact_lifts do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "continuous_joint_compact_lifts depends on forbidden axiom {ax}"
