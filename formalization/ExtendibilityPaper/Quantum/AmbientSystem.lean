import ExtendibilityPaper.Quantum.FiniteSystem
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.MetricSpace.Bounded
import Lean.Util.CollectAxioms

/-!
# Locally finite physical spins and immersed occurrences

Sites in compact physical sets are finite. A bounded region in a proper
metric space therefore has an actual finite tensor-product state space.
For a compact continuous locally injective source, the occurrence set is
proved finite: only finitely many physical sites occur, and every fiber is
compact and discrete. Source points are never identified merely because
their physical images agree.
-/

noncomputable section

namespace ExtendibilityPaper

universe u v w

/-- Physical labels with positive finite-dimensional local Hilbert spaces.
Several labels may occupy a position; local finiteness counts labels. -/
structure AmbientSpinSystem (E : Type u) [TopologicalSpace E] where
  Site : Type v
  position : Site → E
  dim : Site → ℕ
  dim_pos : ∀ i, 0 < dim i
  finite_on_compact : ∀ K : Set E, IsCompact K → {i | position i ∈ K}.Finite

namespace AmbientSpinSystem

section General

variable {E : Type u} [TopologicalSpace E] (H : AmbientSpinSystem.{u,v} E)

abbrev siteBasis (i : H.Site) := Fin (H.dim i)

instance siteDecidableEq : DecidableEq H.Site := Classical.decEq _

instance (i : H.Site) : Nonempty (H.siteBasis i) :=
  ⟨⟨0, H.dim_pos i⟩⟩

def sitesIn (U : Set E) : Set H.Site := {i | H.position i ∈ U}

theorem finite_sitesIn_compact {K : Set E} (hK : IsCompact K) :
    (H.sitesIn K).Finite := H.finite_on_compact K hK

end General

section Metric

variable {E : Type u} [MetricSpace E] [ProperSpace E] (H : AmbientSpinSystem.{u,v} E)

theorem finite_sitesIn_bounded {U : Set E} (hU : Bornology.IsBounded U) :
    (H.sitesIn U).Finite :=
  (H.finite_sitesIn_compact hU.isCompact_closure).subset
    (fun _ hi => subset_closure hi)

/-- The finite set of all physical labels in a bounded region. -/
def regionSites (U : Set E) (hU : Bornology.IsBounded U) : Finset H.Site :=
  (H.finite_sitesIn_bounded hU).toFinset

@[simp] theorem mem_regionSites (U : Set E) (hU : Bornology.IsBounded U) (i : H.Site) :
    i ∈ H.regionSites U hU ↔ H.position i ∈ U := Set.Finite.mem_toFinset _

theorem regionSites_mono {U V : Set E} (hU : Bornology.IsBounded U)
    (hV : Bornology.IsBounded V) (h : U ⊆ V) : H.regionSites U hU ⊆ H.regionSites V hV := by
  intro i hi
  exact (H.mem_regionSites V hV i).mpr (h ((H.mem_regionSites U hU i).mp hi))

abbrev RegionBasis (U : Set E) (hU : Bornology.IsBounded U) :=
  FiniteSystem.Basis H.siteBasis (H.regionSites U hU)

abbrev RegionState (U : Set E) (hU : Bornology.IsBounded U) :=
  QState (H.RegionBasis U hU)

/-- Literal physical partial trace between bounded regions. -/
def restriction {U V : Set E} (hU : Bornology.IsBounded U)
    (hV : Bornology.IsBounded V) (h : U ⊆ V) :
    QChannel (H.RegionBasis V hV) (H.RegionBasis U hU) := by
  classical
  exact FiniteSystem.restriction (H := H.siteBasis) (H.regionSites_mono hU hV h)

theorem restriction_trans {U V W : Set E} (hU : Bornology.IsBounded U)
    (hV : Bornology.IsBounded V) (hW : Bornology.IsBounded W)
    (hUV : U ⊆ V) (hVW : V ⊆ W) (ρ : H.RegionState W hW) :
    (H.restriction hU hV hUV).mapState ((H.restriction hV hW hVW).mapState ρ) =
      (H.restriction hU hW (hUV.trans hVW)).mapState ρ := by
  simpa only [restriction, FiniteSystem.restrictState] using
    FiniteSystem.restrictState_trans (H := H.siteBasis)
      (H.regionSites_mono hV hW hVW) (H.regionSites_mono hU hV hUV) ρ

end Metric

section Occurrences

variable {E : Type u} [TopologicalSpace E] (H : AmbientSpinSystem.{u,v} E)
variable {M : Type w} [TopologicalSpace M]

/-- A spin occurrence remembers both its physical label and its source point. -/
def Occurrence (f : M → E) := {p : H.Site × M // f p.2 = H.position p.1}

def occurrence (f : M → E) (i : H.Site) (x : M) (h : f x = H.position i) :
    H.Occurrence f := ⟨(i,x), h⟩

omit [TopologicalSpace M] in
/-- Two sheets at the same physical site still give different tensor factors. -/
theorem occurrence_ne_of_source_ne {f : M → E} {i : H.Site} {x y : M}
    (hx : f x = H.position i) (hy : f y = H.position i) (hxy : x ≠ y) :
    H.occurrence f i x hx ≠ H.occurrence f i y hy := by
  intro he
  exact hxy (congrArg (fun p : H.Occurrence f => p.val.2) he)

variable [CompactSpace M] [T1Space E]

/-- Compact locally injective continuous maps have finite fibers. -/
theorem finite_fiber {f : M → E} (hf : Continuous f) (hinj : IsLocallyInjective f)
    (y : E) : Finite {x : M // f x = y} := by
  let Z := {x : M // f x = y}
  have hc : IsClosed {x : M | f x = y} := isClosed_singleton.preimage hf
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hc.isCompact
  have hi : IsLocallyInjective (fun _ : Z => y) := by
    have hh := hinj.comp_right (g := fun x : Z => x.val) continuous_subtype_val
      Subtype.val_injective
    convert hh using 1
    funext x
    exact x.property.symm
  let : DiscreteTopology Z := (discreteTopology_iff_locallyInjective y).mpr hi
  exact finite_of_compact_of_discrete

/-- Finiteness is derived from compact image labels and finite source fibers. -/
theorem finite_occurrences {f : M → E} (hf : Continuous f) (hinj : IsLocallyInjective f) :
    Finite (H.Occurrence f) := by
  let I := {i : H.Site // H.position i ∈ Set.range f}
  have hI : (H.sitesIn (Set.range f)).Finite :=
    H.finite_sitesIn_compact (isCompact_range hf)
  let : Finite I := hI.to_subtype
  let (i : I) : Finite {x : M // f x = H.position i.val} := finite_fiber hf hinj _
  let encode : H.Occurrence f → (i : I) × {x : M // f x = H.position i.val} :=
    fun p => ⟨⟨p.val.1, ⟨p.val.2, p.property⟩⟩, ⟨p.val.2, p.property⟩⟩
  apply Finite.of_injective encode
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun z => z.1.val) he
  · exact congrArg (fun z => z.2.val) he

@[instance_reducible] def occurrenceFintype {f : M → E} (hf : Continuous f)
    (hinj : IsLocallyInjective f) :
    Fintype (H.Occurrence f) :=
  @Fintype.ofFinite _ (H.finite_occurrences hf hinj)

/-- Tensor factors are indexed by occurrences, not by the physical image. -/
abbrev ImmersedBasis (f : M → E) := (p : H.Occurrence f) → H.siteBasis p.val.1

@[instance_reducible] def immersedBasisFintype {f : M → E} (hf : Continuous f)
    (hinj : IsLocallyInjective f) :
    Fintype (H.ImmersedBasis f) := by
  classical
  letI := H.occurrenceFintype hf hinj
  infer_instance

/-- Density matrices on the finite occurrence-indexed tensor product. -/
abbrev ImmersedState {f : M → E} (hf : Continuous f) (hinj : IsLocallyInjective f) :=
  @QState (H.ImmersedBasis f) (H.immersedBasisFintype hf hinj) (Classical.decEq _)

end Occurrences

end AmbientSpinSystem

end ExtendibilityPaper

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.AmbientSpinSystem.finite_sitesIn_bounded,
      ``ExtendibilityPaper.AmbientSpinSystem.restriction_trans,
      ``ExtendibilityPaper.AmbientSpinSystem.finite_fiber,
      ``ExtendibilityPaper.AmbientSpinSystem.finite_occurrences,
      ``ExtendibilityPaper.AmbientSpinSystem.occurrence_ne_of_source_ne] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
