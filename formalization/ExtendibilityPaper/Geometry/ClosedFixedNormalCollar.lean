import ExtendibilityPaper.Geometry.ClosedFixedNormalCollarSupport
import ExtendibilityPaper.Geometry.CompactLiftEndpoint
import ExtendibilityPaper.Geometry.WorkingCollarTransportedInward

/-! The genuine closed inward collar at the full tame radius.
Compactness and local physical inverse charts construct the endpoint in the
original source. No value of the totalized collar chart at radius `R` is used.
Physical injectivity is needed only for the subsequent embedding conclusion. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry
open TameParameterSpace WorkingCollar ImmersedRegion

variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {R : ℝ}

/-- A full closed-radius inward collar, including a proved endpoint value. -/
structure ClosedFixedNormalCollar (p : Point b R) (K : Set N) where
  map : K × Icc (0 : ℝ) R → M
  continuous_map : Continuous map
  agrees_inner : ∀ z, z.2.val < R →
    map z = p.collar.chart (z.1.val,inwardHalf z.2.val)
  boundary_eq : ∀ n : K, map (n,⟨0,le_rfl,p.positive.le⟩) = b.inclusion n.val
  normal_formula : ∀ z, p.f.map (map z) =
    p.f.map (b.inclusion z.1.val) - z.2.val • p.normal.map z.1.val

namespace ClosedFixedNormalCollar

def physical (p : Point b R) (K : Set N) (z : K × Icc (0 : ℝ) R) : Ambient d :=
  p.f.map (b.inclusion z.1.val) - z.2.val • p.normal.map z.1.val

def region {p : Point b R} {K : Set N} (c : ClosedFixedNormalCollar p K) : Set M :=
  range c.map

theorem continuous_physical (p : Point b R) (K : Set N) :
    Continuous (physical p K) :=
  (p.f.map.contMDiff.continuous.comp
    (b.inclusion.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_fst))).sub
    ((continuous_subtype_val.comp continuous_snd).smul
      (p.normal.map.contMDiff.continuous.comp (continuous_subtype_val.comp continuous_fst)))

theorem isCompact_region [CompactSpace N] {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (hK : IsClosed K) : IsCompact c.region := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact isCompact_range c.continuous_map

theorem isClosed_region [CompactSpace N] [T2Space M] {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (hK : IsClosed K) : IsClosed c.region :=
  (c.isCompact_region hK).isClosed

/-- The boundary starting point and physical normal ray uniquely determine
the entire closed collar, including its endpoint. -/
theorem map_unique [T2Space M] {p : Point b R} {K : Set N}
    (c c' : ClosedFixedNormalCollar p K) : c.map = c'.map := by
  let : PreconnectedSpace (Icc (0 : ℝ) R) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  funext z
  have heq : (fun t : Icc (0 : ℝ) R => c.map (z.1,t)) =
      (fun t => c'.map (z.1,t)) := by
    refine (T2Space.isSeparatedMap p.f.map).eq_of_comp_eq p.f.isLocallyInjective
      (c.continuous_map.comp (continuous_const.prodMk continuous_id))
      (c'.continuous_map.comp (continuous_const.prodMk continuous_id)) ?_
      ⟨0,le_rfl,p.positive.le⟩ ?_
    · funext t
      exact (c.normal_formula (z.1,t)).trans (c'.normal_formula (z.1,t)).symm
    · exact (c.boundary_eq z.1).trans (c'.boundary_eq z.1).symm
  exact congrFun heq z.2

instance [T2Space M] {p : Point b R} {K : Set N} :
    Subsingleton (ClosedFixedNormalCollar p K) where
  allEq c c' := by
    have heq := c.map_unique c'
    cases c
    cases c'
    cases heq
    rfl

theorem map_injective_of_physical {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (h : Function.Injective (physical p K)) :
    Function.Injective c.map := by
  intro x y hxy
  apply h
  exact (c.normal_formula x).symm.trans ((congrArg p.f.map hxy).trans (c.normal_formula y))

theorem map_isEmbedding_of_physical {p : Point b R} {K : Set N}
    (c : ClosedFixedNormalCollar p K) (h : IsEmbedding (physical p K)) :
    IsEmbedding c.map := by
  apply IsEmbedding.of_comp c.continuous_map p.f.map.contMDiff.continuous
  have heq : p.f.map ∘ c.map = physical p K := funext c.normal_formula
  rwa [heq]

theorem map_isClosedEmbedding_of_physical [CompactSpace N] [T2Space M]
    {p : Point b R} {K : Set N} (c : ClosedFixedNormalCollar p K)
    (hK : IsClosed K) (h : Function.Injective (physical p K)) :
    IsClosedEmbedding c.map := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  exact c.continuous_map.isClosedEmbedding (c.map_injective_of_physical h)

def restrict {p : Point b R} {K L : Set N} (c : ClosedFixedNormalCollar p K)
    (hLK : L ⊆ K) : ClosedFixedNormalCollar p L where
  map z := c.map (⟨z.1.val,hLK z.1.property⟩,z.2)
  continuous_map := c.continuous_map.comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)
  agrees_inner z hz := c.agrees_inner (⟨z.1.val,hLK z.1.property⟩,z.2) hz
  boundary_eq n := c.boundary_eq ⟨n.val,hLK n.property⟩
  normal_formula z := c.normal_formula (⟨z.1.val,hLK z.1.property⟩,z.2)

end ClosedFixedNormalCollar

namespace TameParameterSpace.Point

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

/-- Each inward normal ray acquires an actual continuous endpoint in the
original source, by compactness inside a small working completion. -/
private theorem exists_closed_normal_ray (p : Point b R) (n : N) :
    ∃ γ : C(Icc (0 : ℝ) R, M),
      (∀ t, t.val < R → γ t = p.collar.chart (n,inwardHalf t.val)) ∧
      (∀ t, p.f.map (γ t) = p.f.map (b.inclusion n) - t.val • p.normal.map n) := by
  let a := R/2
  have ha : 0 < a := half_pos p.positive
  have haR : a < R := half_lt_self p.positive
  let Y := Completion b a
  let F : Y → Ambient d := p.completedMap a
  let compactSet : Set Y := range (original b a)
  have hcompact : IsCompact compactSet := isCompact_range (continuous_original b a)
  have hcharts : ∀ x ∈ compactSet, ∃ e : OpenPartialHomeomorph Y (Ambient d),
      x ∈ e.source ∧ (F : Y → Ambient d) = e := by
    rintro _ ⟨x,rfl⟩
    exact p.exists_interior_openPartialHomeomorph a ha haR (original b a x) (by
      change -a < (0 : ℝ); linarith)
  let γ : ℝ → Y := fun t => original b a (p.collar.chart (n,inwardHalf t))
  have hγ : ContinuousOn γ (Ico 0 R) := by
    apply (continuous_original b a).comp_continuousOn
    apply p.collar.chart.continuousOn.comp
      ((continuous_const.prodMk continuous_inwardHalf).continuousOn)
    intro t ht
    rw [p.collar.source_eq]
    change max 0 t < R
    rw [max_eq_right ht.1]
    exact ht.2
  let g : ℝ → Ambient d := fun t => p.f.map (b.inclusion n) - t • p.normal.map n
  have hg : Continuous g := continuous_const.sub (continuous_id.smul continuous_const)
  have hphys : ∀ t ∈ Ico 0 R, F (γ t) = g t := by
    intro t ht
    rw [show F (γ t) = p.f.map (p.collar.chart (n,inwardHalf t)) from
      p.completedMap_original a _]
    have hs : (n,inwardHalf t) ∈ p.collar.chart.source := by
      rw [p.collar.source_eq]
      change max 0 t < R
      rw [max_eq_right ht.1]
      exact ht.2
    rw [p.collar.normal_formula _ hs]
    simp only [collarParameter,inwardHalf_coord,max_eq_right ht.1]
    change p.f.map (p.f.boundary.inclusion n) - t • p.normal.map n = g t
    rw [p.boundary_eq]
  obtain ⟨γbar,hbar,hagree,hmem,hformula⟩ :=
    CompactLiftEndpoint.exists_closed_extension F (p.continuous_completedMap a)
      (p.completedMap_isLocallyInjective a ha.le haR) compactSet hcompact hcharts
      p.positive γ hγ (fun t _ => mem_range_self _) g hg hphys
  let lift : C(Icc (0 : ℝ) R, M) :=
    ⟨fun t => (γbar t.val).val.1,
      continuous_fst.comp (continuous_subtype_val.comp hbar.domRestrict)⟩
  refine ⟨lift,?_,?_⟩
  · intro t ht
    change (γbar t.val).val.1 = _
    rw [hagree t.val ⟨t.property.1,ht⟩]
    rfl
  · intro t
    obtain ⟨x,hx⟩ := hmem t.val t.property
    have hh := hformula t.val t.property
    rw [← hx] at hh
    change p.completedMap a (original b a x) = _ at hh
    rw [p.completedMap_original] at hh
    change p.f.map ((γbar t.val).val.1) = _
    rw [← hx]
    exact hh

/-- Every compact tame source has a genuine closed collar at its full tame
radius. The endpoint is derived, and joint continuity follows from physical
inverse charts and uniqueness of lifts on the connected depth interval. -/
theorem nonempty_closedFixedNormalCollar (p : Point b R) (K : Set N) :
    Nonempty (ClosedFixedNormalCollar p K) := by
  classical
  choose ray hagree hformula using p.exists_closed_normal_ray
  let a := R/2
  have ha : 0 < a := half_pos p.positive
  have haR : a < R := half_lt_self p.positive
  let T := Icc (0 : ℝ) R
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let lifts : N → C(T,Completion b a) := fun n =>
    ⟨fun t => original b a (ray n t),(continuous_original b a).comp (ray n).continuous⟩
  let base : N → C(T,Ambient d) := fun n =>
    ⟨fun t => p.f.map (b.inclusion n) - t.val • p.normal.map n,
      continuous_const.sub (continuous_subtype_val.smul continuous_const)⟩
  have hb : Continuous base := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (p.f.map.contMDiff.continuous.comp
      (b.inclusion.contMDiff.continuous.comp continuous_fst)).sub
      ((continuous_subtype_val.comp continuous_snd).smul
        (p.normal.map.contMDiff.continuous.comp continuous_fst))
  let zero : T := ⟨0,le_rfl,p.positive.le⟩
  have hzero (n : N) : ray n zero = b.inclusion n := by
    rw [hagree n zero p.positive]
    change p.collar.chart (n,inwardHalf 0) = _
    rw [inwardHalf_eq_zero le_rfl,p.collar.boundary_eq,p.boundary_eq]
  have hstart : Continuous (fun n => lifts n zero) := by
    have hh := (continuous_original b a).comp b.inclusion.contMDiff.continuous
    exact hh.congr (fun n => (congrArg (original b a) (hzero n)).symm)
  have hc : Continuous (fun nt : N × T => lifts nt.1 nt.2) :=
    continuous_joint_compact_lifts (p.completedMap a) (p.continuous_completedMap a)
      (p.completedMap_isLocallyInjective a ha.le haR) lifts base hb
      (fun n t => (p.completedMap_original a _).trans (hformula n t))
      (fun n t => p.exists_interior_openPartialHomeomorph a ha haR (lifts n t) (by
        change -a < (0 : ℝ); linarith)) zero hstart
  have hsource : Continuous (fun nt : N × T => ray nt.1 nt.2) :=
    continuous_fst.comp (continuous_subtype_val.comp hc)
  exact ⟨{
    map := fun z => ray z.1.val z.2
    continuous_map := hsource.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    agrees_inner := fun z hz => hagree z.1.val z.2 hz
    boundary_eq := fun n => hzero n.val
    normal_formula := fun z => hformula z.1.val z.2 }⟩

/-- A chosen closed collar, backed by the compact endpoint construction. -/
def closedFixedNormalCollar (p : Point b R) (K : Set N) : ClosedFixedNormalCollar p K :=
  (p.nonempty_closedFixedNormalCollar K).some

end TameParameterSpace.Point
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.continuous_physical,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.isCompact_region,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.isClosed_region,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.map_unique,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.map_injective_of_physical,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.map_isEmbedding_of_physical,
      ``ExtendibilityPaper.Geometry.ClosedFixedNormalCollar.map_isClosedEmbedding_of_physical,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.nonempty_closedFixedNormalCollar,
      ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.closedFixedNormalCollar] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
