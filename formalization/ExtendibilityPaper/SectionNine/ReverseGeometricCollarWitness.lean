import ExtendibilityPaper.SectionNine.BridgeGlobalSectorWindow
import ExtendibilityPaper.SectionNine.ReversePhysicalCollarSeam
import ExtendibilityPaper.SectionNine.ReversePhysicalBridgeVacuum

/-! The separate geometric-collar sector supplies one positive bridge
witness for both cuts of Proposition 9.12. Its pullbacks agree with the
physical reference on the half-open signed seams used in Section 8. -/
noncomputable section
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar SectionEight TameStateFamily ImmersedConstraints
open GeometricCollar FiniteEmbeddedWitness
variable {d : ℕ} [NeZero d] {M N A : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a r δ : ℝ}
  (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (hR : 0<R)
  (H : AmbientSpinSystem (Ambient d)) (ha : 0<a) (haw : a<R/8) (hr : 0<r)
  (hrR : r≤R) (j : Bool → A ↪ N)
local notation "P₀" => pointOfCollar u hc hR
local notation "old" => workingSource H P₀ a ha.le (show a<R by linarith)
local notation "V" => visibleRegion f.boundary a
local notation "W" => witnessRegion f.boundary a (2*r)
local notation "VW" => visibleRegion_subset_witnessRegion f.boundary a (mul_pos (by norm_num : (0:ℝ)<2) hr)
local notation "K" => fun i => occurrence P₀ a (range (j i))
local notation "cuts" => fun i => TrimmedBridgeEnd u hc H hR ha haw (j i) δ

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] in
private theorem chosen_chart_agrees (n : N) {t : ℝ} (ht : 0≤t) (htR : t<R) :
    (P₀).collar.chart (n,inwardHalf t)=u.chart (n,inwardHalf t) := by
  let I := Icc (0:ℝ) t
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let g (s : I) := u.chart (n,inwardHalf s.val)
  have src (s : I) : (n,inwardHalf s.val) ∈u.chart.source := by
    rw [u.source_eq]
    exact (max_eq_right s.property.1).trans_lt (s.property.2.trans_lt htR)
  have eq : (fun s : I => (P₀).inwardStrip t (n,s))=g := by
    apply (T2Space.isSeparatedMap f.map).eq_of_comp_eq f.isLocallyInjective
      (((P₀).continuous_inwardStrip htR).comp (continuous_const.prodMk continuous_id))
      (u.chart.continuousOn.comp_continuous (continuous_const.prodMk
        (continuous_inwardHalf.comp continuous_subtype_val)) src) _ (⟨0,le_rfl,ht⟩ : I)
    · exact ((P₀).inwardStrip_zero ht n).trans (by dsimp [g]; rw [inwardHalf_eq_zero le_rfl,u.boundary_eq])
    · funext s
      have a := (P₀).map_inwardStrip htR (n,s)
      have e := u.normal_formula _ (src s)
      exact a.trans (by simpa only [ImmersedRegion.collarParameter,inwardHalf_coord,max_eq_right s.property.1] using! e.symm)
  exact congrFun eq ⟨t,ht,le_rfl⟩

variable {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU)
local notation "data" => BallDataOn.ofFiniteState (R:=R) hU σ
local notation "seam" => fun (i : Bool) (E : cuts i) =>
  rightCutPoint E.v (j i) '' {z : Slab A a | -r≤z.2.val ∧ z.2.val<r}
local notation "trim" => fun (i : Bool) (E : cuts i) =>
  workingSource H (pointOfCollar E.v E.cv (by positivity)) a ha.le haw

theorem witness_for_both_geometric_cuts
    (emb : ∀i, InjOn (old).map (K i)) (within : ∀i, (old).map '' K i⊆U)
    (depth : δ∈Ioo (3*R/16) (5*R/16)) (E : ∀i : Bool, cuts i)
    (ρ : (old).RegionState V)
    (state : ρ∈separateSector (a:=a) (r:=r) hU σ P₀ ha.le (haw.trans (by linarith : R/8<R)) hr hrR (fun i => range (j i)) emb within) :
    ∃ η : (old).RegionState W, IsConsistentOn old data W r hrR η ∧
      ((old).restriction VW).mapState η=ρ ∧
      ∀ i, let C := witnessRegion (E i).g.boundary a (2*r)
           let Z := seam i (E i)
           let s := trim i (E i)
           ∃ (sub : Z⊆C) (inj : InjOn s.map Z) (buf : s.map '' Z⊆U)
             (ζ : s.RegionState C), IsConsistentOn s data C r hrR ζ ∧
             ζ=((E i).e.pullback ((E i).witness (2*r) (by positivity)).image_subset).mapState η ∧
             (s.restriction sub).mapState ζ=(toSource s inj hU buf).mapState σ := by
  obtain ⟨⟨η,consistent,restrict⟩,marginal⟩ := state
  change ((old).restriction VW).mapState η=ρ at restrict
  refine ⟨η,consistent,restrict,fun i => ?_⟩
  let e := E i
  have sub : seam i e⊆witnessRegion e.g.boundary a (2*r) := by
    rintro _ ⟨z,hz,rfl⟩
    unfold rightCutPoint
    split
    · change -(2*r)<0
      linarith
    · change -(2*r)<z.2.val
      linarith [hz.1]
  have here : e.e.map '' (seam i e)⊆K i := by
    rintro _ ⟨_,⟨z,_,rfl⟩,rfl⟩
    obtain ⟨t,ht,eq⟩ := e.slab_within_half_collar depth z
    rw [eq,←chosen_chart_agrees u hc hR (j i z.1) ht.1.le (ht.2.trans (half_lt_self hR))]
    exact mem_image_of_mem _ (mem_materialBand (mem_range_self z.1) ht.1.le ht.2)
  let kv := occurrence_visible P₀ a (range (j i))
  have known : ((old).restriction (kv.trans VW)).mapState η=(toSource old (emb i) hU (within i)).mapState σ := by
    rw [←(old).restriction_trans kv VW,restrict]
    exact marginal i
  have hw := (e.witness (2*r) (by positivity)).image_subset
  obtain ⟨hi,hu,hc',eq⟩ := cut_witness_single_vacuum old hU σ hrR e.e e.embedded.isEmbedding
    sub hw (kv.trans VW) (emb i) (within i) here η consistent known
  exact ⟨sub,hi,hu,_,hc',rfl,eq⟩

/-- A state in the separate sector of the global reference gives one
consistent extension for both trimmed parents. Each parent reads the
global marginal on its own physical seam, even when the two images overlap. -/
theorem global_witness_for_both_geometric_cuts (g : GlobalState H.siteBasis)
    (depth : δ∈Ioo (3*R/16) (5*R/16)) (E : ∀ i : Bool, cuts i)
    (emb : ∀ i, InjOn (old).map (K i)) (ρ : (old).RegionState V)
    (state : ρ∈globalSeparateSector g P₀ ha.le (haw.trans (by linarith : R/8<R))
      hr hrR (fun i => range (j i)) emb) :
    ∃ η : (old).RegionState W,
      IsConsistentOn old (BallDataOn.ofGlobalState (U:=univ) (R:=R) g) W r hrR η ∧
      ((old).restriction VW).mapState η=ρ ∧
      ∀ i, let C := witnessRegion (E i).g.boundary a (2*r)
           let Z := seam i (E i)
           let s := trim i (E i)
           let ζ := ((E i).e.pullback ((E i).witness (2*r) (by positivity)).image_subset).mapState η
           ∃ (sub : Z⊆C) (inj : InjOn s.map Z),
             IsConsistentOn s (BallDataOn.ofGlobalState (U:=univ) (R:=R) g) C r hrR ζ ∧
             (toPhysical s inj (source_bounded_image s Z)).mapState ((s.restriction sub).mapState ζ)=
               g.state (H.regionSites (s.map '' Z) (source_bounded_image s Z)) := by
  let U₀ := Metric.thickening R (range ((P₀).completedMap a))
  have bounded : Bornology.IsBounded U₀ :=
    (isCompact_range ((P₀).continuous_completedMap a)).isBounded.thickening
  have buffer : (P₀).HasDataBuffer U₀ a := fun z x hx =>
    Metric.mem_thickening_iff.mpr ⟨_, mem_range_self z, hx⟩
  have within (i : Bool) : (old).map '' K i⊆U₀ :=
    (image_subset_range _ _).trans buffer.range_subset
  have finiteState := state
  rw [←separateSector_window_eq_global g P₀ ha.le (haw.trans (by linarith : R/8<R))
    hr hrR (fun i => range (j i)) bounded buffer emb within] at finiteState
  obtain ⟨η,consistent,restrict,parents⟩ := witness_for_both_geometric_cuts
    u hc hR H ha haw hr hrR j bounded _ emb within depth E ρ finiteState
  have globalConsistency := (isConsistentOn_window_iff_global old g bounded
    (fun z _ => buffer z) hr hrR η).mp consistent
  refine ⟨η,globalConsistency,restrict,fun i => ?_⟩
  obtain ⟨sub,inj,buf,ζ,_,rfl,marginal⟩ := parents i
  exact ⟨sub,inj,(E i).e.pullback_isConsistent (E i).embedded.isEmbedding _
    ((E i).witness (2*r) (by positivity)).image_subset hrR η globalConsistency,
    (window_density_iff_global _ g bounded inj buf _ _).mp marginal⟩


end ExtendibilityPaper.SectionNine.ReversePhysical

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.witness_for_both_geometric_cuts,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.global_witness_for_both_geometric_cuts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
