import ExtendibilityPaper.SectionEight.GluedOuterWitnessReadout
import ExtendibilityPaper.SectionNine.MergingSmallRatioChannel

/-! # Theorem 9.16: the glued quotient inside the working source of the attachment

The readouts of Theorem 9.16 are stated on a topological quotient `T` of
the bridge with the old material (`Q'.Bridge` of `IsExteriorGluing`), which
is homeomorphic to `Glued l₀ r₀` for two embeddings of a seam. Theorem 9.15
produces its state on the completion of the smooth glued manifold
`Glued l k` of Section 8, whose right parent is the old host with its own
working collar. The old material of `T` may be larger than the host: it may
contain part of the outer working collar of the host.

`exists_quotient_embedding` embeds `T` in the completion. Points of the
bridge go to their original points through the left parent. Points of the
old material go through the right parent, by the inverse of the completed
map of the host on a compact set `C` on which it is injective. The set `C`
contains the host and lies in its selected witness, so it may contain the
closed outer strips over the boundary labels off the seam, and no strip over
the seam. The two seams are compared by their physical points only. The
image lies in the left visible region together with the image of `C`,
which is the visible region of the placement that retains the old outer
collar.

`exists_working_section` turns a continuous embedded section of `T` over an
ambient set into a continuous section of the glued working source over the
same set, with the points read on the bridge and on the old material
identified, and with an embedded range (`section_sheet_isEmbedding`). The
range is the sheet `K` of `ball_sheet` and of `merging_of_bridge_sector`,
and the section is the one used by the exterior readout on a source.
`traceLeft_mem_informationConvexOn` passes from a state with a spectator to
its traced state. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open SectionEight
open Set Function Topology _root_.ExtendibilityPaper.Geometry
  _root_.ExtendibilityPaper.Geometry.ImmersedRegion _root_.ExtendibilityPaper.Geometry.WorkingCollar
  ExtensionSide ExtensionPair
open ImmersedConstraints TameParameterSpace TameStateFamily MarkovTensor FiniteSystem
open scoped Manifold ContDiff

/-! ### Tracing the spectator of an information convex state -/

section Trace
universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] (s : Source H X)
variable {U : Set E} {R r : ℝ}

/-- The traced state of a member of the information convex set with a
spectator is a member of the information convex set, with the same witness
region. -/
theorem traceLeft_mem_informationConvexOn (data : BallDataOn H U R) {V W : Set X} (hVW : V ⊆ W)
    (hr : r ≤ R) (Z : Type*) [Fintype Z] [DecidableEq Z] (τ : QState (Z × s.RegionBasis V))
    (hτ : τ ∈ (constraints s data W r hr).informationConvexWithAncilla Z
      (s.regionSites_mono hVW)) :
    (QChannel.traceLeft Z _).mapState τ ∈ informationConvexOn s data V W hVW r hr := by
  obtain ⟨wit,hwit,rfl⟩ := hτ
  exact ⟨(QChannel.traceLeft Z _).mapState wit,hwit,(traceLeft_ancilla_mapState _ wit).symm⟩

end Trace

/-! ### The sheet of a section -/

section Sheet
variable {E X T : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace T]

/-- A section of `T` over an ambient set, followed by an embedding of `T`
over the physical maps, has an embedded image: the physical map restricted
to the image is an embedding. -/
theorem section_sheet_isEmbedding (smap : X → E) (phys : T → E) (Θ : T → X)
    (hΘ : IsEmbedding Θ) (lifts : ∀ t, smap (Θ t) = phys t) {V : Set E} (σ : C(↥V,T))
    (hσ : IsEmbedding σ) (right : ∀ x, phys (σ x) = x.val) :
    IsEmbedding (fun z : ↥(range (Θ ∘ σ)) => smap z.val) := by
  have emb : IsEmbedding (Θ ∘ σ) := hΘ.comp hσ
  let h := emb.toHomeomorph
  have eq : (fun z : ↥(range (Θ ∘ σ)) => smap z.val) = Subtype.val ∘ h.symm := by
    funext z
    obtain ⟨x,rfl⟩ := h.surjective z
    change smap (Θ (σ x)) = (h.symm (h x)).val
    rw [h.symm_apply_apply,lifts,right]
  rw [eq]
  exact IsEmbedding.subtypeVal.comp h.symm.isEmbedding

end Sheet

/-! ### The quotient in the completion of the glued manifold -/

variable {d : ℕ} [NeZero d]
variable {M S M' S' N : Type*}
variable [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M] [T2Space M]
  [TopologicalSpace S] [ChartedSpace (Ambient (d-1)) S]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] [T2Space M']
  [TopologicalSpace S'] [ChartedSpace (Ambient (d-1)) S']
  [CompactSpace S] [T2Space S] [IsManifold (𝓡 (d-1)) ∞ S]
  [CompactSpace S'] [T2Space S'] [IsManifold (𝓡 (d-1)) ∞ S']
  [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable {f : ImmersedRegion d M S} {g : ImmersedRegion d M' S'}
  {n : f.UnitNormal} {n' : g.UnitNormal} {R a : ℝ}
variable (u : f.InnerNormalCollar n R) (v : g.InnerNormalCollar n' R)
  (hc : f.CurvatureBound n R) (hc' : g.CurvatureBound n' R)
variable (j : N ↪ S) (j' : N ↪ S') (hj : IsOpenEmbedding j) (hj' : IsOpenEmbedding j')
  (ha : 0 < a) (haR : a < R)
  (agree : ∀ z, f.boundaryMap (j z) = g.boundaryMap (j' z))
  (opposite : ∀ z, n'.map (j' z) = -n.map (j z))

local notation "l" => boundaryMark (f := f) j
local notation "k" => boundaryMark (f := g) j'
local notation "A" => immersedGluedAtlas u v hc hc' j j' hj hj' ha haR agree opposite
local notation "G₀" => parametrizedGluedRegion u v hc hc' j j' hj hj' ha haR agree opposite
local notation "c" => immersedCollars u v j j' hj.continuous hj'.continuous ha.le haR
local notation "L" => ExtensionPair.left ha j j' c
local notation "Tr" => ExtensionPair.right ha j j' c
local notation "B₀" => ImmersedRegion.boundary G₀
set_option quotPrecheck false
local notation "ιL" => embedding (B := B₀) f.boundary L
local notation "ιR" => embedding (B := B₀) g.boundary Tr

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡∂ d) ∞ M'] [CompactSpace M] [CompactSpace M']
variable (H : AmbientSpinSystem (Ambient d))
local notation "sL" => workingSource H (pointOfCollar u hc (ha.trans haR)) a ha.le haR
local notation "sR" => workingSource H (pointOfCollar v hc' (ha.trans haR)) a ha.le haR
local notation "sG" => gluedWorkingSource u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eL" => leftWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
local notation "eR" => rightWorkingEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H

/-- **The glued quotient in the completion.** `T` is homeomorphic to
`Glued l₀ r₀`, with physical map `f.map` on the left parent and `q` on the
right one. The seam of `T` and the seam `l`, `k` of Section 8 have the same
points of the left parent and the same physical points on the right. `C` is
a compact set of the completion of the host on which its completed map is
injective, containing the host, inside the selected witness off the seam,
and covering the range of `q`. -/
theorem exists_quotient_embedding {w : ℝ}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] (phys : T → Ambient d)
    {N₀ M₁ : Type*} [TopologicalSpace M₁] (q : M₁ → Ambient d) (hq : Continuous q)
    (qinj : Injective q) (l₀ : N₀ ↪ M) (r₀ : N₀ ↪ M₁) (e : Glued l₀ r₀ ≃ₜ T)
    (hleft : ∀ p, phys (e (Glued.left l₀ r₀ p)) = f.map p)
    (hright : ∀ y, phys (e (Glued.right l₀ r₀ y)) = q y)
    (seamIn : ∀ z, ∃ z', l z' = l₀ z ∧ g.boundaryMap (j' z') = q (r₀ z))
    (seamOut : ∀ z', ∃ z, l₀ z = l z' ∧ q (r₀ z) = g.boundaryMap (j' z'))
    {C : Set (Completion g.boundary a)} (hC : IsCompact C) (inj : InjOn (sR).map C)
    (seen : C ⊆ selectedWitnessRegion g.boundary a (range j') w)
    (whole : visibleRegion g.boundary a ⊆ C) (cover : range q ⊆ (sR).map '' C) :
    letI := (A).chartedSpace
    ∃ Θ : T → Completion B₀ a, IsEmbedding Θ ∧ (∀ t, (sG).map (Θ t) = phys t) ∧
      (∀ p, Θ (e (Glued.left l₀ r₀ p)) = (eL).map (original f.boundary a p)) ∧
      (∀ y, ∃ x ∈ C, (sR).map x = q y ∧ Θ (e (Glued.right l₀ r₀ y)) = (eR).map x) ∧
      range Θ ⊆ (eL).map '' visibleRegion f.boundary a ∪ (eR).map '' C := by
  let := (A).chartedSpace
  have hl := (f.boundary.inclusion.contMDiff.continuous.comp hj.continuous).isClosedEmbedding
    (l).injective
  have hk := (g.boundary.inclusion.contMDiff.continuous.comp hj'.continuous).isClosedEmbedding
    (k).injective
  let := Glued.hausdorff l k hl hk
  -- the completed map of the host on its original points
  have hostOriginal (m : M') : (sR).map (original g.boundary a m) = g.map m :=
    Point.completedMap_original (pointOfCollar v hc' (ha.trans haR)) a m
  have bridgeOriginal (p : M) : (sL).map (original f.boundary a p) = f.map p :=
    Point.completedMap_original (pointOfCollar u hc (ha.trans haR)) a p
  have leftOriginal (p : M) : (eL).map (original f.boundary a p) =
      original B₀ a (Glued.left l k p) := embedding_original f.boundary B₀ j L p
  have rightOriginal (m : M') : (eR).map (original g.boundary a m) =
      original B₀ a (Glued.right l k m) := embedding_original g.boundary B₀ j' Tr m
  -- the inverse of the completed map of the host on `C`
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC
  have cφ : Continuous (fun x : ↥C => (sR).map x.val) :=
    (sR).continuous_map.comp continuous_subtype_val
  have iφ : Injective (fun x : ↥C => (sR).map x.val) :=
    fun x y h => Subtype.ext (inj x.property y.property h)
  let hφ := (cφ.isClosedEmbedding iφ).isEmbedding.toHomeomorph
  have inRange (y : M₁) : q y ∈ range (fun x : ↥C => (sR).map x.val) := by
    obtain ⟨x,hx,hxy⟩ := cover ⟨y,rfl⟩
    exact ⟨⟨x,hx⟩,hxy⟩
  let sec : M₁ → Completion g.boundary a := fun y => (hφ.symm ⟨q y,inRange y⟩).val
  have csec : Continuous sec :=
    continuous_subtype_val.comp (hφ.symm.continuous.comp (hq.subtype_mk _))
  have sec_mem (y : M₁) : sec y ∈ C := (hφ.symm ⟨q y,inRange y⟩).property
  have sec_map (y : M₁) : (sR).map (sec y) = q y :=
    congrArg Subtype.val (hφ.apply_symm_apply ⟨q y,inRange y⟩)
  have sec_unique (y : M₁) (x : Completion g.boundary a) (hx : x ∈ C)
      (hxy : (sR).map x = q y) : sec y = x := inj (sec_mem y) hx ((sec_map y).trans hxy.symm)
  -- a point of `C` over an original point of the glued manifold is original
  have originalOnly (x : Completion g.boundary a) (hx : x ∈ C) (p : M)
      (same : (eL).map (original f.boundary a p) = (eR).map x) :
      ∃ m, x = original g.boundary a m ∧ Glued.left l k p = Glued.right l k m := by
    obtain ⟨y,rfl⟩ := (parentPoint_bijective g.boundary j' a).2 x
    rw [leftOriginal] at same
    change _ = embedding (B := B₀) g.boundary Tr (parentPoint g.boundary j' a y) at same
    rw [embedding_parentPoint (B := B₀) g.boundary Tr] at same
    rcases y with m | (⟨s,t⟩ | ⟨z,t⟩)
    · exact ⟨m,rfl,original_injective B₀ a same⟩
    · exact (t.property.2.ne ((original_eq_outer_iff B₀ a _ _).mp same).2).elim
    · exact ((((outer_mem_selectedWitnessRegion_iff ..).mp (seen hx)).resolve_left
        t.property.2.ne).1 (mem_range_self z)).elim
  -- the map on the two parents
  have compat (z : N₀) : (eL).map (original f.boundary a (l₀ z)) = (eR).map (sec (r₀ z)) := by
    obtain ⟨z',h1,h2⟩ := seamIn z
    have here : sec (r₀ z) = original g.boundary a (k z') :=
      sec_unique _ _ (whole ⟨_,rfl⟩) ((hostOriginal _).trans h2)
    rw [here,rightOriginal,leftOriginal,← h1]
    exact congrArg (original B₀ a) ((Glued.left_eq_right_iff l k).mpr ⟨z',rfl,rfl⟩)
  let Θ₀ : Glued l₀ r₀ → Completion B₀ a := Quotient.lift
    (Sum.elim (fun p => (eL).map (original f.boundary a p)) (fun y => (eR).map (sec y))) (by
      rintro (x | y) (x' | y') h
      · exact (show x = x' from h) ▸ rfl
      · obtain ⟨z,rfl,rfl⟩ := h
        exact compat z
      · obtain ⟨z,rfl,rfl⟩ := h
        exact (compat z).symm
      · exact (show y = y' from h) ▸ rfl)
  have embL := leftWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
  have embR := rightWorkingEmbedding_isEmbedding u v hc hc' j j' hj hj' ha haR agree opposite H
  have cΘ₀ : Continuous Θ₀ := continuous_quot_lift _
    ((embL.continuous.comp (continuous_original f.boundary a)).sumElim
      (embR.continuous.comp csec))
  have mixed (p : M) (y : M₁) (h : (eL).map (original f.boundary a p) = (eR).map (sec y)) :
      Glued.left l₀ r₀ p = Glued.right l₀ r₀ y := by
    obtain ⟨m,hm,glue⟩ := originalOnly (sec y) (sec_mem y) p h
    obtain ⟨z',rfl,rfl⟩ := (Glued.left_eq_right_iff l k).mp glue
    obtain ⟨z,hz1,hz2⟩ := seamOut z'
    refine (Glued.left_eq_right_iff l₀ r₀).mpr ⟨z,hz1,qinj ?_⟩
    rw [hz2,← sec_map y,hm,hostOriginal]
    rfl
  have iΘ₀ : Injective Θ₀ := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    rintro (p | y) (p' | y') h
    · exact congrArg (Glued.left l₀ r₀)
        (original_injective f.boundary a ((eL).injective h))
    · exact mixed p y' h
    · exact (mixed p' y h.symm).symm
    · have same := congrArg (sR).map ((eR).injective h)
      rw [sec_map,sec_map] at same
      exact congrArg (Glued.right l₀ r₀) (qinj same)
  refine ⟨Θ₀ ∘ e.symm,
    ((cΘ₀.comp e.symm.continuous).isClosedEmbedding (iΘ₀.comp e.symm.injective)).isEmbedding,
    ?_,?_,?_,?_⟩
  · intro t
    obtain ⟨x,rfl⟩ := e.surjective t
    change (sG).map (Θ₀ (e.symm (e x))) = _
    rw [e.symm_apply_apply]
    refine Quotient.inductionOn x ?_
    rintro (p | y)
    · exact ((eL).physical _).trans ((bridgeOriginal p).trans (hleft p).symm)
    · exact ((eR).physical _).trans ((sec_map y).trans (hright y).symm)
  · intro p
    change Θ₀ (e.symm (e (Glued.left l₀ r₀ p))) = _
    rw [e.symm_apply_apply]
    rfl
  · intro y
    refine ⟨sec y,sec_mem y,sec_map y,?_⟩
    change Θ₀ (e.symm (e (Glued.right l₀ r₀ y))) = _
    rw [e.symm_apply_apply]
    rfl
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective t
    change Θ₀ (e.symm (e x)) ∈ _
    rw [e.symm_apply_apply]
    refine Quotient.inductionOn x ?_
    rintro (p | y)
    · exact Or.inl ⟨_,⟨p,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,sec_mem y,rfl⟩

/-- **A section of the quotient as a section of the glued working source.**
A continuous embedded section `σ₀` of `T` over an ambient set `V` gives a
continuous section of the glued working source over `V` which is an
embedding, lies in the left visible region together with the image of `C`,
sends the points of `V` read on the left parent to their original points
and the points read on the old material into the image of `C`. Its range
is an embedded sheet: the physical map restricted to it is an embedding. -/
theorem exists_working_section {w : ℝ}
    {T : Type*} [TopologicalSpace T] [CompactSpace T] (phys : T → Ambient d)
    {N₀ M₁ : Type*} [TopologicalSpace M₁] (q : M₁ → Ambient d) (hq : Continuous q)
    (qinj : Injective q) (l₀ : N₀ ↪ M) (r₀ : N₀ ↪ M₁) (e : Glued l₀ r₀ ≃ₜ T)
    (hleft : ∀ p, phys (e (Glued.left l₀ r₀ p)) = f.map p)
    (hright : ∀ y, phys (e (Glued.right l₀ r₀ y)) = q y)
    (seamIn : ∀ z, ∃ z', l z' = l₀ z ∧ g.boundaryMap (j' z') = q (r₀ z))
    (seamOut : ∀ z', ∃ z, l₀ z = l z' ∧ q (r₀ z) = g.boundaryMap (j' z'))
    {C : Set (Completion g.boundary a)} (hC : IsCompact C) (inj : InjOn (sR).map C)
    (seen : C ⊆ selectedWitnessRegion g.boundary a (range j') w)
    (whole : visibleRegion g.boundary a ⊆ C) (cover : range q ⊆ (sR).map '' C)
    {V : Set (Ambient d)} (σ₀ : C(↥V,T)) (hσ : IsEmbedding σ₀)
    (right : ∀ x, phys (σ₀ x) = x.val) :
    letI := (A).chartedSpace
    ∃ fW : C(↥V,Completion B₀ a), IsEmbedding fW ∧ (∀ x, (sG).map (fW x) = x.val) ∧
      range fW ⊆ (eL).map '' visibleRegion f.boundary a ∪ (eR).map '' C ∧
      (∀ x p, σ₀ x = e (Glued.left l₀ r₀ p) → fW x = (eL).map (original f.boundary a p)) ∧
      (∀ x y, σ₀ x = e (Glued.right l₀ r₀ y) → fW x ∈ (eR).map '' C) ∧
      IsEmbedding (fun z : ↥(range fW) => (sG).map z.val) := by
  let := (A).chartedSpace
  obtain ⟨Θ,hΘ,lifts,onLeft,onRight,rng⟩ := exists_quotient_embedding u v hc hc' j j' hj hj' ha
    haR agree opposite H phys q hq qinj l₀ r₀ e hleft hright seamIn seamOut hC inj seen whole cover
  refine ⟨⟨Θ ∘ σ₀,hΘ.continuous.comp σ₀.continuous⟩,hΘ.comp hσ,
    fun x => (lifts _).trans (right x),?_,?_,?_,
    section_sheet_isEmbedding (sG).map phys Θ hΘ lifts σ₀ hσ right⟩
  · rintro _ ⟨x,rfl⟩
    exact rng ⟨σ₀ x,rfl⟩
  · intro x p hx
    change Θ (σ₀ x) = _
    rw [hx,onLeft]
  · intro x y hx
    obtain ⟨z,hz,-,eq⟩ := onRight y
    change Θ (σ₀ x) ∈ _
    rw [hx,eq]
    exact ⟨z,hz,rfl⟩

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.traceLeft_mem_informationConvexOn,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.section_sheet_isEmbedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_quotient_embedding,
      ``ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_working_section] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_quotient_embedding
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.exists_working_section
