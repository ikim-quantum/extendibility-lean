import ExtendibilityPaper.Geometry.TameOuterEnlargementReference
import ExtendibilityPaper.Geometry.TamePointSimilarityWitness
import ExtendibilityPaper.Geometry.TameFamilyAmplification
import ExtendibilityPaper.Geometry.TameParameterBuffer
import ExtendibilityPaper.Geometry.TameRelativeFamilyStart

/-! A derived small-scale family amplifies into the prescribed tame space,
after the actual outer enlargement. The original fixed reference collar
controls the full new closed collar. Embedded terminal completions and one
finite data guard are retained by the same actual path. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry
open TameParameterSpace WorkingCollar

namespace TameParameterSpace.Point
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {ε Q s : ℝ}

/-- One actual centered similarity amplifies the supplied smaller scale. -/
def centeredAmplifyAt (p : Point b ε) (c : Ambient d) (hs : 1≤s)
    (hQ : 0<Q) (hQε : Q≤s*ε) : Point b Q :=
  (similarity (c-s • c) s (zero_lt_one.trans_le hs)
    (LinearIsometryEquiv.refl ℝ (Ambient d)) p).restrictScale hQ hQε

@[simp] theorem centeredAmplifyAt_map (p : Point b ε) (c : Ambient d) (hs : 1≤s)
    (hQ : 0<Q) (hQε : Q≤s*ε) (x : M) :
    (p.centeredAmplifyAt c hs hQ hQε).f.map x = c+s • (p.f.map x-c) := by
  change c-s • c+s • p.f.map x = _
  rw [smul_sub]
  abel

@[simp] theorem centeredAmplifyAt_normal (p : Point b ε) (c : Ambient d) (hs : 1≤s)
    (hQ : 0<Q) (hQε : Q≤s*ε) (n : N) :
    (p.centeredAmplifyAt c hs hQ hQε).normal.map n=p.normal.map n := rfl

theorem centeredAmplifyAt_completedMap (p : Point b ε) (c : Ambient d) (hs : 1≤s)
    (hQ : 0<Q) (hQε : Q≤s*ε) (a : ℝ) (z : Completion b a) :
    (p.centeredAmplifyAt c hs hQ hQε).completedMap (s*a)
      (scaleHomeomorph b s (zero_lt_one.trans_le hs) a z) = c+s • (p.completedMap a z-c) := by
  change (similarity (c-s • c) s (zero_lt_one.trans_le hs)
    (LinearIsometryEquiv.refl ℝ (Ambient d)) p).completedMap (s*a) _ = _
  rw [similarity_completedMap]
  change c-s • c+s • p.completedMap a z = _
  rw [smul_sub]
  abel

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]

theorem continuous_centeredAmplifyAt (c : Ambient d) (hs : 1≤s)
    (hQ : 0<Q) (hQε : Q≤s*ε) :
    Continuous (fun p : Point b ε => p.centeredAmplifyAt c hs hQ hQε) :=
  (continuous_restrictScale hQ hQε).comp
    (continuous_similarity (c-s • c) s (zero_lt_one.trans_le hs)
      (LinearIsometryEquiv.refl ℝ (Ambient d)))

variable [CompactSpace M] [T2Space M]

omit [IsManifold (𝓡 (d-1)) ∞ N] in
/-- An embedded terminal completion stays embedded at every width within
its actually scaled width; no endpoint completion embedding is postulated. -/
theorem centeredAmplifyAt_completedMap_isClosedEmbedding
    (p : Point b ε) (c : Ambient d) (hs : 1≤s) (hQ : 0<Q) (hQε : Q≤s*ε)
    {a w : ℝ} (ha : a≤s*w) (hemb : IsClosedEmbedding (p.completedMap w)) :
    IsClosedEmbedding ((p.centeredAmplifyAt c hs hQ hQε).completedMap a) := by
  let q := p.centeredAmplifyAt c hs hQ hQε
  have hcomp : Function.Injective
      (q.completedMap (s*w) ∘ scaleHomeomorph b s (zero_lt_one.trans_le hs) w) := by
    intro x y hxy
    change q.completedMap (s*w) (scaleHomeomorph b s (zero_lt_one.trans_le hs) w x) =
      q.completedMap (s*w) (scaleHomeomorph b s (zero_lt_one.trans_le hs) w y) at hxy
    rw [p.centeredAmplifyAt_completedMap c hs hQ hQε,
      p.centeredAmplifyAt_completedMap c hs hQ hQε] at hxy
    apply hemb.injective
    exact sub_left_injective (smul_right_injective (M:=Ambient d)
      (zero_lt_one.trans_le hs).ne' (add_left_cancel hxy))
  have hbig := hcomp.of_comp_right (scaleHomeomorph b s (zero_lt_one.trans_le hs) w).surjective
  apply q.continuous_completedMap a |>.isClosedEmbedding
  intro x y hxy
  apply WorkingCollar.inclusion_injective ha
  apply hbig
  simpa only [q.completedMap_inclusion] using hxy

end TameParameterSpace.Point

namespace TameRelative.Reference
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] [T2Space M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N]
variable {b : SmoothBoundary d M N} {Q ε A s : ℝ} {K : Set N}
variable (F : Reference b Q Kᶜ) (c : Ambient d) (hA : 0<A) (hs : 1≤s)
    (hplace : F.base.ConfinedCollarPlacement K c A 1)
    (hε : 0<ε) (hεQ : ε≤Q) (hQε : Q≤s*ε)
    (p : unitInterval → Point b ε) (hp : Continuous p)
    (hp0 : p 0=F.base.restrictScale hε hεQ)
    (hfixed : ∀t, EqOn (p t).f.map F.base.f.map F.collar.region)

/-- The actual amplified middle family is joined to the constructed initial
confined path, with the full enlarged closed reference collar fixed. -/
def outerEnlargementAmplifiedPath :
    Path (F.outerEnlargement c hA hs hplace).base
      ((p 1).centeredAmplifyAt c hs F.base.positive hQε) := by
  let q : unitInterval → Point b Q := fun t => (p t).centeredAmplifyAt c hs F.base.positive hQε
  have hq0 : q 0=F.base.centeredDilationAt c s hs := by
    apply Point.eq_of_map_eq
    intro x
    rw [Point.centeredAmplifyAt_map,Point.centeredDilationAt_map,hp0]
    rfl
  let middle : Path (F.base.centeredDilationAt c s hs) (q 1) := {
    toFun := q
    continuous_toFun := (Point.continuous_centeredAmplifyAt c hs F.base.positive hQε).comp hp
    source' := hq0
    target' := rfl }
  exact (F.base.outerEnlargementConfinedPath K c hA hs hplace
    (by simpa only [compl_compl] using F.fixed_clopen.compl)).trans middle

include hfixed in
/-- Every actual source occurrence of the full new closed-Q collar is fixed
throughout both stages of the path. -/
theorem outerEnlargementAmplifiedPath_fixed (t : unitInterval) (x : M)
    (hx : x∈(F.outerEnlargement c hA hs hplace).collar.region) :
    (F.outerEnlargementAmplifiedPath c hA hs hplace hε hεQ hQε p hp hp0 t).f.map x =
      (F.outerEnlargement c hA hs hplace).base.f.map x := by
  obtain ⟨z,rfl⟩ := hx
  have hmiddle (u : unitInterval) :
      ((p u).centeredAmplifyAt c hs F.base.positive hQε).f.map
        ((F.outerEnlargement c hA hs hplace).collar.map z) =
      (F.outerEnlargement c hA hs hplace).base.f.map
        ((F.outerEnlargement c hA hs hplace).collar.map z) := by
    rw [Point.centeredAmplifyAt_map]
    rw [hfixed u (F.outerEnlargement_collar_region_subset c hA hs hplace ⟨z,rfl⟩)]
    rw [F.outerEnlargement_collar_map]
    have hout := (hplace z.1.val (divideClosedDepth s hs z.2).val
      (divideClosedDepth s hs z.2).property.1 (divideClosedDepth s hs z.2).property.2).2 z.1.property
    have he := F.collar.normal_formula (z.1,divideClosedDepth s hs z.2)
    have hb : F.base.f.map (b.inclusion z.1.val)=F.base.f.boundaryMap z.1.val := by
      change F.base.f.map (b.inclusion z.1.val)=F.base.f.map (F.base.f.boundary.inclusion z.1.val)
      rw [F.base.boundary_eq]
    rw [hb] at he
    have hd : 2*A≤dist (F.base.f.map (F.collar.map (z.1,divideClosedDepth s hs z.2))) c := by
      rw [he]
      simpa only [one_mul] using hout.le
    exact (ConfinedOuterEnlargement.enlargement_exterior c hA hs hd).symm
  rw [outerEnlargementAmplifiedPath,Path.trans_apply]
  split_ifs
  · exact F.base.outerEnlargementConfinedPath_fixed_closed_collar K c hA hs hplace
      (by simpa only [compl_compl] using F.fixed_clopen.compl)
      (F.outerEnlargement c hA hs hplace).collar _ z
  · exact hmiddle _

include hfixed hε hεQ hp hp0 in
/-- The complete relative path, with a genuinely embedded terminal working
completion and one finite data guard for the same physical path. -/
theorem exists_outerEnlargement_embedded_path
    (hend : IsClosedEmbedding ((p 1).completedMap (ε/2)))
    {a : ℝ} (ha : 0≤a) (haε : a≤s*(ε/2)) :
    ∃ q₁ : Region (F.outerEnlargement c hA hs hplace),
      ∃ γ : Path (Region.basePoint (F.outerEnlargement c hA hs hplace)) q₁,
        q₁.val=(p 1).centeredAmplifyAt c hs F.base.positive hQε ∧
        (∀x, q₁.val.f.map x=c+s • ((p 1).f.map x-c)) ∧
        (∀t, EqOn (γ t).val.f.map (F.outerEnlargement c hA hs hplace).base.f.map
          (F.outerEnlargement c hA hs hplace).collar.region) ∧
        IsClosedEmbedding (q₁.val.completedMap a) ∧
        ∃ G > 0, ∀t, (γ t).val.HasDataBuffer (closedBall 0 G) a := by
  let JF := F.outerEnlargement c hA hs hplace
  let γ := F.outerEnlargementAmplifiedPath c hA hs hplace hε hεQ hQε p hp hp0
  have hfixedγ (t : unitInterval) : EqOn (γ t).f.map JF.base.f.map JF.collar.region := by
    intro x hx
    exact F.outerEnlargementAmplifiedPath_fixed c hA hs hplace hε hεQ hQε p hp hp0 hfixed t x hx
  have hbγ (t : unitInterval) (n : N) (hn : n∈Kᶜ) :
      (γ t).f.map (b.inclusion n)=JF.base.f.map (b.inclusion n) := by
    apply hfixedγ t
    exact ⟨(⟨n,hn⟩,⟨0,le_rfl,F.base.positive.le⟩),JF.collar.boundary_eq ⟨n,hn⟩⟩
  obtain ⟨q₁,hq₁,δ,hδ⟩ := JF.lift_path_from_region (Region.basePoint JF) γ hbγ
  obtain ⟨G,hG,hbuffer⟩ := Point.exists_uniform_dataGuard
    (fun t => (δ t).val) (continuous_subtype_val.comp δ.continuous) ha
  refine ⟨q₁,δ,hq₁,?_,?_,?_,G,hG,hbuffer⟩
  · intro x
    rw [hq₁,Point.centeredAmplifyAt_map]
  · intro t x hx
    rw [hδ]
    exact hfixedγ t hx
  · rw [hq₁]
    exact (p 1).centeredAmplifyAt_completedMap_isClosedEmbedding c hs F.base.positive hQε haε hend

end TameRelative.Reference
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_map,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_normal,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_completedMap,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.continuous_centeredAmplifyAt,
    ``ExtendibilityPaper.Geometry.TameParameterSpace.Point.centeredAmplifyAt_completedMap_isClosedEmbedding,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementAmplifiedPath,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementAmplifiedPath_fixed,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_outerEnlargement_embedded_path] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
