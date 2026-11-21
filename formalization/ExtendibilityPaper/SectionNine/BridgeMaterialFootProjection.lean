import ExtendibilityPaper.SectionNine.BridgeShellCompactRim
import ExtendibilityPaper.SectionNine.BridgeFrameCoreSheet

/-! The foot map from the boundary of a material bridge to the inner sphere
of an annulus.

`rimFoot p G n = f.boundaryMap n + rimHeight p G n • ν n` is the first point
of the inner sphere on the inward normal line of the bridge through the
boundary point `n`. On the neighborhood `U` of the contact set given by
`compact_annulus_rim_normal_form` it has the following properties. None of
them uses a derivative.

* It takes values in the inner sphere, and at a boundary point on the sphere
  it is that point.
* It is the bridge immersion applied to `rimFootSource`, the point of the
  inward collar over `n` at depth `-rimHeight`. That point lies in the
  material annulus `A`. The collar chart is injective and the immersion is
  injective on `A`, so the foot map is injective on `U`.
* Its image is the part of the inner sphere in an open set of the ambient
  space, provided the whole sphere is in the image of `A`.
* It has a continuous inverse on its image.

So the foot map is a topological embedding of `U` onto an open subset of the
inner sphere. A boundary point of `U` is a contact point exactly when its
height vanishes, and exactly when it lies in `A`. The contact set is all of
the free part of the sphere near the attaching face, not only the rim of the
face: the rim is the frontier of the contact set in the sphere. -/

noncomputable section
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)

/-- The foot on the inner sphere of the normal line through a boundary point
of the bridge. -/
def rimFoot (G : SmoothDiskEmbedding d) (n : N) : Ambient d :=
  rimOffset p n (rimHeight p G n)

/-- The point of the source over the foot, in the inward collar. -/
def rimFootSource (G : SmoothDiskEmbedding d) (n : N) : M :=
  p.collar.chart (n,inwardHalf (-rimHeight p G n))

/-- The description of a material annulus near its contact with the boundary
of the bridge, as given by `compact_annulus_rim_normal_form`. -/
structure RimNormalForm (A : Set M) (G : SmoothDiskEmbedding d) (U : Set N) (ε : ℝ) : Prop where
  isOpen : IsOpen U
  pos : 0 < ε
  lt : ε < R
  continuousOn : ContinuousOn (rimHeight p G) U
  lower : ∀ n ∈ U, -ε < rimHeight p G n
  nonpos : ∀ n ∈ U, rimHeight p G n ≤ 0
  frontier_iff : ∀ n ∈ U, ∀ t : ℝ, |t| < ε →
    (rimOffset p n t ∈ frontier G.image ↔ rimHeight p G n = t)
  annulus_iff : ∀ n ∈ U, ∀ t ∈ Ico 0 ε,
    p.collar.chart (n,inwardHalf t) ∈ A ↔ -rimHeight p G n ≤ t

/-! ### The inward collar -/

theorem collar_mem_source (n : N) {t : ℝ} (ht : 0 ≤ t) (htR : t < R) :
    (n,inwardHalf t) ∈ p.collar.chart.source := by
  rw [p.collar.source_eq]
  have value : ImmersedRegion.collarParameter (n,inwardHalf t) = t := by
    simp [ImmersedRegion.collarParameter,max_eq_right ht]
  change ImmersedRegion.collarParameter (n,inwardHalf t) < R
  rw [value]
  exact htR

/-- The bridge immersion in the inward collar is the normal offset. -/
theorem map_collar (n : N) {s : ℝ} (hs : s ≤ 0) (hsR : -s < R) :
    p.f.map (p.collar.chart (n,inwardHalf (-s))) = rimOffset p n s := by
  rw [p.collar.normal_formula _ (collar_mem_source p n (neg_nonneg.mpr hs) hsR)]
  simp [rimOffset,ImmersedRegion.collarParameter,max_eq_right (neg_nonneg.mpr hs)]

theorem rimOffset_zero (n : N) : rimOffset p n 0 = p.f.map (b.inclusion n) := by
  simp [rimOffset,ImmersedRegion.boundaryMap,p.boundary_eq]

theorem collar_zero (n : N) : p.collar.chart (n,inwardHalf 0) = b.inclusion n := by
  rw [inwardHalf_eq_zero le_rfl,p.collar.boundary_eq,p.boundary_eq]

theorem inwardHalf_injOn {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (eq : inwardHalf t = inwardHalf t') : t = t' := by
  have coord := congrArg (fun z : EuclideanHalfSpace 1 => z.val 0) eq
  simpa only [inwardHalf_coord,max_eq_right ht,max_eq_right ht'] using coord

/-! ### The foot map on the normal-form neighborhood -/

theorem RimNormalForm.depth_mem {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N} {ε : ℝ}
    (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) : -rimHeight p G n ∈ Ico 0 ε :=
  ⟨by linarith [X.nonpos n hn],by linarith [X.lower n hn]⟩

theorem RimNormalForm.source_mem {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N} {ε : ℝ}
    (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) :
    (n,inwardHalf (-rimHeight p G n)) ∈ p.collar.chart.source :=
  collar_mem_source p n (X.depth_mem p hn).1 ((X.depth_mem p hn).2.trans X.lt)

/-- The source point over the foot lies in the material annulus. -/
theorem RimNormalForm.rimFootSource_mem {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N}
    {ε : ℝ} (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) : rimFootSource p G n ∈ A :=
  (X.annulus_iff n hn _ (X.depth_mem p hn)).mpr le_rfl

/-- The foot is the image of its source point. -/
theorem RimNormalForm.map_rimFootSource {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N}
    {ε : ℝ} (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) :
    p.f.map (rimFootSource p G n) = rimFoot p G n :=
  map_collar p n (X.nonpos n hn) ((X.depth_mem p hn).2.trans X.lt)

/-- The foot lies on the inner sphere. -/
theorem RimNormalForm.rimFoot_mem_frontier {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N}
    {ε : ℝ} (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) :
    rimFoot p G n ∈ frontier G.image :=
  (X.frontier_iff n hn _ (abs_lt.mpr ⟨X.lower n hn,by linarith [X.nonpos n hn,X.pos]⟩)).mpr rfl

/-- The foot map is injective on the whole neighborhood of the contact set. -/
theorem RimNormalForm.rimFoot_injOn {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N}
    {ε : ℝ} (X : RimNormalForm p A G U ε) (inj : InjOn p.f.map A) : InjOn (rimFoot p G) U := by
  intro n hn n' hn' eq
  rw [←X.map_rimFootSource p hn,←X.map_rimFootSource p hn'] at eq
  have src := inj (X.rimFootSource_mem p hn) (X.rimFootSource_mem p hn') eq
  exact congrArg Prod.fst (p.collar.chart.injOn (X.source_mem p hn) (X.source_mem p hn') src)

/-- Where the height vanishes the foot is the boundary point itself. -/
theorem rimFoot_of_height_zero {G : SmoothDiskEmbedding d} {n : N}
    (zero : rimHeight p G n = 0) : rimFoot p G n = p.f.map (b.inclusion n) := by
  unfold rimFoot
  rw [zero]
  exact rimOffset_zero p n

/-- A boundary point of the neighborhood is on the inner sphere exactly when
its height vanishes. -/
theorem RimNormalForm.height_zero_iff_frontier {A : Set M} {G : SmoothDiskEmbedding d}
    {U : Set N} {ε : ℝ} (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) :
    rimHeight p G n = 0 ↔ p.f.map (b.inclusion n) ∈ frontier G.image := by
  have at0 := X.frontier_iff n hn 0 (by simpa using X.pos)
  rw [rimOffset_zero] at at0
  exact at0.symm

/-- A boundary point of the neighborhood is in the material annulus exactly
when its height vanishes. -/
theorem RimNormalForm.height_zero_iff_mem {A : Set M} {G : SmoothDiskEmbedding d}
    {U : Set N} {ε : ℝ} (X : RimNormalForm p A G U ε) {n : N} (hn : n ∈ U) :
    rimHeight p G n = 0 ↔ b.inclusion n ∈ A := by
  have at0 := X.annulus_iff n hn 0 ⟨le_rfl,X.pos⟩
  rw [collar_zero] at at0
  rw [at0]
  constructor
  · intro zero
    linarith
  · intro le
    linarith [X.nonpos n hn]

theorem RimNormalForm.continuousOn_rimFoot {A : Set M} {G : SmoothDiskEmbedding d} {U : Set N}
    {ε : ℝ} (X : RimNormalForm p A G U ε) : ContinuousOn (rimFoot p G) U :=
  p.f.boundaryMap.contMDiff.continuous.continuousOn.add
    (X.continuousOn.smul p.normal.map.contMDiff.continuous.continuousOn)

/-! ### The image in the sphere and the inverse -/

/-- The image of the foot map is the part of the inner sphere in an open set
of the ambient space. -/
theorem RimNormalForm.rimFoot_image [T2Space M] {A : Set M} {G : SmoothDiskEmbedding d}
    {U : Set N} {ε : ℝ} (X : RimNormalForm p A G U ε) (hA : IsCompact A)
    (inj : InjOn p.f.map A) (sphere : frontier G.image ⊆ p.f.map '' A) :
    ∃ W : Set (Ambient d), IsOpen W ∧ rimFoot p G '' U = frontier G.image ∩ W := by
  let S : Set (N × EuclideanHalfSpace 1) := {q | q.1 ∈ U ∧ q.2.val 0 < ε}
  have coord : Continuous fun q : N × EuclideanHalfSpace 1 => q.2.val 0 :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have openS : IsOpen S := (X.isOpen.preimage continuous_fst).inter
    (isOpen_lt coord continuous_const)
  have subS : S ⊆ p.collar.chart.source := by
    intro q hq
    rw [p.collar.source_eq]
    exact lt_trans hq.2 X.lt
  let O : Set M := p.collar.chart '' S
  have openO : IsOpen O := p.collar.chart.isOpen_image_of_subset_source openS subS
  have closed : IsClosed (p.f.map '' (A \ O)) :=
    ((hA.diff openO).image p.f.map.contMDiff.continuous).isClosed
  refine ⟨(p.f.map '' (A \ O))ᶜ,closed.isOpen_compl,?_⟩
  ext σ
  constructor
  · rintro ⟨n,hn,rfl⟩
    refine ⟨X.rimFoot_mem_frontier p hn,?_⟩
    rintro ⟨a,⟨aA,aO⟩,eq⟩
    rw [←X.map_rimFootSource p hn] at eq
    have same := inj aA (X.rimFootSource_mem p hn) eq
    exact aO (same ▸ ⟨(n,inwardHalf (-rimHeight p G n)),⟨hn,by
      change max 0 (-rimHeight p G n) < ε
      rw [max_eq_right (X.depth_mem p hn).1]
      exact (X.depth_mem p hn).2⟩,rfl⟩)
  · rintro ⟨onSphere,out⟩
    obtain ⟨a,aA,rfl⟩ := sphere onSphere
    have aO : a ∈ O := by
      by_contra no
      exact out ⟨a,⟨aA,no⟩,rfl⟩
    obtain ⟨q,⟨qU,qε⟩,rfl⟩ := aO
    have q0 : 0 ≤ q.2.val 0 := q.2.property
    have shape : q = (q.1,inwardHalf (-(-(q.2.val 0)))) := by
      rw [neg_neg,inwardHalf_of_half]
    have s0 : -(q.2.val 0) ≤ 0 := by linarith
    have sR : -(-(q.2.val 0)) < R := by
      rw [neg_neg]
      linarith [X.lt]
    have value : p.f.map (p.collar.chart q) = rimOffset p q.1 (-(q.2.val 0)) := by
      have base := map_collar p q.1 s0 sR
      rw [←shape] at base
      exact base
    rw [value] at onSphere ⊢
    have height := (X.frontier_iff q.1 qU (-(q.2.val 0))
      (by rw [abs_neg,abs_of_nonneg q0]; exact qε)).mp onSphere
    exact ⟨q.1,qU,by rw [rimFoot,height]⟩

/-- The foot map has a continuous inverse on its image. With the previous
statement, it is a homeomorphism of the neighborhood onto an open subset of
the inner sphere. -/
theorem RimNormalForm.exists_continuous_inverse [T2Space M] {A : Set M}
    {G : SmoothDiskEmbedding d} {U : Set N} {ε : ℝ} (X : RimNormalForm p A G U ε)
    (ne : U.Nonempty) (hA : IsCompact A) (inj : InjOn p.f.map A) :
    ∃ P : Ambient d → N, ContinuousOn P (rimFoot p G '' U) ∧
      ∀ n ∈ U, P (rimFoot p G n) = n := by
  obtain ⟨n₀,-⟩ := ne
  have : Nonempty M := ⟨rimFootSource p G n₀⟩
  have lift (n : N) (hn : n ∈ U) : invFunOn p.f.map A (rimFoot p G n) = rimFootSource p G n := by
    rw [←X.map_rimFootSource p hn]
    exact inj.leftInvOn_invFunOn (X.rimFootSource_mem p hn)
  have back : ContinuousOn (invFunOn p.f.map A) (rimFoot p G '' U) :=
    (BridgeFrame.continuousOn_compact_sheet_inverse hA
      p.f.map.contMDiff.continuous.continuousOn inj).mono (by
        rintro _ ⟨n,hn,rfl⟩
        exact ⟨rimFootSource p G n,X.rimFootSource_mem p hn,X.map_rimFootSource p hn⟩)
  refine ⟨fun σ => (p.collar.chart.symm (invFunOn p.f.map A σ)).1,?_,fun n hn => ?_⟩
  · refine continuous_fst.comp_continuousOn
      (p.collar.chart.continuousOn_symm.comp back ?_)
    rintro _ ⟨n,hn,rfl⟩
    rw [lift n hn]
    exact p.collar.chart.map_source (X.source_mem p hn)
  · change (p.collar.chart.symm (invFunOn p.f.map A (rimFoot p G n))).1 = n
    rw [lift n hn]
    exact congrArg Prod.fst (p.collar.chart.left_inv (X.source_mem p hn))

/-- The inner sphere is in the image of the annulus when the filling lies in
the outer ball. -/
theorem frontier_subset_image_of_shell {A : Set M} {F : Set (Ambient d)}
    (G : SmoothDiskEmbedding d) (shell : p.f.map '' A = F \ interior G.image)
    (sub : G.image ⊆ F) : frontier G.image ⊆ p.f.map '' A := by
  intro σ hσ
  rw [shell]
  exact ⟨sub (G.isClosed_image.closure_eq ▸ hσ.1),hσ.2⟩

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]

/-- The normal form along a compact contact set, with the smoothness of the
height on the neighborhood. -/
theorem exists_rimNormalForm {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d)
    (shell : p.f.map '' A = F \ interior G.image)
    {s : ℝ} (tame : G.IsTameBoundary s) {D : Set N} (hD : IsCompact D)
    (onA : ∀ n∈D, b.inclusion n∈A) (inF : ∀ n∈D, p.f.map (b.inclusion n)∈interior F)
    (touch : ∀ n∈D, p.f.map (b.inclusion n)∈frontier G.image) :
    ∃ (U : Set N) (ε : ℝ), RimNormalForm p A G U ε ∧ D ⊆ U ∧
      ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) U := by
  obtain ⟨-,U,openU,DU,smoothU,ε,hε,εR,form⟩ :=
    compact_annulus_rim_normal_form p hA inj G shell tame hD onA inF touch
  exact ⟨U,ε,{
    isOpen := openU
    pos := hε
    lt := εR
    continuousOn := smoothU.continuousOn
    lower := fun n hn => (form n hn).1
    nonpos := fun n hn => (form n hn).2.1
    frontier_iff := fun n hn t ht => ((form n hn).2.2.1 t ht).2.2
    annulus_iff := fun n hn => (form n hn).2.2.2 },DU,smoothU⟩

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M] in
/-- The foot map is smooth on the neighborhood, as a map to the ambient
space. -/
theorem contMDiffOn_rimFoot {G : SmoothDiskEmbedding d} {U : Set N}
    (smooth : ContMDiffOn (𝓡 (d-1)) 𝓘(ℝ,ℝ) ∞ (rimHeight p G) U) :
    ContMDiffOn (𝓡 (d-1)) (𝓡 d) ∞ (rimFoot p G) U :=
  p.f.boundaryMap.contMDiff.contMDiffOn.add (smooth.smul p.normal.map.contMDiff.contMDiffOn)

end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.rimFootSource_mem,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.map_rimFootSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.rimFoot_mem_frontier,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.rimFoot_injOn,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.height_zero_iff_frontier,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.height_zero_iff_mem,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.rimFoot_image,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.exists_continuous_inverse,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.exists_rimNormalForm,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.contMDiffOn_rimFoot] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.RimNormalForm.rimFoot_image
