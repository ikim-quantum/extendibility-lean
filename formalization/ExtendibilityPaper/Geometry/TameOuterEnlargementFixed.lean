import ExtendibilityPaper.Geometry.TameOuterEnlargementEmbeddedPath

/-! Literal fixed-set interfaces for outer enlargement. The public reference
keeps the original fixed set, so subsequent dependent state families need no
complement-equality casts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.TameRelative.Reference
open TameParameterSpace
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable {b : SmoothBoundary d M N} {Q : ℝ} {K L : Set N}

/-- Restrict only the fixed labels, retaining the same reference point and
its literal collar map on those labels. -/
def restrictFixed (F : Reference b Q K) (hLK : L⊆K) (hL : IsClopen L) : Reference b Q L where
  base := F.base
  fixed_clopen := hL
  collar := F.collar.restrict hLK
  physical_isEmbedding := F.physical_isEmbedding.comp
    ((IsEmbedding.inclusion hLK).prodMap IsEmbedding.id)

theorem restrictFixed_collar_region_subset (F : Reference b Q K)
    (hLK : L⊆K) (hL : IsClopen L) :
    (F.restrictFixed hLK hL).collar.region⊆F.collar.region := by
  rintro _ ⟨z,rfl⟩
  exact ⟨_,rfl⟩

/-- The same point is a relative region for every smaller fixed-label set. -/
def restrictFixedRegion (F : Reference b Q K) (hLK : L⊆K) (hL : IsClopen L)
    (p : Region F) : Region (F.restrictFixed hLK hL) :=
  ⟨p.val,fun n hn => p.property.1 n (hLK hn),fun _ hn => p.property.2 (hLK hn)⟩

theorem continuous_restrictFixedRegion [IsManifold (𝓡∂ d) ∞ M]
    [IsManifold (𝓡 (d-1)) ∞ N] (F : Reference b Q K) (hLK : L⊆K) (hL : IsClopen L) :
    Continuous (F.restrictFixedRegion hLK hL) := continuous_subtype_val.subtype_mk _

/-- Internal complement presentation, with unchanged base point. -/
def asComplement (F : Reference b Q K) : Reference b Q (Kᶜ)ᶜ :=
  F.restrictFixed (fun _ hn => not_not.mp hn) (by simpa only [compl_compl] using F.fixed_clopen)

variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable (F : Reference b Q K) (c : Ambient d) {A s : ℝ}
    (hA : 0<A) (hs : 1≤s) (hplace : F.base.ConfinedCollarPlacement Kᶜ c A 1)

/-- The enlarged reference with the original fixed-label type literally retained. -/
def outerEnlargementFixed : Reference b Q K :=
  (F.asComplement.outerEnlargement c hA hs hplace).restrictFixed
    (fun _ hn => not_not.mpr hn) F.fixed_clopen

@[simp] theorem outerEnlargementFixed_base :
    (F.outerEnlargementFixed c hA hs hplace).base=
      F.base.outerEnlargementAt Kᶜ c hA hs hplace F.fixed_clopen.compl := rfl

@[simp] theorem outerEnlargementFixed_collar_map (z : K × Icc (0:ℝ) Q) :
    (F.outerEnlargementFixed c hA hs hplace).collar.map z =
      F.collar.map (z.1,divideClosedDepth s hs z.2) := by
  change (F.asComplement.outerEnlargement c hA hs hplace).collar.map
    (⟨z.1.val,not_not.mpr z.1.property⟩,z.2) = _
  rw [outerEnlargement_collar_map]
  rfl

theorem outerEnlargementFixed_collar_region_subset :
    (F.outerEnlargementFixed c hA hs hplace).collar.region⊆F.collar.region := by
  rintro _ ⟨z,rfl⟩
  rw [F.outerEnlargementFixed_collar_map]
  exact ⟨_,rfl⟩

/-- The generic amplified relative path, expressed with the literal original
fixed set and the actual enlarged reference. -/
theorem exists_outerEnlargementFixed_embedded_path
    {ε : ℝ} (hε : 0<ε) (hεQ : ε≤Q) (hQε : Q≤s*ε)
    (p : unitInterval → Point b ε) (hp : Continuous p)
    (hp0 : p 0=F.base.restrictScale hε hεQ)
    (hfixed : ∀t, EqOn (p t).f.map F.base.f.map F.collar.region)
    (hend : IsClosedEmbedding ((p 1).completedMap (ε/2)))
    {a : ℝ} (ha : 0≤a) (haε : a≤s*(ε/2)) :
    ∃ q₁ : Region (F.outerEnlargementFixed c hA hs hplace),
      ∃ γ : Path (Region.basePoint (F.outerEnlargementFixed c hA hs hplace)) q₁,
        q₁.val=(p 1).centeredAmplifyAt c hs F.base.positive hQε ∧
        (∀x, q₁.val.f.map x=c+s • ((p 1).f.map x-c)) ∧
        (∀t, EqOn (γ t).val.f.map (F.outerEnlargementFixed c hA hs hplace).base.f.map
          (F.outerEnlargementFixed c hA hs hplace).collar.region) ∧
        IsClosedEmbedding (q₁.val.completedMap a) ∧
        ∃ G > 0, ∀t, (γ t).val.HasDataBuffer (Metric.closedBall 0 G) a := by
  have hfixed' (t : unitInterval) :
      EqOn (p t).f.map F.asComplement.base.f.map F.asComplement.collar.region :=
    (hfixed t).mono (F.restrictFixed_collar_region_subset _ _)
  obtain ⟨q₁,γ,hq₁,hmap,hstationary,hemb,G,hG,hbuffer⟩ :=
    F.asComplement.exists_outerEnlargement_embedded_path c hA hs hplace
      hε hεQ hQε p hp hp0 hfixed' hend ha haε
  let JF := F.asComplement.outerEnlargement c hA hs hplace
  let sub : K⊆(Kᶜ)ᶜ := fun _ hn => not_not.mpr hn
  let δ : Path (Region.basePoint (F.outerEnlargementFixed c hA hs hplace))
      (JF.restrictFixedRegion sub F.fixed_clopen q₁) :=
    γ.map (JF.continuous_restrictFixedRegion sub F.fixed_clopen)
  refine ⟨_,δ,hq₁,hmap,?_,hemb,G,hG,hbuffer⟩
  intro t x hx
  exact hstationary t (JF.restrictFixed_collar_region_subset sub F.fixed_clopen hx)

end ExtendibilityPaper.Geometry.TameRelative.Reference

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictFixed,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.restrictFixedRegion,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.continuous_restrictFixedRegion,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_base,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_collar_map,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.outerEnlargementFixed_collar_region_subset,
    ``ExtendibilityPaper.Geometry.TameRelative.Reference.exists_outerEnlargementFixed_embedded_path] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
