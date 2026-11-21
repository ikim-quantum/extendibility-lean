import ExtendibilityPaper.SectionNine.BridgeFrameStandardSlices

/-! A diffeomorphism of the marked material sources suffices to compare
arbitrary physical endpoint immersions. Material face parametrizations and
a construction profile for the second endpoint are derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M'] {N N' : Type*} [TopologicalSpace N]
  [ChartedSpace (Ambient (d-1)) N] [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {g : ImmersedRegion d M' N'}
  [CompactSpace M] [T2Space M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M'] [T2Space M'] [IsManifold (𝓡∂ d) ∞ M']

private theorem mark_inj (a : MarkedAnnularEnd f) : Injective a.mark :=
  fun x y h => a.embedded ((a.physical _).symm.trans ((congrArg f.map h).trans (a.physical _)))

private theorem cap_inj (a : MarkedAnnularEnd f) : InjOn f.map a.source := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ h
  rw [a.physical,a.physical] at h; exact congrArg a.mark (a.embedded h)

private theorem outer_coordinate (a : MarkedAnnularEnd f) (x : RoundAnnulus.Source d) :
    a.mark x∈a.outerSource ↔ x.2=1 := by
  constructor
  · rintro ⟨n,hn⟩; exact (congrArg Prod.snd (mark_inj a hn)).symm
  · intro h; exact ⟨x.1,congrArg a.mark (Prod.ext rfl h.symm)⟩

theorem annular_coordinates_of_material_alignment (a : MarkedAnnularEnd f) (c : MarkedAnnularEnd g)
    (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞) (hc : A '' a.source=c.source)
    (ho : A '' a.outerSource=c.outerSource) :
    ∃ E : Diffeomorph (𝓡∂ d) (𝓡∂ d) (RoundAnnulus.Source d) (RoundAnnulus.Source d) ∞,
      (∀ z,A (a.mark z)=c.mark (E z)) ∧ ∀ z, (E z).2=1 ↔ z.2=1 := by
  let q := materialPullback f.boundary A g
  let D : ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d) :=
    ⟨a.annulus.boundary,⟨q.map ∘ a.mark,q.map.contMDiff.comp a.smooth_mark⟩,fun x => by
      change Injective (mfderiv (𝓡∂ d) (𝓡 d) (q.map ∘ a.mark) x)
      rw [mfderiv_comp x (q.map.contMDiff.mdifferentiableAt (by simp)) (a.smooth_mark.mdifferentiableAt (by simp))]
      exact (q.differential_injective _).comp (a.regular_mark x)⟩
  have cap (x : RoundAnnulus.Source d) : A (a.mark x)∈c.source := hc ▸ mem_image_of_mem _ (mem_range_self x)
  have inj : Injective D.map := fun x y h => mark_inj a (A.injective (cap_inj c (cap x) (cap y) h))
  have same : range D.map=range c.annulus.map := by
    change range (g.map ∘ A ∘ a.mark)=_
    rw [range_comp,range_comp,show range a.mark=a.source from rfl,hc,marked_shell_image]
  obtain ⟨E,hE,_⟩ := diffeomorph_of_matching_sheets D c.annulus (fun _ : Unit => univ) (fun _ => univ)
    (fun _ => isClosed_univ) (fun _ => isClosed_univ) (fun _ => ⟨(),mem_univ _⟩) (fun _ => ⟨(),mem_univ _⟩)
    (fun _ => inj.injOn) (fun _ => c.embedded.injOn) (fun _ _ => by simpa using same)
  have em (z : RoundAnnulus.Source d) : A (a.mark z)=c.mark (E z) :=
    cap_inj c (cap z) (mem_range_self _) ((hE z).symm.trans (c.physical _).symm)
  refine ⟨E,em,fun z => ?_⟩
  rw [←outer_coordinate c,←outer_coordinate a,←em,←ho]
  exact (show Injective (A : M → M') from A.injective).mem_set_image

variable {profile : MaterialTubeProfile} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- The target's physical tube can have any shape on an identified marked
material source. No width or attachment germ is required of its immersion. -/
theorem standard_bridge_deformation_of_marked_sources [IsManifold (𝓡 (d-1)) ∞ N] (hd : 2≤d)
    (a b : MarkedAnnularEnd f) (c e : MarkedAnnularEnd g) (L : RegularBridgePresentation a b profile V)
    (P : SolidProfile profile V) (A : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞)
    (ha : A '' a.source=c.source) (hb : A '' b.source=e.source)
    (hoa : A '' a.outerSource=c.outerSource) (hob : A '' b.outerSource=e.outerSource)
    {δ : ℝ} (hδ : 0≤δ) (sep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (sep' : ∀ x∈c.outer.image, ∀ y∈e.outer.image, δ≤dist x y) :
    ∃ F : Diffeomorph (𝓡∂ d) (𝓡∂ d) M M' ∞, (∀ x, F x∈c.source ↔ x∈a.source) ∧
      (∀ x, F x∈e.source ↔ x∈b.source) ∧ ∀ {bd : SmoothBoundary d M N} {R : ℝ}
      (p q : TameParameterSpace.Point bd R) (_ : ∀ x, f.map x=p.f.map x) (_ : ∀ x, g.map (F x)=q.f.map x),
      ∃ Γ : Path p q, ∀ t, ∃ U W : MarkedAnnularEnd (Γ t).f, U.mark=a.mark ∧ W.mark=b.mark ∧
        Nonempty (RegularBridgePresentation U W profile V) ∧ ∀ x∈U.outer.image, ∀ y∈W.outer.image, δ≤dist x y := by
  obtain ⟨E,he,ho⟩ := annular_coordinates_of_material_alignment a c A ha hoa
  obtain ⟨D,hd',ho'⟩ := annular_coordinates_of_material_alignment b e A hb hob
  let c' := pullbackMarkedEnd f.boundary A E ho c a.mark he
  let e' := pullbackMarkedEnd f.boundary A D ho' e b.mark hd'
  obtain ⟨Z,_,_,_⟩ := presentation_from_solid_model c' e' L.chart P L.near_mark L.far_mark
  obtain ⟨B,bc,be,move⟩ := deforming_standard_tame_bridges hd a b c' e' L Z P hδ sep sep'
  let F := B.trans A
  have marks (m : Set M) (n : Set M') (hm : A '' m=n) (x : M) : F x∈n ↔ B x∈m := by
    rw [←hm]; exact (show Injective (A : M → M') from A.injective).mem_set_image
  exact ⟨F,fun x => (marks _ _ ha x).trans (bc x),fun x => (marks _ _ hb x).trans (be x),fun p q hp hq => move p q hp hq⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
