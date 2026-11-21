import ExtendibilityPaper.Geometry.SmoothDiskInverse
import ExtendibilityPaper.SectionNine.FiberDiskContraction

/-! Transport material markings through a deformation of the filled outer
disk. The maps on an annulus, its boundary and its attachment disks are
restrictions of the same map, including at the outer face. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry Set Metric Topology
open scoped Manifold ContDiff unitInterval
variable {d : ℕ} [NeZero d]
variable {E Y X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] (J : ModelWithCorners ℝ E Y)
  [TopologicalSpace X] [ChartedSpace Y X]

/-- Coordinates in the fixed filled disk of a marked material region. -/
def sourceCoordinates {Z : Type*} (F : SmoothDiskEmbedding d) (p : Z → Ambient d) (hp : range p ⊆ F.image)
    (x : Z) : RoundBall.Source d := F.imageHomeomorph.symm ⟨p x,hp (mem_range_self x)⟩

@[simp] theorem sourceCoordinates_spec {Z : Type*} (F : SmoothDiskEmbedding d) (p : Z → Ambient d)
    (hp : range p ⊆ F.image) (x : Z) : F.map (sourceCoordinates F p hp x) = p x :=
  congrArg Subtype.val (F.imageHomeomorph.apply_symm_apply ⟨p x,hp (mem_range_self x)⟩)

theorem smooth_sourceCoordinates (F : SmoothDiskEmbedding d) {p : X → Ambient d}
    (hp : range p ⊆ F.image) (hs : ContMDiff J (𝓡 d) ∞ p) :
    ContMDiff J (𝓡∂ d) ∞ (sourceCoordinates F p hp) := by
  apply contMDiffOn_univ.mp
  apply F.contMDiffOn_of_map_comp J
  simpa only [sourceCoordinates_spec] using hs.contMDiffOn (s := univ)

theorem regular_sourceCoordinates (F : SmoothDiskEmbedding d) {p : X → Ambient d}
    (hp : range p ⊆ F.image) (hs : ContMDiff J (𝓡 d) ∞ p) (x : X)
    (hr : Function.Injective (mfderiv J (𝓡 d) p x)) :
    Function.Injective (mfderiv J (𝓡∂ d) (sourceCoordinates F p hp) x) := by
  have hc := smooth_sourceCoordinates J F hp hs
  have he : F.map ∘ sourceCoordinates F p hp = p := funext (sourceCoordinates_spec F p hp)
  rw [← he,mfderiv_comp x (F.map.contMDiff.mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))] at hr
  exact fun a b h => hr (congrArg (mfderiv (𝓡∂ d) (𝓡 d) F.map (sourceCoordinates F p hp x)) h)

theorem marked_family {T : Type*} [TopologicalSpace T]
    (F : SmoothDiskEmbedding d) (H : T → SmoothDiskEmbedding d)
    (hh : Continuous (fun z : T × RoundBall.Source d => (H z.1).map z.2))
    (p : X → Ambient d) (hp : range p ⊆ F.image) (hs : ContMDiff J (𝓡 d) ∞ p)
    (hi : IsEmbedding p) (hr : ∀ x, Function.Injective (mfderiv J (𝓡 d) p x)) :
    let c := sourceCoordinates F p hp
    Continuous (fun z : T × X => (H z.1).map (c z.2)) ∧
      ∀ t, IsEmbedding ((H t).map ∘ c) ∧ ContMDiff J (𝓡 d) ∞ ((H t).map ∘ c) ∧
        ∀ x, Function.Injective (mfderiv J (𝓡 d) ((H t).map ∘ c) x) := by
  intro c
  have hc := smooth_sourceCoordinates J F hp hs
  have he : F.map ∘ c = p := funext (sourceCoordinates_spec F p hp)
  have hci : IsEmbedding c := (F.isClosedEmbedding_map.isEmbedding.of_comp_iff (f := c)).mp (he ▸ hi)
  refine ⟨hh.comp (continuous_fst.prodMk (hc.continuous.comp continuous_snd)),?_⟩
  intro t
  refine ⟨(H t).isClosedEmbedding_map.isEmbedding.comp hci,(H t).map.contMDiff.comp hc,?_⟩
  intro x
  rw [mfderiv_comp x ((H t).map.contMDiff.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))]
  exact ((H t).differential_injective _).comp (regular_sourceCoordinates J F hp hs x (hr x))

theorem matching_marks (F G : SmoothDiskEmbedding d) {Z₁ Z₂ : Type*}
    (p : Z₁ → Ambient d) (q : Z₂ → Ambient d) (hp : range p ⊆ F.image) (hq : range q ⊆ F.image)
    (x : Z₁) (y : Z₂) :
    G.map (sourceCoordinates F p hp x) = G.map (sourceCoordinates F q hq y) ↔ p x = q y := by
  rw [G.injective.eq_iff,← F.injective.eq_iff,sourceCoordinates_spec,sourceCoordinates_spec]

/-- The material image of a physical subset when the disk changes from F to G. -/
def moveSet (F G : SmoothDiskEmbedding d) (S : Set (Ambient d)) : Set (Ambient d) :=
  G.map '' (F.map ⁻¹' S)

theorem moveSet_whole (F G : SmoothDiskEmbedding d) : moveSet F G F.image = G.image := by
  ext x
  exact ⟨fun ⟨y,_,hy⟩ => ⟨y,hy⟩,fun ⟨y,hy⟩ => ⟨y,mem_range_self _,hy⟩⟩

theorem moveSet_sdiff (F G : SmoothDiskEmbedding d) (S K : Set (Ambient d)) :
    moveSet F G (S \ K) = moveSet F G S \ moveSet F G K := by
  exact Set.image_sdiff G.injective _ _

theorem moveSet_identity (F : SmoothDiskEmbedding d) {S : Set (Ambient d)} (hS : S ⊆ F.image) :
    moveSet F F S = S := Set.image_preimage_eq_of_subset hS

theorem moveSet_relativeInterior (F G : SmoothDiskEmbedding d) :
    moveSet F G (interior F.image) = interior G.image := by
  rw [← F.image_source_interior_eq,← G.image_source_interior_eq]
  unfold moveSet
  rw [Set.preimage_image_eq _ F.injective]

theorem marked_image (F G : SmoothDiskEmbedding d) {Z : Type*} (p : Z → Ambient d)
    (hp : range p ⊆ F.image) (S : Set Z) :
    (G.map ∘ sourceCoordinates F p hp) '' S = moveSet F G (p '' S) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,(sourceCoordinates_spec F p hp x).symm⟩,rfl⟩
  · rintro ⟨x,⟨y,hy,he⟩,rfl⟩
    exact ⟨y,hy,congrArg G.map (F.injective ((sourceCoordinates_spec F p hp y).trans he))⟩

end ExtendibilityPaper.SectionNine.BridgeDisk
