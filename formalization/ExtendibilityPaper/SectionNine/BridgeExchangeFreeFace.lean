import ExtendibilityPaper.SectionNine.BridgeCapAnnulusCoordinates
import ExtendibilityPaper.SectionNine.BridgeCappedSourceChart
import ExtendibilityPaper.SectionNine.BridgeCapMaterialSheets

/-! Exchanging the free boundary sphere and one hole of a two-holed
material disk. The other hole is carried through the inversion as an
entire smooth embedded disk. No extension of a prescribed sphere
parametrization is used. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
local notation "V" => Ambient d

/-- Smooth coordinates for a twice-punctured body, with its outside and
first hole exchanged. The equality on the boundary of the second hole
records the otherwise unmarked third boundary component. -/
theorem exchange_free_face (B H K : SmoothDiskEmbedding d)
    (subH : H.image ⊆ interior B.image) (subK : K.image ⊆ interior B.image)
    (apart : Disjoint H.image K.image) :
    ∃ (e : OpenPartialHomeomorph V V) (D : SmoothDiskEmbedding d),
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      B.image \ interior H.image ⊆ e.source ∧
      D.image ⊆ ball 0 1 ∧ Disjoint (closedBall 0 (1/2)) D.image ∧
      e '' (B.image \ (interior H.image ∪ interior K.image)) =
        closedBall 0 1 \ (ball 0 (1/2) ∪ interior D.image) ∧
      e '' frontier B.image = sphere 0 (1/2) ∧ e '' frontier H.image = sphere 0 1 ∧
      e '' frontier K.image = frontier D.image := by
  obtain ⟨e,se,si,src,shell,outer,hole,side⟩ := CapHandle.reversed_annulus_chart B H subH
  have inShell : K.image ⊆ B.image \ interior H.image := fun _ hx =>
    ⟨interior_subset (subK hx), fun h => disjoint_left.mp apart (interior_subset h) hx⟩
  have dom := inShell.trans src
  have pt (x : RoundBall.Source d) := dom (mem_range_self (f:=K.map) x)
  have sm := se.contMDiffOn.comp_contMDiff K.map.contMDiff pt
  let D : SmoothDiskEmbedding d := {
    map := ⟨e ∘ K.map, sm⟩
    injective := fun x y h => K.injective (e.injOn (pt x) (pt y) h)
    differential_injective := by
      intro x
      have eq : e.symm ∘ (e ∘ K.map) = K.map := funext fun y => e.left_inv (pt y)
      have reg := K.differential_injective x
      have ds := (si.contDiffAt (e.open_target.mem_nhds (e.map_source (pt x)))).contMDiffAt
      rw [←eq,mfderiv_comp x (ds.mdifferentiableAt (by simp)) (sm.mdifferentiableAt (by simp))] at reg
      exact fun v w h => reg (congrArg (mfderiv (𝓡 d) (𝓡 d) e.symm _) h) }
  have dImage : D.image = e '' K.image := range_comp e K.map
  have isIm : e.IsImage K.image D.image := by
    intro x hx
    rw [dImage]
    exact ⟨fun ⟨y,hy,eq⟩ => e.injOn (dom hy) hx eq ▸ hy,fun h => mem_image_of_mem e h⟩
  have separate : Disjoint (closedBall (0:V) (1/2)) D.image := by
    apply disjoint_left.mpr
    rintro y hy hyD
    rw [dImage] at hyD
    obtain ⟨x,hx,rfl⟩ := hyD
    have outside : e x ∉ ball 0 (1/2) := (shell ▸ mem_image_of_mem e (inShell hx)).2
    have eq : e x ∈ sphere 0 (1/2) :=
      mem_sphere.mpr (le_antisymm (mem_closedBall.mp hy) (not_lt.mp outside))
    obtain ⟨z,hz,hxz⟩ := outer.symm ▸ eq
    have zSub : z ∈ B.image \ interior H.image :=
      ⟨B.isClosed_image.frontier_subset hz,fun h => hz.2 (subH (interior_subset h))⟩
    exact hz.2 (e.injOn (src zSub) (dom hx) hxz ▸ subK hx)
  refine ⟨e,D,se,si,src,?_,separate,?_,outer,hole,?_⟩
  · rw [dImage]
    rintro _ ⟨x,hx,rfl⟩
    exact mem_ball_zero_iff.mpr ((side x (dom hx)).mpr fun h => disjoint_left.mp apart h hx)
  · ext y
    constructor
    · rintro ⟨x,⟨hb,avoid⟩,rfl⟩
      have hx : x ∈ B.image \ interior H.image := ⟨hb,fun h => avoid (Or.inl h)⟩
      have hy := shell ▸ mem_image_of_mem e hx
      exact ⟨hy.1,fun h => h.elim hy.2 (fun k => avoid (Or.inr ((isIm.interior (src hx)).mp k)))⟩
    · rintro ⟨hb,avoid⟩
      have hy : y ∈ closedBall 0 1 \ ball 0 (1/2) := ⟨hb,fun h => avoid (Or.inl h)⟩
      obtain ⟨x,hx,rfl⟩ := shell.symm ▸ hy
      exact ⟨x,⟨hx.1,fun h => h.elim hx.2 (fun k => avoid (Or.inr ((isIm.interior (src hx)).mpr k)))⟩,rfl⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (isIm.frontier (dom (K.isClosed_image.frontier_subset hx))).mpr hx
    · intro hy
      have hD := D.isClosed_image.frontier_subset hy
      obtain ⟨x,hx,rfl⟩ := dImage ▸ hD
      exact ⟨x,(isIm.frontier (dom hx)).mp hy,rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.exchange_free_face
