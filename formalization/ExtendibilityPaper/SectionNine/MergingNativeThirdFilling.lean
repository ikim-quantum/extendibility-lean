import ExtendibilityPaper.SectionNine.MergingPhysicalCapBridge
import ExtendibilityPaper.SectionNine.MergingNativeBlister

/-! # The third filling as one proposition, and the bridge it gives

`NativeThirdFilling m` is the statement that the native material of every
merging cap bridge in dimension `m+1` has the unmarked punctured
presentation, under exactly the hypotheses of
`native_round_chart_of_third_sphere` and `native_round_chart_of_absorptions`.
It is the only geometric input of Theorem 9.16 that is not yet proved;
`native_round_chart_of_absorptions` reduces it to two absorption maps.
`bridge_with_native_presentation` is `bridge_with_native_fillings` with the
presentation in place of the two-filling data. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry InnerCap MaterialCollar PuncturedOldHost

/-- **The outstanding geometric claim of Theorem 9.16.** -/
def NativeThirdFilling (m : ℕ) [NeZero m] : Prop :=
  ∀ (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) (ν : F.toImmersedRegion.UnitNormal)
    {s : ℝ} (hs : 0 < s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
    {b c ρ r : ℝ} (H : TubeData F i ν s b c) (O I : Bool → SmoothDiskEmbedding (m+1))
    (Q : MaterialCollar.Overlap (roundedTubeBody F i ν hs tube b c)
      (⋃ j, (O j).image \ interior (I j).image)
      (⋃ j, windowCore F i ν hs tube j b) (⋃ j, faceWindow F i ν hs tube j b)
      (⋃ j, {x | reentrantTrench F (F.outwardNormal ν hs tube)
        (F.outwardNormal_normalTube_injOn ν hs tube)
        (F.boundaryMap '' rim i j) b c x ≤ 0} ∩ faceWindow F i ν hs tube j b) r)
    (_ : b ≤ s/8) (_ : c ≤ 1/256) (hρ : 0 < ρ) (_ : ρ ≤ b/2/16384)
    (_ : ∀ j, cthickening b (capImage F i j) ⊆ (O j).image)
    (_ : ∀ j, thickening b (I j).image ⊆ (O j).image)
    (_ : Disjoint (O false).image (O true).image)
    (_ : ∀ j, (I j).image = faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (_ : ∀ j, frontier (I j).image =
      {z | faceFunction F i j (b/2) ρ (half_pos H.hb) hρ z = b/2})
    (A : ImmersedHalfSpaceAtlas.AtlasData Q.phys),
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary)

variable {m : ℕ} [NeZero m]

/-- A sphere in the merging family produces a single bridge with the
unmarked punctured presentation in each of its atlases, the two readouts and
the old host geometry simultaneously at every sufficiently large enclosing
radius, given the third filling. -/
theorem bridge_with_native_presentation (third : NativeThirdFilling m)
    (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) {s a : ℝ} (fam : Family F i s)
    (ha : 0 < a) (small : a ≤ ratio (m+1) * s) (spin : Set (Ambient (m+1)))
    (count : spin.Countable) :
    ∃ (ν : F.toImmersedRegion.UnitNormal)
      (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
      (O I : Bool → SmoothDiskEmbedding (m+1))
      (Q : MaterialCollar.Overlap (roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256))
        (⋃ j,(O j).image \ interior (I j).image) (⋃ j,windowCore F i ν fam.tame.1 tube j (a/8))
        (⋃ j,faceWindow F i ν fam.tame.1 tube j (a/8))
        (⋃ j,{z | reentrantTrench F (F.outwardNormal ν fam.tame.1 tube)
            (F.outwardNormal_normalTube_injOn ν fam.tame.1 tube) (F.boundaryMap '' rim i j)
            (a/8) (1/256) z ≤ 0} ∩ faceWindow F i ν fam.tame.1 tube j (a/8)) (a/8/1024)),
      (∀ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
        letI := A.chartedSpace
        letI := A.boundaryChartedSpace
        Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary)) ∧
      HasBufferedRetainedSheet F i ν fam.tame.1 tube (a:=a) O I Q ∧
      (∀ j, Disjoint (frontier (O j).image) spin ∧
        cthickening (a/8) (frontier (O j).image) ⊆ (configuration F i a).input) ∧
      (configuration F i a).C ⊆ roundedTubeBody F i ν fam.tame.1 tube (a/8) (1/256) ∧
      range Q.phys ⊆ (configuration F i a).support ∧
      ∀ o : Ambient (m+1), ∃ L₀ : ℝ, ∀ L, L₀ ≤ L →
        ∃ P : Placement O o L (a/512) (s/2), AttachmentGeometry Q (a/2048000) P := by
  obtain ⟨ν,tube,O,I,Q,⟨ρ,hρ,smallρ,caps⟩,seams,core,inside,curv,disks,apart,_,_,atlas,sheet⟩ :=
    bridge_with_cap_placement F i fam ha small spin count
  have separated x (hx : x ∈ (O false).image) y (hy : y ∈ (O true).image) : s/2 < dist x y :=
    apart x (self_subset_thickening (by positivity : 0<a/4) _ hx)
      y (self_subset_thickening (by positivity : 0<a/4) _ hy)
  have hs := fam.tame.1
  have ws := wide small
  have dis : Disjoint (O false).image (O true).image := disjoint_left.mpr (by
    intro x hx hy
    have h := separated x hx x hy
    rw [dist_self] at h
    linarith)
  refine ⟨ν,tube,O,I,Q,?_,sheet,fun j => ⟨(disks j).1,seams j⟩,core,inside,?_⟩
  · intro A
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    have dim : 2 ≤ m+1 := Nat.succ_le_succ (NeZero.one_le)
    exact third F i ν hs tube (fam.tubeData dim ν curv ha small)
        O I Q (by linarith) (by norm_num) hρ smallρ
        (fun j => (cthickening_mono (by linarith : a/8 ≤ a/5) _).trans (caps j).1)
        (fun j => (disks j).2.2.2) dis (fun j => (caps j).2.2.1) (fun j => (caps j).2.2.2) A
  · intro o
    exact eventually_attachmentGeometry Q atlas (fun j => (disks j).2.1) (by linarith)
      separated (by linarith) (by linarith) o

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.bridge_with_native_presentation
