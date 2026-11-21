import ExtendibilityPaper.SectionNine.MergingSmallRatioScales
import ExtendibilityPaper.SectionNine.MergingNativeRoundSourceSphere
import ExtendibilityPaper.SectionNine.MergingPuncturedOldHostAttachment

/-! The two native fillings, the spin-free labels, the retained sheet and
the large punctured host all refer to the very same material bridge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
open _root_.ExtendibilityPaper.Geometry InnerCap MaterialCollar PuncturedOldHost

variable {m : ℕ} [NeZero m]

/-- Data of the two holes and the outstanding third-disk criterion for
the physical source, in any smooth atlas carried by its immersion. -/
def NativeDiskFillings {T S K Wn D : Set (Ambient (m+1))} {r : ℝ}
    (Q : Overlap T S K Wn D r) (O : Bool → SmoothDiskEmbedding (m+1)) : Prop :=
  ∀ A : ImmersedHalfSpaceAtlas.AtlasData Q.phys,
    letI := A.chartedSpace
    letI := A.boundaryChartedSpace
    ∃ (g : Q.Bridge → Ambient (m+1)) (hole : Bool → SmoothDiskEmbedding (m+1)),
      ContMDiff (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) ∞ g ∧ Injective g ∧
      (∀ x, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,Ambient (m+1)) g x)) ∧
      Disjoint (hole false).image (hole true).image ∧
      (∀ j, Disjoint (range g) (interior (hole j).image)) ∧
      (∀ j, frontier (hole j).image =
        g '' {x | x ∈ range Q.annulusPoint ∧ Q.phys x ∈ frontier (O j).image}) ∧
      ((∃ body : SmoothDiskEmbedding (m+1), frontier body.image =
          frontier (range g) \ (frontier (hole false).image ∪ frontier (hole true).image)) →
        Nonempty (BridgeSpine.PuncturedPresentation (m+1) Q.Bridge A.Boundary))

/-- A sphere in the merging family produces a single bridge supporting
the native disk fillings, the two readouts and the old host geometry
simultaneously at every sufficiently large enclosing radius. -/
theorem bridge_with_native_fillings (F : SmoothDiskEmbedding (m+1)) (i : Fin (m+1)) {s a : ℝ} (fam : Family F i s)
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
      NativeDiskFillings Q O ∧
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
    obtain ⟨g,hole,sm,inj,reg,_,off,external,face,_,third⟩ :=
      native_round_chart_of_third_sphere F i ν hs tube (fam.tubeData dim ν curv ha small)
        O I Q (by linarith) (by norm_num) hρ smallρ
        (fun j => (cthickening_mono (by linarith : a/8 ≤ a/5) _).trans (caps j).1)
        (fun j => (disks j).2.2.2) dis (fun j => (caps j).2.2.1) (fun j => (caps j).2.2.2) A
    exact ⟨g,hole,sm,inj,reg,off,external,face,fun filling => (third filling).2⟩
  · intro o
    exact eventually_attachmentGeometry Q atlas (fun j => (disks j).2.1) (by linarith)
      separated (by linarith) (by linarith) o

end ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.SmallRatio.bridge_with_native_fillings
