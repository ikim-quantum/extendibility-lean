import ExtendibilityPaper.SectionNine.ReversePhysicalCutReadouts
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)


variable {u hc H hR ha haw}
variable {j k : RoundBall.Boundary d↪N} (E : TrimmedBridgeEnd u hc H hR ha haw j δ)
  (eq : range j=range k)

include eq in
private theorem same_point (z) : ∃ w,j w=k z :=
  show k z∈range j from eq.symm ▸ mem_range_self z

/-- Changing the parameters on a full face leaves the trimmed parent and its
actual source inclusion unchanged. -/
def TrimmedBridgeEnd.remark : TrimmedBridgeEnd u hc H hR ha haw k δ where
  g := E.g
  ν := E.ν
  v := E.v
  cv := E.cv
  e := E.e
  F := E.F
  embedded := E.embedded
  material_embedded := E.material_embedded
  material_range := eq ▸ E.material_range
  original := E.original
  track := by
    intro p
    obtain ⟨w,hw⟩ := same_point eq p.1
    have h := E.track (w,p.2)
    simpa only [rightCutPoint,SectionEight.ExtensionSide.parentPoint,hw] using h
  witness := E.witness
  buffer := E.buffer
  material := E.material
  normal_eq := E.normal_eq
  marked := by intro z; obtain ⟨w,hw⟩ := same_point eq z; rw [←hw]; exact E.marked w
  site_free := by intro z i; obtain ⟨w,hw⟩ := same_point eq z; rw [←hw]; exact E.site_free w i
  collar_eq := E.collar_eq
  fixes := eq ▸ E.fixes

include eq in
private theorem same_image {X : Type*} (b : N→X) :
    range (fun z => b (j z))=range (fun z => b (k z)) := by
  change range (b ∘ j)=range (b ∘ k)
  rw [range_comp,range_comp,eq]

include eq in
private theorem same_discarded : markedDiscarded (f:=f) (ν:=ν) j δ=markedDiscarded (f:=f) (ν:=ν) k δ := by
  ext x
  constructor <;> rintro ⟨n,t,ht,hδ,he⟩
  · obtain ⟨w,hw⟩ := same_point eq.symm n
    exact ⟨w,t,ht,hδ,hw ▸ he⟩
  · obtain ⟨w,hw⟩ := same_point eq n
    exact ⟨w,t,ht,hδ,hw ▸ he⟩

def CutReadout.remark {K : Set M} {F hole : SmoothDiskEmbedding d} (T : CutReadout u hc H hR ha haw E K F hole)
    (ck : Continuous k) : CutReadout u hc H hR ha haw (E.remark eq) K F hole where
  cut := T.cut
  g := T.g
  smooth := T.smooth
  regular := T.regular
  closed_level := T.closed_level
  open_level := T.open_level
  retained_compact := T.retained_compact
  retained_embedded := T.retained_embedded
  marked := (same_image eq E.g.boundaryMap).symm.trans T.marked
  retained_mark := (same_image eq E.g.boundary.inclusion) ▸ T.retained_mark
  retained_image := T.retained_image
  occupied := (same_discarded (f:=f) (ν:=ν) (δ:=δ) eq) ▸ T.occupied
  hole_inside := T.hole_inside
  inside := T.inside
  continuous_mark := (E.g.map.contMDiff.continuous.comp E.g.boundary.inclusion.contMDiff.continuous).comp ck
  injective_mark := by
    intro x y h
    obtain ⟨v,hv⟩ := same_point eq x
    obtain ⟨w,hw⟩ := same_point eq y
    change E.g.boundaryMap (k x)=E.g.boundaryMap (k y) at h
    rw [←hv,←hw] at h
    exact k.injective (hv.symm.trans ((congrArg j (T.injective_mark h)).trans hw))
  marked_level := (same_image eq E.g.boundaryMap).symm.trans T.marked_level
  normal := by
    intro n
    obtain ⟨w,hw⟩ := same_point eq n
    change SmoothLevel.normal T.g (E.g.boundaryMap (k n))=E.ν.map (k n)
    rw [←hw]
    exact T.normal w
  tube := T.tube
  shape := T.shape

variable (u hc H hR ha haw)

theorem exists_two_cut_readouts_between_marks (j k : Bool→(RoundBall.Boundary d↪N)) (hj : ∀i,IsOpenEmbedding (j i))
    (hk : ∀i,IsOpenEmbedding (k i)) (eq : ∀i,range (j i)=range (k i))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d) (bi : ∀i,Injective (B i).map)
    (tame : ∀i,(B i).IsTame R) (F : SmoothDiskEmbedding d) (S : ∀i,ReadoutHole F.image (range (B i).map))
    (out : ∀i,range F.boundaryMap=range (fun n : RoundBall.Boundary d => (B i).map (n,1)))
    (m : Bool→C(RoundAnnulus.Source d,M)) (physical : ∀i z,f.map (m i z)=(B i).map z)
    (rim : ∀i n,f.boundary.inclusion (j i n)=m i (n,1)) {ε : ℝ} (hε : 0<ε) :
    ∃ δ∈Ioo (3*R/16) (5*R/16), |δ-R/4|<ε ∧
      ∀i, ∃ E : TrimmedBridgeEnd u hc H hR ha haw (k i) δ,
        Nonempty (CutReadout u hc H hR ha haw E (range (m i)) F (S i).disk) := by
  obtain ⟨δ,hd,near,ends⟩ := exists_two_cut_readouts u hc H hR ha haw j hj B hb bi tame F S out m physical rim hε
  refine ⟨δ,hd,near,fun i => ?_⟩
  obtain ⟨E,⟨T⟩⟩ := ends i
  exact ⟨E.remark (eq i),⟨T.remark E (eq i) (hk i).continuous⟩⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_two_cut_readouts_between_marks do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
