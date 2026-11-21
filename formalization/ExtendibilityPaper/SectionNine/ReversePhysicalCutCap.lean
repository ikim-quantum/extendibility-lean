import ExtendibilityPaper.SectionNine.ReversePhysicalCutReadouts
import ExtendibilityPaper.Geometry.SmoothDiskMovingCompletedContainment

/-! The cap used in the Section 8 relative gluing is the physical round
enclosure of precisely the chosen cut. Its complete finite-data buffer
and its marked witness embeddings follow at the same macroscopic scale. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar SmoothHoledBall TameParameterSpace SectionEight
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 {u : f.InnerNormalCollar ν R} {hc : f.CurvatureBound ν R} {H : AmbientSpinSystem (Ambient d)}
 {hR : 0<R} {ha : 0<a} {haw : a<R/8} {j : RoundBall.Boundary d↪N}
 {E : TrimmedBridgeEnd u hc H hR ha haw j δ} {K : Set M} {F hole : SmoothDiskEmbedding d}
 (T : CutReadout u hc H hR ha haw E K F hole)
local notation "Q" => (R/8)

theorem CutReadout.exists_cap (c : Ambient d) (L : ℝ) (hL : Q<L)
    (far : F.image⊆ball c (L-2*Q)) :
    ∃ (hcL : 0<L) (inside : {z | T.g z≤1}⊆ball c L) (deep : {z | T.g z=1}⊆closedBall c (L-2*Q)),
      let reg := fun z : {z : Ambient d | T.g z=1} => T.regular z.val z.property
      letI := sourceChartedSpace T.smooth hcL inside reg
      letI := boundaryChartedSpace T.smooth hcL inside reg
      let p := point T.smooth hcL inside reg (show 0<Q by positivity) hL.le deep T.tube T.shape
      ∃ (m : RoundBall.Boundary d↪Boundary T.g 1 c L) (k : RoundBall.Boundary d→Boundary T.g 1 c L),
        IsOpenEmbedding m ∧ (∀z,p.f.boundaryMap (m z)=E.g.boundaryMap (j z)) ∧
        (∀z,E.ν.map (j z)= -p.normal.map (m z)) ∧ (∀z,k z∉range m) ∧
        (∀z,p.f.boundaryMap (k z)=c+L • z.val) ∧ (∀z,p.normal.map (k z)=z.val) ∧
        Injective p.f.map ∧ range p.f.map=closedBall c L \ interior T.cut.image ∧
        (∀ w, 0<w → w≤Q → InjOn (p.completedMap a) (witnessRegion p.f.boundary a w) ∧
          p.completedMap a '' witnessRegion p.f.boundary a w⊆ball c (L+w)) ∧
        p.HasDataBuffer (ball c (L+a+Q)) a := by
  have hQ : 0<Q := by positivity
  have hcL := hQ.trans hL
  have all : {z | T.g z≤1}⊆ball c (L-2*Q) := T.closed_level ▸ T.inside.trans far
  have inside : {z | T.g z≤1}⊆ball c L := all.trans (ball_subset_ball (by linarith))
  have deep : {z | T.g z=1}⊆closedBall c (L-2*Q) := fun _ hz => ball_subset_closedBall (all hz.le)
  refine ⟨hcL,inside,deep,?_⟩
  let reg := fun z : {z : Ambient d | T.g z=1} => T.regular z.val z.property
  let := sourceChartedSpace T.smooth hcL inside reg
  let := boundaryChartedSpace T.smooth hcL inside reg
  let p := point T.smooth hcL inside reg hQ hL.le deep T.tube T.shape
  obtain ⟨m,k,hm,pts,nr,away,round,radial,emb,im⟩ :=
    exists_cap_marks T.smooth hcL inside reg (fun z => E.g.boundaryMap (j z)) T.continuous_mark T.injective_mark T.marked_level
  refine ⟨m,k,hm,pts,?_,away,round,radial,emb,im.trans (congrArg (fun U => closedBall c L \ U) T.open_level),?_,?_⟩
  · intro z
    change E.ν.map (j z)= -(unitNormal T.smooth hcL inside reg).map (m z)
    rw [nr,T.normal,neg_neg]
  · intro w hw hwQ
    exact cap_witness_embedding T.smooth hcL inside reg hQ hL deep T.tube T.shape hw hwQ a
  · intro z x hx
    have bounds : range p.f.map⊆closedBall c L := im ▸ sdiff_subset
    have hh := extendedMap_range_subset_enlarged_closedBall p.f p.normal hcL.le ha.le bounds
    have hz : dist (p.completedMap a z) c≤L+a := hh (mem_range_self z)
    change dist x c<L+a+Q
    have hdist : dist x (p.completedMap a z)<Q := hx
    linarith [dist_triangle x (p.completedMap a z) c]

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.CutReadout.exists_cap do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
