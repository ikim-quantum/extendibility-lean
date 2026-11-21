import ExtendibilityPaper.SectionNine.ReversePhysicalCutTube
import ExtendibilityPaper.SectionNine.FilledDiskExteriorTame

/-! The actual parallel cut of an embedded readout annulus admits a
regular defining function with a signed tube at the bridge working scale. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)
variable (B : Ann d) (hb : B.boundary=RoundAnnulus.boundary d) (bi : Injective B.map)
  (F : SmoothDiskEmbedding d) (sub : range B.map⊆F.image)
  (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => B.map (n,1)))
  {ν : B.UnitNormal} {R δ : ℝ} (u : B.InnerNormalCollar ν R) (hc : B.CurvatureBound ν R)

def parallelMark (n : RoundBall.Boundary d) : Ambient d := B.boundaryMap (.inr n)-δ • ν.map (.inr n)

local notation "k" => parallelMark B (ν:=ν) (δ:=δ)
local notation "Q" => (R/8)

include hb bi sub out u hc in
theorem exists_regular_cut_level (hR : 0<R) (hd : δ∈Ioo (3*R/16) (5*R/16)) :
    ∃ (cut : SmoothDiskEmbedding d) (g : Ambient d→ℝ),
      cut.image=F.image \ discardedNormalBand B (ν:=ν) δ ∧
      ContDiff ℝ ∞ g ∧ {z | g z≤1}=cut.image ∧ {z | g z<1}=interior cut.image ∧
      (∀z, g z=1 → 0<‖fderiv ℝ g z‖) ∧
      Continuous k ∧ Injective k ∧ range k={z | g z=1} ∧
      (∀n, SmoothLevel.normal g (k n)=ν.map (.inr n)) ∧
      InjOn (NormalTube.normalMap (fun z : {z : Ambient d | g z=1} => z.val)
        (fun z => SmoothLevel.normal g z.val)) (univ ×ˢ Ioo (-Q) Q) ∧
      ∀z, g z=1 → ∀v : Ambient d, fderiv ℝ g z v=0 →
        Q*‖fderiv ℝ (SmoothLevel.normal g) z v‖≤‖v‖ := by
  obtain ⟨hole,cut,ret,ri,_,wall,body,_,_,retBody,_,_,μ,v,curv,_,nrm,mark⟩ :=
    exists_occupied_cut_body B hb bi F sub out u hc (δ:=δ) (by linarith [hd.1]) (by linarith [hd.2])
  obtain ⟨g,hg,closed',open',reg⟩ := FilledDiskExterior.exists_regular_defining_function cut
  have lev : range cut.boundaryMap={z | g z=1} := by
    rw [cut.boundaryMap_range_eq_frontier,cut.isClosed_image.frontier_eq,←open',←closed']
    ext z
    change (g z≤1 ∧ ¬g z<1) ↔ g z=1
    exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,not_lt_of_ge h.ge⟩⟩
  let m := fun n : RoundBall.Boundary d => ret.boundaryMap (.inr n)
  have eq : m=k := funext mark
  have rlev : range m={z | g z=1} := (congrArg range eq).trans (wall.symm.trans lev)
  have side (x : RoundAnnulus.Source d) : g (ret.map x)≤1 := by
    have he : ret.map x∈range ret.map := mem_range_self _
    rw [retBody] at he
    exact (show ret.map x∈{z | g z≤1} by rw [closed']; exact he.1)
  have W : 0<(R-δ)/3 := by linarith [hd.2]
  obtain ⟨norm,tube,shape⟩ := shifted_level_geometry B ret u v W
    (curv.mono (by linarith)) bi ri mark (fun n => nrm (.inr n)) hg reg rlev side
  have cm : Continuous m := ret.boundaryMap.contMDiff.continuous.comp continuous_inr
  have im : Injective m := (ri.comp ret.boundary.embedding.injective).comp Sum.inr_injective
  refine ⟨cut,g,body,hg,closed',open',reg,eq ▸ cm,eq ▸ im,wall.symm.trans lev,?_,
    tube Q (by linarith [hd.1]) (by linarith [hd.2]),?_⟩
  · intro n
    rw [←eq]
    exact norm n
  · intro z hz v hv
    exact (mul_le_mul_of_nonneg_right (show Q≤(R-δ)/3 by linarith [hd.2]) (norm_nonneg _)).trans (shape z hz v hv)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_regular_cut_level do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
