import ExtendibilityPaper.SectionNine.ReversePhysicalApplication

/-! A finite data guard and a common occupied enclosure for the actual
marked bridge, chosen before the finite spin state. -/
noncomputable section
set_option Elab.async false
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

private theorem physicalReadout_cast {X Y Z : Set (Ambient d)} (eq : X=Y) (S : ReadoutHole X Z)
    {Q r L g : ℝ} {hQ : 0<Q} (h : PhysicalReadout S 0 L Q hQ r g) :
    PhysicalReadout (cast (congrArg (fun b => ReadoutHole b Z) eq) S) 0 L Q hQ r g := by
  subst Y
  exact h

theorem exists_enclosed_pair (K : SmoothDiskEmbedding d) (A : Ann d) (B : Bool→Ann d) {r R : ℝ}
    (ha : Function.Injective A.map) (hin : range K.boundaryMap=range (fun n => A.map (n,0)))
    (adj : Disjoint (interior K.image) (range A.map)) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (hi : ∀i,Function.Injective (B i).map) (tame : ∀i,(B i).IsTame R)
    (inside : ∀i,range (B i).map⊆K.image∪range A.map)
    (out : ∀i,range (fun n => A.map (n,1))=range (fun n => (B i).map (n,1)))
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : C(X,Ambient d)) :
    ∃ (F : SmoothDiskEmbedding d) (S : ∀i,ReadoutHole F.image (range (B i).map))
      (hQ : 0<R/8) (L guard : ℝ), F.image=K.image∪range A.map ∧
      range F.boundaryMap=range (fun n => A.map (n,1)) ∧
      F.image⊆ball 0 (L-2*(R/8)) ∧ range f⊆closedBall 0 L ∧
      (∀i, PhysicalReadout (S i) 0 L (R/8) hQ r guard) ∧ ball (0 : Ambient d) (L+8*r+R/8)⊆closedBall 0 guard := by
  obtain ⟨F,front,body⟩ := FilledDiskExterior.exists_one_sided_occupied_filling A ha K hin adj
  obtain ⟨S₀,S₁,hQ,large⟩ := exists_common_physical_readouts K A (B false) (B true) ha hin adj
    (hb false) (hb true) (hi false) (hi true) (tame false) (tame true) (inside false) (inside true)
    (out false) (out true) (embedded false) (embedded true)
  obtain ⟨L₀,_,whole⟩ := large 0
  obtain ⟨b,hbnd⟩ := F.isCompact_image.isBounded.subset_ball 0
  obtain ⟨v,hv⟩ := (isCompact_range f.continuous).isBounded.subset_ball 0
  let L := max L₀ (max (b+2*(R/8)) v)
  obtain ⟨_,_,g,h₀,h₁⟩ := whole L (le_max_left ..)
  let G := max g (L+8*r+R/8)
  have hg : g≤G := le_max_left ..
  let S (i : Bool) : ReadoutHole F.image (range (B i).map) := by
    rw [body]
    cases i
    · exact S₀
    · exact S₁
  refine ⟨F,S,hQ,L,G,body,front,hbnd.trans (ball_subset_ball ?_),
    hv.trans ((ball_subset_ball ?_).trans ball_subset_closedBall),?_,ball_subset_closedBall.trans (closedBall_subset_closedBall (le_max_right ..))⟩
  · have h : b+2*(R/8)≤L := (le_max_left ..).trans (le_max_right ..)
    linarith
  · exact (le_max_right ..).trans (le_max_right ..)
  · intro i
    cases i
    · exact physicalReadout_cast body.symm S₀ (h₀.enlarge_guard hg)
    · exact physicalReadout_cast body.symm S₁ (h₁.enlarge_guard hg)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_enclosed_pair do
  unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
   throwError "Unexpected axiom {ax}"
