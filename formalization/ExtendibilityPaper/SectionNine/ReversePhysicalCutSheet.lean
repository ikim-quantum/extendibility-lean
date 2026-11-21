import ExtendibilityPaper.SectionNine.ReversePhysicalHostReadout
import ExtendibilityPaper.SectionNine.BridgeAnnulusTransportPrescribed
import ExtendibilityPaper.SectionEight.GluedTopology

/-! The retained physical annulus in the actual singly glued source.
The two closed original pieces are joined on their marked cut face. Its
selected witness lifts through the full strict microscopic width. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open SectionEight ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace TameStateFamily ImmersedConstraints

section Glued
variable {E M M' N X : Type*} [TopologicalSpace E] [T2Space E]
  [TopologicalSpace M] [CompactSpace M] [TopologicalSpace M'] [TopologicalSpace X]
variable (l : N ↪ M) (r : N ↪ M') (f : C(M,E)) (g : C(M',E))
  (agree : ∀z, f (l z)=g (r z))

/-- In the cut bridge, keep the entire physical cap and just the marked
portion of the bridge parent. Every collision between these pieces occurs
on the actual quotient seam. The resulting occurrence map picks out the
cap copy on its entire physical region, even if another host sheet lies
at the same position. -/
theorem exists_retained_glued_mark (K : Set M') (hK : IsCompact K)
    (hf : Function.Injective f) (hg : InjOn g K) (hr : range r⊆K)
    (hcross : range f ∩ g '' K⊆range (f ∘ l))
    (p : C(X,E)) (hcover : range p⊆range f ∪ g '' K) :
    ∃ j : C(X,Glued l r),
      (∀x, Glued.physicalMap l r f g agree (j x)=p x) ∧
      (∀ x y, f y=p x → j x=Glued.left l r y) ∧
      ∀ x y, y∈K → g y=p x → j x=Glued.right l r y := by
  let S := range (Glued.left l r) ∪ Glued.right l r '' K
  let q := Glued.physicalMap l r f g agree
  have hq : Continuous q := Glued.continuous_physicalMap l r f g agree f.continuous g.continuous
  have hs : IsCompact S := (isCompact_range (show Continuous (Glued.left l r) from continuous_quot_mk.comp continuous_inl)).union
    (hK.image (show Continuous (Glued.right l r) from continuous_quot_mk.comp continuous_inr))
  have cross (x : M) (y : M') (hy : y∈K) (h : f x=g y) : Glued.left l r x=Glued.right l r y := by
    obtain ⟨z,hz⟩ := hcross ⟨mem_range_self x,⟨y,hy,h.symm⟩⟩
    exact (Glued.left_eq_right_iff l r).mpr ⟨z,hf hz,hg (hr (mem_range_self z)) hy
      ((agree z).symm.trans (hz.trans h))⟩
  have hi : InjOn q S := by
    rintro _ (⟨x,rfl⟩|⟨y,hy,rfl⟩) _ (⟨x',rfl⟩|⟨y',hy',rfl⟩) h
    · exact congrArg (Glued.left l r) (hf h)
    · exact cross x y' hy' h
    · exact (cross x' y hy h.symm).symm
    · exact congrArg (Glued.right l r) (hg hy hy' h)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have he : IsEmbedding (fun z : S => q z.val) :=
    ((hq.comp continuous_subtype_val).isClosedEmbedding fun x y h => Subtype.ext (hi x.property y.property h)).isEmbedding
  have hhit (x : X) : ∃z : S, q z.val=p x := by
    rcases hcover (mem_range_self x) with ⟨y,hy⟩|⟨y,hk,hy⟩
    · exact ⟨⟨Glued.left l r y,Or.inl (mem_range_self y)⟩,hy⟩
    · exact ⟨⟨Glued.right l r y,Or.inr ⟨y,hk,rfl⟩⟩,hy⟩
  choose j hj using hhit
  have hjc : Continuous j := he.continuous_iff.mpr (p.continuous.congr fun x => (hj x).symm)
  refine ⟨⟨fun x => (j x).val,continuous_subtype_val.comp hjc⟩,hj,?_,?_⟩
  · intro x y hy
    exact hi (j x).property (Or.inl (mem_range_self y)) ((hj x).trans hy.symm)
  · intro x y hk hy
    exact hi (j x).property (Or.inr ⟨y,hk,rfl⟩) ((hj x).trans hy.symm)

end Glued
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {G : Type*} [TopologicalSpace G] [ChartedSpace (EuclideanHalfSpace d) G]
variable {B : Type*} [TopologicalSpace B] [ChartedSpace (Ambient (d-1)) B]
variable [IsManifold (𝓡∂ d) ∞ G] [IsManifold (𝓡 (d-1)) ∞ B] [CompactSpace G] [T2Space G]
variable {bg : SmoothBoundary d G B}

/-- A mark of the visible annulus suffices. Quantitative continuation of
the outward normal segments places the full selected witness on the same
host sheet up to the strict microscopic cutoff. -/
theorem exists_selected_lift_of_mark (p : Point b R) (q : Point bg R) (j : C(M,G))
    (hj : ∀x, q.f.map (j x)=p.f.map x) (H : AmbientSpinSystem (Ambient d))
    {a w : ℝ} (ha : 0≤a) (haR : a<R) (hw : 0<w) (K : Set N) :
    let s := workingSource H p a ha haR
    let t := workingSource H q a ha haR
    let W := selectedWitnessRegion b a K w
    let vW := visibleRegion_subset_selectedWitnessRegion b a K w
    ∃ J : SheetLift s t W, range J.lift⊆witnessRegion bg a w ∧
      (∀x, J.lift ⟨original b a x,original_mem_selectedWitnessRegion b a K w x⟩=original bg a (j x)) ∧
      range (J.restrict vW).lift⊆visibleRegion bg a := by
  obtain ⟨L,hphys,horig,hdepth⟩ := MovingAnnuli.exists_prescribed_width_lift
    (fun _ : Unit => p) (fun _ : Unit => q) continuous_const continuous_const
    ⟨fun z => j z.2,j.continuous.comp continuous_snd⟩ (fun _ => hj) ha haR
  let W := selectedWitnessRegion b a K w
  let J : SheetLift (workingSource H p a ha haR) (workingSource H q a ha haR) W :=
    ⟨fun z => L ((),z.val),L.continuous.comp (continuous_const.prodMk continuous_subtype_val),
      fun z => hphys () z.val⟩
  refine ⟨J,?_,fun x => horig () x,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (selectedWitnessRegion_subset_witnessRegion b a K hw z.property).trans_le (hdepth () z.val)
  · rintro _ ⟨⟨_,⟨x,rfl⟩⟩,rfl⟩
    exact ⟨j x,(horig () x).symm⟩

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for d in #[``ExtendibilityPaper.SectionNine.ReversePhysical.exists_retained_glued_mark,
      ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_selected_lift_of_mark] do
    for ax in ←Lean.collectAxioms d do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax}"
