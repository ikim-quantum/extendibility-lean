import ExtendibilityPaper.SectionNine.ReversePhysicalMarkedTrack
import ExtendibilityPaper.SectionNine.ReversePhysicalTwoTrimmedEnds

/-! The cuts remove only points on their own annulus away from the
inner attaching face. Thus pre-existing contact along that face does
not create a shared active occurrence. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option quotPrecheck false
open Set Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar TameParameterSpace SectionEight
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R a δ : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (ha : 0<a) (haw : a<R/8)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

/-- Copy of the old annulus with the inner attaching face removed. -/
def freeAnnulus (m : C(RoundAnnulus.Source d,M)) : Set M :=
  range m \ range (fun n : RoundBall.Boundary d => m (n,0))

theorem TrimmedBridgeEnd.contains_outside_freeAnnulus (j : RoundBall.Boundary d↪N) (hj : IsOpenEmbedding j)
    (E : TrimmedBridgeEnd u hc H hR ha haw j δ) (hδ : δ<R)
    (A : Ann d) (hb : A.boundary=RoundAnnulus.boundary d) (ai : Injective A.map) (ta : A.IsTame R)
    (F : SmoothDiskEmbedding d) (out : range F.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,1)))
    (m : C(RoundAnnulus.Source d,M)) (phys : ∀z,f.map (m z)=A.map z) (rim : ∀n,f.boundary.inclusion (j n)=m (n,1)) :
    (freeAnnulus m)ᶜ⊆range E.F := by
  obtain ⟨_,μ,_,⟨v⟩⟩ := ta
  rw [E.material_range]
  intro x hx
  change x∉u.chart '' {p | p.1∉(range j)ᶜ ∧ ImmersedRegion.collarParameter p<δ}
  rintro ⟨⟨n,s⟩,hp,rfl⟩
  obtain ⟨z,rfl⟩ := not_not.mp hp.1
  obtain ⟨eq,away⟩ := marked_material_track u hc hR j hj A hb ai v F out m phys rim z
    (t:=s.val 0) s.property (hp.2.trans hδ)
  rw [inwardHalf_of_half] at eq away
  exact hx ⟨eq ▸ mem_range_self _,away⟩

/-- Restrict the two physical site sets of original occurrences. Only
contact of a free annulus with the opposite material sheet is excluded. -/
theorem old_arm_intersection {X : Type*} {i : M→X} (hi : Injective i)
    (K : Bool→Set M) (cut : Bool→Set M) (m : Bool→C(RoundAnnulus.Source d,M))
    (outside : ∀k,(freeAnnulus (m k))ᶜ⊆cut k)
    (attach : ∀k,∀x∈range (m k),x∈K (!k) → x∈range (fun n : RoundBall.Boundary d => m k (n,0))) :
    (i '' (cut false∩K false)) ∩ (i '' (cut true∩K true))=i '' (K false∩K true) ∧
    ∀k, Disjoint (i '' freeAnnulus (m k)) (i '' (cut (!k)∩K (!k))) := by
  have away (k : Bool) : Disjoint (freeAnnulus (m k)) (K (!k)) :=
    Set.disjoint_left.mpr fun x hx h => hx.2 (attach k x hx.1 h)
  constructor
  · rw [←image_inter hi]
    apply congrArg (i '' ·)
    ext x
    change ((x∈cut false ∧ x∈K false) ∧ x∈cut true ∧ x∈K true) ↔ x∈K false ∧ x∈K true
    refine ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h => ⟨⟨outside false (fun e => Set.disjoint_left.mp (away false) e h.2),h.1⟩,
      outside true (fun e => Set.disjoint_left.mp (away true) e h.1),h.2⟩⟩
  · intro k
    exact Set.disjoint_image_of_injective hi ((away k).mono_right inter_subset_right)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.TrimmedBridgeEnd.contains_outside_freeAnnulus,
    ``ExtendibilityPaper.SectionNine.ReversePhysical.old_arm_intersection] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax}"
