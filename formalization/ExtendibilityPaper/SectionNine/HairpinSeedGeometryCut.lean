import ExtendibilityPaper.SectionNine.HairpinSeedGeometryReadouts
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryRegisters
import ExtendibilityPaper.SectionNine.SeedMatching

/-! Cutting the two terminal capped fingers at the actual physical registers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Geometry Geometry.MicroRecipe WorkingCollar Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
open TameStateFamily TameSelectedQuantumChart TameSelectedTransportReadoutPath TameParameterSpace
universe u
variable {d m k : ℕ} {W r R a B : ℝ}
variable (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (hW : 0<W)
variable (F : Tracks d r hW (show 0≤((m:ℝ)+2)*W by positivity) R)
variable {ha : 0<a} {hw : 8*a<R} {guard : ∀ t, (F.jointHost t).HasDataBuffer (closedBall 0 B) (8*a)}
variable (S : Readouts F ha hw (reflectedSystem H) B guard)

private theorem mem_prefix_empty {I : Type*} [DecidableEq I] {D : ℕ → Finset I} (j : ℕ) (x : I) :
    x∈prefixSites ∅ D j ↔ ∃ l<j,x∈D l := by
  induction j with
  | zero => simp [prefixSites]
  | succ j ih =>
    rw [prefixSites,Finset.mem_union,ih]
    constructor
    · rintro (⟨l,hl,h⟩|h)
      · exact ⟨l,by omega,h⟩
      · exact ⟨j,by omega,h⟩
    · rintro ⟨l,hl,h⟩
      obtain hl|rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hl)
      · exact Or.inl ⟨l,hl,h⟩
      · exact Or.inr h

private theorem retained_congr {x y : H.Site} (hx : H.position x=H.position y) :
    x∈retainedArmSites (W:=W) (r:=r) m k ↔ y∈retainedArmSites (S:=H) (W:=W) (r:=r) m k := by
  simp only [retainedArmSites,Finset.mem_union,mem_prefix_empty,linkSites,outputSites,placedBlock,placedOutput,GeometricCircuitRecovery.mem_sites,hx]

/-- The actual material subset retained after removing the smooth end caps
and cutting at the weak link. -/
def retainedCut (k : ℕ) :=
  S.arms.visibleImage 1 ∩
    (F.jointHost 1).completedMap (8*a) ⁻¹'
      ((reflectedSystem H).position '' (↑(retainedArmSites (S:=H) (W:=W) (r:=r) m k) : Set H.Site))

theorem retainedCut_subset : retainedCut H hW F S k ⊆ S.arms.visibleImage 1 := inter_subset_left

/-- The image-site set of this material cut is exactly the finite retained
register, including all sites that share a physical position. -/
theorem retainedCut_sites (hsep : 9*W<r) (hk : k≤m) :
    let s := workingSource (reflectedSystem H) (F.jointHost 1) (8*a) (by positivity) hw
    let T := retainedCut H hW F S k
    let ht := (image_mono (retainedCut_subset H hW F S (k:=k))).trans (S.arms.visibleImage_enclosed 1)
    (reflectedSystem H).regionSites (s.map '' T) (isBounded_closedBall.subset ht)=
      retainedArmSites (S:=H) (W:=W) (r:=r) m k := by
  dsimp only
  ext z
  rw [(reflectedSystem H).mem_regionSites]
  constructor
  · rintro ⟨p,⟨_,q,hq,he⟩,hp⟩
    apply (retained_congr H (x:=q) (y:=z) _).mp hq
    change -H.position q= (F.jointHost 1).completedMap (8*a) p at he
    change (F.jointHost 1).completedMap (8*a) p= -H.position z at hp
    exact neg_injective (he.trans hp)
  · intro hz
    obtain ⟨x,hx⟩ : ∃ x, (F.jointHost 1).f.map (pairOccurrence (armOccurrence d) (1,x))= -H.position z := by
      rcases Finset.mem_union.mp hz with hp | ho
      · obtain ⟨l,hl,hz⟩ := (mem_prefix_empty k z).mp hp
        obtain ⟨x,hx,_⟩ := unique_terminal_site_label H hW F hsep (hl.le.trans hk) (Or.inr hz)
        exact ⟨x,hx.2⟩
      · obtain ⟨x,hx,_⟩ := unique_terminal_site_label H hW F hsep hk (Or.inl ho)
        exact ⟨x,hx.2⟩
    let p := original (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*a) (pairOccurrence (armOccurrence d) (1,x))
    have hep : (F.jointHost 1).completedMap (8*a) p= -H.position z := by
      exact ((F.jointHost 1).completedMap_original _ _).trans hx
    refine ⟨p,⟨?_,⟨z,hz,hep.symm⟩⟩,hep⟩
    rw [visibleImage_material,S.arm_occurrence]
    exact ⟨_,⟨x,rfl⟩,rfl⟩

variable (hsep : 9*W<r) (hk : k≤m)
variable (obs : ℕ → Finset H.Site)
variable (behind : ∀ j x,x∈obs j → H.position x 0 ≤ firstCenter W j-W/2)
local notation "src" => workingSource (reflectedSystem H) (F.jointHost 1) (8*a) (by positivity) hw
local notation "cut" => retainedCut H hW F S k

/-- A genuine quantum channel from the whole protected two-arm readout to
the endpoint and ordered earlier weak-link factors. -/
def cutToChain : QChannel ((src).RegionBasis (S.arms.visibleImage 1))
    (Basis H.siteBasis (outputSites H W r m k) × ExistenceSmallCMI.Prefix (fun j => Basis H.siteBasis (linkSites H W r m j)) k) :=
  let sub := retainedCut_subset H hW F S (k:=k)
  let inside := (image_mono sub).trans (S.arms.visibleImage_enclosed 1)
  let he := retainedCut_sites H hW F S hsep hk
  (QChannel.reindex (retainedArmCoordinates (S:=H) (W:=W) (r:=r) hW.le obs behind m k)).comp
    ((QChannel.reindex (DoubledReadoutRecovery.basisCast (H:=H.siteBasis) he)).comp
      ((FiniteEmbeddedWitness.toPhysical src ((S.arms.visibleImage_embedded 1).mono sub)
        (isBounded_closedBall.subset inside)).comp ((src).restriction sub)))

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.retainedCut_sites,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.cutToChain] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
