import ExtendibilityPaper.SectionNine.HairpinSeedGeometryUniformReadout
import ExtendibilityPaper.SectionNine.HairpinSeedGeometryChain
import ExtendibilityPaper.SectionNine.HairpinChainShortening

/-! The proximal arm register of the uniform-radius immersed seed, in the
actual doubled elongation coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Geometry Geometry.MicroRecipe WorkingCollar Hairpin FiniteSystem GeometricCircuitRecovery MovingAnnuli
open TameStateFamily TameSelectedQuantumChart TameSelectedTransportReadoutPath TameParameterSpace
universe u
variable {d m k : ℕ} {W r R ε K a B : ℝ}
theorem chainLength_nonneg (hW : 0<W) (hK : 1≤K) (m : ℕ) :
    0≤terminalLength (4*W) K (((m:ℝ)+2)*W) :=
  terminalLength_nonneg (by positivity) hK (by positivity)

abbrev ChainFinger (d : ℕ) (R ε : ℝ) {W K : ℝ} (hW : 0<W) (hK : 1≤K) (m : ℕ) :=
  UniformFinger d R ε _ (chainLength_nonneg hW hK m)

private theorem center_estimates (hW : 0<W) (hk : k≤m) :
    centerAt W m k≤ -(3/2)*W ∧ -centerAt W m k+W/2≤((m:ℝ)+2)*W := by
  have hc : (k:ℝ)≤m := by exact_mod_cast hk
  unfold centerAt firstCenter
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hc hW.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hW.le]

private theorem pair_on_arm {S : Set (Hairpin.Ambient d)} (hW : 0<W)
    (hk : k≤m) (hS : ∀ p∈S, -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2)
    {z : Hairpin.Ambient d} (hz : z∈place d (centerAt W m k) (pair d r S)) :
    ∀ {K R ε} (hK : 1≤K) (F : ChainFinger d R ε hW hK m), ∃ i, ∃ x : RoundBall.Source (d+2),
      (F.pairArm (by positivity : 0<4*W) K r 1).f.map (MaterialSum.tag i x)= -z := by
  intro K R ε hK F
  obtain ⟨v,hv,rfl⟩ := hz
  have hshift (i : Bool) (y : ℝ) (hy : ordinate r i= -y) (p : Hairpin.Ambient d) (hp : p∈S) :
      ∃ x : RoundBall.Source (d+2), (F.pairArm (by positivity : 0<4*W) K r 1).f.map (MaterialSum.tag i x)=
        -(plane d (centerAt W m k) 0 + (plane d 0 y+p)) := by
    obtain ⟨hs,hc,ht⟩ := hS p hp
    let z := -(plane d (centerAt W m k) 0 + (plane d 0 y+p))
    have hx : z 0= -(centerAt W m k+p 0) := by simp [z]
    apply terminal_coverage (by positivity : 0<4*W) hK (by positivity : 0≤((m:ℝ)+2)*W) F r i z
    · rw [hx]; linarith
    · rw [hx]; linarith [(center_estimates hW hk).2]
    · have he : z-plane d (z 0) (ordinate r i)= -(transverse d p) := by
        rw [hx,hy]; unfold transverse z
        simp [plane,add_smul,neg_smul]; abel
      rw [he,norm_neg]; linarith
  rcases hv with ⟨p,hp,rfl⟩|⟨p,hp,rfl⟩
  · exact ⟨true,hshift true r rfl p hp⟩
  · exact ⟨false,hshift false (-r) (by simp [ordinate]) p hp⟩

/-- A site in the physical chain output or its chosen weak link occurs on
one of the two capped terminal arms in the reflected shortening chart. -/
theorem site_on_terminal_arm (H : AmbientSpinSystem (Hairpin.Ambient d)) (hW : 0<W) (hk : k≤m)
    {s : H.Site} (hs : s∈outputSites H W r m k ∨ s∈linkSites H W r m k) :
    ∀ {K R ε} (hK : 1≤K) (F : ChainFinger d R ε hW hK m), ∃ x,
      (F.pairHost (by positivity : 0<4*W) K r 1).f.map (pairOccurrence (coreOccurrence d) (1,x))= -H.position s := by
  intro K R ε hK F
  suffices hh : ∃ i, ∃ x : RoundBall.Source (d+2),
      (F.pairArm (by positivity : 0<4*W) K r 1).f.map (MaterialSum.tag i x)= -H.position s by
    obtain ⟨i,x,h⟩ := hh
    exact ⟨_,(F.pair_arm_occurrence _ K r 1 _).trans h⟩
  have hb (p : Hairpin.Ambient d) (hp : p∈block d W) :
      -W/2≤p 0 ∧ p 0≤ -centerAt W m k ∧ ‖transverse d p‖≤W/2 :=
    ⟨hp.1.le,by linarith [hp.2.1,(center_estimates hW hk).1],hp.2.2⟩
  rcases hs with h | h
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    rcases hp with h | h
    · exact pair_on_arm hW hk (S:=armStrip d W (remaining W m k))
        (fun u hu => ⟨by linarith [hu.1],hu.2.1,hu.2.2.1⟩) ⟨p,h,he⟩ hK F
    · exact pair_on_arm hW hk (S:=back d W) (fun u hu => hb u hu.1) ⟨p,h,he⟩ hK F
  · obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp h
    exact pair_on_arm hW hk hb ⟨p,hp,he⟩ hK F

variable (H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)) (hW : 0<W) (hK : 1≤K)
variable (F : ChainFinger d R ε hW hK m)
private theorem width_pos {W : ℝ} (hW : 0<W) : 0<4*W := by positivity
variable {ha : 0<a} {hw : 8*a<(4*W)*R} {guard : ∀ t, ((F.pairHost (width_pos hW) K r) t).HasDataBuffer (closedBall 0 B) (8*a)}
variable (S : UniformReadouts F (width_pos hW) K r ha hw (reflectedSystem H) B guard)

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
    ((F.pairHost (width_pos hW) K r) 1).completedMap (8*a) ⁻¹'
      ((reflectedSystem H).position '' (↑(retainedArmSites (S:=H) (W:=W) (r:=r) m k) : Set H.Site))

theorem retainedCut_subset : retainedCut H hW hK F S k ⊆ S.arms.visibleImage 1 := inter_subset_left

/-- The image-site set of this material cut is exactly the finite retained
register, including all sites that share a physical position. -/
theorem retainedCut_sites (hk : k≤m) :
    let s := workingSource (reflectedSystem H) ((F.pairHost (width_pos hW) K r) 1) (8*a) (by positivity) hw
    let T := retainedCut H hW hK F S k
    let ht := (image_mono (retainedCut_subset H hW hK F S (k:=k))).trans (S.arms.visibleImage_enclosed 1)
    (reflectedSystem H).regionSites (s.map '' T) (isBounded_closedBall.subset ht)=
      retainedArmSites (S:=H) (W:=W) (r:=r) m k := by
  dsimp only
  ext z
  rw [(reflectedSystem H).mem_regionSites]
  constructor
  · rintro ⟨p,⟨_,q,hq,he⟩,hp⟩
    apply (retained_congr H (x:=q) (y:=z) _).mp hq
    change -H.position q= ((F.pairHost (width_pos hW) K r) 1).completedMap (8*a) p at he
    change ((F.pairHost (width_pos hW) K r) 1).completedMap (8*a) p= -H.position z at hp
    exact neg_injective (he.trans hp)
  · intro hz
    obtain ⟨x,hx⟩ : ∃ x, ((F.pairHost (width_pos hW) K r) 1).f.map (pairOccurrence (coreOccurrence d) (1,x))= -H.position z := by
      rcases Finset.mem_union.mp hz with hp | ho
      · obtain ⟨l,hl,hz⟩ := (mem_prefix_empty k z).mp hp
        exact site_on_terminal_arm H hW (hl.le.trans hk) (Or.inr hz) hK F
      · exact site_on_terminal_arm H hW hk (Or.inl ho) hK F
    let p := original (MaterialSum.boundary (RoundAnnulus.boundary (d+2))) (8*a) (pairOccurrence (coreOccurrence d) (1,x))
    have hep : ((F.pairHost (width_pos hW) K r) 1).completedMap (8*a) p= -H.position z := by
      exact (((F.pairHost (width_pos hW) K r) 1).completedMap_original _ _).trans hx
    refine ⟨p,⟨?_,⟨z,hz,hep.symm⟩⟩,hep⟩
    rw [visibleImage_material,S.arm_occurrence]
    exact ⟨_,⟨x,rfl⟩,rfl⟩

variable (hk : k≤m)
variable (obs : ℕ → Finset H.Site)
variable (behind : ∀ j x,x∈obs j → H.position x 0 ≤ firstCenter W j-W/2)
local notation "src" => workingSource (reflectedSystem H) ((F.pairHost (width_pos hW) K r) 1) (8*a) (by positivity) hw
local notation "cut" => retainedCut H hW hK F S k

/-- A genuine quantum channel from the whole protected two-arm readout to
the endpoint and ordered earlier weak-link factors. -/
def cutToChain : QChannel ((src).RegionBasis (S.arms.visibleImage 1))
    (Basis H.siteBasis (outputSites H W r m k) × ExistenceSmallCMI.Prefix (fun j => Basis H.siteBasis (linkSites H W r m j)) k) :=
  let sub := retainedCut_subset H hW hK F S (k:=k)
  let inside := (image_mono sub).trans (S.arms.visibleImage_enclosed 1)
  let he := retainedCut_sites H hW hK F S hk
  (QChannel.reindex (retainedArmCoordinates (S:=H) (W:=W) (r:=r) hW.le obs behind m k)).comp
    ((QChannel.reindex (DoubledReadoutRecovery.basisCast (H:=H.siteBasis) he)).comp
      ((FiniteEmbeddedWitness.toPhysical src ((S.arms.visibleImage_embedded 1).mono sub)
        (isBounded_closedBall.subset inside)).comp ((src).restriction sub)))

private theorem cast_global {Ω : Type*} [DecidableEq Ω] {D : Ω → Type*}
    [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] (g : GlobalState D) {U V : Finset Ω} (e : U=V) :
    (QChannel.reindex (DoubledReadoutRecovery.basisCast e)).mapState (g.state U)=g.state V := by
  subst V; rfl

/-- In the constructed endpoint coordinates, cutting the terminal joint arm
reference produces precisely the marginal of the independently constructed
elongated weak-link chain. -/
theorem cutToChain_reference (g : GlobalState H.siteBasis) :
    (cutToChain H hW hK F S hk obs behind).mapState
      ((FiniteEmbeddedWitness.toSource src (S.arms.visibleImage_embedded 1) isBounded_closedBall
        (S.arms.visibleImage_enclosed 1)).mapState
        (g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall))) =
      MarkovTensor.marginalAB (physicalElongated (H:=H) (W:=W) (r:=r) g hW.le obs behind m k) := by
  let sub := retainedCut_subset H hW hK F S (k:=k)
  let inside := (image_mono sub).trans (S.arms.visibleImage_enclosed 1)
  let σ : (reflectedSystem H).RegionState (closedBall 0 B) isBounded_closedBall := g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)
  let e := DoubledReadoutRecovery.basisCast (H:=H.siteBasis) (retainedCut_sites H hW hK F S hk)
  let c := retainedArmCoordinates (S:=H) (W:=W) (r:=r) hW.le obs behind m k
  let emb := S.arms.visibleImage_embedded 1
  let enclosed := S.arms.visibleImage_enclosed 1
  let phys := FiniteEmbeddedWitness.toPhysical src (emb.mono sub) (isBounded_closedBall.subset inside)
  have h₁ := FiniteEmbeddedWitness.restriction_toSource src emb isBounded_closedBall enclosed sub σ
  have h₂ := FiniteEmbeddedWitness.toPhysical_toSource src (emb.mono sub) isBounded_closedBall inside σ
  have h₃ := g.consistent ((reflectedSystem H).regionSites_mono
    (isBounded_closedBall.subset inside) isBounded_closedBall inside)
  have h₄ := (congrArg phys.mapState h₁).trans (h₂.trans h₃)
  have h₅ := (congrArg (QChannel.reindex e).mapState h₄).trans
    (cast_global g (retainedCut_sites H hW hK F S hk))
  exact (congrArg (QChannel.reindex c).mapState h₅).trans
    (physicalElongated_marginal (S:=H) (r:=r) hW.le obs behind g m k).symm

/-- A single admissible state on the actual terminal immersed annuli has
the stationary joint annulus marginal and, after cap truncation, precisely
the required endpoint and preceding-link marginal. -/
theorem exists_terminal_chain_readout (g : GlobalState H.siteBasis) {micro : ℝ}
    (hmicro : 0<micro) (hsmall : micro≤(MainScales.constants (d+2)).microscopic*a)
    (hscale : a≤(MainScales.constants (d+2)).macroscopic*((4*W)*R))
    (hg : MicroExtendible H g micro a) :
    let σ : (reflectedSystem H).RegionState (closedBall 0 B) isBounded_closedBall := g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)
    ∃ ρ : QState (OriginalBasis (H:=reflectedSystem H) ((F.pairHost (width_pos hW) K r) 1)),
      ρ∈TameSelectedNearbyChannel.states (BallDataOn.ofFiniteState (H:=reflectedSystem H) (V:=closedBall 0 B) (R:=(4*W)*R) isBounded_closedBall σ)
        ∅ ha hw (MainScales.constants_reference_le_data ha hscale)
        ((materialHost (F.pairHost (width_pos hW) K r) 0 guard) 1).val ∧
      let τ := (fromOriginal (H:=reflectedSystem H) (8*a) (by positivity) hw ((F.pairHost (width_pos hW) K r) 1)).mapState ρ
      ((src).restriction (S.rings.large_visible 1)).mapState τ =
        (FiniteEmbeddedWitness.toSource src (S.rings.visibleImage_embedded 1) isBounded_closedBall
          (S.rings.visibleImage_enclosed 1)).mapState σ ∧
      (cutToChain H hW hK F S hk obs behind).mapState (((src).restriction (S.arms.large_visible 1)).mapState τ) =
        MarkovTensor.marginalAB (physicalElongated (H:=H) (W:=W) (r:=r) g hW.le obs behind m k) := by
  dsimp only
  have href : MicroExtendible (reflectedSystem H) g micro a := microExtendible_reframe H _ g hg
  have hdata := (href.finiteSource (isBounded_closedBall (x:=(0:Hairpin.Ambient d)) (r:= B))).ofFiniteState (R:=(4*W)*R)
  obtain ⟨ρ,hρ,hr,ha'⟩ := UniformReadouts.terminal_joint_references F (width_pos hW) K r ha (reflectedSystem H) B guard hscale S
    (g.state ((reflectedSystem H).regionSites (closedBall 0 B) isBounded_closedBall)) hmicro hsmall hdata
  refine ⟨ρ,hρ,hr,?_⟩
  exact (congrArg (cutToChain H hW hK F S hk obs behind).mapState ha').trans
    (cutToChain_reference H hW hK F S hk obs behind g)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.retainedCut_sites,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.exists_terminal_chain_readout] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
