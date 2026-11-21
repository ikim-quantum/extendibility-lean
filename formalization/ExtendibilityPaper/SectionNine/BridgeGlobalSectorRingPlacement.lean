import ExtendibilityPaper.SectionNine.HairpinFixedBridgeStandard
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorSeedHairpin
import ExtendibilityPaper.SectionNine.BridgeGlobalSectorRingSection
import ExtendibilityPaper.Geometry.SelectedWitnessImageBounds

/-! The fixed bridge material in the fixed joined source `fixedSource F`.
A realization of the material at the parameters of `fixedSource F` sends
both broad annuli onto the marked annuli `joinedRings F`, point by point
onto `fixedRingPoint`. A smooth bridge whose material is the window of the
fixed shape, with a physically embedded witness collar and its labeled
half-collars in the annuli, is then placed in the joined source: the
window buffer supplies the lift of its exterior witness collar. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder
open ExtendibilityPaper.Geometry Geometry.MicroRecipe Hairpin HairpinJoin SectionEight MovingAnnuli
open TameParameterSpace WorkingCollar ImmersedConstraints GeometricCollar GlobalSeed
universe u
variable {d n : ℕ} {M : PhysicalModel.{u} d} {H : AmbientSpinSystem.{0,u} (Hairpin.Ambient d)}
variable (F : ChainFinger d M.R M.ε M.positive M.bound n) (S : BridgeShape d)
private theorem mulpos {w : ℝ} (h : 0<w) : 0<4*w := by positivity
private theorem lenpos (j : ℕ) {w : ℝ} (h : 0<w) : 0≤((j:ℝ)+2)*w := by positivity

/-- A realization of the fixed bridge material at exactly the parameters
of `fixedSource F`: width `4*M.W`, bound `M.K`, arm length `(n+2)*M.W`,
radius `M.rad`, shortening `advance d`, in the reflected system. -/
abbrev FixedRealization := BridgeRealization S (mulpos M.positive) M.bound (lenpos n M.positive) F
  (reflectedSystem H) M.templateBound M.separated M.epsilon_pos.le (advance_bounds d).1.le

variable {F S} (B : FixedRealization (H:=H) F S)

/-- Each point of either broad annulus is realized at its own point of the
marked annuli of the fixed parent. -/
theorem fixedRealization_ring (i : Bool) (y : RoundAnnulus.Source (d+2)) :
    B.map (S.ringPoint (i,y))=(fixedLeft (H:=H) F).map (fixedRingPoint (H:=H) F (MaterialSum.tag i y)) := by
  obtain ⟨q,hq,hv⟩ := B.ring i y
  rw [hq]
  change Glued.left _ _ q=Glued.left _ _ (fixedRingPoint (H:=H) F (MaterialSum.tag i y))
  congr 1
  exact Subtype.ext (Subtype.ext hv)

/-- Both broad annuli of the material are exactly the marked annuli. -/
theorem joinedRings_eq_realized : joinedRings (H:=H) F=B.map '' range S.ringPoint := by
  ext x
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    obtain ⟨i,y,rfl⟩ := MaterialSum.tag_surj u
    exact ⟨_,⟨(i,y),rfl⟩,fixedRealization_ring B i y⟩
  · rintro ⟨_,⟨⟨i,y⟩,rfl⟩,rfl⟩
    exact ⟨_,mem_range_self _,(fixedRealization_ring B i y).symm⟩

theorem fixedRealization_ring_mem {m : S.Material} (hm : m∈range S.ringPoint) :
    B.map m∈joinedRings (H:=H) F := by
  rw [joinedRings_eq_realized B]
  exact mem_image_of_mem _ hm

variable {X N : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (d+2)) X]
  [TopologicalSpace N] [ChartedSpace (Geometry.Ambient ((d+2)-1)) N]
  {b : SmoothBoundary (d+2) X N} {R : ℝ}

/-- Along the completion the physical distance to the base point is the
outward depth. -/
theorem completedMap_dist_base (p : Point b R) (a : ℝ) (z : Completion b a) :
    dist (p.completedMap a z) (p.f.map z.val.1)= -z.val.2 := by
  obtain ⟨u,rfl⟩ := cover_surjective b a z
  cases u with
  | inl x =>
    change dist (p.completedMap a (original b a x)) (p.f.map x)= -(0:ℝ)
    rw [p.completedMap_original,dist_self,neg_zero]
  | inr y => exact p.completedMap_outer_dist a y

/-- The geometric relation of a smooth bridge to the fixed shape at scale
`s`. Its material is the window of the shape, in the positions dilated by
`s`; its witness collar of exterior depth two is physically embedded; and
each labeled half-collar lies in the broad annuli. No map of the exterior
collar into the material or into the joined source is part of the data. -/
structure WindowPlacement (S : BridgeShape d) (p : Point b R) (a s : ℝ) (ends : Bool → Set N) where
  place : X → S.Material
  continuous : Continuous place
  window : ∀ x, place x∈S.window
  physical : ∀ x, p.f.map x=s • S.shapeMap (place x)
  embedded : InjOn (p.completedMap a) (witnessRegion b a (2*1))
  register : ∀ i, ∀ x∈halfCollar p (ends i), place x∈range S.ringPoint

variable [IsManifold (𝓡∂ (d+2)) ∞ X] [IsManifold (𝓡 ((d+2)-1)) ∞ N] [CompactSpace X] [T2Space X]
  {p : Point b R} {a : ℝ} {ends : Bool → Set N}

include B in
omit [IsManifold (𝓡 ((d+2)-1)) ∞ N] in
open Classical in
/-- The placement of the bridge in the fixed joined source. The window
buffer of width `η` at scale `4*M.W` contains the exterior witness collar
of depth two, and its sections through the bridge points assemble to one
continuous lift of the whole witness collar. -/
theorem window_seedGeometry {η : ℝ} (hη : 0<η)
    (hbuf : ∀ m∈S.window, ∃ σ : C(closedBall (S.shapeMap m) η,S.Material),
      (∀ y, S.shapeMap (σ y)=y.val) ∧ σ ⟨S.shapeMap m,mem_closedBall_self hη.le⟩=m)
    (scale : 2*1≤(4*M.W)*η) (P : WindowPlacement S p a (4*M.W) ends) :
    Nonempty (SeedGeometry p a 1 ends (fixedSource (H:=H) F) (joinedRings (H:=H) F)) := by
  have t2 : T2Space (fixedWindow (H:=H) F) := terminalJoined_t2 (mulpos M.positive) M.bound (lenpos n M.positive) F
    (reflectedSystem H) M.templateBound M.separated M.epsilon_pos.le (advance_bounds d).1.le
  let W := witnessRegion b a (2*1)
  let c : W → Hairpin.Ambient d := fun z => p.completedMap a z.val
  let β : W → fixedWindow (H:=H) F := fun z => B.map (P.place z.val.val.1)
  let m : W → Hairpin.Ambient d := fun z => (4*M.W) • S.shapeMap (P.place z.val.val.1)
  have hc : Continuous c := (p.continuous_completedMap a).comp continuous_subtype_val
  have hβ : Continuous β := B.continuous.comp (P.continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hm (z : W) : (fixedSource (H:=H) F).map (β z)=m z := B.physical _
  have near (z : W) : dist (c z) (m z)<2*1 := by
    change dist (p.completedMap a z.val) ((4*M.W) • S.shapeMap (P.place z.val.val.1))<2*1
    rw [←P.physical,completedMap_dist_base]
    have h : -(2*1)<z.val.val.2 := z.property
    linarith
  have fam (z : W) : ∃ τ : C(closedBall (m z) (2*1),fixedWindow (H:=H) F),
      (∀ y, (fixedSource (H:=H) F).map (τ y)=y.val) ∧
      ∀ h : m z∈closedBall (m z) (2*1), τ ⟨m z,h⟩=β z := by
    obtain ⟨σ,hσ,hσb⟩ := hbuf _ (P.window z.val.val.1)
    obtain ⟨τ,sec,-,base⟩ := B.exists_ball_section hη σ hσ hσb scale
    exact ⟨τ,sec,fun _ => base (by norm_num)⟩
  choose τ sec base using fam
  have cont := continuous_assembled_section (fixedSource (H:=H) F).map (fixedSource (H:=H) F).continuous_map
    (fixedSource (H:=H) F).locally_injective c hc β hβ m hm near τ sec base
  let f : Completion b a → fixedWindow (H:=H) F := fun z =>
    if h : z∈W then τ ⟨z,h⟩ ⟨c ⟨z,h⟩,mem_closedBall.mpr (near ⟨z,h⟩).le⟩ else B.map (P.place z.val.1)
  have onW (z : W) : f z.val=τ z ⟨c z,mem_closedBall.mpr (near z).le⟩ := by
    have h : z.val∈W := z.property
    simp only [f,h,↓reduceDIte]
  refine ⟨SeedGeometry.ofEmbedded f ?_ P.embedded ?_ ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : W.domRestrict f=fun z : W => τ z ⟨c z,mem_closedBall.mpr (near z).le⟩ := funext onW
    rw [eq]
    exact cont
  · intro z hz
    rw [onW ⟨z,hz⟩]
    exact sec _ _
  · rintro i _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have hz : original b a x∈W :=
      visibleRegion_subset_witnessRegion b a (by norm_num : (0:ℝ)<2*1) (mem_range_self x)
    rw [onW ⟨_,hz⟩]
    have center : c ⟨original b a x,hz⟩=m ⟨original b a x,hz⟩ :=
      (p.completedMap_original a x).trans (P.physical x)
    have eq : τ ⟨original b a x,hz⟩ ⟨c ⟨original b a x,hz⟩,mem_closedBall.mpr (near ⟨_,hz⟩).le⟩=
        B.map (P.place x) :=
      (congrArg (τ ⟨original b a x,hz⟩) (Subtype.ext center)).trans (base ⟨_,hz⟩ (mem_closedBall_self (by norm_num)))
    rw [eq]
    exact fixedRealization_ring_mem B (P.register i x hx)

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for decl in #[`ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.fixedRealization_ring,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.joinedRings_eq_realized,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.fixedRealization_ring_mem,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.completedMap_dist_base,
      `ExtendibilityPaper.SectionNine.HairpinSeedGeometry.Shoulder.window_seedGeometry] do
    unless env.contains decl do throwError "Missing declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
