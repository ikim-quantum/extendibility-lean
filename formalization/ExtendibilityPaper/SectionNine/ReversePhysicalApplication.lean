import ExtendibilityPaper.SectionNine.ReversePhysicalPair
import ExtendibilityPaper.SectionNine.ReversePhysicalSelected

/-! The common enclosure and its two embedded selected witnesses at the
manuscript scales. Both correlated comparisons live on the same physical
purification ball and use the same finite local-data guard. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry TameParameterSpace TameRelative SmoothHoledBall WorkingCollar
variable {d : ℕ} [NeZero d]
private abbrev Ann (d : ℕ) [NeZero d] :=
  ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)

/-- The original outer collar condition restricted to the moving face. -/
def MovingOuterCollar (A : Ann d) (R w : ℝ) : Prop :=
  ∃ ν : A.UnitNormal, Nonempty (A.InnerNormalCollar ν R) ∧
    InjOn (NormalTube.normalMap A.boundaryMap ν.map) (RoundAnnulus.fixedOuter d ×ˢ Ico 0 w)

/-- The literal embedded outer completion in the hypothesis implies
the moving-face outer collar condition, up to its strict depth cutoff. -/
theorem movingOuterCollar_of_embedded_completion (A : Ann d) {R w : ℝ}
    (ν : A.UnitNormal) (u : A.InnerNormalCollar ν R)
    (he : InjOn (extendedMap A ν w) (selectedWitnessRegion A.boundary w (RoundAnnulus.fixedOuter d)ᶜ w)) :
    MovingOuterCollar A R w := by
  refine ⟨ν,⟨u⟩,?_⟩
  rintro ⟨n,s⟩ ⟨hn,hs⟩ ⟨m,t⟩ ⟨hm,ht⟩ hst
  let p : RoundAnnulus.Boundary d × Icc (-w) 0 := (n,⟨-s,by constructor <;> linarith [hs.1,hs.2]⟩)
  let q : RoundAnnulus.Boundary d × Icc (-w) 0 := (m,⟨-t,by constructor <;> linarith [ht.1,ht.2]⟩)
  have h (v : RoundAnnulus.Boundary d × Icc (-w) 0)
      (hface : v.1∈RoundAnnulus.fixedOuter d) (hd : -w<v.2.val) :
      outer A.boundary w v ∈ selectedWitnessRegion A.boundary w (RoundAnnulus.fixedOuter d)ᶜ w :=
    Or.inr ⟨v,⟨by simpa only [notMem_compl_iff] using hface,hd⟩,rfl⟩
  have eq := outer_injective A.boundary w (he (h p hn (neg_lt_neg hs.2)) (h q hm (neg_lt_neg ht.2)) (by
    rw [extendedMap_outer,extendedMap_outer]
    simpa [p,q,NormalTube.normalMap] using hst))
  exact Prod.ext (congrArg (fun z : RoundAnnulus.Boundary d × Icc (-w) 0 => z.1) eq) (neg_injective (congrArg
    (fun z : RoundAnnulus.Boundary d × Icc (-w) 0 => z.2.val) eq))

private theorem scalar_strip {body : Set (Ambient d)} (A : Ann d)
    (S : ReadoutHole body (range A.map)) (hb : A.boundary=RoundAnnulus.boundary d)
    (hface : range S.disk.boundaryMap=range (fun n => A.map (n,0)))
    {R w : ℝ} (hR : 0<R) (ho : MovingOuterCollar A R w) :
    InjOn (NormalTube.normalMap (fun z : {z : Ambient d | S.defining z=1} => z.val)
      (fun z => SmoothLevel.normal S.defining z.val)) (univ ×ˢ Ioc (-w) 0) := by
  obtain ⟨ν,⟨u⟩,htube⟩ := ho
  apply missing_strip_of_outer_collar A hR u _ (RoundAnnulus.fixedOuter_clopen d).isOpen
    S.smooth S.regular _ _ htube
  · have hlevel : range S.disk.boundaryMap={z | S.defining z=1} := by
      rw [S.disk.boundaryMap_range_eq_frontier,S.disk.isClosed_image.frontier_eq,←S.open_eq,←S.closed_eq]
      ext z
      change (S.defining z≤1 ∧ ¬S.defining z<1) ↔ S.defining z=1
      exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),fun h => ⟨h.le,not_lt_of_ge h.ge⟩⟩
    rw [←hlevel,hface,RoundAnnulus.fixedOuter,←range_comp]
    apply congrArg range
    funext n
    change A.map (A.boundary.inclusion (.inl n))=_
    rw [hb]
    rfl
  · intro x
    have h : A.map x∈range A.map := mem_range_self x
    rw [S.region_eq,←S.open_eq] at h
    exact le_of_not_gt h.2

/-- The embedded selected completion, the actual physical terminal path,
and the required finite data guard for one side. -/
def PhysicalReadout {body region : Set (Ambient d)} (S : ReadoutHole body region)
    (c : Ambient d) (L Q : ℝ) (hQ : 0<Q) (r guard : ℝ) : Prop :=
  ∃ (hL : 0<L) (hscale : 4*Q≤L) (hhole : {z | S.defining z≤1}⊆ball c L),
    let reg := fun z : {z : Ambient d | S.defining z=1} => S.regular z.val z.property
    letI := sourceChartedSpace S.smooth hL hhole reg
    letI := boundaryChartedSpace S.smooth hL hhole reg
    letI := source_isManifold S.smooth hL hhole reg
    letI := boundary_isManifold S.smooth hL hhole reg
    let F := immersedRegion S.smooth hL hhole reg
    let K := outerBoundary S.defining 1 c L
    ∃ (ref : Reference F.boundary Q K) (W : RoundTerminalPath ref c L hQ hscale),
      (∀x,ref.base.f.map x=x.val) ∧ W.guard.radius≤guard ∧
      InjOn (ref.base.completedMap (8*r)) (selectedWitnessRegion F.boundary (8*r) K (2*r)) ∧
      ref.base.completedMap (8*r) '' selectedWitnessRegion F.boundary (8*r) K (2*r)⊆closedBall c L

private theorem physicalReadout_of_guarded {body region : Set (Ambient d)} (S : ReadoutHole body region)
    (c : Ambient d) {L Q r guard : ℝ} (hQ : 0<Q)
    (h : GuardedReadout S c L Q hQ guard)
    (hi : InjOn (NormalTube.normalMap (fun z : {z : Ambient d | S.defining z=1} => z.val)
      (fun z => SmoothLevel.normal S.defining z.val)) (univ ×ˢ Ioc (-(2*r)) 0)) :
    PhysicalReadout S c L Q hQ r guard := by
  obtain ⟨hL,hscale,hhole,ref,href,W,hguard⟩ := h
  let reg := fun z : {z : Ambient d | S.defining z=1} => S.regular z.val z.property
  let := sourceChartedSpace S.smooth hL hhole reg
  let := boundaryChartedSpace S.smooth hL hhole reg
  let := source_isManifold S.smooth hL hhole reg
  let := boundary_isManifold S.smooth hL hhole reg
  exact ⟨hL,hscale,hhole,ref,W,href,hguard,
    selected_completion_of_missing_strip S.smooth hL hhole S.regular hi (8*r) ref.base href⟩

/-- Both fixed-boundary paths and the embeddings needed for the finite
purification comparison, from the original annuli and their outer collars. -/
theorem exists_common_physical_readouts (F : SmoothDiskEmbedding d) (A B C : Ann d)
    (ha : Function.Injective A.map) (hin : range F.boundaryMap=range (fun n => A.map (n,0)))
    (hadj : Disjoint (interior F.image) (range A.map))
    (hb : B.boundary=RoundAnnulus.boundary d) (hc : C.boundary=RoundAnnulus.boundary d)
    (hib : Function.Injective B.map) (hic : Function.Injective C.map)
    {R r : ℝ} (htb : B.IsTame R) (htc : C.IsTame R)
    (hB : range B.map⊆F.image ∪ range A.map) (hC : range C.map⊆F.image ∪ range A.map)
    (hob : range (fun n => A.map (n,1))=range (fun n => B.map (n,1)))
    (hoc : range (fun n => A.map (n,1))=range (fun n => C.map (n,1)))
    (heB : MovingOuterCollar B R (2*r)) (heC : MovingOuterCollar C R (2*r)) :
    let body := F.image ∪ range A.map
    ∃ (U : ReadoutHole body (range B.map)) (V : ReadoutHole body (range C.map)) (hQ : 0<R/8),
      ∀c : Ambient d, ∃L₀ : ℝ, 0<L₀ ∧ ∀L, L₀≤L →
        ∃ E : FilledDiskExterior.ExteriorAnnulus body (interior body) c L (R/8),
          range (E.map ∘ RoundAnnulus.innerInclusion d)=range (fun n => A.map (n,1)) ∧
          ∃guard : ℝ, PhysicalReadout U c L (R/8) hQ r guard ∧ PhysicalReadout V c L (R/8) hQ r guard := by
  obtain ⟨U,V,hQ,hfaceU,hfaceV,hlarge⟩ := exists_common_guarded_readouts_with_faces F A B C ha hin hadj
    hb hc hib hic htb htc hB hC hob hoc
  refine ⟨U,V,hQ,fun c => ?_⟩
  obtain ⟨L₀,hL₀,hall⟩ := hlarge c
  refine ⟨L₀,hL₀,fun L hL => ?_⟩
  obtain ⟨E,hE,k,hu,hv⟩ := hall L hL
  exact ⟨E,hE,k,physicalReadout_of_guarded U c hQ hu (scalar_strip B U hb hfaceU htb.1 heB),
    physicalReadout_of_guarded V c hQ hv (scalar_strip C V hc hfaceV htc.1 heC)⟩


theorem PhysicalReadout.enlarge_guard {body region : Set (Ambient d)} {S : ReadoutHole body region}
    {c : Ambient d} {L Q r gu gv : ℝ} {hQ : 0<Q} (h : PhysicalReadout S c L Q hQ r gu) (hgg : gu≤gv) :
    PhysicalReadout S c L Q hQ r gv := by
  obtain ⟨hL,hscale,hhole,ref,W,href,hguard,hw⟩ := h
  exact ⟨hL,hscale,hhole,ref,W,href,hguard.trans hgg,hw⟩

/-- One bounded data ball covers both actual quantum paths and the full
round purification window, including its prescribed outer collar. -/
theorem exists_common_purification_guard {body region₁ region₂ : Set (Ambient d)}
    {S₁ : ReadoutHole body region₁} {S₂ : ReadoutHole body region₂}
    {c : Ambient d} {L Q r guard : ℝ} {hQ : 0<Q}
    (h₁ : PhysicalReadout S₁ c L Q hQ r guard) (h₂ : PhysicalReadout S₂ c L Q hQ r guard) :
    ∃ b : ℝ, closedBall c (L+2*r)⊆closedBall 0 b ∧
      PhysicalReadout S₁ c L Q hQ r b ∧ PhysicalReadout S₂ c L Q hQ r b := by
  refine ⟨max guard (L+2*r+dist c 0),?_,h₁.enlarge_guard (le_max_left ..),h₂.enlarge_guard (le_max_left ..)⟩
  intro z hz
  exact ((dist_triangle z c 0).trans (add_le_add (show dist z c≤L+2*r from hz) le_rfl)).trans (le_max_right ..)

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.ReversePhysical.exists_common_physical_readouts do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
