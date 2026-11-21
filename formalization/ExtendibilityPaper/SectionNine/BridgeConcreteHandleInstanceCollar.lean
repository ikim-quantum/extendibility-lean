import ExtendibilityPaper.SectionNine.BridgeConcreteHandleInstanceSheets

/-! An actual `StandardHandlePresentation`.

Over a groove rounding the realized bridge is covered by its two full cap
pieces and by the part of the source outside both filled caps. The latter
is an open tube piece whose handle coordinate takes values in the open
unit cylinder, since the rounding lies in the cap-and-handle union. The
tube piece has a cusp along each rim and the source is smooth.

All fields of `CollarAttachment` are constructed for the glued physical
immersion: the annular pieces are compact, disjoint, embedded and mapped
into the shells, the handle coordinate is smooth, regular and injective
on the tube, it tends to the port value at the attaching faces, and near
the faces the immersion is the collar chart in that coordinate. Each
annular piece is mapped onto its whole shell.

For the concrete chord handle on the round ball with two holes this gives
an inhabitant of `StandardHandlePresentation` whose capped body is a disk,
so `StandardHandlePresentation.puncturedPresentation_of_disk` applies to an
actual input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}

section Realized
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {S : StandardAttachment F G c} {R : RimRounding S} {k : ImmersedRegion (m+1) M N}

/-- In round normal form the filled caps are the round caps. -/
theorem caps_subset_of_round (round : S.Round)
    (caps : {p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2≤1} ⊆ R.capped) (i : Bool) :
    S.placement i '' closedBall 0 1 ⊆ R.capped := by
  intro p hp
  have mem : p∈roundCaps m := ⟨i,(round.mem_ball_iff i p).mp hp⟩
  rw [roundCaps_eq] at mem
  exact caps mem

/-- A shell point in the annular chart lies in the body when the rounding
contains the filled caps. -/
theorem shell_mem_body_of_caps (caps : ∀ i, S.placement i '' closedBall 0 1 ⊆ R.capped) (i : Bool)
    {y : ℝ × Ambient m} (hy : y∈S.placement i '' closedBall 0 1 \ interior (S.hole i)) :
    y∈R.body := by
  refine ⟨caps i hy.1,?_⟩
  have other {j : Bool} (ne : i≠j) : y∉interior (S.hole j) := by
    intro h
    have inJ : y∈S.capOpen j := S.filled_cap_inside j
      (image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1)) (interior_subset h))
    have inI : y∈S.capOpen i := S.filled_cap_inside i hy.1
    cases i <;> cases j
    · exact ne rfl
    · exact disjoint_left.mp S.cap_disjoint inI inJ
    · exact disjoint_left.mp S.cap_disjoint inJ inI
    · exact ne rfl
  rintro (h|h)
  · cases i
    · exact hy.2 h
    · exact other (by decide) h
  · cases i
    · exact other (by decide) h
    · exact hy.2 h

/-- A source point outside both filled caps is a handle point of the open
cylinder, and its handle coordinate is that cylinder point. -/
theorem tube_point (Y : BodyPlacement R k) (round : S.Round) (inside : R.capped ⊆ handleBody m)
    {x : M} (hx : Y.position x∉S.placement false '' closedBall 0 1 ∪
      S.placement true '' closedBall 0 1) :
    ∃ q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1, physicalHandle q=Y.position x ∧
      S.tubeChart.symm (Y.position x)=q := by
  rcases round.handleBody_subset (inside (Y.position_mem x).1) with ⟨q,hq,eq⟩|cap
  · have notPort (i : Bool) : q.1≠portSign i := by
      intro h
      have ball := (round.handle_ball i hq).mpr h
      rw [eq] at ball
      cases i
      · exact hx (Or.inl ball)
      · exact hx (Or.inr ball)
    have lo : q.1≠ -1 := by have := notPort false; rwa [portSign_false] at this
    have hi : q.1≠1 := by have := notPort true; rwa [portSign_true] at this
    refine ⟨q,⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm lo),lt_of_le_of_ne hq.1.2 hi⟩,hq.2⟩,eq,?_⟩
    rw [←eq]
    exact round.handle_coordinate hq
  · exact (hx cap).elim

/-- A point in the closure of the tube piece lies over the closed
cylinder. -/
theorem closure_tube_point (Y : BodyPlacement R k) (round : S.Round)
    (inside : R.capped ⊆ handleBody m) {x : M}
    (hx : x∈closure (Y.position ⁻¹' (S.placement false '' closedBall 0 1 ∪
      S.placement true '' closedBall 0 1)ᶜ)) :
    ∃ q∈handleCylinder m, physicalHandle q=Y.position x := by
  have closedK : IsClosed (physicalHandle '' handleCylinder m) :=
    ((isCompact_Icc.prod (isCompact_closedBall (0:Ambient m) 1)).image
      smooth_physicalHandle.continuous).isClosed
  have sub : Y.position '' (Y.position ⁻¹' (S.placement false '' closedBall 0 1 ∪
      S.placement true '' closedBall 0 1)ᶜ) ⊆ physicalHandle '' handleCylinder m := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨q,hq,eq,_⟩ := tube_point Y round inside hy
    exact ⟨q,⟨Ioo_subset_Icc_self hq.1,hq.2⟩,eq⟩
  exact closure_minimal sub closedK
    (image_closure_subset_closure_image Y.continuous_position ⟨x,hx,rfl⟩)

variable [CompactSpace M]

/-- The handle attachment of the realized bridge over a rounding which
lies in the cap-and-handle union. The annular pieces are the full cap
pieces and the tube is the part of the source outside both filled caps. -/
def collarAttachment (Y : BodyPlacement R k) (round : S.Round) (T : PhysicalTube S)
    (inside : R.capped ⊆ handleBody m) : CollarAttachment F G c (Y.region round T) where
  ann := fun i => Y.position ⁻¹' (S.placement i '' closedBall 0 1 \ interior (S.hole i))
  compact_ann := fun i =>
    ((((isCompact_closedBall (0:Ambient (m+1)) 1).image (S.placement i).continuous).isClosed.sdiff
      isOpen_interior).preimage Y.continuous_position).isCompact
  ann_disjoint := disjoint_left.mpr fun x h₀ h₁ =>
    disjoint_left.mp S.cap_disjoint (S.filled_cap_inside false h₀.1) (S.filled_cap_inside true h₁.1)
  ann_injective := fun i x hx y hy eq => by
    have ax := (Y.annulus_region round T i (S.shell_piece i hx)).2
    have ay := (Y.annulus_region round T i (S.shell_piece i hy)).2
    apply Y.position_injective
    rw [←ax,←ay,eq]
  ann_shell := fun i x hx => Y.region_shell round T i hx
  tube := Y.position ⁻¹' (S.placement false '' closedBall 0 1 ∪ S.placement true '' closedBall 0 1)ᶜ
  open_tube :=
    ((((isCompact_closedBall (0:Ambient (m+1)) 1).image (S.placement false).continuous).isClosed.union
      ((isCompact_closedBall (0:Ambient (m+1)) 1).image
        (S.placement true).continuous).isClosed).isOpen_compl).preimage Y.continuous_position
  cover := fun x => by
    have body := Y.position_mem x
    by_cases c₀ : Y.position x∈S.placement false '' closedBall 0 1
    · exact Or.inl ⟨false,c₀,fun h => body.2 (Or.inl h)⟩
    by_cases c₁ : Y.position x∈S.placement true '' closedBall 0 1
    · exact Or.inl ⟨true,c₁,fun h => body.2 (Or.inr h)⟩
    exact Or.inr (fun h => h.elim c₀ c₁)
  coord := fun x => S.tubeChart.symm (Y.position x)
  smooth_coord := (Y.sheets round T).smooth_coord.mono fun x hx => by
    obtain ⟨q,hq,eq,_⟩ := tube_point Y round inside hx
    exact (show Y.position x∈S.tubeOpen from
      eq ▸ round.handle_inside ⟨q,⟨Ioo_subset_Icc_self hq.1,hq.2⟩,rfl⟩)
  regular_coord := fun x hx => (Y.sheets round T).regular_coord x (by
    obtain ⟨q,hq,eq,_⟩ := tube_point Y round inside hx
    exact (show Y.position x∈S.tubeOpen from
      eq ▸ round.handle_inside ⟨q,⟨Ioo_subset_Icc_self hq.1,hq.2⟩,rfl⟩))
  coord_injective := (Y.sheets round T).tube_injective.mono fun x hx => by
    obtain ⟨q,hq,eq,_⟩ := tube_point Y round inside hx
    exact (show Y.position x∈S.tubeOpen from
      eq ▸ round.handle_inside ⟨q,⟨Ioo_subset_Icc_self hq.1,hq.2⟩,rfl⟩)
  cylinder := fun x hx => by
    obtain ⟨q,hq,_,cq⟩ := tube_point Y round inside hx
    change S.tubeChart.symm (Y.position x)∈_
    rw [cq]
    exact hq
  ends := fun i x hx => by
    obtain ⟨q,hq,eq⟩ := closure_tube_point Y round inside hx.2
    have port : q.1=portSign i := (round.handle_ball i hq).mp (eq ▸ hx.1.1)
    have tgt : Y.position x∈S.tubeChart.target :=
      S.tube_target (eq ▸ round.handle_inside ⟨q,hq,rfl⟩)
    have cont : ContinuousAt (fun y => S.tubeChart.symm (Y.position y)) x :=
      ContinuousAt.comp (g:=S.tubeChart.symm) (S.tubeChart.continuousAt_symm tgt)
        Y.continuous_position.continuousAt
    have value : S.tubeChart.symm (Y.position x)=q := by
      rw [←eq]
      exact round.handle_coordinate hq
    have first : Tendsto (fun y => (S.tubeChart.symm (Y.position y)).1) (𝓝 x) (𝓝 (portSign i)) := by
      have h := (continuous_fst.continuousAt.comp cont).tendsto
      change Tendsto _ _ (𝓝 (S.tubeChart.symm (Y.position x)).1) at h
      rwa [value,port] at h
    exact first.mono_left nhdsWithin_le_nhds
  attach := fun i x hx => by
    obtain ⟨ε,pos,_,seam⟩ := S.exists_seam_depth
    obtain ⟨q₀,hq₀,eq₀⟩ := closure_tube_point Y round inside hx.2
    have port : q₀.1=portSign i := (round.handle_ball i hq₀).mp (eq₀ ▸ hx.1.1)
    have tgt : Y.position x∈S.tubeChart.target :=
      S.tube_target (eq₀ ▸ round.handle_inside ⟨q₀,hq₀,rfl⟩)
    have cont : ContinuousAt (fun y => S.tubeChart.symm (Y.position y)) x :=
      ContinuousAt.comp (g:=S.tubeChart.symm) (S.tubeChart.continuousAt_symm tgt)
        Y.continuous_position.continuousAt
    have value : S.tubeChart.symm (Y.position x)=q₀ := by
      rw [←eq₀]
      exact round.handle_coordinate hq₀
    have one : Tendsto (fun y => portSign i*(S.tubeChart.symm (Y.position y)).1) (𝓝 x) (𝓝 1) := by
      have h := (continuous_fst.continuousAt.comp cont).tendsto
      change Tendsto _ _ (𝓝 (S.tubeChart.symm (Y.position x)).1) at h
      rw [value,port] at h
      have prod := (tendsto_const_nhds (x:=portSign i)).mul h
      rwa [portSign_mul_self] at prod
    have near := one.eventually (Ioo_mem_nhds (by linarith : 1-ε<1) (by linarith : (1:ℝ)<1+ε))
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [near] with y hy inT
    obtain ⟨q,hq,eq,cq⟩ := tube_point Y round inside inT
    change (Y.region round T).map y=c i (portSign i*(S.tubeChart.symm (Y.position y)).1-1,
      (S.tubeChart.symm (Y.position y)).2)
    rw [cq] at hy ⊢
    have hp : (portSign i*q.1-1,q.2)∈S.seam i :=
      seam i ⟨⟨by change -ε<portSign i*q.1-1; linarith [hy.1],
        by change portSign i*q.1-1<ε; linarith [hy.2]⟩,hq.2⟩
    rw [T.collar i _ hp hq.2,Y.region_handle round T ⟨Ioo_subset_Icc_self hq.1,hq.2⟩ eq.symm]
    change T.map q=T.map (portSign i*(1+(portSign i*q.1-1)),q.2)
    rw [show portSign i*(1+(portSign i*q.1-1))=portSign i*portSign i*q.1 by ring,
      portSign_mul_self,one_mul]

/-- Each annular piece is mapped onto its whole shell when the rounding
contains the filled caps. -/
theorem collarAttachment_full (Y : BodyPlacement R k) (round : S.Round) (T : PhysicalTube S)
    (inside : R.capped ⊆ handleBody m) (caps : ∀ i, S.placement i '' closedBall 0 1 ⊆ R.capped)
    (i : Bool) : (F i).image \ interior (G i).image ⊆
      (Y.region round T).map '' (collarAttachment Y round T inside).ann i := by
  intro z hz
  have shell : S.annulus i z∈S.placement i '' closedBall 0 1 \ interior (S.hole i) := by
    have h := mem_image_of_mem (S.annulus i) hz
    rwa [S.shell_image] at h
  obtain ⟨x,_,eq,pos⟩ := Y.shell_attained round T i hz (shell_mem_body_of_caps caps i shell)
  exact ⟨x,(show Y.position x∈_ from pos ▸ shell),eq⟩

/-- The capped body of the constructed attachment is the capped body of
the rounding. -/
theorem collarAttachment_cappedBody (Y : BodyPlacement R k) (round : S.Round) (T : PhysicalTube S)
    (inside : R.capped ⊆ handleBody m) (caps : ∀ i, S.placement i '' closedBall 0 1 ⊆ R.capped) :
    (collarAttachment Y round T inside).cappedBody=R.capped := by
  apply Subset.antisymm
  · rintro p (⟨i,hi⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact caps i ((round.mem_ball_iff i p).mpr hi)
    · obtain ⟨q,_,eq,cq⟩ := tube_point Y round inside hx
      change physicalHandle (S.tubeChart.symm (Y.position x))∈R.capped
      rw [cq,eq]
      exact (Y.position_mem x).1
  · intro p hp
    by_cases cap : p∈S.placement false '' closedBall 0 1 ∪ S.placement true '' closedBall 0 1
    · rcases cap with h|h
      · exact Or.inl ⟨false,(round.mem_ball_iff false p).mp h⟩
      · exact Or.inl ⟨true,(round.mem_ball_iff true p).mp h⟩
    · have notHole (i : Bool) : p∉interior (S.hole i) := by
        intro h
        have inCap : p∈S.placement i '' closedBall 0 1 :=
          image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1)) (interior_subset h)
        cases i
        · exact cap (Or.inl inCap)
        · exact cap (Or.inr inCap)
      obtain ⟨x,eq⟩ := Y.position_surjOn
        (show p∈R.body from ⟨hp,fun h => h.elim (notHole false) (notHole true)⟩)
      have inT : Y.position x∉S.placement false '' closedBall 0 1 ∪
          S.placement true '' closedBall 0 1 := eq ▸ cap
      obtain ⟨q,_,pq,cq⟩ := tube_point Y round inside inT
      exact Or.inr ⟨q,⟨x,inT,cq⟩,pq.trans eq⟩

end Realized

/-- An actual standard handle presentation. On the round ball with two
round holes there is a smooth immersion with a handle attachment whose
annular pieces are mapped onto the whole shells and whose tube has its
handle coordinate in the open unit cylinder. Its capped body lies in the
cap-and-handle union and is the image of the unit ball under an ambient
diffeomorphism. The unmarked presentation follows from
`StandardHandlePresentation.puncturedPresentation_of_disk`. -/
theorem exists_concrete_standard_handle (m : ℕ) [NeZero m] :
    ∃ (M N : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace (m+1)) M)
      (_ : TopologicalSpace N) (_ : ChartedSpace (Ambient ((m+1)-1)) N)
      (_ : CompactSpace M) (_ : T2Space M)
      (f : ImmersedRegion (m+1) M N) (A : StandardHandlePresentation f),
      A.cappedBody ⊆ handleBody m ∧
      (∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody) ∧
      Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨S,round,⟨T⟩⟩ := exists_attachment (m:=m)
  obtain ⟨R,capsRound,inside⟩ := exists_groove_rounding round
  have caps := caps_subset_of_round round capsRound
  let u : Ambient (m+1) := RoundBall.e0 (m+1)
  have unit : ‖u‖=1 := RoundBall.norm_e0 (m+1)
  have hu : ‖u‖≤1 := unit.le
  have hv : ‖-u‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist u (-u) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ u,norm_smul,unit]
    norm_num
  have small : (1/4:ℝ)<1/2 := by norm_num
  have hr : (0:ℝ)<1/4 := by norm_num
  have hg := HairpinJoin.holeFunction_smooth u (-u) (1/4)
  have hL : (0:ℝ)<3 := by norm_num
  have hhole := HairpinJoin.holeFunction_hole hu hv sep small hr
  have hreg := HairpinJoin.holeFunction_regular (u:=u) (v:=-u) sep small hr
  letI := SmoothHoledBall.sourceChartedSpace hg hL hhole hreg
  letI := SmoothHoledBall.boundaryChartedSpace hg hL hhole hreg
  haveI : IsManifold (𝓡∂ (m+1)) ∞ (SmoothHoledBall.Source (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := SmoothHoledBall.source_isManifold hg hL hhole hreg
  haveI : IsManifold (𝓡 ((m+1)-1)) ∞ (SmoothHoledBall.Boundary (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := SmoothHoledBall.boundary_isManifold hg hL hhole hreg
  haveI : CompactSpace (SmoothHoledBall.Source (HairpinJoin.holeFunction u (-u) (1/4)) 0
      (0:Ambient (m+1)) 3) := isCompact_iff_compactSpace.mp
      (SmoothHoledBall.isCompact_source hg hL hhole)
  have spec := HairpinJoin.roundChart_spec hu hv sep small hr
  obtain ⟨Y,_⟩ := exists_round_placement R (SmoothHoledBall.immersedRegion hg hL hhole hreg)
    spec.1 u (-u) hu hv sep hr small spec.2
  let A : StandardHandlePresentation (Y.region round T) :=
    { outer := outer
      inner := inner
      nested := nested
      collar := collarChart
      cover := fun i => by
        change _ ⊆ ((portAffine i).trans tubeMap).toHomeomorph.toOpenPartialHomeomorph.source
        rw [Homeomorph.toOpenPartialHomeomorph_source]
        exact subset_univ _
      smooth := fun i => ((portAffine i).trans tubeMap).contDiff.contDiffOn
      smooth_symm := fun i => ((portAffine i).trans tubeMap).symm.contDiff.contDiffOn
      face := face
      side := side
      attachment := collarAttachment Y round T inside
      full := collarAttachment_full Y round T inside caps }
  have body : A.cappedBody=R.capped := collarAttachment_cappedBody Y round T inside caps
  have disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody :=
    ⟨R.disk,body.symm⟩
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Y.region round T,A,body ▸ inside,disk,A.puncturedPresentation_of_disk disk⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.collarAttachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.collarAttachment_full,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.collarAttachment_cappedBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_concrete_standard_handle] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.ConcreteHandle.exists_concrete_standard_handle
