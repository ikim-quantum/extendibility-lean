import ExtendibilityPaper.SectionNine.BridgeCapOriginalAttachmentCollar

/-! The physical rim zone of a standard attachment in round normal form.

Around each unrounded attaching face there is an open set of the physical
space on which the annular chart is defined, with values in the cap chart
and in the handle chart, and away from all handle points at a prescribed
positive depth. The closed attaching face, in particular the rim, lies in
this zone. By compactness the zone contains a neighborhood of the face of
positive physical thickness. The zone extends to both sides of the inner
sphere of the annulus, so added material in the hole is allowed.

The same compactness gives a positive depth of the seam collar along the
whole closed face, and on that collar the annular chart is the physical
handle in the cylinder coordinate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

theorem portSign_false : portSign false = -1 := by norm_num [portSign]
theorem portSign_true : portSign true = 1 := by norm_num [portSign]
theorem portSign_mul_self (i : Bool) : portSign i*portSign i=1 := by
  cases i <;> norm_num [portSign]

theorem portSign_mul_lt {u : ℝ} (i : Bool) (hu : u∈Ioo (-1:ℝ) 1) : portSign i*u<1 := by
  cases i
  · rw [portSign_false]; linarith [hu.1]
  · rw [portSign_true]; linarith [hu.2]

theorem port_mem_cylinder (i : Bool) {x : Ambient m} (hx : x∈closedBall (0:Ambient m) 1) :
    (portSign i,x)∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 := by
  refine ⟨?_,hx⟩
  cases i
  · rw [portSign_false]; exact ⟨le_rfl,by norm_num⟩
  · rw [portSign_true]; exact ⟨by norm_num,le_rfl⟩

/-- Handle points at depth at least `ε` from the port `i`. -/
def deepHandle (m : ℕ) (ε : ℝ) (i : Bool) : Set (ℝ × Ambient m) :=
  physicalHandle '' {q | q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 ∧ portSign i*q.1≤1-ε}

theorem isClosed_deepHandle (ε : ℝ) (i : Bool) : IsClosed (deepHandle m ε i) := by
  have closed : IsClosed {q : ℝ × Ambient m | portSign i*q.1≤1-ε} :=
    isClosed_le (continuous_const.mul continuous_fst) continuous_const
  exact (((isCompact_Icc.prod (isCompact_closedBall (0:Ambient m) 1)).inter_right closed).image
    smooth_physicalHandle.continuous).isClosed

/-- A filled cap meets the handle cylinder exactly in its port face. -/
theorem StandardAttachment.Round.handle_ball {S : StandardAttachment F G c} (round : S.Round)
    (i : Bool) {q : ℝ × Ambient m} (hq : q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) :
    physicalHandle q∈S.placement i '' closedBall 0 1 ↔ q.1=portSign i := by
  have meet := physicalHandle_meets_caps (u:=q.1) (x:=q.2) (abs_le.mpr hq.1)
    (mem_closedBall_zero_iff.mp hq.2)
  have ball : physicalHandle q∈S.placement i '' closedBall 0 1 ↔
      ((physicalHandle q).1-3*portSign i)^2+‖(physicalHandle q).2‖^2≤1 := by
    constructor
    · rintro ⟨z,hz,pz⟩
      rw [←pz]
      exact (round.round_cap i z).mpr hz
    · intro h
      refine ⟨(S.placement i).symm (physicalHandle q),(round.round_cap i _).mp ?_,
        (S.placement i).apply_symm_apply _⟩
      rw [(S.placement i).apply_symm_apply]
      exact h
  rw [ball]
  cases i
  · have h := meet.2
    change ((physicalHandle q).1+3)^2+‖(physicalHandle q).2‖^2≤1 ↔ q.1= -1 at h
    rw [portSign_false,show (physicalHandle q).1-3*(-1)=(physicalHandle q).1+3 by ring]
    exact h
  · have h := meet.1
    change ((physicalHandle q).1-3)^2+‖(physicalHandle q).2‖^2≤1 ↔ q.1=1 at h
    rw [portSign_true,mul_one]
    exact h

/-- The physical rim zone at depth `ε`. -/
def StandardAttachment.rimZone (S : StandardAttachment F G c) (ε : ℝ) (i : Bool) :
    Set (Ambient (m+1)) :=
  (S.annulus i).source ∩ S.annulus i ⁻¹' (S.capOpen i ∩ S.tubeOpen ∩ (deepHandle m ε i)ᶜ)

theorem StandardAttachment.isOpen_rimZone (S : StandardAttachment F G c) (ε : ℝ) (i : Bool) :
    IsOpen (S.rimZone ε i) :=
  (S.annulus i).isOpen_inter_preimage
    (((S.open_cap i).inter S.open_tube).inter (isClosed_deepHandle ε i).isOpen_compl)

theorem StandardAttachment.rimZone_mono (S : StandardAttachment F G c) {ε η : ℝ} (h : ε≤η)
    (i : Bool) : S.rimZone ε i ⊆ S.rimZone η i := by
  rintro v ⟨src,⟨capTube,notDeep⟩⟩
  refine ⟨src,capTube,?_⟩
  rintro ⟨q,⟨hq,deep⟩,eq⟩
  exact notDeep ⟨q,⟨hq,deep.trans (by linarith)⟩,eq⟩

/-- The closed unrounded attaching face, with its rim, lies in the rim
zone. This uses the round normal form, the closed face of the seam and the
inclusion of the handle cylinder in the handle chart. -/
theorem StandardAttachment.Round.face_rimZone {S : StandardAttachment F G c} (round : S.Round)
    {ε : ℝ} (hε : 0<ε) (i : Bool) :
    c i '' ({0} ×ˢ closedBall (0:Ambient m) 1) ⊆ S.rimZone ε i := by
  rintro _ ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
  obtain rfl : t=0 := ht
  obtain ⟨src,val⟩ := S.material_end i (0,x) (S.closed_face i ⟨rfl,hx⟩) hx
  have port : S.annulus i (c i (0,x))=physicalHandle (portSign i,x) := by
    rw [val]
    change physicalHandle (portSign i*(1+0),x)=_
    rw [add_zero,mul_one]
  have cyl := port_mem_cylinder i hx
  refine ⟨src,?_⟩
  rw [mem_preimage,port]
  refine ⟨⟨S.filled_cap_inside i ((round.handle_ball i cyl).mpr rfl),
    round.handle_inside ⟨_,cyl,rfl⟩⟩,?_⟩
  rintro ⟨q,⟨hq,deep⟩,eq⟩
  have same := physicalHandle_injective hq cyl eq
  rw [same] at deep
  change portSign i*portSign i≤1-ε at deep
  rw [portSign_mul_self] at deep
  linarith

/-- A positive physical thickness around both unrounded attaching faces
inside the rim zone. -/
theorem StandardAttachment.Round.exists_rim_thickness {S : StandardAttachment F G c}
    (round : S.Round) (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ, 0<δ ∧ ∀ i, thickening δ (c i '' ({0} ×ˢ closedBall (0:Ambient m) 1)) ⊆ S.rimZone ε i := by
  have one (i : Bool) : ∃ δ, 0<δ ∧
      thickening δ (c i '' ({0} ×ˢ closedBall (0:Ambient m) 1)) ⊆ S.rimZone ε i :=
    ((isCompact_singleton.prod (isCompact_closedBall (0:Ambient m) 1)).image_of_continuousOn
      ((c i).continuousOn.mono (cover i))).exists_thickening_subset_open (S.isOpen_rimZone ε i)
      (round.face_rimZone hε i)
  choose δ pos sub using one
  refine ⟨min (δ false) (δ true),lt_min (pos false) (pos true),fun i => ?_⟩
  cases i
  · exact (thickening_mono (min_le_left _ _) _).trans (sub false)
  · exact (thickening_mono (min_le_right _ _) _).trans (sub true)

/-- In particular the same thickness around the two unrounded rims. -/
theorem StandardAttachment.Round.exists_rim_circle_thickness {S : StandardAttachment F G c}
    (round : S.Round) (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    {ε : ℝ} (hε : 0<ε) :
    ∃ δ, 0<δ ∧ ∀ i, thickening δ (c i '' ({0} ×ˢ sphere (0:Ambient m) 1)) ⊆ S.rimZone ε i := by
  obtain ⟨δ,pos,sub⟩ := round.exists_rim_thickness cover hε
  exact ⟨δ,pos,fun i => (thickening_subset_of_subset δ
    (image_mono (prod_mono subset_rfl sphere_subset_closedBall))).trans (sub i)⟩

/-- A positive depth of the seam collar along both closed faces. -/
theorem StandardAttachment.exists_seam_depth (S : StandardAttachment F G c) :
    ∃ ε, 0<ε ∧ ε≤1 ∧ ∀ i, Ioo (-ε) ε ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i := by
  have one (i : Bool) : ∃ r, 0<r ∧ Ioo (-r) r ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i := by
    obtain ⟨u,v,ou,_,hu,hv,inSeam⟩ := generalized_tube_lemma (isCompact_singleton (x:=(0:ℝ)))
      (isCompact_closedBall (0:Ambient m) 1) (S.open_seam i) (S.closed_face i)
    obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp ou 0 (hu rfl)
    refine ⟨r,pos,fun p hp => inSeam ⟨sub ?_,hv hp.2⟩⟩
    rw [mem_ball_zero_iff,Real.norm_eq_abs,abs_lt]
    exact hp.1
  choose r pos sub using one
  refine ⟨min 1 (min (r false) (r true)),lt_min one_pos (lt_min (pos false) (pos true)),
    min_le_left _ _,fun i p hp => ?_⟩
  have le : min 1 (min (r false) (r true))≤r i := by
    cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  exact sub i ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩

/-- On the seam collar of the cylinder the annular chart of the collar
chart is the physical handle in the cylinder coordinate. -/
theorem StandardAttachment.collar_point (S : StandardAttachment F G c) {ε : ℝ} {i : Bool}
    (depth : Ioo (-ε) ε ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i) {q : ℝ × Ambient m}
    (hq : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) (shallow : 1-ε<portSign i*q.1) :
    c i (portSign i*q.1-1,q.2)∈(S.annulus i).source ∧
      S.annulus i (c i (portSign i*q.1-1,q.2))=physicalHandle q := by
  have below := portSign_mul_lt i hq.1
  have hp : (portSign i*q.1-1,q.2)∈S.seam i :=
    depth ⟨⟨by change -ε<portSign i*q.1-1; linarith,by change portSign i*q.1-1<ε; linarith⟩,hq.2⟩
  obtain ⟨src,val⟩ := S.material_end i _ hp hq.2
  refine ⟨src,val.trans ?_⟩
  change physicalHandle (portSign i*(1+(portSign i*q.1-1)),q.2)=physicalHandle q
  rw [show portSign i*(1+(portSign i*q.1-1))=portSign i*portSign i*q.1 by ring,
    portSign_mul_self,one_mul]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.handle_ball,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.isOpen_rimZone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.face_rimZone,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.exists_rim_thickness,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.exists_seam_depth,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.collar_point] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
