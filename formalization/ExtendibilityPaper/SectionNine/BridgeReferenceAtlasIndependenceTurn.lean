import ExtendibilityPaper.SectionNine.BridgeReferenceFaceTurns
import ExtendibilityPaper.SectionNine.BridgeReferencePunctured
import ExtendibilityPaper.SectionNine.BridgeAttachmentLocalRimFaceChart

/-! Two matchings of one attachment onto the reference: the transition of
the round ball near the placed faces.

Fix open face charts `F`, `H`. A matching `M` of the attachment onto the
reference is normalized at width `ε` and depth `δ` when, at radius at least
`1 - δ` and for labels in the closed ball of radius `1 + ε`, its middle and
end maps are the radial products of the turn `M.O i` of the face parameter.
The turns of two normalized matchings may differ, and so may their end maps
in the interior of the ends.

Each normalized matching gives a homeomorphism of the attachment onto the
closed unit ball. The transition between two of them is a homeomorphism
of the closed unit ball. On each of the three placed balls it is the
placement of the composite of the two matching maps, read in the unfolded
ball.

Near each placed attaching face the transition is one linear isometry
fixing the axis: the ambient rotation of the turn `O₂ ∘ O₁⁻¹`. This holds on
the intersection of the closed ball with an open set of the ambient space
which contains the whole closed placed face, rim included. The open set is
the complement of the compact images of the three balls without the two
collar windows of the face. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology Filter
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.BridgeSpine.ThreeDiskReference
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- A matching onto the reference which is the radial product of the turn
of the face parameter on the outer collars of the given open face charts. -/
structure BallMatch.Normalized {F H : Bool → Ambient m → RoundBall.Boundary (m+1)}
    (M : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)) (ε δ : ℝ) : Prop where
  ε_pos : 0 < ε
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  radial : ∀ i, ∀ x ∈ closedBall (0:Ambient m) (1+ε), ∀ r : ℝ, 1-δ ≤ r →
    M.A (r • (F i x).val) = r • (refMiddleChart m i (M.O i x)).val ∧
    M.C i (r • (H i x).val) = r • (refEndChart m i (M.O i x)).val

theorem BallMatch.Normalized.mono {F H : Bool → E → S}
    {M : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε δ ε' δ' : ℝ}
    (N : M.Normalized ε δ) (hε : 0 < ε') (le : ε' ≤ ε) (hδ : 0 < δ') (le' : δ' ≤ δ) :
    M.Normalized ε' δ' where
  ε_pos := hε
  δ_pos := hδ
  δ_le := le'.trans N.δ_le
  radial i x hx r hr := N.radial i x
    (closedBall_subset_closedBall (by linarith) hx) r (by linarith)

/-- The transition of the closed unit ball between two matchings. -/
def ballTransition {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    (M₁ M₂ : BallMatch f (refMiddle m) h (refEnd m)) :
    RoundBall.Source (m+1) ≃ₜ RoundBall.Source (m+1) :=
  M₁.ballHomeomorph.symm.trans M₂.ballHomeomorph

/-- The ambient value of the transition. -/
def transitionPoint {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    (M₁ M₂ : BallMatch f (refMiddle m) h (refEnd m)) (w : Ambient (m+1)) : Ambient (m+1) :=
  (ballTransition M₁ M₂ (RoundBall.sourceRetraction (m+1) w)).val

section Formulas
variable {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
  (M₁ M₂ : BallMatch f (refMiddle m) h (refEnd m))

theorem transitionPoint_mem (w : V) : transitionPoint M₁ M₂ w ∈ closedBall (0:V) 1 :=
  (ballTransition M₁ M₂ (RoundBall.sourceRetraction (m+1) w)).property

theorem transitionPoint_coe (z : RoundBall.Source (m+1)) :
    transitionPoint M₁ M₂ z.val = (ballTransition M₁ M₂ z).val := by
  rw [transitionPoint,RoundBall.sourceRetraction_coe]

/-- The two transitions are inverse to each other on the closed ball. -/
theorem transitionPoint_transitionPoint {w : V} (hw : w ∈ closedBall (0:V) 1) :
    transitionPoint M₂ M₁ (transitionPoint M₁ M₂ w) = w := by
  rw [transitionPoint,transitionPoint,RoundBall.sourceRetraction_coe,
    RoundBall.sourceRetraction_of_mem (m+1) hw]
  change (M₁.ballHomeomorph (M₂.ballHomeomorph.symm (M₂.ballHomeomorph
    (M₁.ballHomeomorph.symm ⟨w,hw⟩)))).val = w
  rw [Homeomorph.symm_apply_apply,Homeomorph.apply_symm_apply]

/-- On the placed middle ball the transition is the placement of the
composite of the two middle maps. -/
theorem transitionPoint_packMid {u : V} (hu : u ∈ closedBall (0:V) 1) :
    transitionPoint M₁ M₂ (packMid (refPole m : V) u) =
      packMid (refPole m : V) (M₂.A (M₁.A.symm u)) := by
  have hv : M₁.A.symm u ∈ closedBall (0:V) 1 := M₁.symm.mapsA u hu
  have first : M₁.ballHomeomorph (Attachment.middle f h (M₁.A.symm u)) =
      RoundBall.sourceRetraction (m+1) (packMid (refPole m : V) u) := by
    rw [RoundBall.sourceRetraction_of_mem (m+1) (packMid_mem hu)]
    apply Subtype.ext
    change M₁.ballPoint (Attachment.middle f h (M₁.A.symm u)) = _
    rw [M₁.ballPoint_middle hv,Diffeomorph.apply_symm_apply]
  rw [transitionPoint,←first]
  change M₂.ballPoint (M₁.ballHomeomorph.symm (M₁.ballHomeomorph
    (Attachment.middle f h (M₁.A.symm u)))) = _
  rw [Homeomorph.symm_apply_apply,M₂.ballPoint_middle hv]

/-- On each placed end ball the transition is the placement of the
composite of the two end maps. -/
theorem transitionPoint_refEndPack (i : Bool) {u : V} (hu : u ∈ closedBall (0:V) 1) :
    transitionPoint M₁ M₂ (refEndPack m i u) =
      refEndPack m i (M₂.C i ((M₁.C i).symm u)) := by
  have hv : (M₁.C i).symm u ∈ closedBall (0:V) 1 := M₁.symm.mapsC i u hu
  have first : M₁.ballHomeomorph (Attachment.tip f h i ((M₁.C i).symm u)) =
      RoundBall.sourceRetraction (m+1) (refEndPack m i u) := by
    rw [RoundBall.sourceRetraction_of_mem (m+1) (refEndPack_mem i hu)]
    apply Subtype.ext
    change M₁.ballPoint (Attachment.tip f h i ((M₁.C i).symm u)) = _
    rw [M₁.ballPoint_tip i hv,Diffeomorph.apply_symm_apply]
  rw [transitionPoint,←first]
  change M₂.ballPoint (M₁.ballHomeomorph.symm (M₁.ballHomeomorph
    (Attachment.tip f h i ((M₁.C i).symm u)))) = _
  rw [Homeomorph.symm_apply_apply,M₂.ballPoint_tip i hv]

end Formulas

/-- The turn of the face parameter from the first matching to the second. -/
def relativeTurn {f h : Bool → RoundBall.Source m → RoundBall.Boundary (m+1)}
    (M₁ M₂ : BallMatch f (refMiddle m) h (refEnd m)) (i : Bool) :
    Ambient m ≃ₗᵢ[ℝ] Ambient m :=
  (M₁.O i).symm.trans (M₂.O i)

section Collars
variable {F H : Bool → Ambient m → RoundBall.Boundary (m+1)}
  {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
    (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε δ : ℝ}

/-- On the outer collars of the reference the composites of the matching
maps are the radial products of the relative turn. -/
theorem composite_radial (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ) (i : Bool) {x : E}
    (hx : x ∈ closedBall (0:E) (1+ε)) {r : ℝ} (hr : 1-δ ≤ r) :
    M₂.A (M₁.A.symm (r • (refMiddleChart m i x).val)) =
        r • (refMiddleChart m i (relativeTurn M₁ M₂ i x)).val ∧
      M₂.C i ((M₁.C i).symm (r • (refEndChart m i x).val)) =
        r • (refEndChart m i (relativeTurn M₁ M₂ i x)).val := by
  have hy : (M₁.O i).symm x ∈ closedBall (0:E) (1+ε) := by
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hx
  have one := N₁.radial i _ hy r hr
  have two := N₂.radial i _ hy r hr
  rw [LinearIsometryEquiv.apply_symm_apply] at one
  constructor
  · rw [←one.1,Diffeomorph.symm_apply_apply,two.1]
    rfl
  · rw [←one.2,Diffeomorph.symm_apply_apply,two.2]
    rfl

/-- The transition maps a placed face to itself by the relative turn of
its parameter. -/
theorem transitionPoint_face (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ) (i : Bool) {x : E}
    (hx : x ∈ closedBall (0:E) 1) :
    transitionPoint M₁ M₂ (packMid (refPole m : V) (refMiddleChart m i x).val) =
      packMid (refPole m : V) (refMiddleChart m i (relativeTurn M₁ M₂ i x)).val := by
  have big : x ∈ closedBall (0:E) (1+ε) :=
    closedBall_subset_closedBall (by linarith [N₁.ε_pos]) hx
  have rad := (composite_radial N₁ N₂ i big (r:=1) (by linarith [N₁.δ_pos])).1
  rw [one_smul,one_smul] at rad
  rw [transitionPoint_packMid M₁ M₂ (sphere_subset_closedBall (refMiddleChart m i x).property),rad]

/-- On both collar windows of a face the transition is one linear isometry
fixing the axis. -/
theorem transitionPoint_windows (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    (dom : closedBall (0:E) (1+ε) ⊆ nearDomain m) :
    ∃ R : Bool → Ambient (m+1) ≃ₗᵢ[ℝ] Ambient (m+1),
      (∀ i, R i (refPole m).val = (refPole m).val) ∧
      ∀ i, ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 1-δ ≤ r → r ≤ 1 →
        transitionPoint M₁ M₂ (packMid (refPole m : V) (r • (refMiddleChart m i x).val)) =
          R i (packMid (refPole m : V) (r • (refMiddleChart m i x).val)) ∧
        transitionPoint M₁ M₂ (refEndPack m i (r • (refEndChart m i x).val)) =
          R i (refEndPack m i (r • (refEndChart m i x).val)) := by
  choose R fix turn using fun i => physical_reference_collar_turn (relativeTurn M₁ M₂ i)
  refine ⟨R,fix,?_⟩
  intro i x hx r lo hi
  have r0 : 0 ≤ r := by linarith [N₁.δ_le]
  have norm (n : S) : ‖r • n.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg r0,mem_sphere_zero_iff_norm.mp n.property,mul_one]
  have ball (n : S) : r • n.val ∈ closedBall (0:V) 1 := by
    rw [mem_closedBall_zero_iff,norm]
    exact hi
  have rad := composite_radial N₁ N₂ i hx lo
  constructor
  · rw [transitionPoint_packMid M₁ M₂ (ball _),rad.1]
    have t := (turn i i (r-1,x) (dom hx)).1 (by linarith) (by linarith)
    simp only [innerCollar,seamTurn,add_sub_cancel] at t
    exact t
  · rw [transitionPoint_refEndPack M₁ M₂ i (ball _),rad.2]
    have t := (turn i i (1-r,x) (dom hx)).2 (by linarith) (by linarith)
    simp only [outerCollar,seamTurn,sub_sub_cancel] at t
    exact t

end Collars

/-! The collar window of a chart is a neighborhood of its closed face. -/

/-- The radial collar of depth `δ` over the ball of radius `1 + ε` of a
chart of the sphere contains the intersection of the closed unit ball with
an open set around the closed face. -/
theorem exists_open_collar_window (e : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (sub : ball (0:E) (1+ε) ⊆ e.source) :
    ∃ W : Set V, IsOpen W ∧ (∀ x ∈ closedBall (0:E) 1, (e x : V) ∈ W) ∧
      ∀ u ∈ W ∩ closedBall (0:V) 1, ∃ x ∈ closedBall (0:E) (1+ε), ∃ r : ℝ,
        1-δ ≤ r ∧ r ≤ 1 ∧ u = r • (e x : V) := by
  have img : IsOpen (e '' ball (0:E) (1+ε)) := e.isOpen_image_of_subset_source isOpen_ball sub
  have cont : ContinuousOn (fun u : V => unitDirection u) {u : V | u ≠ 0} := fun u hu =>
    (smooth_unitDirection (d:=m+1) hu).continuousAt.continuousWithinAt
  have dir : IsOpen ({u : V | u ≠ 0} ∩ (fun u : V => unitDirection u) ⁻¹' (e '' ball (0:E) (1+ε))) :=
    cont.isOpen_inter_preimage isOpen_ne img
  have rad : IsOpen {u : V | 1-δ < ‖u‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨{u : V | 1-δ < ‖u‖} ∩ ({u : V | u ≠ 0} ∩
    (fun u : V => unitDirection u) ⁻¹' (e '' ball (0:E) (1+ε))),rad.inter dir,?_,?_⟩
  · intro x hx
    have unit : ‖(e x : V)‖ = 1 := mem_sphere_zero_iff_norm.mp (e x).property
    have ne : (e x : V) ≠ 0 := by
      intro h
      rw [h,norm_zero] at unit
      norm_num at unit
    refine ⟨by change 1-δ < ‖(e x : V)‖; rw [unit]; linarith,ne,x,?_,?_⟩
    · rw [mem_ball_zero_iff]
      linarith [mem_closedBall_zero_iff.mp hx]
    · have := unitDirection_radial (e x) (r:=1) one_pos
      rw [one_smul] at this
      exact this.symm
  · rintro u ⟨⟨big,-,x,hx,eq⟩,hu⟩
    refine ⟨x,ball_subset_closedBall hx,‖u‖,le_of_lt big,mem_closedBall_zero_iff.mp hu,?_⟩
    rw [eq]
    exact (radial_unitDirection u).symm

/-! The neighborhood of a placed face. -/

/-- The closed attaching face `i` placed in the round ball. -/
def placedFace (m : ℕ) (i : Bool) : Set (Ambient (m+1)) :=
  packMid (refPole m : Ambient (m+1)) ''
    ((fun x => (refMiddleChart m i x : Ambient (m+1))) '' closedBall (0:Ambient m) 1)

theorem refEndPack_ne_not (i : Bool) {u u' : V} (hu : u ∈ closedBall (0:V) 1)
    (hu' : u' ∈ closedBall (0:V) 1) : refEndPack m i u ≠ refEndPack m (!i) u' := by
  cases i
  · exact packEnd0_ne_packEnd1 norm_refPole hu hu'
  · exact fun e => packEnd0_ne_packEnd1 norm_refPole hu' hu e.symm

/-- The two sides of a placed face. -/
theorem packMid_face_eq (i : Bool) {x : E} (hx : x ∈ closedBall (0:E) 1) :
    packMid (refPole m : V) (refMiddleChart m i x).val = refEndPack m i (refEndChart m i x).val :=
  congrArg Subtype.val (refDiskMap_seam _ _ (Seam.glue i ⟨x,hx⟩))

theorem exists_packed (w : V) (hw : w ∈ closedBall (0:V) 1) :
    (∃ u ∈ closedBall (0:V) 1, packMid (refPole m : V) u = w) ∨
      ∃ i, ∃ u ∈ closedBall (0:V) 1, refEndPack m i u = w := by
  rw [←pack_cover (norm_refPole (m:=m))] at hw
  rcases hw with (⟨u,hu,e⟩ | ⟨u,hu,e⟩) | ⟨u,hu,e⟩
  · exact Or.inr ⟨false,u,hu,e⟩
  · exact Or.inl ⟨u,hu,e⟩
  · exact Or.inr ⟨true,u,hu,e⟩

/-- A map which is `R` on both collar windows of a face is `R` on the
intersection of the closed ball with an open set around the placed face.
The open set is the complement of the compact images of the three balls
without the two windows. -/
theorem open_neighborhood_of_windows (i : Bool)
    (eG eK : OpenPartialHomeomorph (Ambient m) (RoundBall.Boundary (m+1)))
    (valG : ∀ x, eG x = refMiddleChart m i x) (valK : ∀ x, eK x = refEndChart m i x)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (subG : ball (0:E) (1+ε) ⊆ eG.source) (subK : ball (0:E) (1+ε) ⊆ eK.source)
    {τ R : V → V}
    (win : ∀ x ∈ closedBall (0:E) (1+ε), ∀ r : ℝ, 1-δ ≤ r → r ≤ 1 →
      τ (packMid (refPole m : V) (r • (refMiddleChart m i x).val)) =
        R (packMid (refPole m : V) (r • (refMiddleChart m i x).val)) ∧
      τ (refEndPack m i (r • (refEndChart m i x).val)) =
        R (refEndPack m i (r • (refEndChart m i x).val))) :
    ∃ U : Set V, IsOpen U ∧ placedFace m i ⊆ U ∧ ∀ w ∈ U ∩ closedBall (0:V) 1, τ w = R w := by
  obtain ⟨Win,oIn,faceIn,specIn⟩ := exists_open_collar_window eG hε hδ subG
  obtain ⟨Wout,oOut,faceOut,specOut⟩ := exists_open_collar_window eK hε hδ subK
  have cptIn : IsCompact (packMid (refPole m : V) '' (closedBall (0:V) 1 \ Win)) :=
    ((isCompact_closedBall (0:V) 1).diff oIn).image_of_continuousOn
      ((continuousOn_packMid norm_refPole).mono Set.sdiff_subset)
  have cptOut : IsCompact (refEndPack m i '' (closedBall (0:V) 1 \ Wout)) :=
    ((isCompact_closedBall (0:V) 1).diff oOut).image_of_continuousOn
      ((continuousOn_refEndPack i).mono Set.sdiff_subset)
  have cptOther : IsCompact (refEndPack m (!i) '' closedBall (0:V) 1) :=
    (isCompact_closedBall (0:V) 1).image_of_continuousOn (continuousOn_refEndPack (!i))
  refine ⟨(packMid (refPole m : V) '' (closedBall (0:V) 1 \ Win) ∪
    refEndPack m i '' (closedBall (0:V) 1 \ Wout) ∪ refEndPack m (!i) '' closedBall (0:V) 1)ᶜ,
    ((cptIn.union cptOut).union cptOther).isClosed.isOpen_compl,?_,?_⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ hC
    have sG : (refMiddleChart m i x).val ∈ closedBall (0:V) 1 :=
      sphere_subset_closedBall (refMiddleChart m i x).property
    have sK : (refEndChart m i x).val ∈ closedBall (0:V) 1 :=
      sphere_subset_closedBall (refEndChart m i x).property
    rcases hC with (⟨u,⟨hu,out⟩,e⟩ | ⟨u,⟨hu,out⟩,e⟩) | ⟨u,hu,e⟩
    · have eq := (packMid_bijOn (norm_refPole (m:=m))).injOn hu sG e
      apply out
      rw [eq,←valG]
      exact faceIn x hx
    · change refEndPack m i u = packMid (refPole m : V) (refMiddleChart m i x).val at e
      rw [packMid_face_eq i hx] at e
      have eq := refEndPack_injOn i hu sK e
      apply out
      rw [eq,←valK]
      exact faceOut x hx
    · change refEndPack m (!i) u = packMid (refPole m : V) (refMiddleChart m i x).val at e
      rw [packMid_face_eq i hx] at e
      exact refEndPack_ne_not i sK hu e.symm
  · rintro w ⟨hC,hw⟩
    rcases exists_packed w hw with ⟨u,hu,rfl⟩ | ⟨j,u,hu,rfl⟩
    · have inW : u ∈ Win := by
        by_contra out
        exact hC (Or.inl (Or.inl ⟨u,⟨hu,out⟩,rfl⟩))
      obtain ⟨x,hx,r,lo,hi,rfl⟩ := specIn u ⟨inW,hu⟩
      rw [valG]
      exact (win x hx r lo hi).1
    · by_cases hj : j = i
      · subst hj
        have inW : u ∈ Wout := by
          by_contra out
          exact hC (Or.inl (Or.inr ⟨u,⟨hu,out⟩,rfl⟩))
        obtain ⟨x,hx,r,lo,hi,rfl⟩ := specOut u ⟨inW,hu⟩
        rw [valK]
        exact (win x hx r lo hi).2
      · have other : j = !i := by
          cases i <;> cases j <;> simp_all
        subst other
        exact absurd (Or.inr ⟨u,hu,rfl⟩) hC

/-- Two normalized matchings on the same open face charts. Near each placed
attaching face the transition of the round ball is one linear isometry
fixing the axis. The neighborhood is the intersection of the closed ball
with an open set of the ambient space containing the whole closed placed
face, rim included. -/
theorem transitionPoint_eq_isometry_near_faces {F H : Bool → E → S}
    {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε δ : ℝ}
    (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    (dom : closedBall (0:E) (1+ε) ⊆ nearDomain m) :
    ∃ R : Bool → Ambient (m+1) ≃ₗᵢ[ℝ] Ambient (m+1),
      (∀ i, R i (refPole m).val = (refPole m).val) ∧
      ∀ i, ∃ U : Set V, IsOpen U ∧ placedFace m i ⊆ U ∧
        ∀ w ∈ U ∩ closedBall (0:V) 1, transitionPoint M₁ M₂ w = R i w := by
  obtain ⟨R,fix,win⟩ := transitionPoint_windows N₁ N₂ dom
  obtain ⟨eB,srcB,valB⟩ :=
    LocalRim.openPartialHomeomorph_of_openFaceChartOn (backChart_openFaceChart (m:=m))
  obtain ⟨eN,srcN,valN⟩ :=
    LocalRim.openPartialHomeomorph_of_openFaceChartOn (nearChart_openFaceChart (m:=m))
  have subB : ball (0:E) (1+ε) ⊆ eB.source := srcB ▸ subset_univ _
  have subN : ball (0:E) (1+ε) ⊆ eN.source := srcN ▸ ball_subset_closedBall.trans dom
  refine ⟨R,fix,fun i => ?_⟩
  cases i
  · exact open_neighborhood_of_windows false eN eB valN valB N₁.ε_pos N₁.δ_pos subN subB
      (win false)
  · exact open_neighborhood_of_windows true eB eB valB valB N₁.ε_pos N₁.δ_pos subB subB
      (win true)

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
