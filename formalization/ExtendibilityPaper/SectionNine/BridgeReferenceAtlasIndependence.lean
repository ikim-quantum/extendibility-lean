import ExtendibilityPaper.SectionNine.BridgeReferenceAtlasIndependenceTurn
import ExtendibilityPaper.SectionNine.BridgeReferenceOrdinaryGerms

/-! The round ball of a fixed open face diagram does not depend on the
normalized matching.

Fix open face charts `F`, `H` and two matchings of their attachment onto
the reference which are normalized on the collars of these charts. Their
turns of the face parameters may differ, and so may their end maps in the
interior of the ends. Each matching identifies the attachment with the
closed unit ball. The transition between the two identifications is a
homeomorphism of the closed unit ball.

At every point of the closed ball, boundary sphere included, the transition
agrees on a relative neighborhood with a map which is smooth on a
neighborhood in the ambient space. Near a placed attaching face that map is
the linear isometry of `transitionPoint_eq_isometry_near_faces`. At any other
point a relative neighborhood lies in one placed ball without its faces, and
there the transition is the unfolding, the composite of the two matching
maps, and the ordinary smooth inverse germ of the unfolding.

The same holds for the inverse transition. Hence the transition is a
diffeomorphism of the closed unit ball with its standard smooth structure:
the smooth structure which a normalized matching transports to the
attachment does not depend on the matching. Nothing is said about any other
smooth structure on the attachment. -/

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

/-! The placed faces contain the cutting disks of the round reference. -/

theorem face0_subset_placedFace : face0 (refPole m : V) ⊆ placedFace m false := by
  intro v hv
  have vm := face0_subset_mid (norm_refPole (m:=m)) hv
  have img : unfoldMid (refPole m : V) v ∈ unfoldMid (refPole m : V) '' face0 (refPole m : V) :=
    ⟨v,hv,rfl⟩
  rw [unfoldMid_image_face0 norm_refPole] at img
  obtain ⟨b,hb,e⟩ := img
  rw [←backChart_image] at hb
  obtain ⟨x,hx,rfl⟩ := hb
  refine ⟨unfoldMid (refPole m : V) v,⟨x,hx,?_⟩,(packMid_invOn norm_refPole).1 vm⟩
  change (nearChart m x : V) = _
  rw [nearChart_val (closedBall_subset_nearDomain hx),←e]
  rfl

theorem face1_subset_placedFace : face1 (refPole m : V) ⊆ placedFace m true := by
  intro v hv
  have vm : v ∈ mid (refPole m : V) :=
    (mid_inter_end1 (p:=(refPole m : V)) ▸ hv : v ∈ mid (refPole m : V) ∩ end1 (refPole m : V)).1
  have img : unfoldMid (refPole m : V) v ∈ unfoldMid (refPole m : V) '' face1 (refPole m : V) :=
    ⟨v,hv,rfl⟩
  rw [unfoldMid_image_face1 norm_refPole,←backChart_image] at img
  obtain ⟨x,hx,e⟩ := img
  exact ⟨unfoldMid (refPole m : V) v,⟨x,hx,e⟩,(packMid_invOn norm_refPole).1 vm⟩

theorem rim_subset_placedFace : rim (refPole m : V) ⊆ placedFace m false := fun _ hv =>
  face0_subset_placedFace ⟨hv.1.le,hv.2⟩

theorem rim1_subset_placedFace : rim1 (refPole m : V) ⊆ placedFace m true := fun _ hv =>
  face1_subset_placedFace ⟨hv.1,hv.2.2⟩

/-! The transition preserves the placed faces and their complement. -/

section Faces
variable {F H : Bool → Ambient m → RoundBall.Boundary (m+1)}
  {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
    (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε δ : ℝ}

theorem transitionPoint_mem_placedFace (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    {i : Bool} {w : V} (hw : w ∈ placedFace m i) : transitionPoint M₁ M₂ w ∈ placedFace m i := by
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hw
  refine ⟨_,⟨relativeTurn M₁ M₂ i x,?_,rfl⟩,(transitionPoint_face N₁ N₂ i hx).symm⟩
  rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
  exact mem_closedBall_zero_iff.mp hx

theorem transitionPoint_not_mem_placedFace (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    {i : Bool} {w : V} (hw : w ∈ closedBall (0:V) 1) (out : w ∉ placedFace m i) :
    transitionPoint M₁ M₂ w ∉ placedFace m i := by
  intro h
  have back := transitionPoint_mem_placedFace N₂ N₁ h
  rw [transitionPoint_transitionPoint M₁ M₂ hw] at back
  exact out back

end Faces

/-! Germs at ordinary points. -/

/-- A map which near a point of the ball is an unfolding, an ambient smooth
map and a placement with an ordinary inverse germ at the image, agrees near
that point with an ambient smooth map. -/
theorem smooth_germ_of_piece {unfold pack τ Dm : V → V} {Pc : Set V} {w : V}
    (near : ∀ᶠ y in 𝓝[closedBall (0:V) 1] w, y ∈ Pc)
    (su : ContDiffAt ℝ ∞ unfold w) (sD : ContDiff ℝ ∞ Dm)
    (maps : ∀ y ∈ Pc, Dm (unfold y) ∈ closedBall (0:V) 1)
    (formula : ∀ y ∈ Pc, τ y = pack (Dm (unfold y)))
    {v' : V} (germ : HasPlacementGerm unfold pack v') (hv' : unfold v' = Dm (unfold w)) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g w ∧ τ =ᶠ[𝓝[closedBall (0:V) 1] w] g := by
  obtain ⟨e,-,-,-,-,ssymm,eq⟩ := germ
  rw [hv'] at ssymm eq
  refine ⟨fun y => e.symm (Dm (unfold y)),
    ContDiffAt.comp w ssymm (sD.contDiffAt.comp w su),?_⟩
  have tend : Tendsto (fun y => Dm (unfold y)) (𝓝[closedBall (0:V) 1] w ⊓ 𝓟 Pc)
      (𝓝[closedBall (0:V) 1] (Dm (unfold w))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (sD.continuous.continuousAt.comp su.continuousAt).tendsto.mono_left
        (inf_le_left.trans nhdsWithin_le_nhds)
    · exact eventually_inf_principal.mpr (Eventually.of_forall fun y hy => maps y hy)
  have ev := tend.eventually eq
  rw [eventually_inf_principal] at ev
  filter_upwards [near,ev] with y hy hev
  rw [formula y hy]
  exact hev hy

section Germs
variable {F H : Bool → Ambient m → RoundBall.Boundary (m+1)}
  {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
    (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε δ : ℝ}

/-- Two normalized matchings on the same open face charts. At every point of
the closed unit ball the transition agrees, on a relative neighborhood in the
ball, with a map which is smooth at that point of the ambient space. -/
theorem transitionPoint_smooth_germ (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    (dom : closedBall (0:E) (1+ε) ⊆ nearDomain m) {w : V} (hw : w ∈ closedBall (0:V) 1) :
    ∃ g : V → V, ContDiffAt ℝ ∞ g w ∧
      transitionPoint M₁ M₂ =ᶠ[𝓝[closedBall (0:V) 1] w] g := by
  have hp := norm_refPole (m:=m)
  obtain ⟨R,-,nbhd⟩ := transitionPoint_eq_isometry_near_faces N₁ N₂ dom
  by_cases hf : ∃ i, w ∈ placedFace m i
  · obtain ⟨i,hi⟩ := hf
    obtain ⟨U,oU,sub,eq⟩ := nbhd i
    refine ⟨R i,(R i).contDiff.contDiffAt,?_⟩
    filter_upwards [nhdsWithin_le_nhds (oU.mem_nhds (sub hi)),self_mem_nhdsWithin] with y hy hyb
    exact eq y ⟨hy,hyb⟩
  · have off (i : Bool) : w ∉ placedFace m i := fun h => hf ⟨i,h⟩
    have offτ (i : Bool) : transitionPoint M₁ M₂ w ∉ placedFace m i :=
      transitionPoint_not_mem_placedFace N₁ N₂ hw (off i)
    have closed0 : IsClosed (end0 (refPole m : V)) := isClosed_end0
    have closedM : IsClosed (mid (refPole m : V)) := (isCompact_mid hp).isClosed
    have closed1 : IsClosed (end1 (refPole m : V)) := (isCompact_end1 hp).isClosed
    have cover (y : V) (hy : y ∈ closedBall (0:V) 1) :
        y ∈ end0 (refPole m : V) ∨ y ∈ mid (refPole m : V) ∨ y ∈ end1 (refPole m : V) := by
      rw [←pieces_cover (p:=(refPole m : V))] at hy
      rcases hy with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have notBoth0 : ¬ (w ∈ mid (refPole m : V) ∧ w ∈ end0 (refPole m : V)) := fun h =>
      off false (face0_subset_placedFace (mid_inter_end0 hp ▸ h))
    have notBoth1 : ¬ (w ∈ mid (refPole m : V) ∧ w ∈ end1 (refPole m : V)) := fun h =>
      off true (face1_subset_placedFace (mid_inter_end1 (p:=(refPole m : V)) ▸ h))
    have notEnds : ¬ (w ∈ end0 (refPole m : V) ∧ w ∈ end1 (refPole m : V)) := fun h =>
      disjoint_left.mp (end0_disjoint_end1 hp) h.1 h.2
    rcases cover w hw with h0 | hM | h1
    · -- The near end.
      have near : ∀ᶠ y in 𝓝[closedBall (0:V) 1] w, y ∈ end0 (refPole m : V) := by
        have open' := (closedM.union closed1).isOpen_compl.mem_nhds
          (show w ∈ (mid (refPole m : V) ∪ end1 (refPole m : V))ᶜ from fun h =>
            h.elim (fun a => notBoth0 ⟨a,h0⟩) (fun a => notEnds ⟨h0,a⟩))
        filter_upwards [nhdsWithin_le_nhds open',self_mem_nhdsWithin] with y hy hyb
        rcases cover y hyb with a | a | a
        · exact a
        · exact absurd (Or.inl a) hy
        · exact absurd (Or.inr a) hy
      have ball {y : V} (hy : y ∈ end0 (refPole m : V)) :
          M₂.C false ((M₁.C false).symm (unfoldEnd0 (refPole m : V) y)) ∈ closedBall (0:V) 1 :=
        M₂.mapsC false _ (M₁.symm.mapsC false _ ((unfoldEnd0_bijOn hp).mapsTo hy))
      have formula {y : V} (hy : y ∈ end0 (refPole m : V)) : transitionPoint M₁ M₂ y =
          packEnd0 (refPole m : V)
            (M₂.C false ((M₁.C false).symm (unfoldEnd0 (refPole m : V) y))) := by
        have := transitionPoint_refEndPack M₁ M₂ false ((unfoldEnd0_bijOn hp).mapsTo hy)
        change transitionPoint M₁ M₂ (packEnd0 (refPole m : V) (unfoldEnd0 (refPole m : V) y)) =
          packEnd0 (refPole m : V) _ at this
        rwa [(packEnd0_invOn hp).1 hy] at this
      have inPiece := (packEnd0_bijOn hp).mapsTo (ball h0)
      rw [←formula h0] at inPiece
      refine smooth_germ_of_piece (Pc:=end0 (refPole m : V))
        (Dm:=fun u => M₂.C false ((M₁.C false).symm u)) near (contDiffAt_unfoldEnd0 hp h0)
        ((M₂.C false).contDiff.comp (M₁.C false).symm.contDiff) (fun y hy => ball hy)
        (fun y hy => formula hy)
        (end0_ordinary_germ hp inPiece (fun h => offτ false (rim_subset_placedFace h))) ?_
      rw [formula h0]
      exact (packEnd0_invOn hp).2 (ball h0)
    · -- The middle piece.
      have near : ∀ᶠ y in 𝓝[closedBall (0:V) 1] w, y ∈ mid (refPole m : V) := by
        have open' := (closed0.union closed1).isOpen_compl.mem_nhds
          (show w ∈ (end0 (refPole m : V) ∪ end1 (refPole m : V))ᶜ from fun h =>
            h.elim (fun a => notBoth0 ⟨hM,a⟩) (fun a => notBoth1 ⟨hM,a⟩))
        filter_upwards [nhdsWithin_le_nhds open',self_mem_nhdsWithin] with y hy hyb
        rcases cover y hyb with a | a | a
        · exact absurd (Or.inl a) hy
        · exact a
        · exact absurd (Or.inr a) hy
      have ball {y : V} (hy : y ∈ mid (refPole m : V)) :
          M₂.A (M₁.A.symm (unfoldMid (refPole m : V) y)) ∈ closedBall (0:V) 1 :=
        M₂.mapsA _ (M₁.symm.mapsA _ ((unfoldMid_bijOn hp).mapsTo hy))
      have formula {y : V} (hy : y ∈ mid (refPole m : V)) : transitionPoint M₁ M₂ y =
          packMid (refPole m : V) (M₂.A (M₁.A.symm (unfoldMid (refPole m : V) y))) := by
        have := transitionPoint_packMid M₁ M₂ ((unfoldMid_bijOn hp).mapsTo hy)
        rwa [(packMid_invOn hp).1 hy] at this
      have inPiece := (packMid_bijOn hp).mapsTo (ball hM)
      rw [←formula hM] at inPiece
      refine smooth_germ_of_piece (Pc:=mid (refPole m : V))
        (Dm:=fun u => M₂.A (M₁.A.symm u)) near (contDiffAt_unfoldMid hp hM)
        (M₂.A.contDiff.comp M₁.A.symm.contDiff) (fun y hy => ball hy) (fun y hy => formula hy)
        (mid_ordinary_germ hp inPiece (fun h => offτ false (rim_subset_placedFace h))
          (fun h => offτ true (rim1_subset_placedFace h))) ?_
      rw [formula hM]
      exact (packMid_invOn hp).2 (ball hM)
    · -- The far end.
      have near : ∀ᶠ y in 𝓝[closedBall (0:V) 1] w, y ∈ end1 (refPole m : V) := by
        have open' := (closed0.union closedM).isOpen_compl.mem_nhds
          (show w ∈ (end0 (refPole m : V) ∪ mid (refPole m : V))ᶜ from fun h =>
            h.elim (fun a => notEnds ⟨a,h1⟩) (fun a => notBoth1 ⟨a,h1⟩))
        filter_upwards [nhdsWithin_le_nhds open',self_mem_nhdsWithin] with y hy hyb
        rcases cover y hyb with a | a | a
        · exact absurd (Or.inl a) hy
        · exact absurd (Or.inr a) hy
        · exact a
      have ball {y : V} (hy : y ∈ end1 (refPole m : V)) :
          M₂.C true ((M₁.C true).symm (unfoldEnd1 (refPole m : V) y)) ∈ closedBall (0:V) 1 :=
        M₂.mapsC true _ (M₁.symm.mapsC true _ ((unfoldEnd1_bijOn hp).mapsTo hy))
      have formula {y : V} (hy : y ∈ end1 (refPole m : V)) : transitionPoint M₁ M₂ y =
          packEnd1 (refPole m : V)
            (M₂.C true ((M₁.C true).symm (unfoldEnd1 (refPole m : V) y))) := by
        have := transitionPoint_refEndPack M₁ M₂ true ((unfoldEnd1_bijOn hp).mapsTo hy)
        change transitionPoint M₁ M₂ (packEnd1 (refPole m : V) (unfoldEnd1 (refPole m : V) y)) =
          packEnd1 (refPole m : V) _ at this
        rwa [(packEnd1_invOn hp).1 hy] at this
      have inPiece := (packEnd1_bijOn hp).mapsTo (ball h1)
      rw [←formula h1] at inPiece
      refine smooth_germ_of_piece (Pc:=end1 (refPole m : V))
        (Dm:=fun u => M₂.C true ((M₁.C true).symm u)) near (contDiffAt_unfoldEnd1 hp h1)
        ((M₂.C true).contDiff.comp (M₁.C true).symm.contDiff) (fun y hy => ball hy)
        (fun y hy => formula hy)
        (end1_ordinary_germ hp inPiece (fun h => offτ true (rim1_subset_placedFace h))) ?_
      rw [formula h1]
      exact (packEnd1_invOn hp).2 (ball h1)

/-- The transition is smooth as a map of the closed unit ball with its
standard smooth structure. -/
theorem contMDiff_ballTransition (N₁ : M₁.Normalized ε δ) (N₂ : M₂.Normalized ε δ)
    (dom : closedBall (0:E) (1+ε) ⊆ nearDomain m) :
    ContMDiff (𝓡∂ (m+1)) (𝓡∂ (m+1)) ∞ (ballTransition M₁ M₂) := by
  rw [RoundBall.contMDiff_iff_coe]
  intro z
  obtain ⟨g,sg,eq⟩ := transitionPoint_smooth_germ N₁ N₂ dom z.property
  have comp : ContMDiffAt (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ (fun y : RoundBall.Source (m+1) => g y.val) z :=
    sg.contMDiffAt.comp z (RoundBall.contMDiff_coe (m+1)).contMDiffAt
  refine comp.congr_of_eventuallyEq ?_
  have pull : Tendsto (Subtype.val : RoundBall.Source (m+1) → V) (𝓝 z)
      (𝓝[closedBall (0:V) 1] z.val) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_subtype_val.continuousAt (Eventually.of_forall fun y => y.property)
  filter_upwards [pull.eventually eq] with y hy
  rw [←transitionPoint_coe]
  exact hy

end Germs

/-- Two matchings of one attachment onto the reference, each normalized on
the collars of the same open face charts at its own width and depth. The
transition between the two identifications of the attachment with the
closed unit ball is a diffeomorphism of the closed unit ball. Near each
placed attaching face it is one linear isometry fixing the axis, on the
intersection of the closed ball with an open set of the ambient space
containing the whole closed placed face. -/
theorem ball_structure_independent_of_matching {F H : Bool → E → S}
    {M₁ M₂ : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)} {ε₁ δ₁ ε₂ δ₂ : ℝ}
    (N₁ : M₁.Normalized ε₁ δ₁) (N₂ : M₂.Normalized ε₂ δ₂) :
    ∃ (Ψ : Diffeomorph (𝓡∂ (m+1)) (𝓡∂ (m+1)) (RoundBall.Source (m+1))
        (RoundBall.Source (m+1)) ∞)
      (R : Bool → Ambient (m+1) ≃ₗᵢ[ℝ] Ambient (m+1)),
      (∀ q, M₂.ballHomeomorph q = Ψ (M₁.ballHomeomorph q)) ∧
      (∀ i, R i (refPole m).val = (refPole m).val) ∧
      ∀ i, ∃ U : Set V, IsOpen U ∧ placedFace m i ⊆ U ∧
        ∀ z : RoundBall.Source (m+1), z.val ∈ U → (Ψ z : V) = R i z.val := by
  obtain ⟨ε₀,hε₀,dom₀⟩ := exists_closedBall_subset_of_isOpen (isOpen_nearDomain (m:=m))
    closedBall_subset_nearDomain
  have hε : 0 < min (min ε₁ ε₂) ε₀ := lt_min (lt_min N₁.ε_pos N₂.ε_pos) hε₀
  have hδ : 0 < min δ₁ δ₂ := lt_min N₁.δ_pos N₂.δ_pos
  have K₁ := N₁.mono hε ((min_le_left _ _).trans (min_le_left _ _)) hδ (min_le_left _ _)
  have K₂ := N₂.mono hε ((min_le_left _ _).trans (min_le_right _ _)) hδ (min_le_right _ _)
  have dom : closedBall (0:E) (1+min (min ε₁ ε₂) ε₀) ⊆ nearDomain m :=
    (closedBall_subset_closedBall (by linarith [min_le_right (min ε₁ ε₂) ε₀])).trans dom₀
  obtain ⟨R,fix,nbhd⟩ := transitionPoint_eq_isometry_near_faces K₁ K₂ dom
  let Ψ : Diffeomorph (𝓡∂ (m+1)) (𝓡∂ (m+1)) (RoundBall.Source (m+1))
      (RoundBall.Source (m+1)) ∞ :=
    { toEquiv := (ballTransition M₁ M₂).toEquiv
      contMDiff_toFun := contMDiff_ballTransition K₁ K₂ dom
      contMDiff_invFun := contMDiff_ballTransition K₂ K₁ dom }
  refine ⟨Ψ,R,?_,fix,?_⟩
  · intro q
    change M₂.ballHomeomorph q = M₂.ballHomeomorph (M₁.ballHomeomorph.symm (M₁.ballHomeomorph q))
    rw [Homeomorph.symm_apply_apply]
  · intro i
    obtain ⟨U,oU,sub,eq⟩ := nbhd i
    refine ⟨U,oU,sub,fun z hz => ?_⟩
    change (ballTransition M₁ M₂ z).val = _
    rw [←transitionPoint_coe]
    exact eq z.val ⟨hz,z.property⟩

/-- Normalized matchings exist for every pair of prescribed open face charts
with disjoint closed middle faces, with any smooth hole strictly inside each
end sent onto any smooth model hole strictly inside the reference end. Two
choices of holes give two normalized matchings on the same charts, to which
`ball_structure_independent_of_matching` applies. -/
theorem exists_normalized_matching [NeZero m] (F H : Bool → E → S)
    (chartF : ∀ i, ∃ U, OpenFaceChartOn (F i) U) (chartH : ∀ i, ∃ U, OpenFaceChartOn (H i) U)
    (apartF : Disjoint (range fun x : RoundBall.Source m => F false x.val)
      (range fun x : RoundBall.Source m => F true x.val))
    (X Y : Bool → SmoothDiskEmbedding (m+1))
    (insideX : ∀ i, (X i).image ⊆ ball (0:V) 1) (insideY : ∀ i, (Y i).image ⊆ ball (0:V) 1) :
    ∃ (ε δ : ℝ) (M : BallMatch (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
        (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m)),
      M.Normalized ε δ ∧ (∀ x, ‖M.A x‖ = ‖x‖) ∧ ∀ i, M.C i '' (X i).image = (Y i).image := by
  have charts : ∀ u ∈ [F,refMiddleChart m,H,refEndChart m], ∀ i,
      ∃ U, OpenFaceChartOn (u i) U := by
    intro u hu i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact chartF i
    · exact refMiddleChart_openFaceChart i
    · exact chartH i
    · exact refEndChart_openFaceChart i
  obtain ⟨ε,δ,M,hε,hδ,δle,normA,-,holes,-,-,-,-,-,radial,-⟩ :=
    punctured_attachment_homeomorph_of_open_charts
      (fun i (x : RoundBall.Source m) => F i x.val) (refMiddle m)
      (fun i (x : RoundBall.Source m) => H i x.val) (refEnd m) F (refMiddleChart m) H
      (refEndChart m) (fun i x => ⟨rfl,rfl,rfl,rfl⟩) charts apartF refMiddle_disjoint X Y
      insideX insideY
  exact ⟨ε,δ,M,⟨hε,hδ,by linarith,radial⟩,normA,holes⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.transitionPoint_eq_isometry_near_faces,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.transitionPoint_smooth_germ,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.contMDiff_ballTransition,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.ball_structure_independent_of_matching] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
