import ExtendibilityPaper.SectionNine.BridgeCapOriginalFilletZone
import ExtendibilityPaper.SectionNine.BridgeCapMaterialEndpoint

/-! The physical map of the localized rounded body, glued from the actual
maps of the two annuli and of the tube.

The body is the rounded disk of `StandardAttachment.rounded_disk`, with
its rounding inside a closed zone around the two rims, minus the interiors
of the two labeled holes. On the cap pieces the physical map is the
inverse annular chart, so a material point of a physical shell goes to
that shell point. Elsewhere it is the given tube map in the handle
coordinate. The tube map agrees with the collar charts on the seam over
the closed unit disk, and this is the only relation used to glue.

The two definitions agree wherever both apply to a point of the body.
Hence near every point of the body the glued map equals one smooth map
with injective derivative, although the tube map and the annular charts
are unrelated past the wall of the handle.

The handle cylinder lies in the source of the handle chart. This is
derived from the round normal form by connectedness of the cylinder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}

/-- The closed parameter cylinder of the handle. -/
abbrev handleCylinder (m : ℕ) : Set (ℝ × Ambient m) := Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1

/-- A smooth invertible chart has injective derivative on its source. -/
theorem chart_fderiv_injective {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : OpenPartialHomeomorph E₁ E₂)
    (se : ContDiffOn ℝ ∞ e e.source) (si : ContDiffOn ℝ ∞ e.symm e.target) {x : E₁}
    (hx : x∈e.source) : Injective (fderiv ℝ e x) := by
  have de := (se.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)
  have di := (si.contDiffAt (e.open_target.mem_nhds (e.map_source hx))).differentiableAt (by simp)
  have near : e.symm ∘ e =ᶠ[𝓝 x] id :=
    mem_of_superset (e.open_source.mem_nhds hx) (fun _ h => e.left_inv h)
  have der := (di.hasFDerivAt.comp x de.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq near)
  intro v w eq
  have undo (z : E₁) := congrArg (fun D : E₁ →L[ℝ] E₁ => D z) der
  exact (undo v).symm.trans ((congrArg (fderiv ℝ e.symm (e x)) eq).trans (undo w))

section Attachment
variable {S : StandardAttachment F G c}

/-- The handle cylinder lies in the source of the handle chart. -/
theorem StandardAttachment.Round.cylinder_source (round : S.Round) :
    handleCylinder m ⊆ S.tubeChart.source := by
  have pre : IsPreconnected (handleCylinder m) :=
    ((convex_Icc (-1:ℝ) 1).prod (convex_closedBall (0:Ambient m) 1)).isPreconnected
  apply pre.subset_of_closure_inter_subset S.tubeChart.open_source
  · have cyl0 : ((0:ℝ),(0:Ambient m))∈handleCylinder m :=
      ⟨⟨by norm_num,by norm_num⟩,by simp⟩
    have tgt := S.tube_target (round.handle_inside ⟨_,cyl0,rfl⟩)
    have qs := S.tubeChart.map_target tgt
    have eq : physicalHandle (S.tubeChart.symm (physicalHandle ((0:ℝ),(0:Ambient m))))=
        physicalHandle ((0:ℝ),(0:Ambient m)) :=
      (S.handle_map qs).symm.trans (S.tubeChart.right_inv tgt)
    have zero : physicalHandle ((0:ℝ),(0:Ambient m))=(0,0) := by simp [physicalHandle]
    generalize S.tubeChart.symm (physicalHandle ((0:ℝ),(0:Ambient m)))=q at qs eq
    rw [zero] at eq
    have first : q.1*lengthAt ‖q.2‖=0 := congrArg Prod.fst eq
    have len : 2≤lengthAt ‖q.2‖ := by
      change 2≤4-2/(1+‖q.2‖^2)
      have : 2/(1+‖q.2‖^2)≤2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg ‖q.2‖])
      linarith
    have q1 : q.1=0 := (mul_eq_zero.mp first).resolve_right (by linarith)
    have second : (2/(1+‖q.2‖^2)+(1-q.1^2)) • q.2=0 := congrArg Prod.snd eq
    have scalar : 0<2/(1+‖q.2‖^2)+(1-q.1^2) := by
      rw [q1]
      have : 0<2/(1+‖q.2‖^2) := by positivity
      linarith
    have q2 : q.2=0 := (smul_eq_zero.mp second).resolve_left scalar.ne'
    have origin : q=(0,0) := Prod.ext q1 q2
    exact ⟨(0,0),cyl0,origin ▸ qs⟩
  · rintro q ⟨cl,hq⟩
    have tgt := S.tube_target (round.handle_inside ⟨q,hq,rfl⟩)
    have cont : ContinuousAt (fun x => S.tubeChart.symm (physicalHandle x)) q :=
      ContinuousAt.comp (g:=S.tubeChart.symm) (S.tubeChart.continuousAt_symm tgt)
        smooth_physicalHandle.continuous.continuousAt
    have freq : ∃ᶠ x in 𝓝 q, S.tubeChart.symm (physicalHandle x)=id x :=
      (mem_closure_iff_frequently.mp cl).mono fun x hx => by
        rw [←S.handle_map hx]; exact S.tubeChart.left_inv hx
    have eq : S.tubeChart.symm (physicalHandle q)=q :=
      tendsto_nhds_unique_of_frequently_eq cont tendsto_id freq
    exact eq ▸ S.tubeChart.map_target tgt

/-- The handle chart recovers the handle coordinate on the cylinder. -/
theorem StandardAttachment.Round.handle_coordinate (round : S.Round) {q : ℝ × Ambient m}
    (hq : q∈handleCylinder m) : S.tubeChart.symm (physicalHandle q)=q := by
  rw [←S.handle_map (round.cylinder_source hq)]
  exact S.tubeChart.left_inv (round.cylinder_source hq)

/-- Each filled cap is the round unit ball at its port. -/
theorem StandardAttachment.Round.mem_ball_iff (round : S.Round) (i : Bool) (p : ℝ × Ambient m) :
    p∈S.placement i '' closedBall 0 1 ↔ (p.1-3*portSign i)^2+‖p.2‖^2≤1 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (round.round_cap i z).mpr hz
  · intro h
    refine ⟨(S.placement i).symm p,(round.round_cap i _).mp ?_,(S.placement i).apply_symm_apply p⟩
    rw [(S.placement i).apply_symm_apply]
    exact h

/-- The cap-and-handle body consists of the handle and the two filled
caps. -/
theorem StandardAttachment.Round.handleBody_subset (round : S.Round) :
    handleBody m ⊆ physicalHandle '' handleCylinder m ∪
      (S.placement false '' closedBall 0 1 ∪ S.placement true '' closedBall 0 1) := by
  rintro p (h|h)
  · exact Or.inl h
  · change (|p.1|-3)^2+‖p.2‖^2≤1 at h
    by_cases sign : 0≤p.1
    · refine Or.inr (Or.inr ((round.mem_ball_iff true p).mpr ?_))
      rw [portSign_true,mul_one]
      rwa [abs_of_nonneg sign] at h
    · refine Or.inr (Or.inl ((round.mem_ball_iff false p).mpr ?_))
      rw [portSign_false]
      rw [abs_of_neg (lt_of_not_ge sign)] at h
      linarith only [h,show (-p.1-3)^2=(p.1-3*(-1))^2 by ring]

/-- The open cap piece on which the inverse annular chart is used. -/
def StandardAttachment.capPiece (S : StandardAttachment F G c) (i : Bool) : Set (ℝ × Ambient m) :=
  S.capOpen i ∩ (S.annulus i).target

theorem StandardAttachment.isOpen_capPiece (S : StandardAttachment F G c) (i : Bool) :
    IsOpen (S.capPiece i) := (S.open_cap i).inter (S.annulus i).open_target

theorem StandardAttachment.disjoint_capPiece (S : StandardAttachment F G c) :
    Disjoint (S.capPiece false) (S.capPiece true) :=
  S.cap_disjoint.mono inter_subset_left inter_subset_left

/-- The material shell of a filled cap is the annular image of the
physical shell, and lies in the cap piece. -/
theorem StandardAttachment.shell_piece (S : StandardAttachment F G c) (i : Bool) :
    S.placement i '' closedBall 0 1 \ interior (S.hole i) ⊆ S.capPiece i := by
  intro y hy
  have im : y∈S.annulus i '' ((F i).image \ interior (G i).image) := by
    rw [S.shell_image]; exact hy
  obtain ⟨z,hz,rfl⟩ := im
  exact ⟨S.filled_cap_inside i hy.1,(S.annulus i).map_source (S.shell_source i hz)⟩

/-- The two rims lie in the cap pieces. -/
theorem StandardAttachment.Round.rims_capPiece (round : S.Round) :
    attachingRims m ⊆ S.capPiece false ∪ S.capPiece true := by
  rintro p ⟨ht,hx⟩
  have unit : ‖p.2‖=1 := mem_sphere_zero_iff_norm.mp hx
  have notHole (i : Bool) (three : |p.1|=3) : p∉interior (S.hole i) := by
    intro h
    have away := (S.holes_away i (interior_subset h)).1
    linarith
  rcases ht with h|h
  · have h' : p.1= -3 := h
    refine Or.inl (S.shell_piece false ⟨(round.mem_ball_iff false p).mpr ?_,
      notHole false (by rw [h']; norm_num)⟩)
    rw [portSign_false,h',unit]; norm_num
  · have h' : p.1=3 := h
    refine Or.inr (S.shell_piece true ⟨(round.mem_ball_iff true p).mpr ?_,
      notHole true (by rw [h']; norm_num)⟩)
    rw [portSign_true,h',unit]; norm_num

end Attachment

/-- The actual map of the tube in its cylinder coordinate. It is smooth,
regular on the closed cylinder, and equal to the collar charts on the seam
over the closed unit disk. It need not be injective. -/
structure PhysicalTube (S : StandardAttachment F G c) where
  map : ℝ × Ambient m → Ambient (m+1)
  smooth : ContDiff ℝ ∞ map
  regular : ∀ q∈handleCylinder m, Injective (fderiv ℝ map q)
  collar : ∀ i, ∀ p∈S.seam i, p.2∈closedBall (0:Ambient m) 1 →
    c i p=map (portSign i*(1+p.1),p.2)

namespace PhysicalTube
variable {S : StandardAttachment F G c} (T : PhysicalTube S)

open Classical in
/-- The glued physical map on the material atlas. -/
def glue (y : ℝ × Ambient m) : Ambient (m+1) :=
  if y∈S.capPiece false then (S.annulus false).symm y
  else if y∈S.capPiece true then (S.annulus true).symm y
  else T.map (S.tubeChart.symm y)

theorem glue_cap (i : Bool) {y : ℝ × Ambient m} (hy : y∈S.capPiece i) :
    T.glue y=(S.annulus i).symm y := by
  cases i
  · simp only [glue,ite_eq_left hy]
  · have out : y∉S.capPiece false := fun h => disjoint_left.mp S.disjoint_capPiece h hy
    simp only [glue,ite_eq_right out,ite_eq_left hy]

/-- A material point of a physical shell is sent to that shell point. -/
theorem glue_annulus (i : Bool) {z : Ambient (m+1)} (hz : z∈(S.annulus i).source)
    (hy : S.annulus i z∈S.capPiece i) : T.glue (S.annulus i z)=z := by
  rw [T.glue_cap i hy]
  exact (S.annulus i).left_inv hz

/-- On the overlap of a cap piece with the handle the inverse annular
chart is the tube map. -/
theorem annulus_symm_handle (round : S.Round) (i : Bool) {q : ℝ × Ambient m}
    (hq : q∈handleCylinder m) (hy : physicalHandle q∈S.capPiece i) :
    (S.annulus i).symm (physicalHandle q)=T.map q := by
  obtain ⟨p,hp,_,right⟩ := S.overlap i (physicalHandle q)
    ⟨hy.1,round.handle_inside ⟨q,hq,rfl⟩⟩
  rw [round.handle_coordinate hq] at right
  have unitBall : p.2∈closedBall (0:Ambient m) 1 := by
    have h := congrArg Prod.snd right
    change q.2=p.2 at h
    rw [←h]; exact hq.2
  obtain ⟨src,val⟩ := S.material_end i p hp unitBall
  rw [←right] at val
  rw [←val,(S.annulus i).left_inv src,T.collar i p hp unitBall,←right]

/-- On the handle the glued map is the tube map in the cylinder
coordinate. -/
theorem glue_handle (round : S.Round) {q : ℝ × Ambient m} (hq : q∈handleCylinder m) :
    T.glue (physicalHandle q)=T.map q := by
  by_cases h₀ : physicalHandle q∈S.capPiece false
  · rw [T.glue_cap false h₀,T.annulus_symm_handle round false hq h₀]
  · by_cases h₁ : physicalHandle q∈S.capPiece true
    · rw [T.glue_cap true h₁,T.annulus_symm_handle round true hq h₁]
    · simp only [glue,ite_eq_right h₀,ite_eq_right h₁]
      rw [round.handle_coordinate hq]

end PhysicalTube

/-- A rounding of the cap-and-handle body localized in a closed zone
inside the two cap pieces. The rounded body is the image of the closed
unit ball under an ambient diffeomorphism and contains both labeled holes
in its interior. -/
structure RimRounding (S : StandardAttachment F G c) where
  disk : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m)
  zone : Set (ℝ × Ambient m)
  closed_zone : IsClosed zone
  zone_caps : zone ⊆ S.capPiece false ∪ S.capPiece true
  agree : ∀ p∉zone, (p∈disk '' closedBall 0 1 ↔ p∈handleBody m)
  inside : ∀ i, S.hole i ⊆ interior (disk '' closedBall 0 1)

namespace RimRounding
variable {S : StandardAttachment F G c}

/-- The rounded capped body. -/
def capped (R : RimRounding S) : Set (ℝ × Ambient m) := R.disk '' closedBall 0 1

/-- The rounded body with the interiors of the two labeled holes removed.
This is the material position of the source. -/
def body (R : RimRounding S) : Set (ℝ × Ambient m) :=
  R.capped \ (interior (S.hole false) ∪ interior (S.hole true))

/-- A rounding localized in any prescribed neighborhood of the two rims,
with the shape of `StandardAttachment.rounded_disk`. -/
theorem exists_in [NeZero m] (round : S.Round) (U : Set (ℝ × Ambient m)) (op : IsOpen U)
    (rims : attachingRims m ⊆ U) : ∃ R : RimRounding S, R.zone ⊆ U := by
  have compact : IsCompact (attachingRims m) :=
    (Set.toFinite ({-3,3}:Set ℝ)).isCompact.prod (isCompact_sphere _ _)
  have openO : IsOpen ((S.capPiece false ∪ S.capPiece true) ∩ U) :=
    ((S.isOpen_capPiece false).union (S.isOpen_capPiece true)).inter op
  obtain ⟨δ,pos,sub⟩ := compact.exists_cthickening_subset_open openO
    (subset_inter round.rims_capPiece rims)
  obtain ⟨D,_,agree,inside,_⟩ := S.rounded_disk (thickening δ (attachingRims m))
    isOpen_thickening (self_subset_thickening pos _)
  exact ⟨⟨D,cthickening δ (attachingRims m),isClosed_cthickening,sub.trans inter_subset_left,
    fun p hp => agree p fun h => hp (thickening_subset_cthickening _ _ h),inside⟩,
    sub.trans inter_subset_right⟩

variable (R : RimRounding S)

/-- A point of the body lies in a cap piece, or it is a handle point
outside the rounding zone and outside both filled caps. -/
theorem body_cases (round : S.Round) {y : ℝ × Ambient m} (hy : y∈R.body) :
    (∃ i, y∈S.capPiece i) ∨ (y∉R.zone ∧ y∉S.placement false '' closedBall 0 1 ∧
      y∉S.placement true '' closedBall 0 1 ∧ ∃ q∈handleCylinder m, physicalHandle q=y) := by
  by_cases hz : y∈R.zone
  · rcases R.zone_caps hz with h|h
    · exact Or.inl ⟨false,h⟩
    · exact Or.inl ⟨true,h⟩
  · have notHole (i : Bool) : y∉interior (S.hole i) := by
      intro h
      cases i
      · exact hy.2 (Or.inl h)
      · exact hy.2 (Or.inr h)
    by_cases b₀ : y∈S.placement false '' closedBall 0 1
    · exact Or.inl ⟨false,S.shell_piece false ⟨b₀,notHole false⟩⟩
    · by_cases b₁ : y∈S.placement true '' closedBall 0 1
      · exact Or.inl ⟨true,S.shell_piece true ⟨b₁,notHole true⟩⟩
      · rcases round.handleBody_subset ((R.agree y hz).mp hy.1) with ⟨q,hq,eq⟩|h|h
        · exact Or.inr ⟨hz,b₀,b₁,q,hq,eq⟩
        · exact (b₀ h).elim
        · exact (b₁ h).elim

/-- Near every point of the body the glued physical map is one smooth map
with injective derivative. -/
theorem local_piece (round : S.Round) (T : PhysicalTube S) {y₀ : ℝ × Ambient m}
    (hy₀ : y₀∈R.body) :
    ∃ (W : Set (ℝ × Ambient m)) (Ψ : ℝ × Ambient m → Ambient (m+1)), IsOpen W ∧ y₀∈W ∧
      ContDiffOn ℝ ∞ Ψ W ∧ ∀ y∈W ∩ R.body, T.glue y=Ψ y ∧ Injective (fderiv ℝ Ψ y) := by
  rcases R.body_cases round hy₀ with ⟨i,hi⟩|⟨hz,b₀,b₁,q₀,hq₀,eq₀⟩
  · refine ⟨S.capPiece i,(S.annulus i).symm,S.isOpen_capPiece i,hi,
      (S.smooth_annulus_inverse i).mono inter_subset_right,fun y hy => ⟨T.glue_cap i hy.1,?_⟩⟩
    exact chart_fderiv_injective (S.annulus i).symm (S.smooth_annulus_inverse i)
      (by simpa using S.smooth_annulus i) hy.1.2
  · let W : Set (ℝ × Ambient m) := S.tubeOpen ∩ R.zoneᶜ ∩
      ((S.placement false '' closedBall 0 1)ᶜ ∩ (S.placement true '' closedBall 0 1)ᶜ)
    have closedBall' (i : Bool) : IsClosed (S.placement i '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image (S.placement i).continuous).isClosed
    have openW : IsOpen W := (S.open_tube.inter R.closed_zone.isOpen_compl).inter
      ((closedBall' false).isOpen_compl.inter (closedBall' true).isOpen_compl)
    have target : W ⊆ S.tubeChart.target := fun y hy => S.tube_target hy.1.1
    refine ⟨W,fun y => T.map (S.tubeChart.symm y),openW,
      ⟨⟨eq₀ ▸ round.handle_inside ⟨q₀,hq₀,rfl⟩,hz⟩,b₀,b₁⟩,
      T.smooth.comp_contDiffOn (S.smooth_tube_inverse.mono target),?_⟩
    rintro y ⟨hW,hy⟩
    have handle : ∃ q∈handleCylinder m, physicalHandle q=y := by
      rcases round.handleBody_subset ((R.agree y hW.1.2).mp hy.1) with h|h|h
      · exact h
      · exact (hW.2.1 h).elim
      · exact (hW.2.2 h).elim
    obtain ⟨q,hq,rfl⟩ := handle
    refine ⟨?_,?_⟩
    · change T.glue (physicalHandle q)=T.map (S.tubeChart.symm (physicalHandle q))
      rw [T.glue_handle round hq,round.handle_coordinate hq]
    · have dsymm : DifferentiableAt ℝ S.tubeChart.symm (physicalHandle q) :=
        (S.smooth_tube_inverse.contDiffAt (S.tubeChart.open_target.mem_nhds (target hW))).differentiableAt
          (by simp)
      have dmap : DifferentiableAt ℝ T.map (S.tubeChart.symm (physicalHandle q)) :=
        T.smooth.contDiffAt.differentiableAt (by simp)
      change Injective (fderiv ℝ (T.map ∘ S.tubeChart.symm) (physicalHandle q))
      rw [fderiv_comp _ dmap dsymm]
      have inner : Injective (fderiv ℝ S.tubeChart.symm (physicalHandle q)) :=
        chart_fderiv_injective S.tubeChart.symm S.smooth_tube_inverse
          (by simpa using S.smooth_tube) (target hW)
      have outer : Injective (fderiv ℝ T.map (S.tubeChart.symm (physicalHandle q))) := by
        rw [round.handle_coordinate hq]; exact T.regular q hq
      exact outer.comp inner

end RimRounding
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.cylinder_source,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardAttachment.Round.handleBody_subset,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.PhysicalTube.annulus_symm_handle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.PhysicalTube.glue_handle,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimRounding.exists_in,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimRounding.body_cases,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimRounding.local_piece] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
