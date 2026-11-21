import ExtendibilityPaper.SectionNine.BridgeCapOriginalFillet
import ExtendibilityPaper.SectionNine.BridgeHandleUnmarkedRecognition

/-! The capped body of a handle attachment with added fillets.

The source is a `FilletAttachment`: two closed annular pieces, an open tube
with its cylinder coordinate, and a compact added piece at each rim. The
added piece is located only by the rim zone of the standard attachment, so
it may lie outside the unit cylinder of the tube, inside it, or in the cap.
Each annular piece is a full standard annulus.

The material position of an added point is its annular coordinate. By the
overlap relation of the standard attachment it is a point of the extended
handle chart, and every cylinder point over it is shallow.

The capped body is the union of the two round caps, the two fillet images
and the tube image. The two labeled holes lie in its interior and removing
their interiors returns the material image. The capped body differs from
the unrounded cap-and-handle union only on the fillet images, where
material may have been added, and on the image of the part of the open
cylinder which the tube does not fill, where material is absent. No sign
is assumed for either set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

/-- Sheets whose capped set is a disk containing both labeled holes in its
interior, with the puncture identity, give the unmarked presentation of
the source. -/
theorem MaterialSheets.puncturedPresentation_of_disk [NeZero m] (L : MaterialSheets S f)
    (punct : L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied)
    (inside : ∀ i, S.hole i ⊆ interior L.capped)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=L.capped) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  let v := RoundBall.e0 (m+1)
  have unit : ‖v‖=1 := RoundBall.norm_e0 (m+1)
  have vneg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨Z,body⟩ := disk
  obtain ⟨W,cut,_⟩ := S.identify_rounded_source Z body inside v (-v) unit.le vneg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  have cut' : W '' L.occupied=roundSource v (-v) (1/4) := by
    rw [←punct]
    exact cut
  obtain ⟨h,sh,regular,ih,im,_,_⟩ := L.realize
  let g := W ∘ h
  have sg : ContMDiff (𝓡∂ (m+1)) (𝓡 (m+1)) ∞ g := W.contMDiff.comp sh
  let k : ImmersedRegion (m+1) M N := ⟨f.boundary,⟨g,sg⟩,fun x => by
    have undo : W.symm ∘ g=h := funext fun y => W.symm_apply_apply (h y)
    have eq := mfderiv_comp x (W.symm.contMDiff.mdifferentiableAt (by simp))
      (sg.mdifferentiableAt (by simp))
    rw [undo] at eq
    intro a b same
    apply regular x
    rw [eq]
    exact congrArg (mfderiv (𝓡 (m+1)) 𝓘(ℝ,ℝ × Ambient m) W.symm (g x)) same⟩
  have model : range k.map=roundSource v (-v) (1/4) := by
    change range (W ∘ h)=_
    rw [range_comp,im]
    exact cut'
  exact ⟨puncturedPresentationOfRoundSource k (W.injective.comp ih) unit.le vneg sep
    (by norm_num) (by norm_num) model⟩

namespace FilletAttachment

/-- The material position of the added piece at the rim `i`. -/
def filletImage (B : FilletAttachment S f) (i : Bool) : Set (ℝ × Ambient m) :=
  (S.annulus i ∘ f.map) '' B.fil i

/-- The tube drawn through its own cylinder coordinate. -/
def tubeImage (B : FilletAttachment S f) : Set (ℝ × Ambient m) :=
  physicalHandle '' (B.coord '' B.tube)

/-- The image of the part of the open cylinder which the tube does not
fill. -/
def missingImage (B : FilletAttachment S f) : Set (ℝ × Ambient m) :=
  physicalHandle '' ((Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) \ B.coord '' B.tube)

/-- The capped body: the two round caps, the two fillet images and the
tube image. -/
def cappedBody (B : FilletAttachment S f) : Set (ℝ × Ambient m) :=
  (roundCaps m ∪ (B.filletImage false ∪ B.filletImage true)) ∪ B.tubeImage

/-- A fillet image lies in the cap chart and in the handle chart of its
end, off the deep part of the handle. -/
theorem filletImage_subset (B : FilletAttachment S f) (i : Bool) :
    B.filletImage i ⊆ S.capOpen i ∩ S.tubeOpen ∩ (deepHandle m B.depth i)ᶜ := by
  rintro _ ⟨x,hx,rfl⟩
  exact (B.fil_zone i hx).2

/-- The overlap relation of the standard attachment at a fillet point. Its
material position is the physical handle at an extended cylinder point,
which may lie outside the unit cylinder or beyond the port. -/
theorem filletImage_coordinate (B : FilletAttachment S f) (i : Bool) {y : ℝ × Ambient m}
    (hy : y∈B.filletImage i) :
    ∃ p∈S.seam i, (S.placement i).symm y=S.collar i p ∧
      y=physicalHandle (portSign i*(1+p.1),p.2) := by
  have zone := B.filletImage_subset i hy
  obtain ⟨p,hp,left,right⟩ := S.overlap i y zone.1
  have tgt : y∈S.tubeChart.target := S.tube_target zone.1.2
  refine ⟨p,hp,left,?_⟩
  rw [←right,←S.handle_map (S.tubeChart.map_target tgt),S.tubeChart.right_inv tgt]

/-- Every point of the closed cylinder over a fillet point is shallow. -/
theorem filletImage_shallow (B : FilletAttachment S f) (i : Bool) {y : ℝ × Ambient m}
    (hy : y∈B.filletImage i) {q : ℝ × Ambient m}
    (hq : q∈Icc (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1) (eq : physicalHandle q=y) :
    1-B.depth<portSign i*q.1 := by
  by_contra deep
  exact (B.filletImage_subset i hy).2 ⟨q,⟨hq,not_lt.mp deep⟩,eq⟩

/-- A fillet image stays below the height of the labeled holes. -/
theorem filletImage_height (B : FilletAttachment S f) (i : Bool) {y : ℝ × Ambient m}
    (hy : y∈B.filletImage i) : |y.1|<3+1/4 :=
  S.tube_band y (B.filletImage_subset i hy).1.2

/-- The tube of a fillet attachment misses both filled caps. -/
theorem tube_not_mem_cap (B : FilletAttachment S f) (round : S.Round) {y : M} (hy : y∈B.tube)
    (i : Bool) : physicalHandle (B.coord y)∉S.placement i '' closedBall 0 1 := by
  intro h
  have cyl := B.cylinder hy
  have port := (round.handle_ball i ⟨Ioo_subset_Icc_self cyl.1,cyl.2⟩).mp h
  have below := portSign_mul_lt i cyl.1
  rw [port,portSign_mul_self] at below
  exact lt_irrefl _ below

/-- The capped body lies in the cap-and-handle union together with the
two fillet images. -/
theorem cappedBody_subset (B : FilletAttachment S f) :
    B.cappedBody ⊆ handleBody m ∪ (B.filletImage false ∪ B.filletImage true) := by
  rintro p ((hp|hp)|hp)
  · rw [roundCaps_eq] at hp
    exact Or.inl (Or.inr hp)
  · exact Or.inr hp
  · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := hp
    have cyl := B.cylinder hy
    exact Or.inl (Or.inl ⟨_,⟨Ioo_subset_Icc_self cyl.1,cyl.2⟩,rfl⟩)

/-- The cap-and-handle union lies in the capped body together with the
image of the unfilled part of the open cylinder. -/
theorem handleBody_subset (B : FilletAttachment S f) :
    handleBody m ⊆ B.cappedBody ∪ B.missingImage := by
  rintro p (⟨q,⟨hu,hx⟩,rfl⟩|cap)
  · have meet := physicalHandle_meets_caps (u:=q.1) (x:=q.2) (abs_le.mpr ⟨hu.1,hu.2⟩)
      (mem_closedBall_zero_iff.mp hx)
    by_cases top : q.1=1
    · have ball := meet.1.mpr top
      refine Or.inl (Or.inl (Or.inl ⟨true,?_⟩))
      rw [portSign_true,mul_one]
      exact ball
    by_cases bot : q.1= -1
    · have ball := meet.2.mpr bot
      refine Or.inl (Or.inl (Or.inl ⟨false,?_⟩))
      rw [portSign_false,show (physicalHandle q).1-3*(-1)=(physicalHandle q).1+3 by ring]
      exact ball
    have inner : q∈Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1 :=
      ⟨⟨lt_of_le_of_ne hu.1 (Ne.symm bot),lt_of_le_of_ne hu.2 top⟩,hx⟩
    by_cases filled : q∈B.coord '' B.tube
    · exact Or.inl (Or.inr ⟨q,filled,rfl⟩)
    · exact Or.inr ⟨q,⟨inner,filled⟩,rfl⟩
  · refine Or.inl (Or.inl (Or.inl ?_))
    rw [roundCaps_eq]
    exact cap

/-- Off the two fillet images and off the image of the unfilled part of
the cylinder, the capped body is the cap-and-handle union. -/
theorem cappedBody_agree (B : FilletAttachment S f) {p : ℝ × Ambient m}
    (noFillet : p∉B.filletImage false ∪ B.filletImage true) (filled : p∉B.missingImage) :
    p∈B.cappedBody ↔ p∈handleBody m :=
  ⟨fun h => (B.cappedBody_subset h).resolve_right noFillet,
    fun h => (B.handleBody_subset h).resolve_right filled⟩

/-- Material sheets of a fillet attachment with full standard annuli.
Their capped set is the capped body, the two labeled holes lie in its
interior, and removing the interiors of the holes gives back the material
image. Neither boundary labels nor connectedness of the source enter, and
the added pieces are arbitrary within the rim zones. -/
theorem exists_full_sheets [NeZero m] [T2Space M] [CompactSpace M] (B : FilletAttachment S f)
    (round : S.Round) (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i) :
    ∃ L : MaterialSheets S f, L.capped=B.cappedBody ∧
      L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied ∧
      (∀ i, S.hole i ⊆ interior L.capped) ∧
      L.occupied=((S.placement false '' closedBall 0 1 \ interior (S.hole false) ∪
        S.placement true '' closedBall 0 1 \ interior (S.hole true)) ∪
        (B.filletImage false ∪ B.filletImage true)) ∪ B.tubeImage := by
  obtain ⟨L,_,_,_,_,_,_,occ⟩ := B.exists_sheets round
  let cap (i : Bool) : Set (ℝ × Ambient m) := S.placement i '' closedBall 0 1
  have shell (i : Bool) : (S.annulus i ∘ f.map) '' (B.ann i ∪ B.fil i)=
      cap i \ interior (S.hole i) ∪ B.filletImage i := by
    rw [image_union]
    have whole : f.map '' B.ann i=(F i).image \ interior (G i).image :=
      Subset.antisymm (B.ann_shell i).image_subset (full i)
    rw [image_comp (S.annulus i) f.map (B.ann i),whole,S.shell_image i]
    rfl
  have holeSub (i : Bool) : S.hole i ⊆ cap i :=
    image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1))
  have occupied : L.occupied=((cap false \ interior (S.hole false) ∪
      cap true \ interior (S.hole true)) ∪ (B.filletImage false ∪ B.filletImage true)) ∪
      B.tubeImage := by
    rw [occ]
    change ((S.annulus false ∘ f.map) '' (B.ann false ∪ B.fil false) ∪
      (S.annulus true ∘ f.map) '' (B.ann true ∪ B.fil true)) ∪ B.tubeImage=_
    rw [shell false,shell true]
    ext x
    simp only [mem_union]
    tauto
  have capSub (i : Bool) : cap i ⊆ L.capped := by
    intro x hx
    by_cases hole : x∈S.hole i
    · exact Or.inr (by cases i; exact Or.inl hole; exact Or.inr hole)
    · have part : x∈cap i \ interior (S.hole i) := ⟨hx,fun h => hole (interior_subset h)⟩
      refine Or.inl ?_
      rw [occupied]
      exact Or.inl (Or.inl (by cases i; exact Or.inl part; exact Or.inr part))
  have capsEq : roundCaps m=cap false ∪ cap true := by
    ext p
    rw [mem_union]
    change _ ↔ p∈S.placement false '' closedBall 0 1 ∨ p∈S.placement true '' closedBall 0 1
    rw [round.cap_image false,round.cap_image true]
    constructor
    · rintro ⟨i,hi⟩
      cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  have cappedEq : L.capped=B.cappedBody := by
    apply Subset.antisymm
    · rintro x (hx|hx)
      · rw [occupied] at hx
        rcases hx with ((h|h)|h)|h
        · exact Or.inl (Or.inl (capsEq ▸ Or.inl h.1))
        · exact Or.inl (Or.inl (capsEq ▸ Or.inr h.1))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rcases hx with h|h
        · exact Or.inl (Or.inl (capsEq ▸ Or.inl (holeSub false h)))
        · exact Or.inl (Or.inl (capsEq ▸ Or.inr (holeSub true h)))
    · rintro x ((hx|hx)|hx)
      · rw [capsEq] at hx
        exact hx.elim (fun h => capSub false h) (fun h => capSub true h)
      · refine Or.inl ?_
        rw [occupied]
        exact Or.inl (Or.inr hx)
      · refine Or.inl ?_
        rw [occupied]
        exact Or.inr hx
  have distinct {i j : Bool} (ne : i≠j) : Disjoint (cap i) (cap j) := by
    have d := S.cap_disjoint
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact d.mono (S.filled_cap_inside false) (S.filled_cap_inside true)
    · exact d.symm.mono (S.filled_cap_inside true) (S.filled_cap_inside false)
    · exact (ne rfl).elim
  have avoid {x : ℝ × Ambient m} (hx : x∈L.occupied) (j : Bool) : x∉interior (S.hole j) := by
    intro hit
    have inHole : x∈S.hole j := interior_subset hit
    have inCap : x∈cap j := holeSub j inHole
    rw [occupied] at hx
    have piece (i : Bool) (h : x∈cap i \ interior (S.hole i)) : False := by
      by_cases same : i=j
      · exact h.2 (same ▸ hit)
      · exact disjoint_left.mp (distinct same) h.1 inCap
    have fillet (i : Bool) (h : x∈B.filletImage i) : False := by
      have low := B.filletImage_height i h
      have high := (S.holes_away j inHole).1
      linarith
    rcases hx with ((h|h)|(h|h))|h
    · exact piece false h
    · exact piece true h
    · exact fillet false h
    · exact fillet true h
    · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := h
      exact B.tube_not_mem_cap round hy j inCap
  refine ⟨L,cappedEq,?_,?_,occupied⟩
  · apply Subset.antisymm
    · rintro x ⟨hx|hx,out⟩
      · exact hx
      · have part (i : Bool) (h : x∈S.hole i) : x∈L.occupied := by
          rw [occupied]
          have mem : x∈cap i \ interior (S.hole i) :=
            ⟨holeSub i h,fun hi => out (by cases i; exact Or.inl hi; exact Or.inr hi)⟩
          exact Or.inl (Or.inl (by cases i; exact Or.inl mem; exact Or.inr mem))
        exact hx.elim (part false) (part true)
    · intro x hx
      exact ⟨Or.inl hx,fun h => h.elim (avoid hx false) (avoid hx true)⟩
  · intro i
    have openBall : IsOpen (S.placement i '' ball 0 1) :=
      (S.placement i).toHomeomorph.isOpenMap _ isOpen_ball
    refine (image_mono (closedBall_subset_ball (by norm_num : (1/2:ℝ)<1))).trans
      (interior_maximal ?_ openBall)
    exact (image_mono ball_subset_closedBall).trans (capSub i)

/-- The capped body of a full fillet attachment is compact. -/
theorem compact_cappedBody [NeZero m] [T2Space M] [CompactSpace M] (B : FilletAttachment S f)
    (round : S.Round) (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i) :
    IsCompact B.cappedBody := by
  obtain ⟨L,capped,_,_⟩ := B.exists_full_sheets round full
  rw [←capped]
  exact L.compact_capped

/-- A disk realization of the capped body of a full fillet attachment
gives the unmarked two-holed disk presentation of the source. -/
theorem puncturedPresentation_of_disk [NeZero m] [T2Space M] [CompactSpace M]
    (B : FilletAttachment S f) (round : S.Round)
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=B.cappedBody) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  obtain ⟨L,capped,punct,inside,_⟩ := B.exists_full_sheets round full
  obtain ⟨Z,body⟩ := disk
  exact L.puncturedPresentation_of_disk punct inside ⟨Z,body.trans capped.symm⟩

end FilletAttachment
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.MaterialSheets.puncturedPresentation_of_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.filletImage_coordinate,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.filletImage_shallow,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.cappedBody_agree,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.exists_full_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.compact_cappedBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.puncturedPresentation_of_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletAttachment.puncturedPresentation_of_disk
