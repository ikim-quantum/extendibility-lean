import ExtendibilityPaper.SectionNine.BridgeCapOriginalAttachmentCollar
import ExtendibilityPaper.SectionNine.BridgeCapLocalizedRoundSource
import ExtendibilityPaper.SectionNine.BridgeMaterialRecapping
import ExtendibilityPaper.SectionNine.BridgeCapMaterialPunctures

/-! The unmarked two-holed disk from the handle attachment of the source.

The source is given by its closed annular pieces, its open tube with a
cylinder coordinate, and the physical collar charts of the two attaching
faces, as in `CollarAttachment`. Each annular piece is a full standard
annulus: the immersion maps it onto the whole shell between its two nested
disks. No sheet chart, boundary label, marked annulus, puncture identity or
connectedness of the source is assumed.

For a full attachment the capped body in the handle chart is computed. It
is the union of the two round unit caps and of the tube drawn through its
own cylinder coordinate. The two labeled holes lie in its interior and
removing their interiors returns the material image. Hence a disk
realization of this one explicit set gives the unmarked presentation of the
source as a disk with two holes. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine

section Round
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace d) M] [TopologicalSpace N] [ChartedSpace (Geometry.Ambient (d-1)) N]
open ExtendibilityPaper.Geometry

/-- An embedding of the source onto the round two-hole region is an
unmarked presentation. -/
def puncturedPresentationOfRoundSource (k : ImmersedRegion d M N) (inj : Injective k.map)
    {u v : Ambient d} (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v) {r : ℝ} (hr : 0<r)
    (small : r<1/2) (model : range k.map=roundSource u v r) : PuncturedPresentation d M N where
  j := k
  injective := inj
  body := SmoothDiskEmbedding.round 0 3 (by norm_num)
  hole i := SmoothDiskEmbedding.round (if i then v else u) r hr
  inside i := by
    rw [SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image,
      interior_closedBall _ (by norm_num : (3:ℝ)≠0)]
    apply closedBall_subset_ball'
    rw [dist_zero_right]
    cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> linarith
  apart := by
    rw [SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image]
    apply closedBall_disjoint_closedBall
    simp only [Bool.false_eq_true,ite_false,ite_true]
    linarith
  occupied := by
    rw [model,SmoothDiskEmbedding.round_image,SmoothDiskEmbedding.round_image,
      SmoothDiskEmbedding.round_image,interior_closedBall _ hr.ne',interior_closedBall _ hr.ne']
    rfl

end Round

namespace CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m+1)) M]
  [TopologicalSpace N] [ChartedSpace (Ambient ((m+1)-1)) N]
variable {F G : Bool → SmoothDiskEmbedding (m+1)}
  {c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {f : ImmersedRegion (m+1) M N}

/-- The two round unit caps of the handle chart. -/
def roundCaps (m : ℕ) : Set (ℝ × Ambient m) := {p | ∃ i : Bool, (p.1-3*portSign i)^2+‖p.2‖^2≤1}

theorem roundCaps_eq : roundCaps m={p : ℝ × Ambient m | (|p.1|-3)^2+‖p.2‖^2≤1} := by
  ext p
  constructor
  · rintro ⟨i,hi⟩
    have key : (|p.1|-3)^2≤(p.1-3*portSign i)^2 := by
      cases i
      · have : (p.1-3*portSign false)^2=(p.1+3)^2 := by norm_num [portSign]
        rw [this]; nlinarith [neg_abs_le p.1,sq_abs p.1]
      · have : (p.1-3*portSign true)^2=(p.1-3)^2 := by norm_num [portSign]
        rw [this]; nlinarith [le_abs_self p.1,sq_abs p.1]
    change (|p.1|-3)^2+‖p.2‖^2≤1
    linarith
  · intro hp
    change (|p.1|-3)^2+‖p.2‖^2≤1 at hp
    by_cases sign : 0≤p.1
    · refine ⟨true,?_⟩
      have : (p.1-3*portSign true)^2=(|p.1|-3)^2 := by rw [abs_of_nonneg sign]; norm_num [portSign]
      rw [this]; exact hp
    · refine ⟨false,?_⟩
      have : (p.1-3*portSign false)^2=(|p.1|-3)^2 := by
        rw [abs_of_neg (lt_of_not_ge sign)]; norm_num [portSign]; ring
      rw [this]; exact hp

/-- In round normal form each filled cap is the round unit ball at its port. -/
theorem StandardAttachment.Round.cap_image {S : StandardAttachment F G c} (round : S.Round) (i : Bool) :
    S.placement i '' closedBall 0 1={p | (p.1-3*portSign i)^2+‖p.2‖^2≤1} := by
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (round.round_cap i z).mpr hz
  · intro hp
    refine ⟨(S.placement i).symm p,(round.round_cap i _).mp ?_,(S.placement i).apply_symm_apply p⟩
    rw [(S.placement i).apply_symm_apply]
    exact hp

namespace CollarAttachment

/-- The capped body of a collar attachment in the handle chart: the two
round caps and the tube drawn through its own cylinder coordinate. It does
not depend on any choice of standard attachment or sheets. -/
def cappedBody (B : CollarAttachment F G c f) : Set (ℝ × Ambient m) :=
  roundCaps m ∪ physicalHandle '' (B.coord '' B.tube)

/-- The tube of a collar attachment misses both round caps. -/
theorem tube_not_mem_cap (B : CollarAttachment F G c f) {y : M} (hy : y∈B.tube) (i : Bool) :
    ¬ ((physicalHandle (B.coord y)).1-3*portSign i)^2+‖(physicalHandle (B.coord y)).2‖^2≤1 := by
  intro ball
  have cyl := B.cylinder hy
  have meet := physicalHandle_meets_caps (u:=(B.coord y).1) (x:=(B.coord y).2)
    (abs_le.mpr ⟨cyl.1.1.le,cyl.1.2.le⟩) (mem_closedBall_zero_iff.mp cyl.2)
  cases i
  · have hit := meet.2.mp (by
      change ((physicalHandle (B.coord y)).1+3)^2+‖(physicalHandle (B.coord y)).2‖^2≤1
      have same : (physicalHandle (B.coord y)).1-3*portSign false=
          (physicalHandle (B.coord y)).1+3 := by norm_num [portSign]
      rwa [same] at ball)
    exact cyl.1.1.ne' hit
  · have hit := meet.1.mp (by
      change ((physicalHandle (B.coord y)).1-3)^2+‖(physicalHandle (B.coord y)).2‖^2≤1
      have same : (physicalHandle (B.coord y)).1-3*portSign true=
          (physicalHandle (B.coord y)).1-3 := by norm_num [portSign]
      rwa [same] at ball)
    exact cyl.1.2.ne hit

/-- Material sheets of a full collar attachment. Their capped set is the
capped body, the two labeled holes lie in its interior, and removing the
interiors of the holes gives back the material image. Neither boundary
labels nor connectedness of the source enter. -/
theorem exists_full_sheets [NeZero m] [T2Space M] [CompactSpace M] (B : CollarAttachment F G c f)
    (full : ∀ i, (F i).image \ interior (G i).image ⊆ f.map '' B.ann i)
    (S : StandardAttachment F G c) (round : S.Round) :
    ∃ L : MaterialSheets S f, L.capped=B.cappedBody ∧
      L.capped \ (interior (S.hole false) ∪ interior (S.hole true))=L.occupied ∧
      ∀ i, S.hole i ⊆ interior L.capped := by
  obtain ⟨L,_,_,_,_,occ⟩ := B.exists_sheets_image S round
  let cap (i : Bool) : Set (ℝ × Ambient m) := S.placement i '' closedBall 0 1
  let H : Set (ℝ × Ambient m) := physicalHandle '' (B.coord '' B.tube)
  have shell (i : Bool) : (S.annulus i ∘ f.map) '' B.ann i=cap i \ interior (S.hole i) := by
    rw [image_comp]
    have whole : f.map '' B.ann i=(F i).image \ interior (G i).image :=
      Subset.antisymm (B.ann_shell i).image_subset (full i)
    rw [whole]
    exact S.shell_image i
  have holeSub (i : Bool) : S.hole i ⊆ cap i :=
    image_mono (closedBall_subset_closedBall (by norm_num : (1/2:ℝ)≤1))
  have occupied : L.occupied=(cap false \ interior (S.hole false) ∪ cap true \ interior (S.hole true)) ∪ H := by
    rw [occ]
    change ((S.annulus false ∘ f.map) '' B.ann false ∪ (S.annulus true ∘ f.map) '' B.ann true) ∪ H=_
    rw [shell false,shell true]
  have capSub (i : Bool) : cap i ⊆ L.capped := by
    intro x hx
    by_cases hole : x∈S.hole i
    · exact Or.inr (by cases i; exact Or.inl hole; exact Or.inr hole)
    · have part : x∈cap i \ interior (S.hole i) := ⟨hx,fun h => hole (interior_subset h)⟩
      refine Or.inl ?_
      rw [occupied]
      exact Or.inl (by cases i; exact Or.inl part; exact Or.inr part)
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
        rcases hx with (h|h)|h
        · exact Or.inl (capsEq ▸ Or.inl h.1)
        · exact Or.inl (capsEq ▸ Or.inr h.1)
        · exact Or.inr h
      · rcases hx with h|h
        · exact Or.inl (capsEq ▸ Or.inl (holeSub false h))
        · exact Or.inl (capsEq ▸ Or.inr (holeSub true h))
    · rintro x (hx|hx)
      · rw [capsEq] at hx
        exact hx.elim (fun h => capSub false h) (fun h => capSub true h)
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
    have inCap : x∈cap j := holeSub j (interior_subset hit)
    rw [occupied] at hx
    have piece (i : Bool) (h : x∈cap i \ interior (S.hole i)) : False := by
      by_cases same : i=j
      · exact h.2 (same ▸ hit)
      · exact disjoint_left.mp (distinct same) h.1 inCap
    rcases hx with (h|h)|h
    · exact piece false h
    · exact piece true h
    · obtain ⟨_,⟨y,hy,rfl⟩,rfl⟩ := h
      have ball : physicalHandle (B.coord y)∈{p : ℝ × Ambient m | (p.1-3*portSign j)^2+‖p.2‖^2≤1} :=
        round.cap_image j ▸ inCap
      exact B.tube_not_mem_cap hy j ball
  refine ⟨L,cappedEq,?_,?_⟩
  · apply Subset.antisymm
    · rintro x ⟨hx|hx,out⟩
      · exact hx
      · have part (i : Bool) (h : x∈S.hole i) : x∈L.occupied := by
          rw [occupied]
          have mem : x∈cap i \ interior (S.hole i) :=
            ⟨holeSub i h,fun hi => out (by cases i; exact Or.inl hi; exact Or.inr hi)⟩
          exact Or.inl (by cases i; exact Or.inl mem; exact Or.inr mem)
        exact hx.elim (part false) (part true)
    · intro x hx
      exact ⟨Or.inl hx,fun h => h.elim (avoid hx false) (avoid hx true)⟩
  · intro i
    have openBall : IsOpen (S.placement i '' ball 0 1) :=
      (S.placement i).toHomeomorph.isOpenMap _ isOpen_ball
    refine (image_mono (closedBall_subset_ball (by norm_num : (1/2:ℝ)<1))).trans
      (interior_maximal ?_ openBall)
    exact (image_mono ball_subset_closedBall).trans (capSub i)

end CollarAttachment

/-- The handle attachment of a source with full standard annuli. The
immersion maps each closed annular piece onto the whole shell between two
nested smooth disks. The tube has a cylinder coordinate which near each
attaching face is the given physical collar chart of that face. -/
structure StandardHandlePresentation (f : ImmersedRegion (m+1) M N) where
  outer : Bool → SmoothDiskEmbedding (m+1)
  inner : Bool → SmoothDiskEmbedding (m+1)
  nested : ∀ i, (inner i).image ⊆ interior (outer i).image
  collar : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))
  cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (collar i).source
  smooth : ∀ i, ContDiffOn ℝ ∞ (collar i) (collar i).source
  smooth_symm : ∀ i, ContDiffOn ℝ ∞ (collar i).symm (collar i).target
  face : ∀ i x, x∈closedBall (0:Ambient m) 1 → collar i (0,x)∈frontier (inner i).image
  side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
    ∀ᶠ t in 𝓝[>] (0:ℝ), collar i (t,x)∉interior (inner i).image
  attachment : CollarAttachment outer inner collar f
  full : ∀ i, (outer i).image \ interior (inner i).image ⊆ f.map '' attachment.ann i

namespace StandardHandlePresentation

/-- The capped body of the presentation in the handle chart. -/
def cappedBody (A : StandardHandlePresentation f) : Set (ℝ × Ambient m) := A.attachment.cappedBody

/-- The capped body is compact. -/
theorem compact_cappedBody [NeZero m] [T2Space M] [CompactSpace M] (A : StandardHandlePresentation f) :
    IsCompact A.cappedBody := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round A.outer A.inner A.nested A.collar A.cover
    A.smooth A.smooth_symm A.face A.side
  obtain ⟨L,capped,_,_⟩ := A.attachment.exists_full_sheets A.full S round
  change IsCompact A.attachment.cappedBody
  rw [←capped]
  exact L.compact_capped

/-- A disk realization of the capped body gives an embedding of the given
source onto the round region with two holes. The capped body is the
explicit set `cappedBody`, so the hypothesis concerns only the two round
caps and the image of the tube in its own cylinder coordinate. -/
theorem round_chart_of_disk [NeZero m] [T2Space M] [CompactSpace M] (A : StandardHandlePresentation f)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody)
    (u v : Ambient (m+1)) (hu : ‖u‖≤1) (hv : ‖v‖≤1) (sep : 2≤dist u v)
    {r : ℝ} (hr : 0<r) (small : r<1/2) :
    ∃ k : ImmersedRegion (m+1) M N, k.boundary=f.boundary ∧ Injective k.map ∧
      range k.map=roundSource u v r := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round A.outer A.inner A.nested A.collar A.cover
    A.smooth A.smooth_symm A.face A.side
  obtain ⟨L,capped,punct,inside⟩ := A.attachment.exists_full_sheets A.full S round
  obtain ⟨Z,body⟩ := disk
  obtain ⟨W,cut,_⟩ := S.identify_rounded_source Z (body.trans capped.symm) inside u v hu hv sep hr small
  have cut' : W '' L.occupied=roundSource u v r := by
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
  refine ⟨k,rfl,W.injective.comp ih,?_⟩
  change range (W ∘ h)=_
  rw [range_comp,im]
  exact cut'

/-- The unmarked two-holed disk presentation of the source of a standard
handle presentation whose capped body is a disk. -/
theorem puncturedPresentation_of_disk [NeZero m] [T2Space M] [CompactSpace M]
    (A : StandardHandlePresentation f)
    (disk : ∃ Z : Ambient (m+1) ≃ₘ[ℝ] (ℝ × Ambient m), Z '' closedBall 0 1=A.cappedBody) :
    Nonempty (PuncturedPresentation (m+1) M N) := by
  let v := RoundBall.e0 (m+1)
  have unit : ‖v‖=1 := RoundBall.norm_e0 (m+1)
  have vneg : ‖-v‖≤1 := by rw [norm_neg,unit]
  have sep : 2≤dist v (-v) := by
    rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ v,norm_smul,unit]
    norm_num
  obtain ⟨k,_,ik,model⟩ := A.round_chart_of_disk disk v (-v) unit.le vneg sep
    (by norm_num : (0:ℝ)<1/4) (by norm_num)
  exact ⟨puncturedPresentationOfRoundSource k ik unit.le vneg sep (by norm_num) (by norm_num) model⟩

end StandardHandlePresentation
end CapHandle
end ExtendibilityPaper.SectionNine.BridgeSpine

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.puncturedPresentationOfRoundSource,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.CollarAttachment.exists_full_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.compact_cappedBody,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.round_chart_of_disk,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_disk] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.StandardHandlePresentation.puncturedPresentation_of_disk
