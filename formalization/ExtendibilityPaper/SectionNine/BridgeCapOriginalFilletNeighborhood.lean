import ExtendibilityPaper.SectionNine.BridgeCapOriginalFillet

/-! Actual rim neighborhoods for added fillets.

The base data are the two closed annular pieces and the open tube with
its cylinder coordinate and its collar relation at the attaching faces.
The physical immersion is prescribed only on these pieces. No cover of
the source by these pieces is assumed, since the source also contains the
added material at the rims.

From the base data and a standard attachment in round normal form, open
neighborhoods `U i` of the closed annular pieces in the source and a
positive depth `ε` are constructed. The immersion is injective on each
`U i`, the two neighborhoods are disjoint, every tube point of `U i` lies
in the seam collar and satisfies the collar relation, and the shallow
collar of depth `ε` of the tube lies in `U i`. The neighborhoods come from
local injectivity of the immersion and from compactness of the closed
pieces and of the complement of the neighborhoods.

Any compact added piece inside `U i` whose physical image lies in the rim
zone of depth `ε` then gives material sheets, as soon as the pieces cover
the source. Nothing else is assumed about the added piece. -/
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

/-- The closed annular pieces and the open tube of the original bridge,
with the collar relation at the attaching faces. The pieces are not
assumed to cover the source. -/
structure FilletBase (F G : Bool → SmoothDiskEmbedding (m+1))
    (c : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
    (f : ImmersedRegion (m+1) M N) where
  ann : Bool → Set M
  compact_ann : ∀ i, IsCompact (ann i)
  ann_disjoint : Disjoint (ann false) (ann true)
  ann_injective : ∀ i, InjOn f.map (ann i)
  ann_shell : ∀ i, MapsTo f.map (ann i) ((F i).image \ interior (G i).image)
  tube : Set M
  open_tube : IsOpen tube
  coord : M → ℝ × Ambient m
  smooth_coord : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ coord tube
  regular_coord : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) coord x)
  coord_injective : InjOn coord tube
  cylinder : MapsTo coord tube (Ioo (-1:ℝ) 1 ×ˢ closedBall (0:Ambient m) 1)
  ends : ∀ i, ∀ x∈ann i ∩ closure tube,
    Tendsto (fun y => (coord y).1) (𝓝[tube] x) (𝓝 (portSign i))
  attach : ∀ i, ∀ x∈ann i ∩ closure tube,
    ∀ᶠ y in 𝓝[tube] x, f.map y=c i (portSign i*(coord y).1-1,(coord y).2)

/-- A collar attachment is base data. -/
def CollarAttachment.filletBase {f : ImmersedRegion (m+1) M N} (B : CollarAttachment F G c f) :
    FilletBase F G c f :=
  ⟨B.ann,B.compact_ann,B.ann_disjoint,B.ann_injective,B.ann_shell,B.tube,B.open_tube,B.coord,
    B.smooth_coord,B.regular_coord,B.coord_injective,B.cylinder,B.ends,B.attach⟩

namespace FilletBase
variable {f : ImmersedRegion (m+1) M N}

/-- The material image of the closed pieces with added pieces `fil`. -/
def materialImage (B : FilletBase F G c f) (S : StandardAttachment F G c) (fil : Bool → Set M) :
    Set (ℝ × Ambient m) :=
  ((S.annulus false ∘ f.map) '' (B.ann false ∪ fil false) ∪
    (S.annulus true ∘ f.map) '' (B.ann true ∪ fil true)) ∪
    physicalHandle '' (B.coord '' B.tube)

/-- Source neighborhoods of the closed annular pieces and a shallow collar
depth, for a prescribed seam depth `ε₁`. They depend only on the base
pieces and on `ε₁`. The standard attachment does not enter. Every tube
point of `U i` lies in the seam collar and satisfies the collar relation.
If the tube and the neighborhoods cover the source, the shallow collar of
the tube at end `i` lies in `U i`. -/
theorem exists_source_neighborhoods [T2Space M] [CompactSpace M] (B : FilletBase F G c f)
    {ε₁ : ℝ} (pos₁ : 0<ε₁) (le₁ : ε₁≤1) :
    ∃ (U : Bool → Set M) (ε : ℝ), (∀ i, IsOpen (U i)) ∧ (∀ i, B.ann i ⊆ U i) ∧
      Disjoint (U false) (U true) ∧ (∀ i, InjOn f.map (U i)) ∧ 0<ε ∧ ε≤ε₁ ∧
      (∀ i, ∀ y∈U i, y∈B.tube → 1-ε₁<portSign i*(B.coord y).1 ∧
        f.map y=c i (portSign i*(B.coord y).1-1,(B.coord y).2)) ∧
      ((∀ x, x∈B.tube ∨ x∈U false ∨ x∈U true) →
        ∀ i y, y∈B.tube → 1-ε<portSign i*(B.coord y).1 → y∈U i) := by
  classical
  -- Points near which every tube point lies in the seam collar and
  -- satisfies the collar relation.
  let Side (i : Bool) : Set M := {x | ∀ᶠ y in 𝓝 x, y∈B.tube →
    1-ε₁<portSign i*(B.coord y).1 ∧ f.map y=c i (portSign i*(B.coord y).1-1,(B.coord y).2)}
  have oSide (i : Bool) : IsOpen (Side i) := isOpen_setOfPred_eventually_nhds
  have annSide (i : Bool) : B.ann i ⊆ Side i := by
    intro x hx
    by_cases cl : x∈closure B.tube
    · have t1 : Tendsto (fun y => portSign i*(B.coord y).1) (𝓝[B.tube] x) (𝓝 1) := by
        have h := (tendsto_const_nhds (x:=portSign i)).mul (B.ends i x ⟨hx,cl⟩)
        rwa [portSign_mul_self] at h
      exact eventually_nhdsWithin_iff.mp
        ((t1.eventually (lt_mem_nhds (by linarith : 1-ε₁<1))).and (B.attach i x ⟨hx,cl⟩))
    · exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds cl)
        fun _ out inT => (out (subset_closure inT)).elim
  choose Inj oInj annInj injInj using fun i =>
    open_sheet_of_compact f (B.compact_ann i) (B.ann_injective i)
  obtain ⟨D₀,D₁,o₀,o₁,s₀,s₁,disD⟩ := SeparatedNhds.of_isCompact_isCompact
    (B.compact_ann false) (B.compact_ann true) B.ann_disjoint
  let D (i : Bool) : Set M := if i then D₁ else D₀
  have oD (i : Bool) : IsOpen (D i) := by cases i <;> simpa [D]
  have annD (i : Bool) : B.ann i ⊆ D i := by cases i <;> simpa [D]
  let U (i : Bool) : Set M := Inj i ∩ D i ∩ Side i
  have oU (i : Bool) : IsOpen (U i) := ((oInj i).inter (oD i)).inter (oSide i)
  have annU (i : Bool) : B.ann i ⊆ U i := fun x hx => ⟨⟨annInj i hx,annD i hx⟩,annSide i hx⟩
  have disU : Disjoint (U false) (U true) :=
    disjoint_left.mpr fun x h₀ h₁ => disjoint_left.mp disD h₀.1.2 h₁.1.2
  have inU (i : Bool) (y : M) (hy : y∈U i) (inT : y∈B.tube) :
      1-ε₁<portSign i*(B.coord y).1 ∧
        f.map y=c i (portSign i*(B.coord y).1-1,(B.coord y).2) :=
    (show ∀ᶠ z in 𝓝 y, z∈B.tube → 1-ε₁<portSign i*(B.coord z).1 ∧
      f.map z=c i (portSign i*(B.coord z).1-1,(B.coord z).2) from hy.2).self_of_nhds inT
  -- A shallow collar of the tube inside the neighborhoods.
  have shallow : ∃ ε, 0<ε ∧ ε≤ε₁ ∧ ((∀ x, x∈B.tube ∨ x∈U false ∨ x∈U true) →
      ∀ i y, y∈B.tube → 1-ε<portSign i*(B.coord y).1 → y∈U i) := by
    by_cases all : ∀ x, x∈B.tube ∨ x∈U false ∨ x∈U true
    · let Q : Set M := (U false ∪ U true)ᶜ
      have cQ : IsCompact Q := ((oU false).union (oU true)).isClosed_compl.isCompact
      have QT : Q ⊆ B.tube := fun x hx => (all x).resolve_right fun h => hx h
      have bound (i : Bool) : ∃ r, r<1 ∧ ∀ q∈Q, portSign i*(B.coord q).1≤r := by
        rcases Q.eq_empty_or_nonempty with em|ne
        · exact ⟨0,zero_lt_one,fun q hq => by rw [em] at hq; exact hq.elim⟩
        · have cont : ContinuousOn (fun q => portSign i*(B.coord q).1) Q :=
            continuousOn_const.mul
              (continuous_fst.comp_continuousOn (B.smooth_coord.continuousOn.mono QT))
          obtain ⟨q₀,hq₀,mx⟩ := cQ.exists_isMaxOn ne cont
          exact ⟨_,portSign_mul_lt i (B.cylinder (QT hq₀)).1,fun q hq => mx hq⟩
      choose r r1 rb using bound
      refine ⟨min ε₁ (min (1-r false) (1-r true)),
        lt_min pos₁ (lt_min (by linarith [r1 false]) (by linarith [r1 true])),min_le_left _ _,
        fun _ i y inT sh => ?_⟩
      have small : min ε₁ (min (1-r false) (1-r true))≤1-r i := by
        cases i
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      have notQ : y∉Q := fun hq => by linarith [rb i y hq]
      have inUnion : y∈U false ∪ U true := not_not.mp notQ
      have first : min ε₁ (min (1-r false) (1-r true))≤ε₁ := min_le_left _ _
      cases i
      · rcases inUnion with h|h
        · exact h
        · have other := (inU true y h inT).1
          rw [portSign_true] at other
          rw [portSign_false] at sh
          linarith
      · rcases inUnion with h|h
        · have other := (inU false y h inT).1
          rw [portSign_false] at other
          rw [portSign_true] at sh
          linarith
        · exact h
    · exact ⟨ε₁,pos₁,le_rfl,fun h => (all h).elim⟩
  obtain ⟨ε,pos,le,collar⟩ := shallow
  exact ⟨U,ε,oU,annU,disU,fun i => (injInj i).mono fun _ h => h.1.1,pos,le,inU,collar⟩

/-- A compact added piece inside source neighborhoods with the properties
above, with physical image in the rim zone of the shallow depth, gives a
fillet attachment for every standard attachment whose seam collar has the
prescribed depth along the closed faces. -/
theorem exists_attachment (B : FilletBase F G c f) (S : StandardAttachment F G c) {ε₁ ε : ℝ}
    (seam : ∀ i, Ioo (-ε₁) ε₁ ×ˢ closedBall (0:Ambient m) 1 ⊆ S.seam i) (le : ε≤ε₁)
    {U : Bool → Set M} (oU : ∀ i, IsOpen (U i)) (annU : ∀ i, B.ann i ⊆ U i)
    (disU : Disjoint (U false) (U true)) (injU : ∀ i, InjOn f.map (U i))
    (inU : ∀ i, ∀ y∈U i, y∈B.tube → 1-ε₁<portSign i*(B.coord y).1 ∧
      f.map y=c i (portSign i*(B.coord y).1-1,(B.coord y).2))
    (collar : (∀ x, x∈B.tube ∨ x∈U false ∨ x∈U true) →
      ∀ i y, y∈B.tube → 1-ε<portSign i*(B.coord y).1 → y∈U i)
    (fil : Bool → Set M) (compact : ∀ i, IsCompact (fil i)) (filU : ∀ i, fil i ⊆ U i)
    (zone : ∀ i, MapsTo f.map (fil i) (S.rimZone ε i))
    (cover : ∀ x, (∃ i, x∈B.ann i ∪ fil i) ∨ x∈B.tube) :
    ∃ A : FilletAttachment S f, A.ann=B.ann ∧ A.fil=fil ∧ A.tube=B.tube ∧ A.coord=B.coord := by
  have extU (i : Bool) : B.ann i ∪ fil i ⊆ U i := union_subset (annU i) (filU i)
  have all : ∀ x, x∈B.tube ∨ x∈U false ∨ x∈U true := by
    intro x
    rcases cover x with ⟨i,hi⟩|ht
    · cases i
      · exact Or.inr (Or.inl (extU false hi))
      · exact Or.inr (Or.inr (extU true hi))
    · exact Or.inl ht
  have inside := collar all
  exact ⟨{ ann := B.ann
           compact_ann := B.compact_ann
           ann_shell := B.ann_shell
           fil := fil
           compact_fil := compact
           ext_disjoint := disjoint_left.mpr fun x h₀ h₁ =>
             disjoint_left.mp disU (extU false h₀) (extU true h₁)
           ext_injective := fun i => (injU i).mono (extU i)
           tube := B.tube
           open_tube := B.open_tube
           cover := cover
           coord := B.coord
           smooth_coord := B.smooth_coord
           regular_coord := B.regular_coord
           coord_injective := B.coord_injective
           cylinder := B.cylinder
           seamDepth := ε₁
           seam_depth := seam
           near_attach := fun i x hx =>
             mem_of_superset ((oU i).mem_nhds (extU i hx.1)) fun y hy inT => inU i y hy inT
           depth := ε
           depth_le := le
           fil_zone := zone
           collar_attach := fun i y inT sh => (inU i y (inside i y inT sh) inT).2
           fil_collar := fun i x hx y inT sh eq =>
             injU i (filU i hx) (inside i y inT sh) eq },rfl,rfl,rfl,rfl⟩

/-- Source neighborhoods and a collar depth which admit every added piece,
for a given standard attachment. -/
theorem exists_neighborhoods [T2Space M] [CompactSpace M] (B : FilletBase F G c f)
    (S : StandardAttachment F G c) :
    ∃ (U : Bool → Set M) (ε : ℝ), (∀ i, IsOpen (U i)) ∧ (∀ i, B.ann i ⊆ U i) ∧
      Disjoint (U false) (U true) ∧ (∀ i, InjOn f.map (U i)) ∧ 0<ε ∧
      ∀ fil : Bool → Set M, (∀ i, IsCompact (fil i)) → (∀ i, fil i ⊆ U i) →
        (∀ i, MapsTo f.map (fil i) (S.rimZone ε i)) →
        (∀ x, (∃ i, x∈B.ann i ∪ fil i) ∨ x∈B.tube) →
        ∃ A : FilletAttachment S f, A.ann=B.ann ∧ A.fil=fil ∧ A.tube=B.tube ∧ A.coord=B.coord := by
  obtain ⟨ε₁,pos₁,le₁,seam⟩ := S.exists_seam_depth
  obtain ⟨U,ε,oU,annU,disU,injU,pos,le,inU,collar⟩ := B.exists_source_neighborhoods pos₁ le₁
  exact ⟨U,ε,oU,annU,disU,injU,pos,fun fil compact filU zone cover =>
    B.exists_attachment S seam le oU annU disU injU inU collar fil compact filU zone cover⟩

/-- Material sheets for every added fillet inside the constructed rim
neighborhoods. The unrounded closed attaching faces lie in the rim zone
of the constructed depth. The cap sheets contain the annular pieces and
the added pieces, and the tube sheet contains the tube and the added
pieces. Every point is a shell point of a cap sheet or a point of the tube
sheet. The added pieces may lie over the hole of the annulus. -/
theorem exists_fillet_sheets [T2Space M] [CompactSpace M] (B : FilletBase F G c f)
    (S : StandardAttachment F G c) (round : S.Round) :
    ∃ (U : Bool → Set M) (ε : ℝ), (∀ i, IsOpen (U i)) ∧ (∀ i, B.ann i ⊆ U i) ∧
      Disjoint (U false) (U true) ∧ (∀ i, InjOn f.map (U i)) ∧ 0<ε ∧
      (∀ i, c i '' ({0} ×ˢ closedBall (0:Ambient m) 1) ⊆ S.rimZone ε i) ∧
      ∀ fil : Bool → Set M, (∀ i, IsCompact (fil i)) → (∀ i, fil i ⊆ U i) →
        (∀ i, MapsTo f.map (fil i) (S.rimZone ε i)) →
        (∀ x, (∃ i, x∈B.ann i ∪ fil i) ∨ x∈B.tube) →
        ∃ L : MaterialSheets S f, (∀ i, B.ann i ∪ fil i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
          (∀ i, fil i ⊆ L.tube) ∧
          (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
          (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
          (∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) ∧
          L.occupied=B.materialImage S fil := by
  obtain ⟨U,ε,oU,annU,disU,injU,pos,admit⟩ := B.exists_neighborhoods S
  refine ⟨U,ε,oU,annU,disU,injU,pos,round.face_rimZone pos,?_⟩
  intro fil compact filU zone cover
  obtain ⟨A,ea,ef,et,ec⟩ := admit fil compact filU zone cover
  have h := A.exists_sheets round
  rw [FilletAttachment.materialImage,ea,ef,et,ec] at h
  exact h

end FilletBase

/-- From the two nested physical disks at each end, the collar charts of
the tube at its attaching faces and the base pieces of the original
bridge, there are a standard attachment in round normal form, source
neighborhoods of the closed annular pieces, a collar depth and a positive
physical thickness around the unrounded attaching faces, such that every
added fillet inside the source neighborhoods with physical image in the
rim zone gives material sheets. In particular it suffices that the
physical image of the fillet lies within the physical thickness of the
closed attaching face. -/
theorem fillet_material_sheets [NeZero m] [T2Space M] [CompactSpace M]
    (nested : ∀ i, (G i).image⊆interior (F i).image)
    (cover : ∀ i, {0} ×ˢ closedBall (0:Ambient m) 1 ⊆ (c i).source)
    (sc : ∀ i, ContDiffOn ℝ ∞ (c i) (c i).source)
    (sic : ∀ i, ContDiffOn ℝ ∞ (c i).symm (c i).target)
    (face : ∀ i x, x∈closedBall (0:Ambient m) 1 → c i (0,x)∈frontier (G i).image)
    (side : ∀ i x, x∈closedBall (0:Ambient m) 1 →
      ∀ᶠ t in 𝓝[>] (0:ℝ), c i (t,x)∉interior (G i).image)
    {f : ImmersedRegion (m+1) M N} (B : FilletBase F G c f) :
    ∃ (S : StandardAttachment F G c) (U : Bool → Set M) (ε δ : ℝ), S.Round ∧
      (∀ i, IsOpen (U i)) ∧ (∀ i, B.ann i ⊆ U i) ∧ 0<ε ∧ 0<δ ∧
      (∀ i, thickening δ (c i '' ({0} ×ˢ closedBall (0:Ambient m) 1)) ⊆ S.rimZone ε i) ∧
      ∀ fil : Bool → Set M, (∀ i, IsCompact (fil i)) → (∀ i, fil i ⊆ U i) →
        (∀ i, MapsTo f.map (fil i) (S.rimZone ε i)) →
        (∀ x, (∃ i, x∈B.ann i ∪ fil i) ∨ x∈B.tube) →
        ∃ L : MaterialSheets S f, (∀ i, B.ann i ∪ fil i ⊆ L.cap i) ∧ B.tube ⊆ L.tube ∧
          (∀ i, fil i ⊆ L.tube) ∧
          (∀ y∈B.tube, S.tubeChart (L.coord y)=physicalHandle (B.coord y)) ∧
          (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
          (∀ x, (∃ i, x∈L.cap i ∧ f.map x∈(F i).image \ interior (G i).image) ∨ x∈L.tube) ∧
          L.occupied=B.materialImage S fil := by
  obtain ⟨S,round⟩ := standard_attachment_exists_round F G nested c cover sc sic face side
  obtain ⟨U,ε,oU,annU,_,_,pos,_,sheets⟩ := B.exists_fillet_sheets S round
  obtain ⟨δ,dpos,thick⟩ := round.exists_rim_thickness cover pos
  exact ⟨S,U,ε,δ,round,oU,annU,pos,dpos,thick,sheets⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.exists_source_neighborhoods,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.exists_attachment,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.exists_neighborhoods,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.FilletBase.exists_fillet_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.fillet_material_sheets] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
