import ExtendibilityPaper.SectionNine.MergingPhysicalExteriorGluing

/-! In the physical merging construction the preferred occurrences of BC
and of the old exterior extend to one sheet with a buffer of order a.
The old material is added along the outer faces of the annuli. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall MaterialCollar
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
    (ν : F.toImmersedRegion.UnitNormal) {s b c : ℝ} (hs : 0<s)
    (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
local notation "outN" => F.outwardNormal ν hs tube
local notation "outTube" => F.outwardNormal_normalTube_injOn ν hs tube
local notation "T" => roundedTubeBody F i ν hs tube b c
local notation "K" => ⋃ j,windowCore F i ν hs tube j b
local notation "Wn" => ⋃ j,faceWindow F i ν hs tube j b

/-- The bridge switches sheets only at identified points throughout the
complement of a narrower neighborhood of the middle band. -/
theorem tube_frontier_in_seam (H : TubeData F i ν s b c) {a : ℝ} (fit : b≤a) (small : a≤s/4) :
    frontier T \ thickening a (F.boundaryMap '' band i) ⊆ K := by
  intro x hx
  have raw := roundedTubeBody_eq_trenchedBody F i ν hs tube H.dim H.hb H.hc0 H.hc1
  obtain ⟨j,q,hq,eq,_⟩ := trenchedBody_boundary_of_away_band F i ν hs tube H.hb fit small _
    (raw ▸ hx.1) hx.2
  have ht := (isClosed_roundedTubeBody F i ν hs tube H).frontier_subset hx.1
  have disk : x∈attachingDisk F i ν hs tube j b c :=
    (attachingDisk_eq F i ν hs tube H.dim H.sep j H.hb H.hbs H.hc0 H.hc1) ▸ ⟨ht,q,hq,eq⟩
  obtain ⟨p,hbase,rfl⟩ := disk
  let y := F.outerBoundaryMap ν hs tube (b/2) p
  have wall := seamWall_nonpos_of_mem_attachingBase F i ν hs tube j H.hb H.hc0 hbase
  have hw : seamWall F outN outTube (F.boundaryMap '' rim i j) b y ≤ b/64 := wall.trans (by linarith [H.hb])
  have hw' := closedBall_subset_faceWindow F i ν hs tube H j hbase.1 (n:=b/2)
    (by rw [sub_self,abs_zero]; linarith [H.hb]) hw
  have here : y∈faceWindow F i ν hs tube j b := hw' (mem_closedBall_self (by linarith [H.hb]))
  have height : F.signedNormalHeight outN outTube y=b/2 :=
    F.signedNormalHeight_normalTube outN outTube p (b/2) (by rw [abs_of_pos (half_pos H.hb)]; linarith [H.hbs,H.hb])
  exact mem_iUnion.mpr ⟨j,here.1,by rw [seamTop,height,sub_self,abs_zero]; linarith [H.hb],hw⟩

variable {a : ℝ}
local notation "Γ" => F.boundaryMap '' band i
local notation "config" => configuration F i a

/-- The buffer around the desired registers lies outside the narrower band,
including at the cusps of BC. -/
theorem buffered_sites_avoid_band (ha : 0<a) (Y : Set (Ambient d)) :
    cthickening (a/4) ((config).B ∪ (config).C ∪ (Y \ (config).support)) ⊆ (thickening (a/2) Γ)ᶜ := by
  have outside : (config).B ∪ (config).C ∪ (Y \ (config).support) ⊆ (thickening a Γ)ᶜ := by
    rintro x ((hb|hc)|hy)
    · exact hb.2
    · exact fun h => hc.2 (Or.inr h)
    · exact fun h => hy.2 ((support_eq_thickening F i ha) ▸ thickening_subset_of_subset a
        ((image_subset_range _ _).trans F.boundary_subset_image) h)
  intro x hx inBand
  obtain ⟨y,hy,hxy⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' (by positivity : 0<a/3)
    (by linarith : a/4<a/3) _ hx)
  obtain ⟨z,hz,hxz⟩ := mem_thickening_iff.mp inBand
  apply outside hy
  exact mem_thickening_iff.mpr ⟨z,hz,(dist_triangle y x z).trans_lt (by rw [dist_comm y x]; linarith)⟩

variable (O I : Bool → SmoothDiskEmbedding d)
local notation "S" => ⋃ j,(O j).image \ interior (I j).image

/-- One sheet containing the retained physical registers and their buffers
in the actual exterior attachment, with both parents identified. -/
def HasBufferedRetainedSheet {R : Set (Ambient d)} {r : ℝ} (Q : Overlap T S K Wn R r) : Prop :=
  ∀ Y : Set (Ambient d), IsCompact Y → (∀ j,(O j).image⊆Y) →
    let old := Y \ ⋃ j,interior (O j).image
    let V := Y \ thickening (a/2) Γ
    ∃ Q' : Overlap T (S ∪ old) K Wn R r, IsExteriorGluing Q Q' (⋃ j,frontier (O j).image) ∧
    ∃ f : C(↥V,Q'.Bridge), IsEmbedding f ∧
      (∀ x,Q'.phys (f x)=x.val) ∧ (∀ (x : ↥V) (ht : x.val∈T),f x=Q'.tubePoint ⟨x.val,ht⟩) ∧
      (∀ (x : ↥V),x.val∉T → f x∈range Q'.annulusPoint) ∧
      Y ∩ cthickening (a/4) ((config).B ∪ (config).C ∪ (Y \ (config).support)) ⊆ V

/-- In an enclosing compact host the section uses the tube wherever it
is present and the old or annular sheet elsewhere. Its physical coordinate
is the identity throughout the buffered region. -/
theorem buffered_retained_sheet (H : TubeData F i ν s b c) {R : Set (Ambient d)} {r ρ : ℝ}
    (Q : Overlap T S K Wn R r) (fit : b≤a/2) (small : a≤s/4) (hρ : 0<ρ) (hρw : ρ≤b/2/16384)
    (inner : ∀ j,(I j).image=faceBody F i j (b/2) ρ (half_pos H.hb) hρ)
    (win : Wn ⊆ ⋃ j,interior (O j).image) (nested : ∀ j, (I j).image ⊆ interior (O j).image)
    (dis : Disjoint (O false).image (O true).image) :
    HasBufferedRetainedSheet F i ν hs tube (a:=a) O I Q := by
  intro Y compact contain old V
  have ha : 0<a := by linarith [H.hb]
  have comp : IsCompact (S ∪ old) := Q.compact_A.union (compact.diff (isOpen_iUnion fun _ => isOpen_interior))
  let Q' := Q.extend_sheet comp subset_union_left (by rintro x ⟨h,hw⟩; exact h.resolve_right (fun ho => ho.2 (win hw)))
  have cov : V \ T ⊆ Q'.annulusPiece := by
    rintro x ⟨hx,ht⟩
    apply Or.inl
    by_cases h : x∈⋃ j,interior (O j).image
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      refine Or.inl (mem_iUnion.mpr ⟨j,interior_subset hj,?_⟩)
      intro inside
      have body : x∈faceBody F i j (b/2) ρ (half_pos H.hb) hρ := inner j ▸ interior_subset inside
      have slab := (mem_faceBody_iff_of_avoid_band F i j (half_pos H.hb) hρ H.sep
        (by linarith : 2*(b/2)≤a/2) (by linarith [H.hbs] : b/2≤s/8) hρw hx.2).mp body
      exact ht (slab_subset_roundedTubeBody F i ν hs tube H.dim H.hb fit H.hc0 H.hc1 j hx.2 slab)
    · exact Or.inr ⟨hx.1,h⟩
  have switch : frontier T ∩ closure (V \ T) ⊆ K := by
    rintro x ⟨edge,atB⟩
    apply tube_frontier_in_seam F i ν hs tube H fit (by linarith : a/2≤s/4)
    exact ⟨edge,closure_minimal (fun _ h => h.1.2) isOpen_thickening.isClosed_compl atB⟩
  obtain ⟨f,emb,phys,preferred,rest⟩ := retained_section Q' V cov switch
  have seam : (⋃ j,frontier (O j).image)=Q.annulusPiece ∩ old := by
    ext x
    constructor
    · intro hit
      obtain ⟨j,face⟩ := mem_iUnion.mp hit
      have inO := (O j).isClosed_image.frontier_subset face
      refine ⟨Or.inl (mem_iUnion.mpr ⟨j,inO,fun h => face.2 (nested j (interior_subset h))⟩),contain j inO,?_⟩
      intro deep
      obtain ⟨k,hk⟩ := mem_iUnion.mp deep
      by_cases eq : j=k
      · exact face.2 (eq ▸ hk)
      · have dj : Disjoint (O j).image (O k).image := by
          cases j <;> cases k <;> first | exact (eq rfl).elim | exact dis | exact dis.symm
        exact disjoint_left.mp dj inO (interior_subset hk)
    · rintro ⟨hx,_,near⟩
      rcases hx with shell|core
      · obtain ⟨j,hj⟩ := mem_iUnion.mp shell
        exact mem_iUnion.mpr ⟨j,subset_closure hj.1,fun h => near (mem_iUnion.mpr ⟨j,h⟩)⟩
      · exact (near (win (Q.core_subset_window core.2))).elim
  have glued := exterior_gluing Q Q' (compact.diff (isOpen_iUnion fun _ => isOpen_interior)) seam
  refine ⟨Q',glued,f,emb,phys,preferred,fun x h => rest x h ▸ mem_range_self _,?_⟩
  exact fun x hx => ⟨hx.1,buffered_sites_avoid_band F i ha Y hx.2⟩

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.buffered_retained_sheet
