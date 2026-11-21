import ExtendibilityPaper.SectionNine.BridgeCapOriginalSheets

/-! Material sheets of the original bridge from its closed pieces.

The input consists of the two closed annular pieces of the source, each
compact and embedded by the physical immersion, and an open tube piece
with one injective regular material map. The pieces need not be disjoint
and the physical images of different pieces may overlap. Only two
relations between the pieces are used. Near the common part of an annular
piece and the closed tube, the annular coordinate and the tube map agree
at tube points. A point of a closed annular piece and a different point of
the open tube have different material coordinates.

The open cap sheets are constructed. They are obtained from local
injectivity of the immersion at interior and boundary points and from
compactness of the closed pieces. All extra coordinate identifications
between a cap sheet and the tube are removed by shrinking the cap sheet.
The constructed tube sheet contains the given tube and every cap point
whose annular coordinate lies in the handle chart. In particular a
rounding zone inside a cap sheet belongs to the tube sheet as soon as its
annular coordinates lie in the handle chart. -/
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

/-- The original bridge as two closed annular pieces and an open tube.
`ann i` is compact and may contain boundary points of the source. The
tube carries its material map `tubeMap` into the open handle chart. -/
structure OriginalAttachment (S : StandardAttachment F G c) (f : ImmersedRegion (m+1) M N) where
  ann : Bool → Set M
  compact_ann : ∀ i, IsCompact (ann i)
  ann_disjoint : Disjoint (ann false) (ann true)
  ann_injective : ∀ i, InjOn f.map (ann i)
  ann_source : ∀ i, MapsTo f.map (ann i) (S.annulus i).source
  ann_domain : ∀ i, MapsTo (S.annulus i ∘ f.map) (ann i) (S.capOpen i)
  tube : Set M
  open_tube : IsOpen tube
  cover : ∀ x, (∃ i, x∈ann i) ∨ x∈tube
  tubeMap : M → ℝ × Ambient m
  smooth_tube : ContMDiffOn (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ tubeMap tube
  regular_tube : ∀ x∈tube, Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) tubeMap x)
  tube_injective : InjOn tubeMap tube
  tube_domain : MapsTo tubeMap tube S.tubeOpen
  face : ∀ i, ∀ x∈ann i ∩ closure tube,
    ∀ᶠ y in 𝓝 x, y∈tube → S.annulus i (f.map y)=tubeMap y
  separate : ∀ i, ∀ x∈ann i, ∀ y∈tube, S.annulus i (f.map x)=tubeMap y → x=y

namespace OriginalAttachment
variable {S : StandardAttachment F G c} {f : ImmersedRegion (m+1) M N}

/-- The closed pieces determine the open material sheets. The cap sheets
contain the closed annular pieces, the tube sheet contains the given tube
and its handle coordinate reproduces the given tube map. Every point of
the tube sheet is a given tube point or a cap point, and a cap point with
annular coordinate in the handle chart is a tube sheet point. -/
theorem exists_sheets [T2Space M] [CompactSpace M] (A : OriginalAttachment S f) :
    ∃ L : MaterialSheets S f, (∀ i, A.ann i ⊆ L.cap i) ∧ A.tube ⊆ L.tube ∧
      (∀ y∈A.tube, S.tubeChart (L.coord y)=A.tubeMap y) ∧
      (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
      (∀ i, ∀ y∈L.cap i, S.annulus i (f.map y)∈S.tubeOpen → y∈L.tube) ∧
      (∀ y∈L.tube, y∈A.tube ∨ ∃ i, y∈L.cap i) := by
  classical
  let g (i : Bool) : M → ℝ × Ambient m := S.annulus i ∘ f.map
  have cf : Continuous f.map := f.map.contMDiff.continuous
  have cg (i : Bool) {x : M} (hx : f.map x∈(S.annulus i).source) : ContinuousAt (g i) x :=
    ((S.annulus i).continuousAt hx).comp cf.continuousAt
  have ch {y : M} (hy : y∈A.tube) : ContinuousAt A.tubeMap y :=
    A.smooth_tube.continuousOn.continuousAt (A.open_tube.mem_nhds hy)
  have capsep {i j : Bool} (ne : i≠j) : Disjoint (S.capOpen i) (S.capOpen j) := by
    cases i <;> cases j <;>
      first | exact (ne rfl).elim | exact S.cap_disjoint | exact S.cap_disjoint.symm
  -- No extra identification of a cap sheet with the tube.
  have cross (i : Bool) : ∃ U, IsOpen U ∧ A.ann i ⊆ U ∧
      ∀ a∈U, ∀ b∈A.tube, g i a=A.tubeMap b → a=b := by
    apply exclude_cross_identifications (A.compact_ann i) isClosed_closure.isCompact
    intro x hx y hy
    have sx := A.ann_source i hx
    by_cases same : y=x
    · subst same
      obtain ⟨V,hV,inj⟩ := isLocallyInjective_iff_nhds.mp f.isLocallyInjective y
      have src : f.map ⁻¹' (S.annulus i).source∈𝓝 y :=
        cf.continuousAt.preimage_mem_nhds ((S.annulus i).open_source.mem_nhds sx)
      have agree := A.face i y ⟨hx,hy⟩
      refine ⟨_,inter_mem hV src,_,inter_mem (inter_mem hV src) agree,?_⟩
      rintro a ⟨aV,as⟩ b ⟨⟨⟨bV,bs⟩,bagree⟩,bt⟩ eq
      exact inj aV bV ((S.annulus i).injOn as bs (eq.trans (bagree bt).symm))
    · have limit : ∃ w : ℝ × Ambient m, w≠g i x ∧
          ∀ O∈𝓝 w, ∀ᶠ b in 𝓝 y, b∈A.tube → A.tubeMap b∈O := by
        by_cases inT : y∈A.tube
        · exact ⟨A.tubeMap y,fun eq => same (A.separate i x hx y inT eq.symm).symm,
            fun O hO => mem_of_superset ((ch inT).preimage_mem_nhds hO) fun _ h _ => h⟩
        · obtain ⟨j,hj⟩ := (A.cover y).resolve_right inT
          have sy := A.ann_source j hj
          refine ⟨g j y,?_,fun O hO => ?_⟩
          · intro eq
            by_cases ij : j=i
            · subst ij
              exact same (A.ann_injective j hj hx ((S.annulus j).injOn sy sx eq))
            · have hi : g i x∈S.capOpen i := A.ann_domain i hx
              rw [←eq] at hi
              exact disjoint_left.mp (capsep ij) (A.ann_domain j hj) hi
          · filter_upwards [A.face j y ⟨hj,hy⟩,(cg j sy).preimage_mem_nhds hO] with b eq near inT
            rw [←eq inT]; exact near
      obtain ⟨w,ne,tends⟩ := limit
      obtain ⟨O₁,O₂,o₁,o₂,m₁,m₂,dis⟩ := t2_separation ne.symm
      refine ⟨_,(cg i sx).preimage_mem_nhds (o₁.mem_nhds m₁),_,tends O₂ (o₂.mem_nhds m₂),?_⟩
      rintro a ha b ⟨hb,bt⟩ eq
      exact (disjoint_left.mp dis ha (eq ▸ hb bt)).elim
  choose X oX annX exclude using cross
  -- Injective coordinate sheets around the closed annular pieces.
  choose U oU annU injU srcU domU _ using fun i => chart_sheet_of_compact f (S.annulus i)
    (A.compact_ann i) (A.ann_injective i) (A.ann_source i) (S.open_cap i) (A.ann_domain i)
  obtain ⟨D₀,D₁,o₀,o₁,s₀,s₁,disD⟩ := SeparatedNhds.of_isCompact_isCompact
    (A.compact_ann false) (A.compact_ann true) A.ann_disjoint
  let D (i : Bool) : Set M := if i then D₁ else D₀
  have oD (i : Bool) : IsOpen (D i) := by cases i <;> simpa [D]
  have annD (i : Bool) : A.ann i ⊆ D i := by cases i <;> simpa [D]
  -- Agreement of the annular coordinate with the tube map.
  let Agree (i : Bool) : Set M := {x | ∀ᶠ y in 𝓝 x, y∈A.tube → g i y=A.tubeMap y}
  have oAgree (i : Bool) : IsOpen (Agree i) := isOpen_agreement (g i) A.tubeMap A.tube
  have annAgree (i : Bool) : A.ann i ⊆ Agree i := by
    intro x hx
    by_cases cl : x∈closure A.tube
    · exact A.face i x ⟨hx,cl⟩
    · exact agreement_of_notMem_closure (g i) A.tubeMap cl
  let cap (i : Bool) : Set M := U i ∩ D i ∩ Agree i ∩ X i
  have oCap (i : Bool) : IsOpen (cap i) := (((oU i).inter (oD i)).inter (oAgree i)).inter (oX i)
  have annCap (i : Bool) : A.ann i ⊆ cap i :=
    fun x hx => ⟨⟨⟨annU i hx,annD i hx⟩,annAgree i hx⟩,annX i hx⟩
  have capU (i : Bool) {x : M} (hx : x∈cap i) : x∈U i := hx.1.1.1
  have disCap : Disjoint (cap false) (cap true) :=
    disjoint_left.mpr fun x h₀ h₁ => disjoint_left.mp disD h₀.1.1.2 h₁.1.1.2
  have agreeCap (i : Bool) {x : M} (hx : x∈cap i) (inT : x∈A.tube) : g i x=A.tubeMap x :=
    (show ∀ᶠ y in 𝓝 x, y∈A.tube → g i y=A.tubeMap y from hx.1.2).self_of_nhds inT
  -- Cap points with annular coordinate in the handle chart.
  let Near (i : Bool) : Set M :=
    cap i ∩ f.map ⁻¹' ((S.annulus i).source ∩ S.annulus i ⁻¹' S.tubeOpen)
  have oNear (i : Bool) : IsOpen (Near i) :=
    (oCap i).inter (((S.annulus i).isOpen_inter_preimage S.open_tube).preimage cf)
  let tube : Set M := A.tube ∪ (Near false ∪ Near true)
  have oTube : IsOpen tube := A.open_tube.union ((oNear false).union (oNear true))
  have tubeCases {y : M} (hy : y∈tube) : y∈A.tube ∨ ∃ i, y∈Near i := by
    rcases hy with h|h|h
    · exact Or.inl h
    · exact Or.inr ⟨false,h⟩
    · exact Or.inr ⟨true,h⟩
  have nearTube (i : Bool) {y : M} (hy : y∈Near i) : y∈tube := by
    cases i
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr hy)
  let T (x : M) : ℝ × Ambient m :=
    if x∈A.tube then A.tubeMap x else if x∈cap false then g false x else g true x
  have T_tube {x : M} (hx : x∈A.tube) : T x=A.tubeMap x := ite_eq_left hx
  have T_cap (i : Bool) {x : M} (hx : x∈cap i) : T x=g i x := by
    by_cases inT : x∈A.tube
    · rw [T_tube inT,agreeCap i hx inT]
    · cases i
      · simp only [T,ite_eq_right inT,ite_eq_left hx]
      · have out : x∉cap false := fun h => disjoint_left.mp disCap h hx
        simp only [T,ite_eq_right inT,ite_eq_right out]
  have T_open {y : M} (hy : y∈tube) : T y∈S.tubeOpen := by
    rcases tubeCases hy with h|⟨i,h⟩
    · rw [T_tube h]; exact A.tube_domain h
    · rw [T_cap i h.1]; exact h.2.2
  have key (i : Bool) {a : M} (ha : a∈cap i) {b : M} (hb : b∈tube) (eq : g i a=T b) : a=b := by
    rcases tubeCases hb with h|⟨j,h⟩
    · exact exclude i a ha.2 b h (eq.trans (T_tube h))
    · rw [T_cap j h.1] at eq
      by_cases ij : i=j
      · subst ij
        exact injU i (capU i ha) (capU i h.1)
          ((S.annulus i).injOn (srcU i (capU i ha)) (srcU i (capU i h.1)) eq)
      · have hj : g j b∈S.capOpen j := domU j (capU j h.1)
        rw [←eq] at hj
        exact (disjoint_left.mp (capsep ij) (domU i (capU i ha)) hj).elim
  let coord (x : M) : ℝ × Ambient m := S.tubeChart.symm (T x)
  have coordSource {y : M} (hy : y∈tube) : coord y∈S.tubeChart.source :=
    S.tubeChart.map_target (S.tube_target (T_open hy))
  have coordChart {y : M} (hy : y∈tube) : S.tubeChart (coord y)=T y :=
    S.tubeChart.right_inv (S.tube_target (T_open hy))
  have smoothG (i : Bool) {y : M} (hy : y∈cap i) :
      ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ (g i) y :=
    ((S.smooth_annulus i |>.contDiffAt ((S.annulus i).open_source.mem_nhds
      (srcU i (capU i hy)))).contMDiffAt).comp y f.map.contMDiff.contMDiffAt
  have germTube {y : M} (hy : y∈A.tube) : T =ᶠ[𝓝 y] A.tubeMap :=
    mem_of_superset (A.open_tube.mem_nhds hy) fun _ h => T_tube h
  have germCap (i : Bool) {y : M} (hy : y∈cap i) : T =ᶠ[𝓝 y] g i :=
    mem_of_superset ((oCap i).mem_nhds hy) fun _ h => T_cap i h
  have smoothT {y : M} (hy : y∈tube) : ContMDiffAt (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) ∞ T y := by
    rcases tubeCases hy with h|⟨i,h⟩
    · exact (A.smooth_tube.contMDiffAt (A.open_tube.mem_nhds h)).congr_of_eventuallyEq (germTube h)
    · exact (smoothG i h.1).congr_of_eventuallyEq (germCap i h.1)
  have regularT {y : M} (hy : y∈tube) :
      Injective (mfderiv (𝓡∂ (m+1)) 𝓘(ℝ,ℝ × Ambient m) T y) := by
    rcases tubeCases hy with h|⟨i,h⟩
    · rw [(germTube h).mfderiv_eq]; exact A.regular_tube y h
    · rw [(germCap i h.1).mfderiv_eq]
      exact regular_after_chart (S.annulus i) (S.smooth_annulus i) (S.smooth_annulus_inverse i)
        (srcU i (capU i h.1)) (f.map.contMDiff.mdifferentiableAt (by simp))
        (f.differential_injective _)
  let L : MaterialSheets S f :=
    { cap := cap
      tube := tube
      open_cap := oCap
      open_tube := oTube
      disjoint := disCap
      cover := fun x => (A.cover x).imp (fun ⟨i,hi⟩ => ⟨i,annCap i hi⟩) (fun h => Or.inl h)
      coord := coord
      cap_source := fun i _ hx => srcU i (capU i hx)
      cap_domain := fun i _ hx => domU i (capU i hx)
      tube_domain := fun y hy => ⟨coordSource hy,by
        rw [mem_preimage,coordChart hy]; exact T_open hy⟩
      cap_injective := fun i => (injU i).mono fun _ hx => capU i hx
      tube_injective := by
        intro a ha b hb eq
        have same : T a=T b := by rw [←coordChart ha,←coordChart hb]; exact congrArg S.tubeChart eq
        rcases tubeCases ha with h|⟨i,h⟩
        · rcases tubeCases hb with k|⟨j,k⟩
          · exact A.tube_injective h k ((T_tube h).symm.trans (same.trans (T_tube k)))
          · exact (key j k.1 ha ((T_cap j k.1).symm.trans same.symm)).symm
        · exact key i h.1 hb ((T_cap i h.1).symm.trans same)
      smooth_coord := fun y hy =>
        (((S.smooth_tube_inverse.contDiffAt (S.tubeChart.open_target.mem_nhds
          (S.tube_target (T_open hy)))).contMDiffAt).comp y (smoothT hy)).contMDiffWithinAt
      regular_coord := fun y hy =>
        regular_after_chart S.tubeChart.symm S.smooth_tube_inverse
          (by simpa using S.smooth_tube) (S.tube_target (T_open hy))
          ((smoothT hy).mdifferentiableAt (by simp)) (regularT hy)
      seam := by
        intro i x hx y hy
        constructor
        · rintro rfl
          have val : T x=g i x := T_cap i hx
          obtain ⟨p,hp,left,right⟩ := S.overlap i (g i x)
            ⟨domU i (capU i hx),val ▸ T_open hy⟩
          exact ⟨p,hp,left,by change S.tubeChart.symm (T x)=_; rw [val]; exact right⟩
        · rintro ⟨p,hp,left,right⟩
          have h := congrArg (S.placement i) left
          rw [(S.placement i).apply_symm_apply,S.seam_placement i p hp] at h
          have eq : g i x=T y :=
            h.trans ((congrArg physicalHandle right).symm.trans
              ((S.handle_map (coordSource hy)).symm.trans (coordChart hy)))
          exact key i hx hy eq }
  refine ⟨L,annCap,fun _ h => Or.inl h,fun y hy => ?_,fun i y hy inT => ?_,fun i y hy near => ?_,
    fun y hy => ?_⟩
  · exact (coordChart (Or.inl hy)).trans (T_tube hy)
  · exact (coordChart inT).trans (T_cap i hy)
  · exact nearTube i ⟨hy,srcU i (capU i hy),near⟩
  · exact (tubeCases hy).imp id fun ⟨i,h⟩ => ⟨i,h.1⟩

/-- The material image of the closed pieces. -/
def materialImage (A : OriginalAttachment S f) : Set (ℝ × Ambient m) :=
  ((S.annulus false ∘ f.map) '' A.ann false ∪ (S.annulus true ∘ f.map) '' A.ann true) ∪
    A.tubeMap '' A.tube

/-- The occupied set of the constructed sheets is the material image of
the closed pieces. Conditions on the occupied set at a material endpoint
are therefore conditions on the closed annular pieces and the tube. -/
theorem exists_sheets_image [T2Space M] [CompactSpace M] (A : OriginalAttachment S f) :
    ∃ L : MaterialSheets S f, (∀ i, A.ann i ⊆ L.cap i) ∧ A.tube ⊆ L.tube ∧
      (∀ y∈A.tube, S.tubeChart (L.coord y)=A.tubeMap y) ∧
      (∀ i, ∀ y∈L.cap i, y∈L.tube → S.tubeChart (L.coord y)=S.annulus i (f.map y)) ∧
      L.occupied=A.materialImage := by
  obtain ⟨L,caps,tube,onTube,onCap,_,parts⟩ := A.exists_sheets
  refine ⟨L,caps,tube,onTube,onCap,?_⟩
  have capImage (i : Bool) {x : M} (hx : x∈L.cap i) :
      S.annulus i (f.map x)∈A.materialImage := by
    rcases A.cover x with ⟨j,hj⟩|ht
    · have hj' := caps j hj
      cases i <;> cases j
      · exact Or.inl (Or.inl ⟨x,hj,rfl⟩)
      · exact (disjoint_left.mp L.disjoint hx hj').elim
      · exact (disjoint_left.mp L.disjoint hj' hx).elim
      · exact Or.inl (Or.inr ⟨x,hj,rfl⟩)
    · exact Or.inr ⟨x,ht,(onTube x ht).symm.trans (onCap i x hx (tube ht))⟩
  ext z
  constructor
  · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · exact capImage false hx
    · exact capImage true hx
    · rcases parts x hx with ht|⟨i,hi⟩
      · exact Or.inr ⟨x,ht,(onTube x ht).symm⟩
      · change S.tubeChart (L.coord x)∈_
        rw [onCap i x hi hx]
        exact capImage i hi
  · rintro ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
    · exact Or.inl (Or.inl ⟨x,caps false hx,rfl⟩)
    · exact Or.inl (Or.inr ⟨x,caps true hx,rfl⟩)
    · exact Or.inr ⟨x,tube hx,onTube x hx⟩

end OriginalAttachment
end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.OriginalAttachment.exists_sheets,
      ``ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.OriginalAttachment.exists_sheets_image] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
