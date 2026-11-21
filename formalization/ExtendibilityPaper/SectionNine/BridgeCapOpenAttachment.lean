import ExtendibilityPaper.SectionNine.BridgeCapMaterialCollarPlacement

/-! Thicken all three material pieces at once. Every intersection of the
open pieces lies in the prescribed smooth collar transition. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)

private theorem thicken_intersection {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {K L U : Set X} (k : IsClosed K) (l : IsClosed L) (op : IsOpen U) (sub : K ∩ L ⊆ U) :
    ∃ v w : Set X, IsOpen v ∧ IsOpen w ∧ K⊆v ∧ L⊆w ∧ v ∩ w ⊆ U := by
  obtain ⟨v,w,ov,ow,kv,lw,dis⟩ := normal_separation (k.sdiff op) (l.sdiff op)
    (disjoint_left.mpr fun _ hx hy => hx.2 (sub ⟨hx.1,hy.1⟩))
  refine ⟨v∪U,w∪U,ov.union op,ow.union op,?_,?_,?_⟩
  · intro x hx; by_cases h : x∈U
    · exact Or.inr h
    · exact Or.inl (kv ⟨hx,h⟩)
  · intro x hx; by_cases h : x∈U
    · exact Or.inr h
    · exact Or.inl (lw ⟨hx,h⟩)
  · rintro x ⟨hv|hu,hw|hu'⟩
    · exact False.elim (disjoint_left.mp dis hv hw)
    all_goals assumption

/-- Open cap charts and an open handle chart form an ambient neighborhood
of the glued body. Their overlaps use the given smooth material collars,
including beyond the closed seam. -/
theorem open_attachment_neighborhood (A : Bool → V ≃ₘ[ℝ] P)
    (a : Bool → OpenPartialHomeomorph P V) (W : Bool → Set P)
    (openW : ∀ i, IsOpen (W i))
    (face : ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ W i) (onA : ∀ i, W i ⊆ (a i).source)
    (caps : ∀ i z, ((A i z).1-3*portSign i)^2+‖(A i z).2‖^2≤1 ↔ z∈closedBall 0 1)
    (matchCollar : ∀ i p, p∈W i → A i (a i p)=physicalHandle (portSign i*(1+p.1),p.2)) :
    ∃ (C : Bool → Set P) (T : Set P) (e : OpenPartialHomeomorph P P),
      (∀ i, IsOpen (C i) ∧ A i '' closedBall 0 1 ⊆ C i) ∧ Disjoint (C false) (C true) ∧
      IsOpen T ∧ physicalHandle '' (Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1) ⊆ T ∧
      T ⊆ e.target ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      EqOn e physicalHandle e.source ∧
      ∀ i y, y∈C i ∩ T → ∃ p∈W i, (A i).symm y=a i p ∧
        e.symm y=(portSign i*(1+p.1),p.2) := by
  let X := Icc (-1:ℝ) 1 ×ˢ closedBall (0:E) 1
  let B (i : Bool) := A i '' closedBall 0 1
  let H := physicalHandle '' X
  obtain ⟨e,dom,se,si,eq⟩ := physical_handle_chart (m:=m)
  have cB (i : Bool) : IsClosed (B i) := ((isCompact_closedBall _ _).image (A i).continuous).isClosed
  have cH : IsClosed H := ((isCompact_Icc.prod (isCompact_closedBall _ _)).image smooth_physicalHandle.continuous).isClosed
  have th : H⊆e.target := by
    rintro _ ⟨p,hp,rfl⟩; rw [←eq (dom hp)]; exact e.map_source (dom hp)
  have inCap (i : Bool) {p : P} (h : p∈B i) : (p.1-3*portSign i)^2+‖p.2‖^2≤1 := by
    obtain ⟨z,hz,rfl⟩ := h; exact (caps i z).mpr hz
  have dis : Disjoint (B false) (B true) := by
    apply disjoint_left.mpr
    intro p h k
    have l := inCap false h
    have r := inCap true k
    simp [portSign] at l r
    nlinarith [sq_nonneg p.1,sq_nonneg ‖p.2‖]
  obtain ⟨L,R,ol,or',bl,br,lr⟩ := normal_separation (cB false) (cB true) dis
  let D (i : Bool) := if i then R else L
  let J (i : Bool) (p : P) : P := (portSign i*(1+p.1),p.2)
  let F (i : Bool) := W i ∩ (J i ⁻¹' e.source)
  have jo (i : Bool) : Continuous (J i) := (continuous_const.mul (continuous_const.add continuous_fst)).prodMk continuous_snd
  have of' (i : Bool) : IsOpen (F i) := (openW i).inter (e.open_source.preimage (jo i))
  let U (i : Bool) := A i '' (a i '' F i)
  have ou (i : Bool) : IsOpen (U i) := (A i).toHomeomorph.isOpenMap _
    ((a i).isOpen_image_of_subset_source (of' i) (inter_subset_left.trans (onA i)))
  have meet (i : Bool) : B i ∩ H ⊆ U i := by
    rintro _ ⟨hb,⟨⟨u,x⟩,⟨hu,hx⟩,rfl⟩⟩
    have test := physicalHandle_meets_caps (abs_le.mpr hu) (mem_closedBall_zero_iff.mp hx)
    have cap := inCap i hb
    have h : u=portSign i := by
      cases i
      · exact test.2.mp (by simpa [portSign] using cap)
      · exact test.1.mp (by simpa [portSign] using cap)
    have wall : J i (0,x)=(u,x) := by simp [J,h]
    have w := face i (show ((0:ℝ),x)∈{0} ×ˢ closedBall (0:E) 1 from ⟨rfl,hx⟩)
    refine ⟨_,⟨(0,x),⟨w,?_⟩,rfl⟩,?_⟩
    · change J i (0,x) ∈ e.source; rw [wall]; exact dom ⟨hu,hx⟩
    · exact (matchCollar i _ w).trans (congrArg physicalHandle wall)
  choose C T oc ot bc ht overlap using fun i => thicken_intersection (cB i) cH (ou i) (meet i)
  refine ⟨fun i => C i ∩ D i,(T false ∩ T true) ∩ e.target,e,?_,?_,
    ((ot false).inter (ot true)).inter e.open_target,subset_inter (subset_inter (ht false) (ht true)) th,
    inter_subset_right,se,si,eq,?_⟩
  · intro i
    exact ⟨(oc i).inter (by cases i <;> assumption),subset_inter (bc i) (by cases i <;> assumption)⟩
  · exact lr.mono inter_subset_right inter_subset_right
  · rintro i y ⟨hc,hty⟩
    have yt : y∈T i := by cases i; exact hty.1.1; exact hty.1.2
    obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := overlap i ⟨hc.1,yt⟩
    refine ⟨p,hp.1,(A i).symm_apply_apply _,?_⟩
    change e.symm (A i (a i p))=J i p
    rw [matchCollar i p hp.1,←eq hp.2,e.left_inv hp.2]

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
