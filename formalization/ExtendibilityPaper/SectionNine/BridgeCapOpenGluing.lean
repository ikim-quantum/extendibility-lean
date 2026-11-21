import ExtendibilityPaper.SectionNine.BridgeCapOpenAttachment

/-! The open attachment quotient.

`open_attachment_neighborhood` produces two open physical cap neighborhoods
`C i` and an open physical handle neighborhood `T` inside the target of the
handle chart `e`. Their material domains are `A i ⁻¹' C i` and
`e.source ∩ e ⁻¹' T`. The quotient of the sum of these three material
domains identifies a cap point `z` with a handle point `q` exactly when
`z = a i p` and `q = (portSign i * (1 + p.1), p.2)` for a point `p` of the
prescribed seam collar `W i`. The relation is material: it never compares
physical images.

The physical projection of this quotient is a homeomorphism onto the open
set `C false ∪ C true ∪ T`. It is `A i` on the cap pieces and `e` on the
handle piece, so smoothness on the quotient is tested on the three
material pieces. No rounding has been chosen at this stage. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "P" => ℝ × E
local notation "V" => Ambient (m+1)

namespace OpenGluing

section Definitions
variable (A : Bool → Ambient (m+1) ≃ₘ[ℝ] ℝ × Ambient m)
  (a : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1)))
  (W C : Bool → Set (ℝ × Ambient m)) (T : Set (ℝ × Ambient m))
  (e : OpenPartialHomeomorph (ℝ × Ambient m) (ℝ × Ambient m))

/-- The sum of the two cap material domains and the handle material domain. -/
abbrev Pieces : Type := (Σ i : Bool, ↥(A i ⁻¹' C i)) ⊕ ↥(e.source ∩ e ⁻¹' T)

/-- The material seam relation. A cap point is related to a handle point
exactly when both are named by one point of the prescribed collar. -/
def Seam : Pieces A C T e → Pieces A C T e → Prop
  | Sum.inl x, Sum.inr q =>
      ∃ p ∈ W x.1, (x.2 : V) = a x.1 p ∧ (q : P) = (portSign x.1 * (1 + p.1), p.2)
  | _, _ => False

/-- The open attachment quotient. -/
abbrev Body : Type := Quot (Seam A a W C T e)

/-- The physical placement of a material point. -/
def place : Pieces A C T e → P := Sum.elim (fun x => A x.1 x.2) (fun q => e q)

end Definitions

variable {A : Bool → Ambient (m+1) ≃ₘ[ℝ] ℝ × Ambient m}
  {a : Bool → OpenPartialHomeomorph (ℝ × Ambient m) (Ambient (m+1))}
  {W C : Bool → Set (ℝ × Ambient m)} {T : Set (ℝ × Ambient m)}
  {e : OpenPartialHomeomorph (ℝ × Ambient m) (ℝ × Ambient m)}

/-- The class of a cap material point. -/
def cap (i : Bool) (z : ↥(A i ⁻¹' C i)) : Body A a W C T e := Quot.mk _ (Sum.inl ⟨i, z⟩)

/-- The class of a handle material point. -/
def handle (q : ↥(e.source ∩ e ⁻¹' T)) : Body A a W C T e := Quot.mk _ (Sum.inr q)

/-- Every point of the quotient is the class of a cap point or of a handle point. -/
@[elab_as_elim] theorem body_cases {motive : Body A a W C T e → Prop}
    (onCap : ∀ i z, motive (cap i z)) (onHandle : ∀ q, motive (handle q)) (x : Body A a W C T e) :
    motive x := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with ⟨i, z⟩ | q
    · exact onCap i z
    · exact onHandle q

theorem continuous_cap (i : Bool) :
    Continuous (cap i : ↥(A i ⁻¹' C i) → Body A a W C T e) :=
  continuous_quot_mk.comp (continuous_inl.comp continuous_sigmaMk)

theorem continuous_handle :
    Continuous (handle : ↥(e.source ∩ e ⁻¹' T) → Body A a W C T e) :=
  continuous_quot_mk.comp continuous_inr

/-- Points named by one collar point are identified. -/
theorem cap_eq_handle {i : Bool} {z : ↥(A i ⁻¹' C i)} {q : ↥(e.source ∩ e ⁻¹' T)} {p : P}
    (hp : p ∈ W i) (hz : (z : V) = a i p) (hq : (q : P) = (portSign i * (1 + p.1), p.2)) :
    (cap i z : Body A a W C T e) = handle q :=
  Quot.sound ⟨p, hp, hz, hq⟩

theorem continuous_place : Continuous (place A C T e) :=
  Continuous.sumElim (continuous_sigma fun i => (A i).continuous.comp continuous_subtype_val)
    (e.continuousOn.comp_continuous continuous_subtype_val fun q => q.2.1)

theorem isOpenMap_place (openC : ∀ i, IsOpen (C i)) (openT : IsOpen T) :
    IsOpenMap (place A C T e) := by
  refine isOpenMap_sum.2 ⟨isOpenMap_sigma.2 fun i => ?_, ?_⟩
  · exact (A i).toHomeomorph.isOpenMap.comp
      ((openC i).preimage (A i).continuous).isOpenMap_subtype_val
  · intro U hU
    have image : place A C T e ∘ Sum.inr '' U = e '' (Subtype.val '' U) := by
      rw [image_image]; rfl
    change IsOpen (place A C T e ∘ Sum.inr '' U)
    rw [image]
    exact e.isOpen_image_of_subset_source
      ((e.isOpen_inter_preimage openT).isOpenMap_subtype_val U hU)
      (by rintro _ ⟨q, -, rfl⟩; exact q.2.1)

theorem place_eq_of_seam
    (matchCollar : ∀ i p, p ∈ W i → A i (a i p) = physicalHandle (portSign i * (1 + p.1), p.2))
    (onSource : EqOn e physicalHandle e.source) {x y : Pieces A C T e}
    (h : Seam A a W C T e x y) : place A C T e x = place A C T e y := by
  rcases x with x | q <;> rcases y with y | q'
  · exact False.elim h
  · obtain ⟨p, hp, hz, hq⟩ := h
    change A x.1 x.2 = e q'
    rw [hz, matchCollar _ p hp, onSource q'.2.1, hq]
  · exact False.elim h
  · exact False.elim h

variable (matchCollar : ∀ i p, p ∈ W i →
    A i (a i p) = physicalHandle (portSign i * (1 + p.1), p.2))
  (onSource : EqOn e physicalHandle e.source)

variable (C T) in
/-- The physical projection of the open attachment quotient. -/
def proj : Body A a W C T e → P :=
  Quot.lift (place A C T e) fun _ _ => place_eq_of_seam matchCollar onSource

@[simp] theorem proj_cap (i : Bool) (z : ↥(A i ⁻¹' C i)) :
    proj C T matchCollar onSource (cap i z) = A i z := rfl

@[simp] theorem proj_handle (q : ↥(e.source ∩ e ⁻¹' T)) :
    proj C T matchCollar onSource (handle q) = e q := rfl

theorem continuous_proj : Continuous (proj C T matchCollar onSource) :=
  continuous_quot_lift _ continuous_place

theorem isOpenMap_proj (openC : ∀ i, IsOpen (C i)) (openT : IsOpen T) :
    IsOpenMap (proj C T matchCollar onSource) := by
  intro U hU
  have image : proj C T matchCollar onSource '' U =
      place A C T e '' (Quot.mk (Seam A a W C T e) ⁻¹' U) := by
    ext y; constructor
    · rintro ⟨⟨x⟩, hx, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, hx, rfl⟩
  rw [image]
  exact isOpenMap_place openC openT _ (hU.preimage continuous_quot_mk)

/-- A cap point and a handle point with one physical image are named by one
collar point. -/
theorem collar_of_place_eq
    (overlap : ∀ i y, y ∈ C i ∩ T → ∃ p ∈ W i, (A i).symm y = a i p ∧
      e.symm y = (portSign i * (1 + p.1), p.2))
    {i : Bool} {z : ↥(A i ⁻¹' C i)} {q : ↥(e.source ∩ e ⁻¹' T)} (h : A i z = e q) :
    ∃ p ∈ W i, (z : V) = a i p ∧ (q : P) = (portSign i * (1 + p.1), p.2) := by
  obtain ⟨p, hp, hz, hq⟩ := overlap i (A i z) ⟨z.2, h ▸ q.2.2⟩
  refine ⟨p, hp, ?_, ?_⟩
  · rw [← hz, (A i).symm_apply_apply]
  · rw [← hq, h, e.left_inv q.2.1]

theorem proj_injective (disjointC : Disjoint (C false) (C true))
    (overlap : ∀ i y, y ∈ C i ∩ T → ∃ p ∈ W i, (A i).symm y = a i p ∧
      e.symm y = (portSign i * (1 + p.1), p.2)) :
    Injective (proj C T matchCollar onSource) := by
  have glue {i : Bool} {z : ↥(A i ⁻¹' C i)} {q : ↥(e.source ∩ e ⁻¹' T)} (h : A i z = e q) :
      (cap i z : Body A a W C T e) = handle q := by
    obtain ⟨p, hp, hz, hq⟩ := collar_of_place_eq overlap h
    exact cap_eq_handle hp hz hq
  have apart {z : ↥(A false ⁻¹' C false)} {z' : ↥(A true ⁻¹' C true)}
      (h : A false z = A true z') : False :=
    disjoint_left.mp disjointC z.2 (h ▸ z'.2)
  intro x y
  induction x using body_cases with
  | onCap i z =>
    induction y using body_cases with
    | onCap j z' =>
      intro h
      change A i z = A j z' at h
      cases i <;> cases j
      · rw [Subtype.ext ((A false).injective h)]
      · exact (apart h).elim
      · exact (apart h.symm).elim
      · rw [Subtype.ext ((A true).injective h)]
    | onHandle q => exact fun h => glue h
  | onHandle q =>
    induction y using body_cases with
    | onCap j z' => exact fun h => (glue h.symm).symm
    | onHandle q' =>
      intro h
      rw [Subtype.ext (e.injOn q.2.1 q'.2.1 h)]

theorem range_proj (inTarget : T ⊆ e.target) :
    range (proj C T matchCollar onSource) = C false ∪ C true ∪ T := by
  apply Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using body_cases with
    | onCap i z => cases i; exact Or.inl (Or.inl z.2); exact Or.inl (Or.inr z.2)
    | onHandle q => exact Or.inr q.2.2
  · have fromCap (i : Bool) {y : P} (hy : y ∈ C i) :
        y ∈ range (proj C T matchCollar onSource) :=
      ⟨cap i ⟨(A i).symm y, by simpa using hy⟩, (A i).apply_symm_apply y⟩
    rintro y ((hy | hy) | hy)
    · exact fromCap false hy
    · exact fromCap true hy
    · have right := e.right_inv (inTarget hy)
      exact ⟨handle ⟨e.symm y, e.map_target (inTarget hy), by simpa [right] using hy⟩, right⟩

/-- The open attachment quotient is the open set `C false ∪ C true ∪ T`.
The hypotheses are those returned by `open_attachment_neighborhood`. -/
def homeomorph (openC : ∀ i, IsOpen (C i)) (disjointC : Disjoint (C false) (C true))
    (openT : IsOpen T) (inTarget : T ⊆ e.target)
    (overlap : ∀ i y, y ∈ C i ∩ T → ∃ p ∈ W i, (A i).symm y = a i p ∧
      e.symm y = (portSign i * (1 + p.1), p.2)) :
    Body A a W C T e ≃ₜ ↥(C false ∪ C true ∪ T) :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_proj matchCollar onSource)
    (proj_injective matchCollar onSource disjointC overlap)
    (isOpenMap_proj matchCollar onSource openC openT)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_proj matchCollar onSource inTarget))

section Homeomorph
variable (openC : ∀ i, IsOpen (C i)) (disjointC : Disjoint (C false) (C true))
  (openT : IsOpen T) (inTarget : T ⊆ e.target)
  (overlap : ∀ i y, y ∈ C i ∩ T → ∃ p ∈ W i, (A i).symm y = a i p ∧
    e.symm y = (portSign i * (1 + p.1), p.2))

local notation "Φ" => homeomorph matchCollar onSource openC disjointC openT inTarget overlap

@[simp] theorem homeomorph_coe (x : Body A a W C T e) :
    (Φ x : P) = proj C T matchCollar onSource x := rfl

theorem homeomorph_cap (i : Bool) (z : ↥(A i ⁻¹' C i)) : (Φ (cap i z) : P) = A i z := rfl

theorem homeomorph_handle (q : ↥(e.source ∩ e ⁻¹' T)) : (Φ (handle q) : P) = e q := rfl

/-- On a cap neighborhood the inverse is the inverse cap diffeomorphism. -/
theorem homeomorph_symm_cap (i : Bool) (z : ↥(A i ⁻¹' C i)) (h : A i z ∈ C false ∪ C true ∪ T) :
    (Φ).symm ⟨A i z, h⟩ = cap i z :=
  (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)

/-- On the handle neighborhood the inverse is the inverse handle chart. -/
theorem homeomorph_symm_handle (q : ↥(e.source ∩ e ⁻¹' T)) (h : e q ∈ C false ∪ C true ∪ T) :
    (Φ).symm ⟨e q, h⟩ = handle q :=
  (Homeomorph.symm_apply_eq _).2 (Subtype.ext rfl)

include matchCollar onSource overlap in
/-- The quotient identifies a cap point with a handle point exactly along
the prescribed collar. -/
theorem cap_eq_handle_iff {i : Bool} {z : ↥(A i ⁻¹' C i)} {q : ↥(e.source ∩ e ⁻¹' T)} :
    (cap i z : Body A a W C T e) = handle q ↔
      ∃ p ∈ W i, (z : V) = a i p ∧ (q : P) = (portSign i * (1 + p.1), p.2) := by
  constructor
  · intro h
    exact collar_of_place_eq overlap (congrArg (proj C T matchCollar onSource) h)
  · rintro ⟨p, hp, hz, hq⟩
    exact cap_eq_handle hp hz hq

include matchCollar onSource disjointC in
/-- Distinct cap material points stay distinct in the quotient. -/
theorem cap_eq_cap_iff {i j : Bool} {z : ↥(A i ⁻¹' C i)} {z' : ↥(A j ⁻¹' C j)} :
    (cap i z : Body A a W C T e) = cap j z' ↔ i = j ∧ (z : V) = z' := by
  constructor
  · intro h
    have image : A i z = A j z' := congrArg (proj C T matchCollar onSource) h
    have same : i = j := by
      by_contra ne
      have hz := z.2
      have hz' := z'.2
      rw [mem_preimage, image] at hz
      cases i <;> cases j <;> first
        | exact ne rfl
        | exact disjoint_left.mp disjointC hz hz'
        | exact disjoint_left.mp disjointC hz' hz
    subst same
    exact ⟨rfl, (A i).injective image⟩
  · rintro ⟨rfl, h⟩
    rw [Subtype.ext h]

include matchCollar onSource in
/-- Distinct handle material points stay distinct in the quotient. -/
theorem handle_injective :
    Injective (handle : ↥(e.source ∩ e ⁻¹' T) → Body A a W C T e) := fun q q' h =>
  Subtype.ext (e.injOn q.2.1 q'.2.1 (congrArg (proj C T matchCollar onSource) h))

end Homeomorph

/-- On the overlap the cap point is the class of its handle chart coordinate. -/
theorem cap_eq_handle_symm (inTarget : T ⊆ e.target)
    (overlap : ∀ i y, y ∈ C i ∩ T → ∃ p ∈ W i, (A i).symm y = a i p ∧
      e.symm y = (portSign i * (1 + p.1), p.2))
    (i : Bool) (z : ↥(A i ⁻¹' C i)) (h : A i z ∈ T) :
    (cap i z : Body A a W C T e) =
      handle ⟨e.symm (A i z), e.map_target (inTarget h),
        by simpa [e.right_inv (inTarget h)] using h⟩ := by
  obtain ⟨p, hp, hz, hq⟩ := overlap i (A i z) ⟨z.2, h⟩
  exact cap_eq_handle hp (by rw [← hz, (A i).symm_apply_apply]) hq

section Smooth
variable (smoothChart : ContDiffOn ℝ ∞ e e.source)
  (smoothInverse : ContDiffOn ℝ ∞ e.symm e.target)

variable (A C) in
include smoothInverse in
/-- The transition from a cap piece to the handle piece is smooth. -/
theorem contDiffOn_cap_to_handle (inTarget : T ⊆ e.target) (i : Bool) :
    ContDiffOn ℝ ∞ (fun z => e.symm (A i z)) (A i ⁻¹' (C i ∩ T)) :=
  smoothInverse.comp (A i).contDiff.contDiffOn fun _ hz => inTarget hz.2

variable (A C T) in
include smoothChart in
/-- The transition from the handle piece to a cap piece is smooth. -/
theorem contDiffOn_handle_to_cap (i : Bool) :
    ContDiffOn ℝ ∞ (fun q => (A i).symm (e q)) (e.source ∩ e ⁻¹' (C i ∩ T)) :=
  (A i).symm.contDiff.comp_contDiffOn (smoothChart.mono inter_subset_left)

variable (A) in
include smoothChart smoothInverse in
/-- A function on the open union is smooth exactly when its pullbacks to the
three material pieces are smooth. The pullbacks use the global cap
diffeomorphisms and the handle chart. -/
theorem contDiffOn_iff_pieces {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (openC : ∀ i, IsOpen (C i)) (openT : IsOpen T) (inTarget : T ⊆ e.target) (g : P → F) :
    ContDiffOn ℝ ∞ g (C false ∪ C true ∪ T) ↔
      (∀ i, ContDiffOn ℝ ∞ (g ∘ A i) (A i ⁻¹' C i)) ∧
        ContDiffOn ℝ ∞ (g ∘ e) (e.source ∩ e ⁻¹' T) := by
  constructor
  · intro h
    refine ⟨fun i => h.comp (A i).contDiff.contDiffOn fun z hz => ?_,
      h.comp (smoothChart.mono inter_subset_left) fun q hq => Or.inr hq.2⟩
    cases i; exact Or.inl (Or.inl hz); exact Or.inl (Or.inr hz)
  · rintro ⟨hc, ht⟩
    have onCap (i : Bool) : ContDiffOn ℝ ∞ g (C i) := by
      have h := (hc i).comp (A i).symm.contDiff.contDiffOn
        (s := C i) fun y hy => by simpa using hy
      refine h.congr fun y _ => ?_
      simp
    have onHandle : ContDiffOn ℝ ∞ g T := by
      have h := ht.comp (smoothInverse.mono inTarget) (s := T) fun y hy =>
        ⟨e.map_target (inTarget hy), by simpa [e.right_inv (inTarget hy)] using hy⟩
      refine h.congr fun y hy => ?_
      simp [e.right_inv (inTarget hy)]
    exact (((onCap false).union_of_isOpen (onCap true) (openC false) (openC true)).union_of_isOpen
      onHandle ((openC false).union (openC true)) openT)

end Smooth

end OpenGluing

/-- The cover of `open_attachment_neighborhood` realizes the open attachment
quotient: its physical projection is a homeomorphism onto the open union
of the three physical neighborhoods, equal to `A i` on cap representatives
and to `e` on handle representatives. -/
theorem open_attachment_gluing (A : Bool → V ≃ₘ[ℝ] P)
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
      (∀ i y, y∈C i ∩ T → ∃ p∈W i, (A i).symm y=a i p ∧
        e.symm y=(portSign i*(1+p.1),p.2)) ∧
      IsOpen (C false ∪ C true ∪ T) ∧
      ∃ Φ : OpenGluing.Body A a W C T e ≃ₜ ↥(C false ∪ C true ∪ T),
        (∀ i z, (Φ (OpenGluing.cap i z) : P) = A i z) ∧
        ∀ q, (Φ (OpenGluing.handle q) : P) = e q := by
  obtain ⟨C, T, e, hC, disjointC, openT, hT, inTarget, smoothChart, smoothInverse, onSource,
    overlap⟩ := open_attachment_neighborhood A a W openW face onA caps matchCollar
  exact ⟨C, T, e, hC, disjointC, openT, hT, inTarget, smoothChart, smoothInverse, onSource,
    overlap, ((hC false).1.union (hC true).1).union openT,
    OpenGluing.homeomorph matchCollar onSource (fun i => (hC i).1) disjointC openT inTarget
      overlap, fun _ _ => rfl, fun _ => rfl⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
