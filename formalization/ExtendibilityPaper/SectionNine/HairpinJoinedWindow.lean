import ExtendibilityPaper.SectionNine.HairpinJoinedSource

/-! A joined material window made by clipping the marked part of the
actual proximal parent and the physical tube at two axial cuts. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open Set Topology SectionEight ImmersedConstraints
variable {d : ℕ} {M : Type*} [TopologicalSpace M]
variable {H : AmbientSpinSystem (Hairpin.Ambient d)} (s : Source H M)
variable (Q : Set M) (tube : Set (Hairpin.Ambient d))

/-- Preserve every proximal sheet below zero. Above zero only the
marked arm occurrences in the chosen physical tube are retained. -/
def proximal (b : ℝ) : Set M :=
  {x | s.map x 0 ≤ 0} ∪ ((Q ∩ s.map ⁻¹' tube) ∩ {x | s.map x 0 ≤ b})

def distal (a : ℝ) := tube ∩ {x | a ≤ x 0}
def overlap (a b : ℝ) := ((Q ∩ s.map ⁻¹' tube) ∩ {x | s.map x 0 ∈ Icc a b})

def toProximal (a b : ℝ) : overlap s Q tube a b ↪ proximal s Q tube b where
  toFun x := ⟨x.val,Or.inr ⟨x.property.1,x.property.2.2⟩⟩
  inj' _ _ he := Subtype.ext (congrArg (fun x : proximal s Q tube b => x.val) he)

def toDistal (a b : ℝ) (he : InjOn s.map Q) : overlap s Q tube a b ↪ distal tube a where
  toFun x := ⟨s.map x.val, x.property.1.2,x.property.2.1⟩
  inj' x y h := Subtype.ext (he x.property.1.1 y.property.1.1 (congrArg Subtype.val h))

private theorem axial_cont : Continuous (fun x => s.map x 0) :=
  (PiLp.continuous_apply 2 _ 0).comp s.continuous_map

theorem proximal_compact [CompactSpace M] {b : ℝ} (hQ : IsClosed Q) (hT : IsClosed tube) :
    IsCompact (proximal s Q tube b) :=
  ((isClosed_le (axial_cont s) continuous_const).union
    ((hQ.inter (hT.preimage s.continuous_map)).inter (isClosed_le (axial_cont s) continuous_const))).isCompact

theorem distal_compact {a : ℝ} (hT : IsCompact tube) : IsCompact (distal tube a) :=
  hT.inter_right (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))

theorem overlap_compact [CompactSpace M] {a b : ℝ} (hQ : IsClosed Q) (hT : IsClosed tube) :
    IsCompact (overlap s Q tube a b) :=
  ((hQ.inter (hT.preimage s.continuous_map)).inter (isClosed_Icc.preimage (axial_cont s))).isCompact

def proximalSource (b : ℝ) : Source H (proximal s Q tube b) where
  map x := s.map x.val
  continuous_map := s.continuous_map.comp continuous_subtype_val
  locally_injective := by
    intro x
    obtain ⟨U,ho,hx,hi⟩ := s.locally_injective x.val
    exact ⟨Subtype.val ⁻¹' U,ho.preimage continuous_subtype_val,hx,
      fun _ hp _ hq h => Subtype.ext (hi hp hq h)⟩

def distalSource (a : ℝ) : Source H (distal tube a) :=
  ⟨Subtype.val,continuous_subtype_val,fun _ => ⟨univ,isOpen_univ,trivial,Subtype.val_injective.injOn⟩⟩

variable {Q tube} [CompactSpace M] [T2Space M]
variable {a b : ℝ} (ha : 0<a) (hab : a<b)
variable (hQ : IsClosed Q) (hT : IsCompact tube) (he : InjOn s.map Q)
variable (hc : ∀ x ∈ tube, x 0 ∈ Icc a b → x ∈ s.map '' Q)
local notation "l" => toProximal s Q tube a b
local notation "k" => toDistal s Q tube a b he

include hQ hT in
theorem proximal_closedEmbedding : IsClosedEmbedding l := by
  let : CompactSpace (overlap s Q tube a b) := isCompact_iff_compactSpace.mp (overlap_compact s Q tube (a:=a) (b:=b) hQ hT.isClosed)
  exact (continuous_subtype_val.subtype_mk _).isClosedEmbedding (toProximal s Q tube a b).injective

omit [T2Space M] in
include hQ hT in
theorem distal_closedEmbedding : IsClosedEmbedding k := by
  let : CompactSpace (overlap s Q tube a b) := isCompact_iff_compactSpace.mp (overlap_compact s Q tube (a:=a) (b:=b) hQ hT.isClosed)
  exact ((s.continuous_map.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding (toDistal s Q tube a b he).injective

omit [CompactSpace M] [T2Space M] in
include ha in
theorem proximal_cut (x : proximal s Q tube b) (hx : a < s.map x.val 0) : x ∈ range l := by
  obtain h | h := x.property
  · exact False.elim ((show ¬ s.map x.val 0 ≤ 0 by linarith) h)
  · exact ⟨⟨x.val,h.1,hx.le,h.2⟩,Subtype.ext rfl⟩

omit [CompactSpace M] [T2Space M] in
include hc in
theorem distal_cut (y : distal tube a) (hy : y.val 0 < b) : y ∈ range k := by
  obtain ⟨x,hx,eq⟩ := hc y.val y.property.1 ⟨y.property.2,hy.le⟩
  have hmem : x ∈ overlap s Q tube a b := by
    refine ⟨⟨hx,?_⟩,?_⟩
    · change s.map x ∈ tube
      simpa only [eq] using y.property.1
    · change s.map x 0 ∈ Icc a b
      rw [eq]
      exact ⟨y.property.2,hy.le⟩
  exact ⟨⟨x,hmem⟩,Subtype.ext eq⟩

/-- The closed quotient identifies exactly the corresponding points on
the embedded straight arms; distinct proximal sheets remain distinct. -/
def clippedSource : Source H (Glued l k) :=
  source l k (proximal_closedEmbedding s hQ hT) (distal_closedEmbedding s hQ hT he)
    (proximalSource s Q tube b) (distalSource tube a) (fun _ => rfl) hab
    (proximal_cut s ha) (distal_cut s he hc)

end ExtendibilityPaper.SectionNine.HairpinJoin
