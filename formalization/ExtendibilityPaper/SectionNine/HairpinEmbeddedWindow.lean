import ExtendibilityPaper.SectionNine.HairpinJoinedWindow

/-! The marked proximal arms and the distal tube form one embedded subset
of the joined material, including their overlap. Physical inverse images
on this subset give a continuous lift of any contained handle collar. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinJoin
open SectionEight ImmersedConstraints Set Topology
variable {d : ℕ} {M : Type*} [TopologicalSpace M] {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable (s : Source H M) {Q : Set M} {T : Set (Hairpin.Ambient d)} {a b : ℝ}
variable (he : InjOn s.map Q)
local notation "l" => toProximal s Q T a b
local notation "k" => toDistal s Q T a b he
local notation "f" => Glued.physicalMap l k (s.map ∘ Subtype.val) Subtype.val (fun _ => rfl)

def armWindow : Set (Glued l k) :=
  Glued.left l k '' {p | p.val∈Q} ∪ range (Glued.right l k)

private theorem arm_mixed (hb : 0≤b) (x : proximal s Q T b) (hx : x.val∈Q)
    (y : distal T a) (eq : s.map x.val=y.val) :
    Glued.left l k x=Glued.right l k y := by
  have htop : s.map x.val 0≤b := x.property.elim (fun h => h.trans hb) (fun h => h.2)
  have hmem : x.val∈overlap s Q T a b := by
    refine ⟨⟨hx,?_⟩,?_,htop⟩
    · change s.map x.val∈T
      rw [eq]; exact y.property.1
    · change a≤s.map x.val 0
      rw [eq]; exact y.property.2
  exact (Glued.left_eq_right_iff l k).mpr ⟨⟨x.val,hmem⟩,Subtype.ext rfl,Subtype.ext eq⟩

theorem armWindow_injOn (hb : 0≤b) : InjOn f (armWindow s (T:=T) (a:=a) (b:=b) he) := by
  rintro _ (⟨x,hx,rfl⟩|⟨x,rfl⟩) _ (⟨y,hy,rfl⟩|⟨y,rfl⟩) h
  · exact congrArg (Glued.left l k) (Subtype.ext (he hx hy h))
  · exact arm_mixed s he hb x hx y h
  · exact (arm_mixed s he hb y hy x h.symm).symm
  · exact congrArg (Glued.right l k) (Subtype.ext h)

variable [CompactSpace M] [T2Space M]
omit [T2Space M] in
theorem armWindow_compact (hQ : IsClosed Q) (hT : IsCompact T) :
    IsCompact (armWindow s (T:=T) (a:=a) (b:=b) he) := by
  let : CompactSpace (proximal s Q T b) := isCompact_iff_compactSpace.mp (proximal_compact s Q T hQ hT.isClosed)
  let : CompactSpace (distal T a) := isCompact_iff_compactSpace.mp (distal_compact T (a:=a) hT)
  apply IsCompact.union
  · exact (hQ.preimage continuous_subtype_val).isCompact.image (continuous_quot_mk.comp continuous_inl)
  · exact isCompact_range (continuous_quot_mk.comp continuous_inr)

/-- The restriction of the physical map is an actual closed embedding.
In particular its inverse on the physical image agrees across both cuts. -/
theorem armWindow_closedEmbedding (hQ : IsClosed Q) (hT : IsCompact T) (hb : 0≤b) :
    IsClosedEmbedding (fun p : armWindow s (T:=T) (a:=a) (b:=b) he => f p.val) := by
  let : CompactSpace (armWindow s (T:=T) (a:=a) (b:=b) he) :=
    isCompact_iff_compactSpace.mp (armWindow_compact s he hQ hT)
  have hF : Continuous f := Glued.continuous_physicalMap l k _ _ _ (s.continuous_map.comp continuous_subtype_val) continuous_subtype_val
  exact (hF.comp continuous_subtype_val).isClosedEmbedding (fun p q h => Subtype.ext
    (armWindow_injOn s he hb p.property q.property h))

/-- Any physical subset covered by the arms and the distal tube lifts
continuously, with a unique material point on this specified sheet. -/
theorem exists_armWindow_lift (hQ : IsClosed Q) (hT : IsCompact T) (hb : 0≤b)
    {P : Set (Hairpin.Ambient d)} (cover : P⊆f '' armWindow s he) :
    ∃ j : C(P,Glued l k), ∀ x, f (j x)=x.val ∧ j x∈armWindow s he ∧
      ∀ y∈armWindow s he, f y=x.val → y=j x := by
  let A := armWindow s (T:=T) (a:=a) (b:=b) he
  let g := fun z : A => f z.val
  let E := (armWindow_closedEmbedding s he hQ hT hb (a:=a)).isEmbedding.toHomeomorph
  have hin (x : P) : x.val∈range g := by
    obtain ⟨z,hz,eq⟩ := cover x.property
    exact ⟨⟨z,hz⟩,eq⟩
  let m : P → range g := fun x => ⟨x.val,hin x⟩
  have hm : Continuous m := continuous_subtype_val.subtype_mk _
  let j : C(P,Glued l k) := ⟨fun x => (E.symm (m x)).val,
    continuous_subtype_val.comp (E.symm.continuous.comp hm)⟩
  refine ⟨j,fun x => ?_⟩
  have eq : f (j x)=x.val := congrArg Subtype.val (E.apply_symm_apply (m x))
  exact ⟨eq,(E.symm (m x)).property,fun y hy heq =>
    armWindow_injOn s he hb hy (E.symm (m x)).property (heq.trans eq.symm)⟩

end ExtendibilityPaper.SectionNine.HairpinJoin
