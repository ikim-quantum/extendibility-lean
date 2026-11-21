import ExtendibilityPaper.SectionNine.ReverseActualArmMarks

/-! # The double of two arms along their common core

Two closed sets `S false` and `S true` of the ambient space, the arms, are
doubled along a set `C` contained in both: a space `X` with a continuous
map `phys` to the ambient space and two continuous sheet maps `emb k` from
the arms, such that `phys` is the inclusion on each sheet, every point of
`X` lies on a sheet, and two sheet points are one point of `X` exactly when
they have the same position and lie on the same sheet or in `C`. No
smooth structure enters here.

The arms have the shape of Proposition 9.12. With an outer set `O`, a
filling `U`, the closed attaching sets `Bc` and `Dc` and the core `C`,

`S false = (O \ U) ∪ Bc ∪ C`, `S true = (O \ U) ∪ Dc ∪ C`.

The pieces of the double are the two copies of the annulus `O \ U`, the
set `Bc` on the first sheet, the set `Dc` on the second sheet and the
core. The set identities between them which Proposition 9.12 requires of
the bridge are proved: each arm is its annulus with its attaching piece
and the core, the two attaching pieces meet only in the core, the two
annuli are disjoint, each annulus meets the tube only on the frontier of
the filling inside its own attaching piece, the pieces cover the double
and the tube is closed.

A round parametrization of a set contained in an arm is lifted to the
double through the sheet map. For a parametrization of the annulus and for
parametrizations of the two arms, the lifts are the marks of the two
annuli and of the two readout arms, and the identities above are restated
for their ranges and faces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReverseGeneralArms
open ExtendibilityPaper.Geometry ExtendibilityPaper.SectionNine.ReverseActualArmSource
variable {d : ℕ} [NeZero d]

/-- The double of the two arms `S false`, `S true` along `C`. -/
structure Doubling (S : Bool → Set (Ambient d)) (C : Set (Ambient d)) (X : Type*)
    [TopologicalSpace X] where
  phys : X → Ambient d
  emb : (k : Bool) → S k → X
  continuous_phys : Continuous phys
  continuous_emb : ∀ k, Continuous (emb k)
  phys_emb : ∀ (k : Bool) (x : S k), phys (emb k x) = x.val
  emb_eq_iff : ∀ {i j : Bool} (x : S i) (y : S j),
    emb i x = emb j y ↔ x.val = y.val ∧ (i = j ∨ x.val ∈ C)
  exists_emb : ∀ p : X, ∃ (k : Bool) (x : S k), emb k x = p

/-- The shape of the two arms of Proposition 9.12: an outer set `O`, a
filling `U`, the closed attaching sets `Bc`, `Dc` and the core `C`. -/
structure Shape (S : Bool → Set (Ambient d)) (C O U Bc Dc : Set (Ambient d)) : Prop where
  sheet_false : S false = (O \ U) ∪ Bc ∪ C
  sheet_true : S true = (O \ U) ∪ Dc ∪ C
  sheet_sub : ∀ k, S k ⊆ O
  compact : ∀ k, IsCompact (S k)
  core_sub : C ⊆ U
  lower_sub : Bc ⊆ closure U
  upper_sub : Dc ⊆ closure U
  closed_core : IsClosed C
  closed_lower : IsClosed Bc
  closed_upper : IsClosed Dc

namespace Shape
variable {S : Bool → Set (Ambient d)} {C O U Bc Dc : Set (Ambient d)} (Z : Shape S C O U Bc Dc)
include Z

theorem core_sheet (k : Bool) : C ⊆ S k := by
  intro x hx
  cases k
  · rw [Z.sheet_false]
    exact Or.inr hx
  · rw [Z.sheet_true]
    exact Or.inr hx

theorem annulus_sheet (k : Bool) : O \ U ⊆ S k := by
  intro x hx
  cases k
  · rw [Z.sheet_false]
    exact Or.inl (Or.inl hx)
  · rw [Z.sheet_true]
    exact Or.inl (Or.inl hx)

end Shape

namespace Doubling
variable {S : Bool → Set (Ambient d)} {C O U Bc Dc : Set (Ambient d)} {X : Type*}
  [TopologicalSpace X] (W : Doubling S C X)

theorem emb_injective (k : Bool) : Injective (W.emb k) := fun x y h =>
  Subtype.ext ((W.emb_eq_iff x y).mp h).1

theorem range_emb_union : range (W.emb false) ∪ range (W.emb true) = univ := by
  apply eq_univ_of_forall
  intro p
  obtain ⟨k,x,rfl⟩ := W.exists_emb p
  cases k
  · exact Or.inl ⟨x,rfl⟩
  · exact Or.inr ⟨x,rfl⟩

/-- A point over the core lies on both sheets. -/
theorem mem_range_of_core (core : ∀ k, C ⊆ S k) (k : Bool) {p : X} (hp : W.phys p ∈ C) :
    p ∈ range (W.emb k) := by
  obtain ⟨j,x,rfl⟩ := W.exists_emb p
  rw [W.phys_emb] at hp
  exact ⟨⟨x.val,core k hp⟩,(W.emb_eq_iff (i := k) (j := j) ⟨x.val,core k hp⟩ x).mpr
    ⟨rfl,Or.inr hp⟩⟩

/-- The two sheets meet exactly over the core. -/
theorem range_emb_inter (core : ∀ k, C ⊆ S k) :
    range (W.emb false) ∩ range (W.emb true) = W.phys ⁻¹' C := by
  ext p
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,eq⟩⟩
    obtain ⟨_,same | inCore⟩ := (W.emb_eq_iff x y).mp eq.symm
    · exact absurd same (by decide)
    · change W.phys (W.emb false x) ∈ C
      rw [W.phys_emb]
      exact inCore
  · intro hp
    exact ⟨W.mem_range_of_core core false hp,W.mem_range_of_core core true hp⟩

/-- The copy of the annulus on the sheet `k`. -/
def annulusPiece (U : Set (Ambient d)) (k : Bool) : Set X := W.emb k '' {x | x.val ∉ U}

/-- The attaching set `Bc` on the first sheet. -/
def lowerPiece (Bc : Set (Ambient d)) : Set X := W.emb false '' {x | x.val ∈ Bc}

/-- The attaching set `Dc` on the second sheet. -/
def upperPiece (Dc : Set (Ambient d)) : Set X := W.emb true '' {x | x.val ∈ Dc}

/-- The core, common to both sheets. -/
def corePiece : Set X := W.phys ⁻¹' C

/-- The tube: the two attaching pieces and the core. -/
def tube (Bc Dc : Set (Ambient d)) : Set X := W.lowerPiece Bc ∪ W.corePiece ∪ W.upperPiece Dc

variable (Z : Shape S C O U Bc Dc)
include Z

theorem range_emb_false :
    range (W.emb false) = W.annulusPiece U false ∪ (W.lowerPiece Bc ∪ W.corePiece) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have mem := Z.sheet_false.subset x.property
    rcases mem with (out | inB) | inC
    · exact Or.inl ⟨x,out.2,rfl⟩
    · exact Or.inr (Or.inl ⟨x,inB,rfl⟩)
    · refine Or.inr (Or.inr ?_)
      change W.phys (W.emb false x) ∈ C
      rw [W.phys_emb]
      exact inC
  · rintro p (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩ | hp)
    · exact ⟨x,rfl⟩
    · exact ⟨x,rfl⟩
    · exact W.mem_range_of_core Z.core_sheet false hp

theorem range_emb_true :
    range (W.emb true) = W.annulusPiece U true ∪ (W.corePiece ∪ W.upperPiece Dc) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    have mem := Z.sheet_true.subset x.property
    rcases mem with (out | inD) | inC
    · exact Or.inl ⟨x,out.2,rfl⟩
    · exact Or.inr (Or.inr ⟨x,inD,rfl⟩)
    · refine Or.inr (Or.inl ?_)
      change W.phys (W.emb true x) ∈ C
      rw [W.phys_emb]
      exact inC
  · rintro p (⟨x,_,rfl⟩ | hp | ⟨x,_,rfl⟩)
    · exact ⟨x,rfl⟩
    · exact W.mem_range_of_core Z.core_sheet true hp
    · exact ⟨x,rfl⟩

omit Z in
/-- The two attaching pieces meet only in the core. -/
theorem lowerPiece_inter_upperPiece : W.lowerPiece Bc ∩ W.upperPiece Dc ⊆ W.corePiece := by
  rintro _ ⟨⟨x,_,rfl⟩,⟨y,_,eq⟩⟩
  obtain ⟨_,same | inCore⟩ := (W.emb_eq_iff x y).mp eq.symm
  · exact absurd same (by decide)
  · change W.phys (W.emb false x) ∈ C
    rw [W.phys_emb]
    exact inCore

/-- The two copies of the annulus are disjoint. -/
theorem annulusPiece_disjoint : Disjoint (W.annulusPiece U false) (W.annulusPiece U true) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,_,eq⟩
  obtain ⟨_,same | inCore⟩ := (W.emb_eq_iff x y).mp eq.symm
  · exact absurd same (by decide)
  · exact hx (Z.core_sub inCore)

/-- A point of an annulus piece is not over the core. -/
theorem not_core_of_annulus {k : Bool} {p : X} (hp : p ∈ W.annulusPiece U k) : p ∉ W.corePiece := by
  obtain ⟨x,hx,rfl⟩ := hp
  intro inC
  have : W.phys (W.emb k x) ∈ C := inC
  rw [W.phys_emb] at this
  exact hx (Z.core_sub this)

/-- The first annulus meets the tube only along the frontier of the
filling, inside the first attaching piece. -/
theorem annulusPiece_false_inter : W.annulusPiece U false ∩ W.tube Bc Dc ⊆
    W.emb false '' {x | x.val ∈ frontier U} ∩ W.lowerPiece Bc := by
  rintro p ⟨hp,(inB | inC) | inD⟩
  · obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,eq⟩ := inB
    have same : y = x := W.emb_injective false eq
    subst same
    have inB' : y.val ∈ Bc := hy
    exact ⟨⟨y,⟨Z.lower_sub inB',fun h => hx (interior_subset h)⟩,rfl⟩,⟨y,hy,rfl⟩⟩
  · exact absurd inC (W.not_core_of_annulus Z hp)
  · obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,_,eq⟩ := inD
    obtain ⟨_,same | inCore⟩ := (W.emb_eq_iff x y).mp eq.symm
    · exact absurd same (by decide)
    · exact absurd (Z.core_sub inCore) hx

/-- The second annulus meets the tube only along the frontier of the
filling, inside the second attaching piece. -/
theorem annulusPiece_true_inter : W.annulusPiece U true ∩ W.tube Bc Dc ⊆
    W.emb true '' {x | x.val ∈ frontier U} ∩ W.upperPiece Dc := by
  rintro p ⟨hp,(inB | inC) | inD⟩
  · obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,_,eq⟩ := inB
    obtain ⟨vals,same | inCore⟩ := (W.emb_eq_iff y x).mp eq
    · exact absurd same (by decide)
    · rw [vals] at inCore
      exact absurd (Z.core_sub inCore) hx
  · exact absurd inC (W.not_core_of_annulus Z hp)
  · obtain ⟨x,hx,rfl⟩ := hp
    obtain ⟨y,hy,eq⟩ := inD
    have same : y = x := W.emb_injective true eq
    subst same
    have inD' : y.val ∈ Dc := hy
    exact ⟨⟨y,⟨Z.upper_sub inD',fun h => hx (interior_subset h)⟩,rfl⟩,⟨y,hy,rfl⟩⟩

/-- The double is the two annuli together with the tube. -/
theorem source_cover (p : X) :
    p ∈ W.annulusPiece U false ∨ p ∈ W.annulusPiece U true ∨ p ∈ W.tube Bc Dc := by
  have cover : p ∈ range (W.emb false) ∪ range (W.emb true) := by
    rw [W.range_emb_union]
    exact mem_univ p
  rcases cover with h | h
  · rw [W.range_emb_false Z] at h
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
  · rw [W.range_emb_true Z] at h
    rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr h))

/-- The tube is closed in the double. -/
theorem isClosed_tube [T2Space X] : IsClosed (W.tube Bc Dc) := by
  have (k : Bool) : CompactSpace (S k) := isCompact_iff_compactSpace.mp (Z.compact k)
  have lower : IsClosed (W.lowerPiece Bc) :=
    ((Z.closed_lower.preimage continuous_subtype_val).isCompact.image
      (W.continuous_emb false)).isClosed
  have upper : IsClosed (W.upperPiece Dc) :=
    ((Z.closed_upper.preimage continuous_subtype_val).isCompact.image
      (W.continuous_emb true)).isClosed
  have core : IsClosed W.corePiece := Z.closed_core.preimage W.continuous_phys
  exact (lower.union core).union upper

omit Z in
/-- The tube lies over the two attaching sets and the core. -/
theorem phys_tube_subset : W.phys '' W.tube Bc Dc ⊆ Bc ∪ C ∪ Dc := by
  rintro _ ⟨p,(⟨x,hx,rfl⟩ | inC) | ⟨x,hx,rfl⟩,rfl⟩
  · rw [W.phys_emb]
    exact Or.inl (Or.inl hx)
  · exact Or.inl (Or.inr inC)
  · rw [W.phys_emb]
    exact Or.inr hx

theorem phys_lowerPiece : W.phys '' W.lowerPiece Bc = Bc := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [W.phys_emb]
    exact hx
  · intro z hz
    have mem : z ∈ S false := by
      rw [Z.sheet_false]
      exact Or.inl (Or.inr hz)
    exact ⟨W.emb false ⟨z,mem⟩,⟨⟨z,mem⟩,hz,rfl⟩,W.phys_emb false ⟨z,mem⟩⟩

theorem phys_upperPiece : W.phys '' W.upperPiece Dc = Dc := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [W.phys_emb]
    exact hx
  · intro z hz
    have mem : z ∈ S true := by
      rw [Z.sheet_true]
      exact Or.inl (Or.inr hz)
    exact ⟨W.emb true ⟨z,mem⟩,⟨⟨z,mem⟩,hz,rfl⟩,W.phys_emb true ⟨z,mem⟩⟩

theorem phys_corePiece : W.phys '' W.corePiece = C := by
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    exact hp
  · intro z hz
    have mem : z ∈ S false := Z.core_sheet false hz
    refine ⟨W.emb false ⟨z,mem⟩,?_,W.phys_emb false ⟨z,mem⟩⟩
    change W.phys (W.emb false ⟨z,mem⟩) ∈ C
    rw [W.phys_emb]
    exact hz

omit Z

/-- The lift of a round parametrization with values in the arm `k`. -/
def mark (k : Bool) (T : Ann d) (sub : range T.map ⊆ S k) : C(RoundAnnulus.Source d,X) :=
  ⟨fun z => W.emb k ⟨T.map z,sub ⟨z,rfl⟩⟩,
    (W.continuous_emb k).comp (T.map.contMDiff.continuous.subtype_mk _)⟩

theorem phys_mark (k : Bool) (T : Ann d) (sub : range T.map ⊆ S k) (z : RoundAnnulus.Source d) :
    W.phys (W.mark k T sub z) = T.map z := W.phys_emb k _

theorem range_mark (k : Bool) (T : Ann d) (sub : range T.map ⊆ S k) :
    range (W.mark k T sub) = W.emb k '' {x | x.val ∈ range T.map} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨⟨T.map z,sub ⟨z,rfl⟩⟩,⟨z,rfl⟩,rfl⟩
  · rintro ⟨x,⟨z,hz⟩,rfl⟩
    exact ⟨z,congrArg (W.emb k) (Subtype.ext hz)⟩

theorem range_mark_face (k : Bool) (T : Ann d) (sub : range T.map ⊆ S k) (t : unitInterval) :
    range (fun n : RoundBall.Boundary d => W.mark k T sub (n,t)) =
      W.emb k '' {x | x.val ∈ range (fun n : RoundBall.Boundary d => T.map (n,t))} := by
  ext p
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨⟨T.map (n,t),sub ⟨(n,t),rfl⟩⟩,⟨n,rfl⟩,rfl⟩
  · rintro ⟨x,⟨n,hn⟩,rfl⟩
    exact ⟨n,congrArg (W.emb k) (Subtype.ext hn)⟩

include Z in
/-- The lift of a parametrization of the annulus fills the copy of the
annulus on its sheet. -/
theorem range_mark_annulus (k : Bool) (A : Ann d) (hA : range A.map = O \ U)
    (sub : range A.map ⊆ S k) : range (W.mark k A sub) = W.annulusPiece U k := by
  rw [range_mark, hA]
  apply congrArg (fun T => W.emb k '' T)
  ext x
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Z.sheet_sub k x.property,h⟩

/-- The lift of a parametrization of an arm fills its sheet. -/
theorem range_mark_arm (k : Bool) (B : Ann d) (hB : range B.map = S k) :
    range (W.mark k B hB.subset) = range (W.emb k) := by
  rw [range_mark, hB]
  ext p
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

end Doubling
end ExtendibilityPaper.SectionNine.ReverseGeneralArms

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_emb_inter,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_emb_false,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_emb_true,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.lowerPiece_inter_upperPiece,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.annulusPiece_disjoint,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.annulusPiece_false_inter,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.annulusPiece_true_inter,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.source_cover,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.isClosed_tube,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.phys_tube_subset,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.phys_lowerPiece,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.phys_upperPiece,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.phys_corePiece,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_mark,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_mark_face,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_mark_annulus,
      ``ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.range_mark_arm] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
#print axioms ExtendibilityPaper.SectionNine.ReverseGeneralArms.Doubling.source_cover
