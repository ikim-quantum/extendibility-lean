import ExtendibilityPaper.SectionNine.ReversePhysicalIncomingSites

/-! Physical locality of the merging operation of Theorem 9.16.
Restricting the old host, attaching on both seam components, and retaining
the designated copies of B and C gives a single channel on BE. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.StandardMerging
open MarkovTensor FiniteSystem ImmersedConstraints Matrix
set_option backward.isDefEq.respectTransparency false
variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {S K L Window Old : Finset Ω}
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Drop the holes, expose the two-component seam S and apply the
attachment to it, leaving all the retained old sites K untouched. -/
def attachOn (hd : Disjoint S K) (h : S ∪ K ⊆ Window) (attach : QChannel (Basis H S) Z) :
    QChannel (Basis H Window) (Z × Basis H K) :=
  (amplifyLeft attach).comp ((QChannel.reindex (unionSplit hd)).comp (restriction (H:=H) h))

/-- Exact locality on arbitrary operators. The global calculation can
keep all old spectator sites through attachment and trace them out last. -/
theorem attachOn_local (hSL : Disjoint S L) (hKL : K ⊆ L)
    (hbig : S ∪ L ⊆ Old) (hsmall : S ∪ K ⊆ Window) (hwin : Window ⊆ Old)
    (attach : QChannel (Basis H S) Z) (ξ : Operator (Basis H Old)) :
    (attachOn H (hSL.mono_right hKL) hsmall attach).toLinearMap
      ((restriction (H:=H) hwin).toLinearMap ξ) =
    ((restriction (H:=H) hKL).ancilla Z).toLinearMap
      ((attachOn H hSL hbig attach).toLinearMap ξ) := by
  let small := hSL.mono_right hKL
  let hkeep : S ∪ K ⊆ S ∪ L := Finset.union_subset_union (Finset.Subset.refl S) hKL
  let ω := (restriction (H:=H) hbig).toLinearMap ξ
  let σ := (QChannel.reindex (unionSplit (H:=H) hSL)).toLinearMap ω
  have hs := ReversePhysical.split_restrict_right_op H (S:=S∪L) (T:=S∪K)
    rfl rfl hSL hKL hkeep ω
  change (QChannel.reindex (unionSplit small)).toLinearMap ((restriction (H:=H) hkeep).toLinearMap ω) =
    ((restriction (H:=H) hKL).ancilla (Basis H S)).toLinearMap σ at hs
  have he : (restriction (H:=H) hsmall).toLinearMap ((restriction hwin).toLinearMap ξ) =
      (restriction hkeep).toLinearMap ω := by
    unfold ω
    rw [restriction_comp,restriction_comp]
  change (amplifyLeft attach).toLinearMap ((QChannel.reindex (unionSplit small)).toLinearMap
    ((restriction (H:=H) hsmall).toLinearMap ((restriction hwin).toLinearMap ξ))) =
    ((restriction (H:=H) hKL).ancilla Z).toLinearMap ((amplifyLeft attach).toLinearMap σ)
  rw [he,hs]
  exact (interchange attach.toLinearMap (restriction (H:=H) hKL).toLinearMap σ).symm

/-- Equality survives an arbitrary external purifier, entry by entry. -/
theorem attachOn_local_ancilla (hSL : Disjoint S L) (hKL : K ⊆ L)
    (hbig : S ∪ L ⊆ Old) (hsmall : S ∪ K ⊆ Window) (hwin : Window ⊆ Old)
    (attach : QChannel (Basis H S) Z) (P : Type*) [Fintype P] [DecidableEq P]
    (ρ : QState (P × Basis H Old)) :
    ((attachOn H (hSL.mono_right hKL) hsmall attach).ancilla P).mapState
      (((restriction (H:=H) hwin).ancilla P).mapState ρ) =
    (((restriction (H:=H) hKL).ancilla Z).ancilla P).mapState
      (((attachOn H hSL hbig attach).ancilla P).mapState ρ) := by
  apply QState.ext
  ext ⟨p,x⟩ ⟨q,y⟩
  exact congrFun (congrFun (attachOn_local H hSL hKL hbig hsmall hwin attach
    (bipartiteBlock ρ.val p q)) x) y

variable {B C E : Finset Ω}

private theorem retained_split (hK : K ⊆ B) :
    B ∪ C = ((B \ K) ∪ C) ∪ K := by
  ext j
  have := @hK j
  simp only [Finset.mem_union,Finset.mem_sdiff]
  tauto

private theorem retained_disjoint (hK : K ⊆ B) (hBC : Disjoint B C) :
    Disjoint ((B \ K) ∪ C) K := by
  apply Finset.disjoint_left.mpr
  intro j hj hk
  rcases Finset.mem_union.mp hj with hb | hc
  · exact (Finset.mem_sdiff.mp hb).2 hk
  · exact Finset.disjoint_left.mp hBC (hK hk) hc

/-- The old copy on K and the bridge copy on the rest of B together
give precisely one copy of each physical B site, along with C. -/
def mergedCoordinates (hK : K ⊆ B) (hBC : Disjoint B C) :
    (Basis H ((B \ K) ∪ C) × Basis H K) ≃ (Basis H B × Basis H C) :=
  (castSplit (retained_split (C:=C) hK) (retained_disjoint hK hBC)).symm.trans (unionSplit hBC)

variable {Ω' : Type*} [DecidableEq Ω'] (J : Ω' → Type*) [∀j,Fintype (J j)] [∀j,DecidableEq (J j)]
variable {V W : Finset Ω'}

/-- Erase the unused new occurrences and identify the selected new
copies of (B minus K) and C with their physical spin bases. -/
def retainedBridgeReadout (hV : V ⊆ W) (labels : Basis J V ≃ Basis H ((B \ K) ∪ C))
    (hK : K ⊆ B) (hBC : Disjoint B C) :
    QChannel (Basis J W × Basis H K) (Basis H B × Basis H C) :=
  (QChannel.reindex (mergedCoordinates H hK hBC)).comp
    (amplifyLeft ((QChannel.reindex labels).comp (restriction (H:=J) hV)))

/-- The CPTP channel in the native ordered registers BE → BC. -/
def mergingChannel (hK : K ⊆ B) (hBC : Disjoint B C) (hBE : Disjoint B E)
    (hSK : Disjoint S K) (hlocal : S ∪ K ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis J W)) (hV : V ⊆ W)
    (labels : Basis J V ≃ Basis H ((B \ K) ∪ C)) :
    QChannel (Basis H B × Basis H E) (Basis H B × Basis H C) :=
  ((retainedBridgeReadout H J hV labels hK hBC).comp (attachOn H hSK hlocal attach)).comp
    (QChannel.reindex (unionSplit hBE).symm)

/-- Acting on just BE has the same purified BC readout as the entire
attachment in the larger host, including its two concluding traces. -/
theorem mergingChannel_realizes (hK : K ⊆ B) (hBC : Disjoint B C) (hBE : Disjoint B E)
    (hSL : Disjoint S L) (hKL : K ⊆ L) (hbig : S ∪ L ⊆ Old)
    (hsmall : S ∪ K ⊆ B ∪ E) (hwin : B ∪ E ⊆ Old)
    (attach : QChannel (Basis H S) (Basis J W)) (hV : V ⊆ W)
    (labels : Basis J V ≃ Basis H ((B \ K) ∪ C)) (P : Type*) [Fintype P] [DecidableEq P]
    (ρ : QState (P × Basis H Old)) :
    ((mergingChannel H J hK hBC hBE (hSL.mono_right hKL) hsmall attach hV labels).ancilla P).mapState
      (((QChannel.reindex (unionSplit hBE)).ancilla P).mapState
        (((restriction (H:=H) hwin).ancilla P).mapState ρ)) =
    ((retainedBridgeReadout H J hV labels hK hBC).ancilla P).mapState
      ((((restriction (H:=H) hKL).ancilla (Basis J W)).ancilla P).mapState
        (((attachOn H hSL hbig attach).ancilla P).mapState ρ)) := by
  simp only [mergingChannel,QChannel.mapState_ancilla_comp,QChannel.reindex_ancilla_symm_mapState]
  rw [attachOn_local_ancilla H hSL hKL hbig hsmall hwin attach P ρ]

/-- If the retained occurrence sheet maps injectively onto the requested
physical sites, its tensor-product labels are determined by the site map. -/
def sheetLabels (p : Ω' → Ω) (h : Set.InjOn p (V : Set Ω'))
    (he : V.image p = (B \ K) ∪ C) :
    Basis (fun j => H (p j)) V ≃ Basis H ((B \ K) ∪ C) := by
  let label (j : V) : ((B \ K) ∪ C : Finset Ω) :=
    ⟨p j, he ▸ Finset.mem_image.mpr ⟨j,j.property,rfl⟩⟩
  have hi : Function.Injective label :=
    fun x y hxy => Subtype.ext (h x.property y.property (congrArg Subtype.val hxy))
  have ho : Function.Surjective label := by
    intro x
    have hx : x.val ∈ V.image p := (congrArg (fun U : Finset Ω => x.val ∈ U) he).mpr x.property
    obtain ⟨y,hy,hyx⟩ := Finset.mem_image.mp hx
    exact ⟨⟨y,hy⟩,Subtype.ext hyx⟩
  exact Equiv.piCongr (Equiv.ofBijective label ⟨hi,ho⟩) (fun _ => Equiv.refl _)

end ExtendibilityPaper.SectionNine.StandardMerging
