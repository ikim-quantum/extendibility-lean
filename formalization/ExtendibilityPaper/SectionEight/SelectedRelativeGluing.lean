import ExtendibilityPaper.SectionEight.GluedExtensionCircuit
import ExtendibilityPaper.SectionEight.GluedExtensionSwap

/-! # Boundary gluing on selected witnesses

Both parent witnesses may be shortened, provided each shortened cut still
contains the whole seam overlap. The glued witness is then the union of the
two shortened cuts. Nothing is extended: a state given on a shortened parent
witness is glued as it stands, together with an arbitrary spectator.

The seam split, the admitted-ball dichotomy and the two oriented shell
contexts survive the shortening by set theory alone, so Theorem 8.6 and
Corollary 8.7 apply to the shortened placement. The two visible recovery
channels are literally the channels of the unshortened placement. -/
noncomputable section
attribute [local irreducible] ExtendibilityPaper.ImmersedConstraints.Source.regionSites
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512
namespace ExtendibilityPaper.SectionEight
open Set Topology ImmersedConstraints MarkovTensor MarkovGluing FiniteSystem
namespace BoundaryQuantum

section Sets
variable {X : Type*} {L L' R R' : Set X}

/-- Shortened cuts that still contain the seam overlap have the same overlap. -/
theorem selected_inter (hL : L' ⊆ L) (hR : R' ⊆ R) (keepL : L ∩ R ⊆ L') (keepR : L ∩ R ⊆ R') :
    L' ∩ R' = L ∩ R :=
  Subset.antisymm (inter_subset_inter hL hR) (subset_inter keepL keepR)

/-- A set inside one of the two original cuts and inside the union of the
shortened cuts lies inside the corresponding shortened cut. -/
theorem selected_part {Y : Set X} (hR : R' ⊆ R) (keepL : L ∩ R ⊆ L')
    (hY : Y ⊆ L' ∪ R') (hYL : Y ⊆ L) : Y ⊆ L' := by
  intro x hx
  rcases hY hx with h | h
  · exact h
  · exact keepL ⟨hYL hx,hR h⟩

theorem selected_diff (hL : L' ⊆ L) (keepR : L ∩ R ⊆ R') : L' \ R' ⊆ L \ R :=
  fun _ hx => ⟨hL hx.1,fun hR => hx.2 (keepR ⟨hL hx.1,hR⟩)⟩

end Sets

variable {E P Q X : Type*} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem E}
  [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]
  [CompactSpace P] [CompactSpace Q] [CompactSpace X]
  {sL : Source H P} {sR : Source H Q} {s : Source H X}
  {VL WL : Set P} {VR WR : Set Q} {V W : Set X} {r R : ℝ} {U : Set E}
  (g : Placement sL sR s VL WL VR WR V W r)

/-- Shortened parent witnesses `WL'`, `WR'` and glued witness `W'` for a
placement. `keepL` and `keepR` say that no point of the seam overlap is
removed from either cut. No inclusion `WL' ⊆ WL` is required. -/
structure Placement.Selection (WL' : Set P) (WR' : Set Q) (W' : Set X) : Prop where
  visibleL : VL ⊆ WL'
  visibleR : VR ⊆ WR'
  keepL : (g.eL.map '' g.cutL) ∩ (g.eR.map '' g.cutR) ⊆ g.eL.map '' (g.cutL ∩ WL')
  keepR : (g.eL.map '' g.cutL) ∩ (g.eR.map '' g.cutR) ⊆ g.eR.map '' (g.cutR ∩ WR')
  witness : g.eL.map '' (g.cutL ∩ WL') ∪ g.eR.map '' (g.cutR ∩ WR') = W'

variable {WL' : Set P} {WR' : Set Q} {W' : Set X}

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
theorem Placement.Selection.overlap {g : Placement sL sR s VL WL VR WR V W r}
    (h : g.Selection WL' WR' W') :
    g.eL.map '' (g.cutL ∩ WL') ∩ g.eR.map '' (g.cutR ∩ WR') =
      (g.eL.map '' g.cutL) ∩ (g.eR.map '' g.cutR) :=
  selected_inter (image_mono inter_subset_left) (image_mono inter_subset_left) h.keepL h.keepR

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
theorem Placement.Selection.swap {g : Placement sL sR s VL WL VR WR V W r}
    (h : g.Selection WL' WR' W') : g.swap.Selection WR' WL' W' :=
  ⟨h.visibleR,h.visibleL,(inter_comm _ _).subset.trans h.keepR,(inter_comm _ _).subset.trans h.keepL,
    (union_comm _ _).trans h.witness⟩

/-- The same common source and visible registers, with both parent
witnesses shortened. -/
def Placement.select (h : g.Selection WL' WR' W') : Placement sL sR s VL WL' VR WR' V W' r where
  eL := g.eL
  eR := g.eR
  embL := g.embL
  embR := g.embR
  cutL := g.cutL ∩ WL'
  cutR := g.cutR ∩ WR'
  deepL := subset_inter g.deepL h.visibleL
  deepR := subset_inter g.deepR h.visibleR
  intoL := inter_subset_right
  intoR := inter_subset_right
  B := g.B
  C := g.C
  split := ⟨by rw [h.overlap]; exact g.split.sites_eq, g.split.disjoint⟩
  visible := g.visible
  witness := h.witness
  balls U R q := by
    have hsub : g.eL.map '' (g.cutL ∩ WL') ∪ g.eR.map '' (g.cutR ∩ WR') ⊆
        (g.eL.map '' g.cutL) ∪ (g.eR.map '' g.cutR) :=
      union_subset_union (image_mono inter_subset_left) (image_mono inter_subset_left)
    rcases g.balls U R ⟨q.center,q.branch,q.patch_subset.trans hsub,q.data_admitted⟩ with hq | hq
    · exact Or.inl (selected_part (image_mono inter_subset_left) h.keepL q.patch_subset hq)
    · exact Or.inr (selected_part (image_mono inter_subset_left)
        ((inter_comm _ _).subset.trans h.keepR) (q.patch_subset.trans_eq (union_comm _ _)) hq)
  B_visible := g.B_visible
  C_visible := g.C_visible

omit [ProperSpace E] [CompactSpace P] [CompactSpace Q] in
/-- Shortening commutes with interchanging the two parents. -/
theorem Placement.select_swap (h : g.Selection WL' WR' W') :
    (g.select h).swap = g.swap.select h.swap := rfl

/-- An oriented shell context of the full placement is a shell context of
every shortened placement whose own parent witness contains the shell. -/
def ShellContext.select {P₀ : Type*} [TopologicalSpace P₀] [CompactSpace P₀] {p : Source H P₀}
    {e : SourceEmbedding p s} {W₀ W₁ : Set P₀} {L L' K K' B : Set X}
    (b : ShellContext e W₀ L K B) (hT : b.T ⊆ W₁) (hL : L' ⊆ L)
    (keepK : L ∩ K ⊆ K') (hI : L' ∩ K' = L ∩ K) : ShellContext e W₁ L' K' B where
  T := b.T
  I := b.I
  O := b.O
  input := b.input
  output := b.output
  inside := hT
  input_sites := b.input_sites
  output_sites := hI ▸ b.output_sites
  half := hI ▸ b.half
  exclusive := b.exclusive.mono_left (selected_diff hL keepK)

/-- The left shell context of the shortened placement. -/
def Placement.selectLeft (h : g.Selection WL' WR' W')
    (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B) (hb : b.T ⊆ WL') :
    ShellContext (g.select h).eL WL' ((g.select h).eL.map '' (g.select h).cutL)
      ((g.select h).eR.map '' (g.select h).cutR) (g.select h).B :=
  b.select hb (image_mono inter_subset_left) h.keepR h.overlap

/-- The right shell context of the shortened placement. -/
def Placement.selectRight (h : g.Selection WL' WR' W')
    (c : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C) (hc : c.T ⊆ WR') :
    ShellContext (g.select h).eR WR' ((g.select h).eR.map '' (g.select h).cutR)
      ((g.select h).eL.map '' (g.select h).cutL) (g.select h).C :=
  c.select hc (image_mono inter_subset_left) ((inter_comm _ _).subset.trans h.keepL)
    ((inter_comm _ _).trans (h.overlap.trans (inter_comm _ _)))

private theorem split_restriction_congr {Ω : Type*} [DecidableEq Ω] {K : Ω → Type*}
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {α : Type*} [Fintype α] [DecidableEq α]
    {Y Y' O Bs Cs : Finset Ω} (hYY : Y' = Y) (hY : Y ⊆ O) (hY' : Y' ⊆ O)
    (hs : Y = Bs ∪ Cs) (hs' : Y' = Bs ∪ Cs) (hd : Disjoint Bs Cs)
    (Φ : QChannel α (Basis K O)) :
    (QChannel.reindex (castSplit (H := K) hs' hd)).comp ((restriction hY').comp Φ) =
      (QChannel.reindex (castSplit (H := K) hs hd)).comp ((restriction hY).comp Φ) := by
  subst hYY
  rfl

omit [ProperSpace E] [CompactSpace P] in
/-- Shortening the witnesses does not change the visible backward channel. -/
theorem Placement.select_backwardChannel (h : g.Selection WL' WR' W')
    (c : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C) (hc : c.T ⊆ WR')
    (Ψ : QChannel (sR.RegionBasis c.I) (sR.RegionBasis c.O)) :
    (g.select h).backwardChannel (g.selectRight h c hc) Ψ = g.backwardChannel c Ψ :=
  split_restriction_congr (K := s.localBasis) (congrArg s.regionSites h.overlap) _ _ _ _ _ _

omit [ProperSpace E] [CompactSpace Q] in
/-- Shortening the witnesses does not change the visible forward channel. -/
theorem Placement.select_forwardChannel (h : g.Selection WL' WR' W')
    (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B) (hb : b.T ⊆ WL')
    (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O)) :
    (g.select h).forwardChannel (g.selectLeft h b hb) Φ = g.forwardChannel b Φ :=
  split_restriction_congr (K := s.localBasis) (congrArg s.regionSites h.overlap) _ _ _ _ _ _

/-- Corollary 8.7 on selected witnesses. The spectator-correlated left state
is given on the shortened witness `WL'` only. The recovery channel is the
backward channel of the full placement. -/
theorem selected_relative_gluing_with.{z} (h : g.Selection WL' WR' W')
    (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
    (data : BallDataOn H U R) (hr : r ≤ R)
    (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B)
    (c : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C)
    (hb : b.T ⊆ WL') (hc : c.T ⊆ WR')
    (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O))
    (Ψ : QChannel (sR.RegionBasis c.I) (sR.RegionBasis c.O))
    (left : ∀ (Z : Type z) [Fintype Z] [DecidableEq Z], b.Admitted data hr Φ
      (Z × s.RegionBasis (g.eL.map '' (g.cutL ∩ WL') \ g.eR.map '' (g.cutR ∩ WR'))))
    (right : c.Admitted data hr Ψ
      (s.RegionBasis (g.eR.map '' (g.cutR ∩ WR') \ g.eL.map '' (g.cutL ∩ WL')))) :
    RelativeGluingWith.{_,_,_,_,z,_} (g.select h) noSeam data hr (g.backwardChannel c Ψ) := by
  rw [← g.select_backwardChannel h c hc Ψ]
  exact relative_gluing_with (g.select h) noSeam data hr (g.selectLeft h b hb)
    (g.selectRight h c hc) Φ Ψ left right

/-- Theorem 8.6 on selected witnesses, with both channels of the full placement. -/
theorem selected_gluing_with (h : g.Selection WL' WR' W')
    (noSeam : Disjoint (s.regionSites (g.eL.map '' VL)) (s.regionSites (g.eR.map '' VR)))
    (data : BallDataOn H U R) (hr : r ≤ R)
    (b : ShellContext g.eL WL (g.eL.map '' g.cutL) (g.eR.map '' g.cutR) g.B)
    (c : ShellContext g.eR WR (g.eR.map '' g.cutR) (g.eL.map '' g.cutL) g.C)
    (hb : b.T ⊆ WL') (hc : c.T ⊆ WR')
    (Φ : QChannel (sL.RegionBasis b.I) (sL.RegionBasis b.O))
    (Ψ : QChannel (sR.RegionBasis c.I) (sR.RegionBasis c.O))
    (left : b.Admitted data hr Φ
      (s.RegionBasis (g.eL.map '' (g.cutL ∩ WL') \ g.eR.map '' (g.cutR ∩ WR'))))
    (right : c.Admitted data hr Ψ
      (s.RegionBasis (g.eR.map '' (g.cutR ∩ WR') \ g.eL.map '' (g.cutL ∩ WL')))) :
    GluingWith (g.select h) noSeam data hr (g.forwardChannel b Φ) (g.backwardChannel c Ψ) := by
  rw [← g.select_backwardChannel h c hc Ψ, ← g.select_forwardChannel h b hb Φ]
  exact gluing_with (g.select h) noSeam data hr (g.selectLeft h b hb)
    (g.selectRight h c hc) Φ Ψ left right

end BoundaryQuantum
end ExtendibilityPaper.SectionEight

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement.select,
      ``ExtendibilityPaper.SectionEight.BoundaryQuantum.Placement.select_backwardChannel,
      ``ExtendibilityPaper.SectionEight.BoundaryQuantum.selected_relative_gluing_with,
      ``ExtendibilityPaper.SectionEight.BoundaryQuantum.selected_gluing_with] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
