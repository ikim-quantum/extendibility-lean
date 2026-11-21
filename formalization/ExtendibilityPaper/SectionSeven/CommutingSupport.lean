import ExtendibilityPaper.SectionSeven.CommutingLayer

/-! Commutation can be tested on the union of the two gate supports. -/
noncomputable section
namespace ExtendibilityPaper.SectionSeven.CommutingCircuit
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.CircuitInvariance CircuitGlobal
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable {S T U V : Finset Ω}

private def block (X : Operator (Basis H V)) (x y : Basis H V) : Operator (Basis H U) :=
  Matrix.of fun a b => X (siteUpdate a x) (siteUpdate b y)

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
private theorem update_inside (h : S ⊆ U) (z : Basis H S) (a : Basis H U) (x : Basis H V) :
    siteUpdate z (siteUpdate a x) = siteUpdate (siteUpdate z a) x := by
  funext i
  by_cases hs : i.val ∈ S
  · simp [siteUpdate, hs, h hs]
  · by_cases hu : i.val ∈ U <;> simp [siteUpdate, hs, hu]

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
private theorem restrict_inside (hSU : S ⊆ U) (hUV : U ⊆ V) (a : Basis H U) (x : Basis H V) :
    siteRestrict (hSU.trans hUV) (siteUpdate a x) = siteRestrict hSU a := by
  funext i
  simp [siteRestrict, siteUpdate, hSU i.property]

private theorem block_gate (hSU : S ⊆ U) (hUV : U ⊆ V) (A : QChannel (Basis H S) (Basis H S))
    (X : Operator (Basis H V)) (x y : Basis H V) :
    block ((gateChannel (hSU.trans hUV) A).toLinearMap X) x y =
      (gateChannel hSU A).toLinearMap (block X x y) := by
  ext a b
  change (gateChannel (hSU.trans hUV) A).toLinearMap X (siteUpdate a x) (siteUpdate b y) = _
  rw [gateChannel_entry, gateChannel_entry, restrict_inside hSU hUV, restrict_inside hSU hUV]
  simp only [block, Matrix.of_apply, update_inside hSU]

omit [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] in
private theorem diagonal_block_entry (hUV : U ⊆ V) (X : Operator (Basis H V)) (x y : Basis H V) :
    block X x y (siteRestrict hUV x) (siteRestrict hUV y) = X x y := by
  have eq (z : Basis H V) : siteUpdate (siteRestrict hUV z) z = z := by
    funext i
    by_cases h : i.val ∈ U <;> simp [siteRestrict, siteUpdate, h]
  change X _ _ = X x y
  rw [eq, eq]

/-- Equality of the two channel composites on their finite joint support
lifts to every larger register, including arbitrary correlations outside it. -/
theorem commute_of_union (g h : GlobalGate H)
    (comm : ∀ X, (gateChannel (Finset.subset_union_right : h.supp ⊆ g.supp ∪ h.supp) h.fwd).toLinearMap
      ((gateChannel Finset.subset_union_left g.fwd).toLinearMap X) =
      (gateChannel Finset.subset_union_left g.fwd).toLinearMap
        ((gateChannel Finset.subset_union_right h.fwd).toLinearMap X))
    (hg : g.supp ⊆ V) (hh : h.supp ⊆ V) (ρ : QState (Basis H V)) :
    (h.toGate hh).apply ((g.toGate hg).apply ρ) = (g.toGate hg).apply ((h.toGate hh).apply ρ) := by
  let U := g.supp ∪ h.supp
  have huv : U ⊆ V := Finset.union_subset hg hh
  have hgu : g.supp ⊆ U := Finset.subset_union_left
  have hhu : h.supp ⊆ U := Finset.subset_union_right
  apply QState.ext
  ext x y
  change (gateChannel hh h.fwd).toLinearMap ((gateChannel hg g.fwd).toLinearMap ρ.val) x y =
    (gateChannel hg g.fwd).toLinearMap ((gateChannel hh h.fwd).toLinearMap ρ.val) x y
  let X := (gateChannel hh h.fwd).toLinearMap ((gateChannel hg g.fwd).toLinearMap ρ.val)
  let Y := (gateChannel hg g.fwd).toLinearMap ((gateChannel hh h.fwd).toLinearMap ρ.val)
  have eq : (block X x y : Operator (Basis H U)) = block Y x y := by
    dsimp only [X,Y]
    rw [block_gate hhu huv, block_gate hgu huv, block_gate hgu huv, block_gate hhu huv, comm]
  exact (diagonal_block_entry huv X x y).symm.trans
    ((congrArg (fun Z : Operator (Basis H U) => Z (siteRestrict huv x) (siteRestrict huv y)) eq).trans
      (diagonal_block_entry huv Y x y))

/-- Construct a locally finite support-indexed layer directly from
commutation of linear operators on the minimal joint register. -/
def SpatialLayer.ofJointSupports (gates : Set (GlobalGate H)) (hs : Set.InjOn GlobalGate.supp gates)
    (hc : ∀ g ∈ gates, ∀ h ∈ gates, ∀ X,
      (gateChannel (Finset.subset_union_right : h.supp ⊆ g.supp ∪ h.supp) h.fwd).toLinearMap
        ((gateChannel Finset.subset_union_left g.fwd).toLinearMap X) =
      (gateChannel Finset.subset_union_left g.fwd).toLinearMap
        ((gateChannel Finset.subset_union_right h.fwd).toLinearMap X)) : SpatialLayer H :=
  SpatialLayer.ofSupports gates hs (fun g hg h hh _ => commute_of_union g h (hc g hg h hh))

end ExtendibilityPaper.SectionSeven.CommutingCircuit
