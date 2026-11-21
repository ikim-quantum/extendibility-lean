import ExtendibilityPaper.SectionNine.ArmChainBridge

/-! Dropping the bend from the long-chain reference yields precisely the
global marginal on the retained arm blocks and their elongated endpoint. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ExtendibilityPaper.SectionNine.Hairpin
open FiniteSystem MarkovTensor ExistenceSmallCMI DoubledReadoutRecovery Matrix
universe u v
variable {Ω : Type u} [DecidableEq Ω] {H : Ω → Type v}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
variable (Y : Finset Ω) (links : ℕ → Finset Ω)

private theorem observer_in (k : ℕ) : Y ⊆ prefixSites Y links k := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih => exact ih.trans Finset.subset_union_left

private theorem link_in {j k : ℕ} (hj : j < k) : links j ⊆ prefixSites Y links k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · exact (ih h).trans Finset.subset_union_left
    · exact Finset.subset_union_right

private theorem observer_union (k : ℕ) : Y ∪ prefixSites ∅ links k = prefixSites Y links k := by
  induction k with
  | zero => simp [prefixSites]
  | succ k ih => simp only [prefixSites,←Finset.union_assoc,ih]

variable (hd : ∀ k, Disjoint (prefixSites Y links k) (links k))

include hd in
private theorem parts_disjoint (k : ℕ) : Disjoint Y (prefixSites ∅ links k) := by
  induction k with
  | zero => simp [prefixSites]
  | succ k ih => exact Finset.disjoint_union_right.mpr ⟨ih,(hd k).mono_left (observer_in Y links k)⟩

private theorem bare_subset (k : ℕ) : prefixSites ∅ links k ⊆ prefixSites Y links k :=
  (observer_union Y links k) ▸ Finset.subset_union_right

include hd in
private theorem bare_disjoint (k : ℕ) : Disjoint (prefixSites ∅ links k) (links k) :=
  (hd k).mono_left (bare_subset Y links k)

/-- The prefix subsystem without its spectator, in the exact order of the chain rule. -/
def bareCoordinates (k : ℕ) : Basis H (prefixSites ∅ links k) ≃ Prefix (fun j => Basis H (links j)) k :=
  (prefixCoordinates (H := H) ∅ links (bare_disjoint Y links hd) k).trans
    ((Equiv.prodCongr (Equiv.ofUnique (Basis H ∅) PUnit.{1}) (Equiv.refl _)).trans (Equiv.punitProd _))

private theorem observer_projection (k : ℕ) (ψ : Basis H (prefixSites Y links k)) :
    (prefixCoordinates Y links hd k ψ).1 = fun j : Y => ψ ⟨j.val,observer_in Y links k j.property⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih ((unionSplit (hd k) ψ).1)

private theorem prefix_agree (Y' : Finset Ω) (hd' : ∀ k, Disjoint (prefixSites Y' links k) (links k))
    (k : ℕ) (ψ : Basis H (prefixSites Y links k)) (φ : Basis H (prefixSites Y' links k))
    (h : ∀ j (hj : j<k) (z : links j), ψ ⟨z.val,link_in Y links hj z.property⟩ =
      φ ⟨z.val,link_in Y' links hj z.property⟩) :
    (prefixCoordinates Y links hd k ψ).2 = (prefixCoordinates Y' links hd' k φ).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Prod.ext
    · exact ih ((unionSplit (hd k) ψ).1) ((unionSplit (hd' k) φ).1)
        (fun j hj z => h j (Nat.lt_succ_of_lt hj) z)
    · funext z
      exact h k (Nat.lt_succ_self k) z

variable {E : Finset Ω}

/-- Coordinates for the retained raw physical arm sites. -/
def rawTubeCoordinates (k : ℕ) (he : Disjoint (prefixSites Y links k) E) :
    Basis H (prefixSites ∅ links k ∪ E) ≃ Basis H E × Prefix (fun j => Basis H (links j)) k :=
  ((unionSplit (he.mono_left (bare_subset Y links k))).trans
    ((bareCoordinates Y links hd k).prodCongr (Equiv.refl _))).trans (Equiv.prodComm _ _)

private def fullCoordinates (k : ℕ) (he : Disjoint (prefixSites Y links k) E) :
    Basis H (prefixSites Y links k ∪ E) ≃
      (Basis H E × Prefix (fun j => Basis H (links j)) k) × Basis H Y :=
  (((unionSplit he).trans ((prefixCoordinates Y links hd k).prodCongr (Equiv.refl _))).trans
    (Equiv.prodAssoc _ _ _)).trans ((reverseEndpoints _ _ _).trans (Equiv.prodAssoc _ _ _).symm)

private theorem all_parts (k : ℕ) : prefixSites Y links k ∪ E = (prefixSites ∅ links k ∪ E) ∪ Y := by
  rw [←observer_union]
  ac_rfl

private theorem whole_split (k : ℕ) (he : Disjoint (prefixSites Y links k) E) :
    fullCoordinates (H := H) Y links hd k he = (basisCast (all_parts Y links k)).trans
      ((unionSplit (Finset.disjoint_union_left.mpr
        ⟨(parts_disjoint Y links hd k).symm,(he.mono_left (observer_in Y links k)).symm⟩)).trans
          ((rawTubeCoordinates Y links hd k he).prodCongr (Equiv.refl _))) := by
  apply Equiv.ext
  intro ψ
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · apply prefix_agree Y links hd ∅ (bare_disjoint Y links hd) k
      intros
      rfl
  · exact observer_projection Y links hd k ((unionSplit he ψ).1)

/-- The global marginal on the raw arm sites in recovery order; the physical
bend is traced out in precisely the basis order used in the CMI bound. -/
theorem raw_marginal (g : GlobalState H) (k : ℕ) (he : Disjoint (prefixSites Y links k) E) :
    (QChannel.traceRight _ _).mapState (relabel (fullCoordinates Y links hd k he)
      (g.state (prefixSites Y links k ∪ E))) =
    relabel (rawTubeCoordinates Y links hd k he) (g.state (prefixSites ∅ links k ∪ E)) := by
  let T := prefixSites ∅ links k ∪ E
  have ht : Disjoint T Y := Finset.disjoint_union_left.mpr
    ⟨(parts_disjoint Y links hd k).symm,(he.mono_left (observer_in Y links k)).symm⟩
  have hi : T ⊆ prefixSites Y links k ∪ E := Finset.union_subset_union (bare_subset Y links k) (Finset.Subset.refl E)
  have hs := split_readout ht (rawTubeCoordinates (H := H) Y links hd k he) (Equiv.refl (Basis H Y))
    ((QChannel.reindex (basisCast (all_parts (E := E) Y links k))).toLinearMap (g.state _).val)
  have hc := restriction_basisCast (all_parts (E := E) Y links k) hi Finset.subset_union_left (g.state _).val
  rw [hc] at hs
  rw [whole_split]
  apply QState.ext
  exact hs.symm.trans (congrArg (QChannel.reindex (rawTubeCoordinates Y links hd k he)).toLinearMap
    (congrArg QState.val (g.consistent hi)))


section Physical
open Geometry GeometricCircuitRecovery
variable {d : ℕ} {S : AmbientSpinSystem.{0,u} (Ambient d)}
variable {W r : ℝ} (hw : 0 ≤ W) (obs : ℕ → Finset S.Site)
variable (behind : ∀ i x, x ∈ obs i → S.position x 0 ≤ firstCenter W i-W/2)

def retainedArmSites (i j : ℕ) : Finset S.Site :=
  prefixSites ∅ (linkSites S W r i) j ∪ outputSites S W r i j

include hw behind in
private theorem output_disjoint (i j : ℕ) :
    Disjoint (prefixSites (obs i) (linkSites S W r i) j) (outputSites S W r i j) :=
  (physical_prefix_disjoint_host (r := r) hw (passes d W i) (obs i) (behind i) j).mono_right
    (sites_subset _ (place d (centerAt W i j) (elongatedPair d W (remaining W i j) r)))

def retainedArmCoordinates (i j : ℕ) : Basis S.siteBasis (retainedArmSites (S := S) (W := W) (r := r) i j) ≃
    Basis S.siteBasis (outputSites S W r i j) × Prefix (fun k => Basis S.siteBasis (linkSites S W r i k)) j :=
  rawTubeCoordinates (obs i) (linkSites S W r i) (linkPrefix_disjoint hw obs behind i) j
    (output_disjoint hw obs behind i j)

/-- Trace the moving bend from the actual link-extension reference. Only the
elongated endpoint and the unmodified earlier links remain. -/
theorem physicalElongated_marginal (g : GlobalState S.siteBasis) (i j : ℕ) :
    marginalAB (physicalElongated (r := r) g hw obs behind i j) =
      relabel (retainedArmCoordinates hw obs behind i j) (g.state (retainedArmSites (S := S) (W := W) (r := r) i j)) := by
  exact raw_marginal (obs i) (linkSites S W r i) (linkPrefix_disjoint hw obs behind i) g j
    (output_disjoint hw obs behind i j)

end Physical
end ExtendibilityPaper.SectionNine.Hairpin
