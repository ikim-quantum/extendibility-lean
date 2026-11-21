import ExtendibilityPaper.SectionNine.SmallLink
import ExtendibilityPaper.SectionNine.UniformEntropy
import ExtendibilityPaper.Quantum.DoubledReadoutRecovery
import ExtendibilityPaper.Quantum.GlobalState

/-! The reference chain in Theorem 9.11 comes from actual disjoint finite
site windows in a global state. Compatibility and the uniform entropy bound
are consequences of the physical hypotheses. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine
open FiniteSystem MarkovTensor ExistenceSmallCMI Matrix ImmersedConstraints Geometry Metric
universe u v

variable {Ω : Type u} [DecidableEq Ω]
def prefixSites (Y : Finset Ω) (blocks : ℕ → Finset Ω) : ℕ → Finset Ω
  | 0 => Y
  | k+1 => prefixSites Y blocks k ∪ blocks k

variable {H : Ω → Type v} [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
variable (Y : Finset Ω) (blocks : ℕ → Finset Ω)
variable (hd : ∀ k, Disjoint (prefixSites Y blocks k) (blocks k))

def prefixCoordinates : ∀ k, Basis H (prefixSites Y blocks k) ≃
    Basis H Y × Prefix (fun j => Basis H (blocks j)) k
  | 0 => (Equiv.prodPUnit _).symm
  | k+1 => ((unionSplit (hd k)).trans
      ((prefixCoordinates k).prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

def physicalChain (σ : GlobalState H) (k : ℕ) :=
  relabel (prefixCoordinates Y blocks hd k) (σ.state (prefixSites Y blocks k))

theorem physicalChain_compatible (σ : GlobalState H) (k : ℕ) :
    marginalAB (physicalChain Y blocks hd σ (k+1)) = physicalChain Y blocks hd σ k := by
  let e := prefixCoordinates (H := H) Y blocks hd k
  have hc := σ.consistent (Finset.subset_union_left : prefixSites Y blocks k ⊆ prefixSites Y blocks (k+1))
  have h := DoubledReadoutRecovery.split_readout (hd k) e (Equiv.refl (Basis H (blocks k)))
    (σ.state (prefixSites Y blocks (k+1))).val
  apply QState.ext
  change partialTraceRight ((QChannel.reindex ((unionSplit (hd k)).trans
    (e.prodCongr (Equiv.refl (Basis H (blocks k)))))).toLinearMap
      (σ.state (prefixSites Y blocks (k+1))).val) = (QChannel.reindex e).toLinearMap _
  rw [← h]
  exact congrArg (QChannel.reindex e).toLinearMap (congrArg QState.val hc)

variable {d : ℕ} {S : AmbientSpinSystem.{0,u} (Ambient d)}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- Specialization of the long-chain theorem to a single physical reference
state. The extension, seed and shortening data refer to its actual finite
marginals. No separate abstract chains or uniform entropy premise occur. -/
theorem bridge_nonempty_of_physical_chains (s : Source S P) {U : Set (Ambient d)} {R r : ℝ}
    (data : BallDataOn S U R) {W Wx A12 : Set P} (hW : W ⊆ Wx) (hr : r ≤ R)
    (hA : A12 ⊆ W) (σg : s.State) (σ : GlobalState S.siteBasis)
    (D : ℕ) (bound : ∀ x, Fintype.card (S.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (L : ℝ) (y : ℕ → Ambient d) (obs : ℕ → Finset S.Site) (blocks : ℕ → ℕ → Finset S.Site)
    (ho : ∀ i j, j ∈ obs i → S.position j ∈ closedBall (y i) L)
    (hd : ∀ i k, Disjoint (prefixSites (obs i) (blocks i) k) (blocks i k))
    (ends Z : ℕ → ℕ → Type*)
    [∀ i k, Fintype (ends i k)] [∀ i k, DecidableEq (ends i k)] [∀ i k, Nonempty (ends i k)]
    [∀ i k, Fintype (Z i k)] [∀ i k, DecidableEq (Z i k)]
    (extend : ∀ i k, QChannel (Basis S.siteBasis (blocks i k)) (ends i k))
    (seed : ∀ i k, QState ((Z i k × ends i k) × Prefix (fun j => Basis S.siteBasis (blocks i j)) k))
    (geom : ∀ i k, k < i+1 → HairpinReadouts s data hW hr hA σg
      (elongate (extend i k) (physicalChain (H := S.siteBasis) (obs i) (blocks i) (hd i) σ (k+1))) (seed i k)) :
    (Sigma11 s data W Wx A12 hA hW σg r hr).Nonempty := by
  obtain ⟨M,hM⟩ := uniform_window_entropy S D bound L
  apply bridge_nonempty_of_long_chains s data hW hr hA σg (fun i => Basis S.siteBasis (obs i))
    (fun i k => Basis S.siteBasis (blocks i k)) ends Z
    (fun i => physicalChain (H := S.siteBasis) (obs i) (blocks i) (hd i) σ)
    (fun i => physicalChain_compatible (H := S.siteBasis) (obs i) (blocks i) (hd i) σ) extend seed geom M
  intro i
  exact hM (y i) (obs i) (ho i) _

end ExtendibilityPaper.SectionNine
