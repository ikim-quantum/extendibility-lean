import ExtendibilityPaper.SectionNine.PlacedEndpoint

/-! # The bridge theorem with physically constructed endpoint channels -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.FiniteSystem ExtendibilityPaper.GeometricCircuitRecovery
open ExtendibilityPaper.MarkovTensor ExtendibilityPaper.ExistenceSmallCMI
open ExtendibilityPaper.ImmersedConstraints Set Metric

universe u
variable {d : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- In the outward-oriented chart the annular ends are at axial coordinate
zero. The bend shifts back by one block width when the chain is lengthened. -/
def firstCenter (W : ℝ) (i : ℕ) := -((i:ℝ)+3/2)*W
def centerAt (W : ℝ) (i j : ℕ) := firstCenter W i+(j:ℝ)*W
def remaining (W : ℝ) (i j : ℕ) := -centerAt W i j
def passes (d : ℕ) (W : ℝ) (i j : ℕ) := ⌈remaining W i j / stride d W⌉₊+1

theorem enough_passes (d : ℕ) {W : ℝ} (hs : 10 ≤ stride d W) (i j : ℕ) :
    remaining W i j ≤ (passes d W i j : ℝ)*stride d W := by
  have h := (div_le_iff₀ (by linarith : 0 < stride d W)).mp (Nat.le_ceil (remaining W i j /stride d W))
  simp only [passes,Nat.cast_add,Nat.cast_one]
  linarith

abbrev linkSites (H : AmbientSpinSystem.{0,u} (Ambient d)) (W r : ℝ) (i j : ℕ) :=
  placedBlock H W r (centerAt W i j) (passes d W i j)

abbrev outputSites (H : AmbientSpinSystem.{0,u} (Ambient d)) (W r : ℝ) (i j : ℕ) :=
  placedOutput H W (remaining W i j) r (centerAt W i j) (passes d W i j)

theorem linkPrefix_disjoint {W r : ℝ} (hw : 0 ≤ W) (obs : ℕ → Finset H.Site)
    (behind : ∀ i x, x ∈ obs i → H.position x 0 ≤ firstCenter W i-W/2) (i j : ℕ) :
    Disjoint (prefixSites (obs i) (linkSites H W r i) j) (linkSites H W r i j) :=
  (physical_prefix_disjoint_host hw (passes d W i) (obs i) (behind i) j).mono_right (sites_subset _ _)

private def factorCoordinates {P Y B : Type*} (e : P ≃ Y × B) (X : Type*) :
    (P × X) ≃ (Y × B × X) := (e.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)

private theorem apply_after_coordinates {P Y B X U : Type*}
    [Fintype P] [DecidableEq P] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype U] [DecidableEq U]
    (e : P ≃ Y × B) (T : QChannel X U) (ρ : QState (P × X)) :
    (((T.ancilla B).ancilla Y).mapState (relabel (factorCoordinates e X) ρ)) =
      relabel (factorCoordinates e U) ((T.ancilla P).mapState ρ) := by
  apply QState.ext
  ext ⟨y,b,u⟩ ⟨y',b',u'⟩
  rfl

/-- The actual elongated reference in recovery order. Its density is the
global marginal on the protected prefix and the two longer arms. -/
def physicalElongated (g : GlobalState H.siteBasis) {W r : ℝ} (hw : 0 ≤ W)
    (obs : ℕ → Finset H.Site)
    (behind : ∀ i x, x ∈ obs i → H.position x 0 ≤ firstCenter W i-W/2) (i j : ℕ) :=
  let hd := linkPrefix_disjoint (r := r) hw obs behind i
  let e := prefixCoordinates (H := H.siteBasis) (obs i) (linkSites H W r i) hd j
  let hhost := physical_prefix_disjoint_host (r := r) hw (passes d W i) (obs i) (behind i) j
  let ρ := jointState g (hhost.mono_right (sites_subset _ (place d (centerAt W i j)
    (elongatedPair d W (remaining W i j) r))))
  relabel (reverseEndpoints (Basis H.siteBasis (outputSites H W r i j))
    (Prefix (fun k => Basis H.siteBasis (linkSites H W r i k)) j) (Basis H.siteBasis (obs i)))
    (relabel (factorCoordinates e _) ρ)

/-- No link extension channel is a premise. The geometric elongation on raw
width-W links, followed by retaining the two longer arms, gives the specified
physical elongated state for each candidate in each chain. -/
theorem physical_elongation_channels (g : GlobalState H.siteBasis) {W r micro : ℝ}
    (hg : MicroExtendible H g micro 1) (hw : 0 < W) (hW : 65536 ≤ advance d*W)
    (hs : 10 ≤ stride d W) (hsep : W < r) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) (obs : ℕ → Finset H.Site)
    (behind : ∀ i x, x ∈ obs i → H.position x 0 ≤ firstCenter W i-W/2) (i j : ℕ) :
    ∃ T : QChannel (Basis H.siteBasis (linkSites H W r i j)) (Basis H.siteBasis (outputSites H W r i j)),
      elongate T (physicalChain (obs i) (linkSites H W r i) (linkPrefix_disjoint hw.le obs behind i) g (j+1)) =
        physicalElongated g hw.le obs behind i j := by
  let hb := placedHost_bounded d W r (centerAt W i j) (passes d W i j)
  obtain ⟨T,hT⟩ := protected_joint_of_recoverable g _ _
    (placed_endpoint_recovery g hg hW hs hsep hμ hμ' (Nat.zero_lt_succ _) (enough_passes d hs i j) (centerAt W i j))
  refine ⟨T,?_⟩
  let hd := linkPrefix_disjoint (r := r) hw.le obs behind i
  let e := prefixCoordinates (H := H.siteBasis) (obs i) (linkSites H W r i) hd j
  have hhost := physical_prefix_disjoint_host (r := r) hw.le (passes d W i) (obs i) (behind i) j
  have hmap := hT _ hhost
  have hr : physicalChain (obs i) (linkSites H W r i) hd g (j+1) =
      relabel (factorCoordinates e _) (jointState g (hd j)) := by
    apply QState.ext; rfl
  unfold elongate physicalElongated
  rw [hr]
  apply congrArg (relabel _)
  exact (apply_after_coordinates e T (jointState g (hd j))).trans
    (congrArg (relabel (factorCoordinates e _)) hmap)

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]

/-- Theorem 9.11 reduced to the transported seed and shortening readouts.
The source chains, compatibility, entropy bound, and vacuum-preserving
endpoint channels are all constructed from the corresponding physical data. -/
theorem bridge_nonempty_of_arm_chains (s : Source H P) {U : Set (Ambient d)} {R r₁ : ℝ}
    (data : BallDataOn H U R) {V Vx A12 : Set P} (hV : V ⊆ Vx) (hr₁ : r₁ ≤ R)
    (hA : A12 ⊆ V) (σg : s.State) (g : GlobalState H.siteBasis)
    {W r micro : ℝ} (hg : MicroExtendible H g micro 1) (hw : 0 < W)
    (hW : 65536 ≤ advance d*W) (hs : 10 ≤ stride d W) (hsep : W < r) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    (D : ℕ) (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D)
    (L : ℝ) (y : ℕ → Ambient d) (obs : ℕ → Finset H.Site)
    (ho : ∀ i x, x ∈ obs i → H.position x ∈ closedBall (y i) L)
    (behind : ∀ i x, x ∈ obs i → H.position x 0 ≤ firstCenter W i-W/2)
    (Z : ℕ → ℕ → Type*) [∀ i j, Fintype (Z i j)] [∀ i j, DecidableEq (Z i j)]
    (seedState : ∀ i j, QState ((Z i j × Basis H.siteBasis (outputSites H W r i j)) ×
      Prefix (fun k => Basis H.siteBasis (linkSites H W r i k)) j))
    (geometry : ∀ i j, j < i+1 → HairpinReadouts s data hV hr₁ hA σg
      (physicalElongated (r := r) g hw.le obs behind i j) (seedState i j)) :
    (Sigma11 s data V Vx A12 hA hV σg r₁ hr₁).Nonempty := by
  classical
  choose T hT using physical_elongation_channels g hg hw hW hs hsep hμ hμ' obs behind
  apply bridge_nonempty_of_physical_chains s data hV hr₁ hA σg g D bound L y obs
    (linkSites H W r) ho (linkPrefix_disjoint hw.le obs behind)
    (fun i j => Basis H.siteBasis (outputSites H W r i j)) Z T seedState
  intro i j h
  rw [hT]
  exact geometry i j h

end ExtendibilityPaper.SectionNine.Hairpin
