import ExtendibilityPaper.SectionNine.TwoArms
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery
import ExtendibilityPaper.Quantum.GeometricGlobalSource
import ExtendibilityPaper.Quantum.FiniteSystemRecovery

/-! # The elongation channel on the actual weak-link blocks -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.FiniteSystem ExtendibilityPaper.GeometricCircuitRecovery
open Set Metric Matrix

/-- In the outward axial coordinate, each weak link includes its far endpoint.
The near endpoint is assigned to its neighboring protected link. -/
def block (d : ℕ) (W : ℝ) : Set (Ambient d) :=
  {p | -W/2 < p 0 ∧ p 0 ≤ W/2 ∧ ‖transverse d p‖ ≤ W/2}

def back (d : ℕ) (W : ℝ) : Set (Ambient d) := block d W ∩ {p | p 0 < 0}

def pair (d : ℕ) (r : ℝ) (S : Set (Ambient d)) := shift d r S ∪ shift d (-r) S

def elongatedPair (d : ℕ) (W L r : ℝ) := pair d r (armStrip d W L) ∪ pair d r (back d W)

private theorem seed_subset_block (d : ℕ) {W : ℝ} (hW : 0 < W) : seed d W ⊆ block d W := by
  intro p hp
  have hn : ‖p‖ ≤ W/2 := by simpa [mem_closedBall] using hp.1
  have hx : 0 ≤ p 0 := hp.2
  have hc := (PiLp.norm_apply_le p 0).trans hn
  simp [Real.norm_eq_abs,abs_of_nonneg hx] at hc
  have hsplit := norm_axial_split d p
  exact ⟨by linarith,hc,by nlinarith [norm_nonneg p,norm_nonneg (transverse d p),sq_nonneg (p 0)]⟩

/-- The complete geometric circuit accepts the two raw width-W links without
tracing any previously protected link. -/
theorem block_endpoint_circuit (d : ℕ) {W L r micro : ℝ} (hW : 65536 ≤ advance d*W)
    (hs : 10 ≤ stride d W) (hsep : W < r) (hμ : 0 < micro)
    (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2)) {k : ℕ} (hk : 0 < k)
    (hL : L ≤ (k:ℝ)*stride d W) :
    ∃ C : Circuit (Ambient d), C.Transforms (pair d r (block d W)) (elongatedPair d W L r) ∧
      ∀ K ∈ C, ∀ j, ∃ cfg ∈ standardScheduledConfigurations (d+2) micro 1,
        K.gate j = cfg.toGate ∧ ∃ z ∈ cfg.support, cfg.support ⊆ ball z 1 ∧
          ‖z‖ ≤ |r|+(k:ℝ)*stride d W+2*W ∧ ∀ p ∈ cfg.support, 0 ≤ p 0 := by
  have hc := (advance_bounds d).1
  have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have hback : ∀ p ∈ pair d r (back d W), p 0 < 0 := by
    intro p hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;> simpa using hq.2
  obtain ⟨C,hne,htr,hg⟩ := two_arm_circuit d hW hs hsep hμ hμ' hk hL _ hback
  refine ⟨C,htr.mono_source hne ?_,hg⟩
  apply union_subset
  · exact union_subset_union (image_mono (seed_subset_block d hw)) (image_mono (seed_subset_block d hw))
  · exact union_subset_union (image_mono inter_subset_left) (image_mono inter_subset_left)

/-- Active finite-site host. The protected links at axial coordinate at most
-W/2 are outside this host. -/
def endpointHost (d : ℕ) (W r : ℝ) (k : ℕ) : Set (Ambient d) :=
  closedBall 0 (|r|+(k:ℝ)*stride d W+2*W+2) ∩ {p | -W/2 < p 0}

theorem endpointHost_bounded (d : ℕ) (W r : ℝ) (k : ℕ) :
    Bornology.IsBounded (endpointHost d W r k) := isBounded_closedBall.subset inter_subset_left

private theorem in_host (d : ℕ) {W r : ℝ} {k : ℕ} (hw : 0 < W) (hs : 0 ≤ stride d W)
    {S : Set (Ambient d)}
    (hax : ∀ p ∈ S, -W/2 < p 0 ∧ p 0 ≤ (k:ℝ)*stride d W+W/2 ∧ ‖transverse d p‖ ≤ W/2) :
    pair d r S ⊆ endpointHost d W r k := by
  have hk := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hs
  have hshift (y : ℝ) (hy : |y| = |r|) {x : Ambient d} (hx : x ∈ shift d y S) :
      x ∈ endpointHost d W r k := by
    obtain ⟨p,hp,rfl⟩ := hx
    obtain ⟨hl,hu,ht⟩ := hax p hp
    have hnorm : ‖p‖ ≤ |p 0|+‖transverse d p‖ := by
      have hh := norm_add_le (plane d (p 0) 0) (transverse d p)
      have he : plane d (p 0) 0 + transverse d p = p := by unfold transverse; abel
      rw [he] at hh
      simpa [plane,norm_smul,Real.norm_eq_abs] using hh
    have hx' : |p 0| ≤ (k:ℝ)*stride d W+W/2 := abs_le.mpr ⟨by linarith,hu⟩
    have htri := norm_add_le (plane d 0 y) p
    have hy' : ‖plane d 0 y‖ = |r| := by simpa [plane,norm_smul,Real.norm_eq_abs] using hy
    rw [hy'] at htri
    exact ⟨by simpa [mem_closedBall] using (show ‖plane d 0 y+p‖ ≤ |r|+k*stride d W+2*W+2 by linarith),
      by simpa using hl⟩
  intro p hp
  exact hp.elim (hshift r rfl) (hshift (-r) (abs_neg _))

theorem block_subset_host (d : ℕ) {W r : ℝ} (hw : 0 < W) (hs : 0 ≤ stride d W) (k : ℕ) :
    pair d r (block d W) ⊆ endpointHost d W r k :=
  in_host d hw hs (fun p hp => ⟨hp.1,by linarith [hp.2.1,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hs],hp.2.2⟩)

theorem elongated_subset_host (d : ℕ) {W L r : ℝ} (hw : 0 < W) (hs : 0 ≤ stride d W) {k : ℕ}
    (hL : L ≤ (k:ℝ)*stride d W) : elongatedPair d W L r ⊆ endpointHost d W r k := by
  apply union_subset
  · exact in_host d hw hs (fun p hp => ⟨by linarith [hp.1],by linarith [hp.2.1],hp.2.2.1⟩)
  · exact (union_subset_union (image_mono inter_subset_left) (image_mono inter_subset_left)).trans
      (block_subset_host d hw hs k)

universe u
variable {d : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- The endpoint channel from the actual pair of input links to the two
elongated cylinders outside the original erasures satisfies the canonical
purification test for their bounded physical host. -/
theorem block_endpoint_recovery (g : GlobalState H.siteBasis) {W L r micro : ℝ}
    (hg : MicroExtendible H g micro 1) (hW : 65536 ≤ advance d*W) (hs : 10 ≤ stride d W)
    (hsep : W < r) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {k : ℕ} (hk : 0 < k) (hL : L ≤ (k:ℝ)*stride d W) :
    let hb := endpointHost_bounded d W r k
    LocallyRecoverable (g.state (H.regionSites _ hb))
      (restriction (H := H.siteBasis) (sites_subset hb (pair d r (block d W))))
      (restriction (H := H.siteBasis) (sites_subset hb (elongatedPair d W L r))) := by
  let V := endpointHost d W r k
  let hb := endpointHost_bounded d W r k
  let Γ := standardScheduledConfigurations (d+2) micro 1
  obtain ⟨C,htr,hgate⟩ := block_endpoint_circuit d hW hs hsep hμ hμ' hk hL
  apply locallyRecoverable_of_circuit hb _ Γ (hg.finiteSource hb) htr
  intro K hK j
  obtain ⟨cfg,hcfg,he,z,hz,hsu,hbnd,hside⟩ := hgate K hK j
  refine ⟨⟨cfg,hcfg,?_⟩,he⟩
  intro p hp
  have hc := (advance_bounds d).1
  have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
  have hdist := dist_triangle p z 0
  have hnear := mem_ball.mp (hsu hp)
  simp only [dist_zero_right] at hdist
  exact ⟨by simpa [mem_closedBall] using (show ‖p‖ ≤ |r|+k*stride d W+2*W+2 by linarith),
    show -W/2 < p 0 by linarith [hside p hp]⟩

/-- The global density on the disjoint union written in spectator-first
tensor coordinates. -/
def jointState {D X : Finset H.Site} (g : GlobalState H.siteBasis) (h : Disjoint D X) :
    QState (Basis H.siteBasis D × Basis H.siteBasis X) :=
  (QChannel.reindex (unionSplit h)).mapState (g.state (D ∪ X))

private theorem jointState_restrict (g : GlobalState H.siteBasis) {D V X : Finset H.Site}
    (hD : Disjoint D V) (hX : X ⊆ V) :
    ((restriction (H := H.siteBasis) hX).ancilla (Basis H.siteBasis D)).mapState (jointState g hD) =
      jointState g (hD.mono_right hX) := by
  unfold jointState
  rw [← g.consistent (Finset.union_subset_union (Finset.Subset.refl D) hX)]
  apply QState.ext
  exact (restriction_union_subregion hD hX (g.state (D ∪ V)).val).symm

/-- A purification-test channel on the working sites extends beside every
disjoint set of physical spectator sites of the same global state. -/
theorem protected_joint_of_recoverable (g : GlobalState H.siteBasis) {V X Z : Finset H.Site}
    (hX : X ⊆ V) (hZ : Z ⊆ V)
    (h : LocallyRecoverable (g.state V) (restriction (H := H.siteBasis) hX) (restriction (H := H.siteBasis) hZ)) :
    ∃ T : QChannel (Basis H.siteBasis X) (Basis H.siteBasis Z), ∀ D : Finset H.Site,
      ∀ hD : Disjoint D V,
      (T.ancilla (Basis H.siteBasis D)).mapState (jointState g (hD.mono_right hX)) =
        jointState g (hD.mono_right hZ) := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,?_⟩
  intro D hD
  have hmargin : partialTraceLeft (jointState g hD).val = (g.state V).val := by
    apply Eq.trans (restriction_union_right hD (g.state _).val).symm
    exact congrArg QState.val (g.consistent (Finset.subset_union_right (s₁ := D)))
  simpa only [jointState_restrict] using hT.on_state (jointState g hD) hmargin

/-- The channel of Eq. Ek_extension with the physical global marginals on
both sides. One channel works for every finite collection of spectator sites
behind the weak-link cut, including every previously selected block and bend
supported there. -/
theorem block_endpoint_on_protected_sites (g : GlobalState H.siteBasis) {W L r micro : ℝ}
    (hg : MicroExtendible H g micro 1) (hW : 65536 ≤ advance d*W) (hs : 10 ≤ stride d W)
    (hsep : W < r) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {k : ℕ} (hk : 0 < k) (hL : L ≤ (k:ℝ)*stride d W) :
    let hb := endpointHost_bounded d W r k
    let X := sites (H := H) hb (pair d r (block d W))
    let Z := sites (H := H) hb (elongatedPair d W L r)
    ∃ T : QChannel (Basis H.siteBasis X) (Basis H.siteBasis Z), ∀ D : Finset H.Site,
      ∀ hD : Disjoint D (H.regionSites _ hb),
      (T.ancilla (Basis H.siteBasis D)).mapState
        (jointState g (hD.mono_right (sites_subset hb (pair d r (block d W))))) =
        jointState g (hD.mono_right (sites_subset hb (elongatedPair d W L r))) := by
  exact protected_joint_of_recoverable g _ _ (block_endpoint_recovery g hg hW hs hsep hμ hμ' hk hL)

theorem disjoint_endpointHost_of_behind {W r : ℝ} {k : ℕ} (D : Finset H.Site)
    (hD : ∀ i ∈ D, H.position i 0 ≤ -W/2) :
    Disjoint D (H.regionSites _ (endpointHost_bounded d W r k)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hv
  have hh := ((H.mem_regionSites _ _ _).mp hv).2
  exact (hD i hi).not_gt hh

end ExtendibilityPaper.SectionNine.Hairpin
