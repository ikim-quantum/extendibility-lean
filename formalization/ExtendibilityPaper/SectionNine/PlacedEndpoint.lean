import ExtendibilityPaper.SectionNine.Endpoint
import ExtendibilityPaper.SectionNine.PhysicalChains

/-! # Positioned arm blocks and their protected physical prefixes -/

noncomputable section
namespace ExtendibilityPaper.SectionNine.Hairpin

open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
open ExtendibilityPaper.FiniteSystem ExtendibilityPaper.GeometricCircuitRecovery
open Set Metric

def place (d : ℕ) (a : ℝ) (S : Set (Ambient d)) : Set (Ambient d) :=
  (fun p => plane d a 0+p) '' S

@[simp] theorem mem_place (d : ℕ) (a : ℝ) (S : Set (Ambient d)) (p : Ambient d) :
    p ∈ place d a S ↔ p-plane d a 0 ∈ S := by
  constructor
  · rintro ⟨q,hq,rfl⟩; simpa using hq
  · intro h; exact ⟨_,h,by simp⟩

def placedHost (d : ℕ) (W r a : ℝ) (k : ℕ) := place d a (endpointHost d W r k)

theorem placedHost_bounded (d : ℕ) (W r a : ℝ) (k : ℕ) :
    Bornology.IsBounded (placedHost d W r a k) := by
  apply (isBounded_closedBall (x := plane d a 0) (r := |r|+(k:ℝ)*stride d W+2*W+2)).subset
  rintro _ ⟨p,hp,rfl⟩
  simpa [mem_closedBall] using hp.1

universe u
variable {d : ℕ} {H : AmbientSpinSystem.{0,u} (Ambient d)}

/-- The finite site labels in a translated link do not rely on any spatial
translation symmetry of the state or of the spin system. -/
def placedBlock (H : AmbientSpinSystem.{0,u} (Ambient d)) (W r a : ℝ) (k : ℕ) :=
  sites (H := H) (placedHost_bounded d W r a k) (place d a (pair d r (block d W)))

def placedOutput (H : AmbientSpinSystem.{0,u} (Ambient d)) (W L r a : ℝ) (k : ℕ) :=
  sites (H := H) (placedHost_bounded d W r a k) (place d a (elongatedPair d W L r))

theorem placed_endpoint_recovery (g : GlobalState H.siteBasis) {W L r micro : ℝ}
    (hg : MicroExtendible H g micro 1) (hW : 65536 ≤ advance d*W) (hs : 10 ≤ stride d W)
    (hsep : W < r) (hμ : 0 < micro) (hμ' : micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2))
    {k : ℕ} (hk : 0 < k) (hL : L ≤ (k:ℝ)*stride d W) (a : ℝ) :
    let hb := placedHost_bounded d W r a k
    LocallyRecoverable (g.state (H.regionSites _ hb))
      (restriction (H := H.siteBasis) (sites_subset hb (place d a (pair d r (block d W)))))
      (restriction (H := H.siteBasis) (sites_subset hb (place d a (elongatedPair d W L r)))) := by
  let hb := placedHost_bounded d W r a k
  let Γ := standardScheduledConfigurations (d+2) micro 1
  let T := fun p : Ambient d => plane d a 0+p
  have hT : Function.Injective T := add_right_injective _
  obtain ⟨C,htr,hgate⟩ := block_endpoint_circuit d hW hs hsep hμ hμ' hk hL
  apply locallyRecoverable_of_circuit hb _ Γ (hg.finiteSource hb) (htr.image T hT)
  intro K hK j
  obtain ⟨K₀,hK₀,rfl⟩ := List.mem_map.mp hK
  obtain ⟨cfg,hcfg,he,z,_,hsu,hbnd,hside⟩ := hgate K₀ hK₀ j
  refine ⟨⟨cfg.translate (plane d a 0),standardScheduledConfigurations_translate hcfg _,?_⟩,?_⟩
  · rw [Configuration.support_translate]
    rintro _ ⟨p,hp,rfl⟩
    refine ⟨p,?_,rfl⟩
    have hc := (advance_bounds d).1
    have hw : 0 < W := by by_contra! h; linarith [mul_nonpos_of_nonneg_of_nonpos hc.le h]
    have hdist := dist_triangle p z 0
    have hnear := mem_ball.mp (hsu hp)
    simp only [dist_zero_right] at hdist
    exact ⟨by simpa [mem_closedBall] using (show ‖p‖ ≤ |r|+k*stride d W+2*W+2 by linarith),
      show -W/2 < p 0 by linarith [hside p hp]⟩
  · change (K₀.gate j).image T = _
    rw [he]; exact (cfg.toGate_translate _).symm

theorem placedBlock_bounds {W r a : ℝ} {k : ℕ} {i : H.Site}
    (hi : i ∈ placedBlock H W r a k) : a-W/2 < H.position i 0 ∧ H.position i 0 ≤ a+W/2 := by
  obtain ⟨_,p,hp,he⟩ := (mem_sites _ _ _).mp hi
  rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
  all_goals
    have hx := congrArg (fun p : Ambient d => p 0) he
    simp at hx
    exact ⟨by linarith [hq.1],by linarith [hq.2.1]⟩

theorem placedHost_after {W r a : ℝ} {k : ℕ} {i : H.Site}
    (hi : i ∈ H.regionSites _ (placedHost_bounded d W r a k)) : a-W/2 < H.position i 0 := by
  obtain ⟨p,hp,he⟩ := (H.mem_regionSites _ _ _).mp hi
  have hx := congrArg (fun p : Ambient d => p 0) he
  simp at hx
  have ht : -W/2 < p 0 := hp.2
  linarith

/-- All previously encountered block sites lie behind the current leading
plane. The auxiliary set Y can be any finite observation of the bend there. -/
theorem physical_prefix_behind {W r a : ℝ} (hw : 0 ≤ W) (k : ℕ → ℕ) (Y : Finset H.Site)
    (hY : ∀ i ∈ Y, H.position i 0 ≤ a-W/2) (j : ℕ) :
    ∀ i ∈ prefixSites Y (fun n => placedBlock H W r (a+n*W) (k n)) j,
      H.position i 0 ≤ a+j*W-W/2 := by
  induction j with
  | zero => simpa [prefixSites] using hY
  | succ j ih =>
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · have h := ih i hi
      push_cast; linarith
    · have h := (placedBlock_bounds hi).2
      push_cast; linarith

theorem physical_prefix_disjoint_host {W r a : ℝ} (hw : 0 ≤ W) (k : ℕ → ℕ) (Y : Finset H.Site)
    (hY : ∀ i ∈ Y, H.position i 0 ≤ a-W/2) (j : ℕ) :
    Disjoint (prefixSites Y (fun n => placedBlock H W r (a+n*W) (k n)) j)
      (H.regionSites _ (placedHost_bounded d W r (a+j*W) (k j))) := by
  apply Finset.disjoint_left.mpr
  intro i hi hv
  exact (physical_prefix_behind hw k Y hY j i hi).not_gt (placedHost_after hv)

end ExtendibilityPaper.SectionNine.Hairpin
