import ExtendibilityPaper.SectionNine.HairpinInputWindow

/-! Equation for the physical shortening channel on the actual elongated
weak-link output and untouched prefix. The same geometry works for every
chain length and every weak-link choice. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace ExtendibilityPaper.SectionNine.Hairpin
open Geometry Geometry.MicroRecipe Geometry.TameGrowth Set FiniteSystem

def reflectedSystem {d : ℕ} (H : AmbientSpinSystem (Ambient d)) :=
  reframe H (LinearIsometryEquiv.neg ℝ)

def elongatedSites {d : ℕ} (H : AmbientSpinSystem (Ambient d)) {w r : ℝ}
    (hw : 0<w) (hr : w<r) (m k : ℕ) :=
  prefixSites (bendSites H hw hr m) (linkSites H w r m) k ∪ outputSites H w r m k

private theorem prepend_trace {Ω : Type*} [DecidableEq Ω] {H : Ω → Type*}
    [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] (g : GlobalState H)
    {D S Z U : Finset Ω} (hi : D ⊆ S) (ho : D ⊆ Z) (hs : S ⊆ U)
    (T : QChannel (Basis H S) (Basis H Z)) (ht : T.mapState (g.state S) = g.state Z)
    (hD : ∀ ρ, restrictState (H:=H) ho (T.mapState ρ) = restrictState (H:=H) hi ρ) :
    ∃ Φ : QChannel (Basis H U) (Basis H Z),
      Φ.mapState (g.state U) = g.state Z ∧
      ∀ ρ, restrictState (H:=H) ho (Φ.mapState ρ) = restrictState (H:=H) (hi.trans hs) ρ := by
  refine ⟨T.comp (restriction hs),?_,?_⟩
  · rw [QChannel.mapState_comp]
    change T.mapState (restrictState hs (g.state U)) = _
    rw [g.consistent hs,ht]
  · intro ρ
    rw [QChannel.mapState_comp]
    exact (hD (restrictState (H:=H) hs ρ)).trans (restrictState_trans hs hi ρ)

/-- For the actual physical elongated source, including its weak-link
erasure, shortening has a fixed target and preserves the proximal marginal
on arbitrary inputs. No cap, circuit, or site-inclusion witness is supplied. -/
theorem physical_shortening_family (d : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 2 ≤ K ∧ 256 ≤ (p:ℝ)*advance d ∧
    ∀ W : ℝ, ∃ (w : ℝ) (hw : 0<w) (hr : w<K*w),
      W ≤ w ∧ 65536 ≤ advance d*w ∧ 10 ≤ stride d w ∧
      ∀ (H : AmbientSpinSystem (Ambient d)) (g : GlobalState H.siteBasis)
        (micro : ℝ), MicroExtendible H g micro 1 → 0<micro →
        micro ≤ 1/(294912*((2*depth d : ℕ):ℝ)^2) →
      ∀ m k : ℕ, 1 ≤ m → k ≤ m →
      let Z := Retraction.finalTube d (K*w) w (advance d)
      let D := Z ∩ {x | x 0 ≤ 5*w/4}
      let U := elongatedSites H hw hr m k
      let H' := reflectedSystem H
      ∃ (hZ : Bornology.IsBounded Z) (hD : Bornology.IsBounded D)
        (hi : H'.regionSites D hD ⊆ U) (ho : H'.regionSites D hD ⊆ H'.regionSites Z hZ)
        (Φ : QChannel (Basis H.siteBasis U) (Basis H.siteBasis (H'.regionSites Z hZ))),
        Φ.mapState (g.state U) = g.state (H'.regionSites Z hZ) ∧
        ∀ ρ, restrictState (H:=H.siteBasis) ho (Φ.mapState ρ) = restrictState (H:=H.siteBasis) hi ρ := by
  obtain ⟨K,p,hK,hp,Hstep⟩ := Retraction.exists_unit_shortening d
  refine ⟨K,p,hK,hp,?_⟩
  intro W
  have hc := (advance_bounds d).1
  let W₀ := max (max W 80) (max (65536/advance d) (40960/(advance d)^2))
  obtain ⟨w,hw,hw64,hstep⟩ := Hstep W₀
  have hW : W ≤ w := (le_max_left _ _).trans ((le_max_left _ _).trans hw)
  have h80 : 80 ≤ w := (le_max_right _ _).trans ((le_max_left _ _).trans hw)
  have hw' : 0<w := by linarith
  have hr : w<K*w := by nlinarith [mul_le_mul_of_nonneg_right hK hw'.le]
  have h₁ : 65536 ≤ advance d*w := by
    have h := (div_le_iff₀ hc).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hw))
    linarith
  have hs : 10 ≤ stride d w := by
    have h := (div_le_iff₀ (sq_pos_of_pos hc)).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hw))
    unfold stride
    linarith
  refine ⟨w,hw',hr,hW,h₁,hs,?_⟩
  intro H g micro hg hμ hμ' m k hm hk
  let H' := reflectedSystem H
  let U := elongatedSites H hw' hr m k
  let S := Retraction.tube d (K*w) w p (advance d) (((((m+1):ℕ):ℝ)+1)*w)
  have hg' : MicroExtendible H' g micro 1 := microExtendible_reframe H _ g hg
  obtain ⟨hS,hZ,hD,hi,ho,Φ,hΦ,hprotect⟩ :=
    Retraction.shortening_channel_of_step g (H:=H') (n:=m+1) (by omega) hg' hp hw64 (hstep micro hμ hμ')
  have hsub : H'.regionSites S hS ⊆ U := by
    intro i hi
    apply reflected_input_sites H h80 hr hs m k hk i
    have hx := (H'.mem_regionSites S hS i).mp hi
    change -H.position i ∈ Retraction.tube d (K*w) w p (advance d) (((((m+1):ℕ):ℝ)+1)*w) at hx
    rwa [show (((m+1:ℕ):ℝ)+1) = (m:ℝ)+2 by push_cast; ring] at hx
  let inc := H'.regionSites_mono hD hS hi
  refine ⟨hZ,hD,inc.trans hsub,H'.regionSites_mono hD hZ ho,?_⟩
  exact prepend_trace (H:=H'.siteBasis) g inc (H'.regionSites_mono hD hZ ho) hsub Φ hΦ hprotect

end ExtendibilityPaper.SectionNine.Hairpin

open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms ``ExtendibilityPaper.SectionNine.Hairpin.physical_shortening_family do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
