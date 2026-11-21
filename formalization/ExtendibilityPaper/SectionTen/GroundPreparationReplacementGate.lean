import ExtendibilityPaper.SectionTen.GroundPreparationScheduleThin

/-! Growth gates with a parametric comparison window.

`thinGate` fixes the small window of Lemma 10.17 to the whole input of the
scheduled gate. Here the window `B̃` is any set with `B ⊆ B̃ ⊆ q.input`, where
`B = p.B` is the retained part of a stronger configuration `p` and `q` is the
scheduled gate. The large window is `B̂ = B̃ ∪ p.B ∪ p.C`. The choices
`B̃ = B^{+ℓ}` (the witness of Lemma 10.17) and `B̃ = q.input` are both
instances, and Eq. `eq:supps_assumption_v2` is assumed for the chosen window
itself: no comparison between different windows is used.

A geometric circuit whose gates all carry such data compiles into a circuit
of growth gates with the same layers. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry GeometricCircuitRecovery LocalHamiltonian
open Geometry.MicroRecipe (Configuration)

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {V : Set E} (hV : Bornology.IsBounded V) {ι : Type*} [Fintype ι]
variable (K : LocalHamiltonian H.siteBasis ι)

/-- Equation `eq:supps_assumption_v2` with `B = p.B`, small window `B̃` and
large window `B̂ = B̃ ∪ p.B ∪ p.C`, as physical site sets of the host. -/
def WindowSupportCondition (p : Configuration E) (window : Set E) (hB : p.B ⊆ window) : Prop :=
  K.SupportCondition (sites_mono (H:=H) hV hB)
    ((sites_mono (H:=H) hV hB).trans (Finset.subset_union_left :
      sites (H:=H) hV window ⊆
        sites (H:=H) hV window ∪ (sites (H:=H) hV p.B ∪ sites (H:=H) hV p.C)))

variable {K}

/-- LTQO of any region containing `B` in any window inside `B̃` gives the
support condition for `B̃`. For `B̃ = B^{+ℓ}` this is `(B, ℓ)`-LTQO. -/
theorem windowSupportCondition_of_ltqo {p : Configuration E} {window : Set E}
    (hB : p.B ⊆ window) {A A' : Set E} (hBA : p.B ⊆ A) (hA : A ⊆ A') (hA' : A' ⊆ window)
    (hLT : K.LTQO (sites_mono (H:=H) hV hA)) : WindowSupportCondition hV K p window hB :=
  K.supportCondition_of_ltqo (LTQO.mono K hLT (sites_mono hV hBA) (sites_mono hV hA'))
    Finset.subset_union_left

/-- `(B, ℓ)`-LTQO gives Eq. `eq:supps_assumption_v2` for the exact witness
`B̃ = B^{+ℓ}` of Lemma 10.17. -/
theorem windowSupportCondition_of_collar_ltqo {p : Configuration E} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hLT : K.LTQO (sites_mono (H:=H) hV (self_subset_thickening hℓ p.B))) :
    WindowSupportCondition hV K p (thickening ℓ p.B) (self_subset_thickening hℓ _) :=
  windowSupportCondition_of_ltqo hV _ subset_rfl (self_subset_thickening hℓ _) subset_rfl hLT

variable (K)

/-- The data of Lemma 10.17 for one scheduled gate: a stronger configuration
`p` acting inside the gate `q`, a comparison window between `p.B` and the
input of `q`, the range gap of `p.C`, and the support condition. -/
structure WindowThinning (rH : ℝ) (gate : Gate E) where
  p : Configuration E
  q : Configuration E
  stronger : p.Stronger q
  gate_eq : gate = q.toGate
  window : Set E
  kept_window : p.B ⊆ window
  window_input : window ⊆ q.input
  gap : ∀ x ∈ p.C, ∀ y, dist x y ≤ rH → y ∈ p.support
  support : WindowSupportCondition hV K p window kept_window

variable {K}

/-- The growth gate with the chosen comparison window. The three ground
references exist because the host has a ground state `w`. -/
def windowGate {rH : ℝ} {gate : Gate E} (t : WindowThinning hV K rH gate)
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w) :
    K.GrowthGate (H.regionSites V hV) where
  support := sites hV t.p.support
  kept := sites hV t.p.B
  fresh := sites hV t.p.C
  small := sites hV t.window
  disjoint := Finset.disjoint_left.mpr fun i hb hc =>
    Set.disjoint_left.mp t.p.disjoint_BC ((GeometricCircuitRecovery.mem_sites hV _ i).mp hb).2
      ((GeometricCircuitRecovery.mem_sites hV _ i).mp hc).2
  kept_subset := sites_mono hV t.p.B_subset_support
  fresh_subset := sites_mono hV t.p.C_subset_support
  kept_small := sites_mono hV t.kept_window
  support_host := GeometricCircuitRecovery.sites_subset hV _
  patchRef := hostReference hV w hw (Finset.union_subset
    (GeometricCircuitRecovery.sites_subset hV _) (GeometricCircuitRecovery.sites_subset hV _))
  smallRef := hostReference hV w hw (GeometricCircuitRecovery.sites_subset hV _)
  largeRef := hostReference hV w hw (Finset.union_subset
    (GeometricCircuitRecovery.sites_subset hV _)
    (Finset.union_subset (GeometricCircuitRecovery.sites_subset hV _)
      (GeometricCircuitRecovery.sites_subset hV _)))
  eqSupp := t.support _ _
  cover := by
    intro i hi
    have hiW : K.support i ⊆ H.regionSites V hV := hi.trans (Finset.union_subset
      Finset.sdiff_subset (Finset.union_subset (GeometricCircuitRecovery.sites_subset hV _)
        (GeometricCircuitRecovery.sites_subset hV _)))
    by_cases hl : K.support i ⊆ (H.regionSites V hV \ sites hV t.p.support) ∪ sites hV t.p.B
    · exact Or.inl hl
    obtain ⟨x, hx, hxn⟩ := Finset.not_subset.mp hl
    have hxC : x ∈ sites (H:=H) hV t.p.C := by
      rcases Finset.mem_union.mp (hi hx) with h1 | h2
      · exact (hxn (Finset.mem_union_left _ h1)).elim
      · rcases Finset.mem_union.mp h2 with hb | hc
        · exact (hxn (Finset.mem_union_right _ hb)).elim
        · exact hc
    right
    intro y hy
    have hyS : H.position y ∈ t.p.support :=
      t.gap _ ((GeometricCircuitRecovery.mem_sites hV _ x).mp hxC).2 _ (hdiam i hiW x hx y hy)
    rcases Finset.mem_union.mp (hi hy) with h1 | h2
    · exact ((Finset.mem_sdiff.mp h1).2 ((GeometricCircuitRecovery.mem_sites hV _ y).mpr
        ⟨(H.mem_regionSites V hV y).mp (hiW hy), hyS⟩)).elim
    · exact h2

/-- One geometric layer as a parallel layer of windowed growth gates
between the same physical regions. -/
theorem exists_windowLayer {rH : ℝ}
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    {L : Layer E} {Y T : Set E} (hL : L.Transforms Y T)
    (t : ∀ i : Fin L.count, WindowThinning hV K rH (L.gate i)) :
    ∃ P : K.GrowthLayer (H.regionSites V hV) (sites hV Y) (sites hV T),
      P.layer = L.pullback H.position := by
  classical
  have ht := (L.transforms_iff Y T).mp hL
  let gate : Fin L.count → K.GrowthGate (H.regionSites V hV) := fun i =>
    windowGate hV (t i) hdiam w hw
  have hfoot (i : Fin L.count) : ((gate i).footprint : Set H.Site) ⊆
      H.position ⁻¹' (L.gate i).support := by
    intro x hx
    change H.position x ∈ (L.gate i).support
    rw [(t i).gate_eq]
    change H.position x ∈ (t i).q.support
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hs | hs
    · have hs' : x ∈ sites (H:=H) hV (t i).p.support := hs
      exact (t i).stronger.support_subset ((GeometricCircuitRecovery.mem_sites hV _ x).mp hs').2
    · have hs' : x ∈ sites (H:=H) hV (t i).window := hs
      exact (t i).q.input_subset_support
        ((t i).window_input ((GeometricCircuitRecovery.mem_sites hV _ x).mp hs').2)
  have hpair : (List.ofFn gate).Pairwise (fun g k => Disjoint g.footprint k.footprint) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have hd := L.disjoint (ne_of_lt hij)
    exact Finset.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp hd (hfoot i (Finset.mem_coe.mpr hi)) (hfoot j (Finset.mem_coe.mpr hj))
  have hout (i : Fin L.count) {x : H.Site} (hx : x ∈ sites (H:=H) hV T)
      (hs : H.position x ∈ (L.gate i).support) : H.position x ∈ (t i).q.output := by
    have ho := ht.2.1 i ⟨((GeometricCircuitRecovery.mem_sites hV T x).mp hx).2, hs⟩
    rwa [(t i).gate_eq] at ho
  have hin (i : Fin L.count) : (t i).q.input ⊆ Y := by
    have hi := ht.1 i
    rw [(t i).gate_eq] at hi
    exact hi
  refine ⟨{
    layer := L.pullback H.position
    gate := gate
    footprint_subset := hfoot
    available := fun i => sites_mono hV ((t i).window_input.trans (hin i))
    source_subset := GeometricCircuitRecovery.sites_subset hV Y
    target_available := ?_ }, rfl⟩
  apply GrowthGate.target_subset_runMax _ hpair
  · intro g hg x hx hxg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    have hxs : x ∈ sites (H:=H) hV (t i).p.support := hxg
    have hps := ((GeometricCircuitRecovery.mem_sites hV _ x).mp hxs).2
    have hqs : H.position x ∈ (L.gate i).support := by
      rw [(t i).gate_eq]
      exact (t i).stronger.support_subset hps
    have hxV := ((GeometricCircuitRecovery.mem_sites hV _ x).mp hxs).1
    rcases stronger_output_of_support (t i).stronger (hout i hx hqs) hps with hb | hc
    · exact Finset.mem_union_left _ ((GeometricCircuitRecovery.mem_sites hV _ x).mpr ⟨hxV, hb⟩)
    · exact Finset.mem_union_right _ ((GeometricCircuitRecovery.mem_sites hV _ x).mpr ⟨hxV, hc⟩)
  · intro x hx hxout
    have hxV := ((GeometricCircuitRecovery.mem_sites hV T x).mp hx).1
    refine (GeometricCircuitRecovery.mem_sites hV Y x).mpr ⟨hxV, ?_⟩
    by_cases hh : ∃ i, H.position x ∈ (L.gate i).support
    · obtain ⟨i, hi⟩ := hh
      have hnp : H.position x ∉ (t i).p.support := fun hp =>
        hxout (gate i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
          ((GeometricCircuitRecovery.mem_sites hV _ x).mpr ⟨hxV, hp⟩)
      exact hin i (stronger_input_of_not_support (t i).stronger (hout i hx hi) hnp)
    · have hn : H.position x ∉ L.combined.support := by
        simpa only [Layer.combined, Set.mem_iUnion] using hh
      exact (ht.2.2 ⟨((GeometricCircuitRecovery.mem_sites hV T x).mp hx).2, hn⟩).1

/-- A geometric circuit whose gates all carry windowed thinnings compiles,
layer by layer, into a circuit of growth gates along the same run. -/
theorem exists_windowSequence {rH : ℝ}
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    {C : Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hthin : ∀ L ∈ C, ∀ i : Fin L.count, Nonempty (WindowThinning hV K rH (L.gate i))) :
    ∃ plan : K.GrowthSequence (H.regionSites V hV) (sites hV Y) (sites hV Z),
      plan.geometric = C.pullback H.position := by
  induction hC with
  | nil Y => exact ⟨.nil _, rfl⟩
  | @cons L C Y T Z hL hC ih =>
    obtain ⟨P, hP⟩ := exists_windowLayer hV hdiam w hw hL
      (fun i => Classical.choice (hthin L (by simp) i))
    obtain ⟨tail, htail⟩ := ih (fun L hL i => hthin L (by simp [hL]) i)
    refine ⟨.cons P tail, ?_⟩
    change P.layer :: tail.geometric = L.pullback H.position :: C.pullback H.position
    rw [hP, htail]

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.SectionTen.windowSupportCondition_of_ltqo,
      ``ExtendibilityPaper.SectionTen.windowSupportCondition_of_collar_ltqo,
      ``ExtendibilityPaper.SectionTen.windowGate,
      ``ExtendibilityPaper.SectionTen.exists_windowLayer,
      ``ExtendibilityPaper.SectionTen.exists_windowSequence] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
