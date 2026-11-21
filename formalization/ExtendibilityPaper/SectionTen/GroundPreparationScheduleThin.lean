import ExtendibilityPaper.SectionTen.GroundPreparationScheduleGate
import ExtendibilityPaper.Quantum.GeometricCircuitRecovery
import ExtendibilityPaper.Geometry.HalfLipschitzPairThickness

/-! Growth gates from thinned geometric gates.

A scheduled gate `q` only guarantees that its input `q.B ∪ q.E` lies in the
current region. A stronger configuration `p` with the same sheets and a
smaller thickness acts inside `q`, and its retained part `p.B` has all of
`q.input` as a window inside the current region. This gives the data of
Lemma 10.17 for every gate from `Transforms` alone:

* `B = p.B`, `B'C = p.C`, `X' =` current region minus `p.support`;
* `B̃ = q.input ⊆ X` and `B̂ = B̃ ∪ p.C`;
* a term meeting `p.C` stays in `p.support`, since `p.C` is farther than
  the interaction range from the complement of `p.support`.

Replacing each gate of a geometric circuit by its thinning keeps every
layer and every run of the original circuit. -/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (f : HalfLipschitzPair n R)

/-- A point within the thickness of a site of `C` stays in the support:
the open ball misses both sheets, so it stays in the enclosed component. -/
theorem configuration_gap {a : ℝ} (ha : 0 < a) {x y : Ambient (n+1)}
    (hx : x ∈ (f.configuration a).C) (hxy : dist x y < a) : y ∈ (f.configuration a).support := by
  change x ∈ f.interior \ (thickening a f.lowerSheet ∪ thickening a f.upperSheet) at hx
  have hball : ball x a ⊆ f.boundaryᶜ := by
    intro z hz hboundary
    have hz' : dist x z < a := by simpa only [mem_ball, dist_comm] using hz
    rcases hboundary with h | h
    · exact hx.2 (Or.inl (mem_thickening_iff.mpr ⟨z, h, hz'⟩))
    · exact hx.2 (Or.inr (mem_thickening_iff.mpr ⟨z, h, hz'⟩))
  have hyb : y ∈ ball x a := by rwa [mem_ball, dist_comm]
  have hcomp := (convex_ball x a).isPreconnected.subset_connectedComponentIn
    (mem_ball_self ha) hball hyb
  have hyI : y ∈ f.interior := by
    refine ⟨hball hyb, ?_⟩
    rw [← connectedComponentIn_eq hcomp]
    exact hx.1.2
  rw [configuration, Configuration.fromRegions_support]
  exact Or.inl (Or.inl hyI)

theorem configuration_input (a : ℝ) : (f.configuration a).input = thickening a f.lowerSheet :=
  Configuration.fromRegions_input _ _ _

/-- The `ℓ`-neighborhood of the thin input lies in the original input. -/
theorem thickening_thin_input_subset {a b ℓ : ℝ} (h : b + ℓ ≤ a) :
    thickening ℓ (f.configuration b).input ⊆ (f.configuration a).input := by
  rw [configuration_input, configuration_input]
  exact (thickening_thickening_subset ℓ b _).trans (thickening_mono (by linarith) _)

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

namespace ExtendibilityPaper.SectionTen
open FiniteSystem Geometry GeometricCircuitRecovery LocalHamiltonian
open Geometry.MicroRecipe (Configuration)

universe u v
variable {E : Type u} [MetricSpace E] [ProperSpace E] {H : AmbientSpinSystem.{u,v} E}
variable {V : Set E} (hV : Bornology.IsBounded V) {ι : Type*} [Fintype ι]
variable (K : LocalHamiltonian H.siteBasis ι)

theorem sites_mono {S T : Set E} (h : S ⊆ T) : sites (H:=H) hV S ⊆ sites (H:=H) hV T := by
  intro i hi
  rw [mem_sites] at hi ⊢
  exact ⟨hi.1, h hi.2⟩

omit [MetricSpace E] [ProperSpace E] in
/-- Inside the thin support the original output is the thin output. -/
theorem stronger_output_of_support {p q : Configuration E} (h : p.Stronger q) {x : E}
    (hq : x ∈ q.output) (hp : x ∈ p.support) : x ∈ p.output := by
  rw [Configuration.output_eq_support_sdiff_discardedSide] at hq ⊢
  exact ⟨hp, fun hd => hq.2 (h.discarded_subset hd)⟩

omit [MetricSpace E] [ProperSpace E] in
/-- Outside the thin support the original output was already available. -/
theorem stronger_input_of_not_support {p q : Configuration E} (h : p.Stronger q) {x : E}
    (hq : x ∈ q.output) (hp : x ∉ p.support) : x ∈ q.input := by
  rcases hq with hb | hc
  · exact Or.inl hb
  · exact (hp (p.C_subset_support (h.interior_subset hc))).elim

theorem kept_small {p q : Configuration E} (h : p.Stronger q) :
    sites (H:=H) hV p.B ⊆ sites (H:=H) hV q.input :=
  sites_mono hV fun _ hx => h.input_subset (Or.inl hx)

/-- Equation `eq:supps_assumption_v2` for the thinning `p` of the gate `q`:
`B = p.B`, `B̃ = q.input`, `B̂ = B̃ ∪ p.B ∪ p.C`, as physical site sets. -/
def ThinSupportCondition (p q : Configuration E) (h : p.Stronger q) : Prop :=
  K.SupportCondition (kept_small (H:=H) hV h)
    ((kept_small (H:=H) hV h).trans (Finset.subset_union_left :
      sites (H:=H) hV q.input ⊆
        sites (H:=H) hV q.input ∪ (sites (H:=H) hV p.B ∪ sites (H:=H) hV p.C)))

variable {K}

/-- LTQO of any region containing `p.B` in any window inside `q.input`
gives the support condition of the thinned gate. -/
theorem thinSupportCondition_of_ltqo {p q : Configuration E} (h : p.Stronger q)
    {A A' : Set E} (hB : p.B ⊆ A) (hA : A ⊆ A') (hq : A' ⊆ q.input)
    (hLT : K.LTQO (sites_mono (H:=H) hV hA)) : ThinSupportCondition hV K p q h :=
  K.supportCondition_of_ltqo (LTQO.mono K hLT (sites_mono hV hB) (sites_mono hV hq))
    Finset.subset_union_left

/-- The normalized ground projector of a subregion of a frustration-free host. -/
def hostReference (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    {S : Finset H.Site} (hS : S ⊆ H.regionSites V hV) : K.GroundReference S :=
  Classical.choice (K.groundReference_exists (restrictState (H:=H.siteBasis) hS w)
    (hw.restrict K hS))

/-- The growth gate of a thinned geometric gate. The three ground references
exist because the host has a ground state `w`. -/
def thinGate (p q : Configuration E) (h : p.Stronger q) {rH : ℝ}
    (hgap : ∀ x ∈ p.C, ∀ y, dist x y ≤ rH → y ∈ p.support)
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    (hsupp : ThinSupportCondition hV K p q h) : K.GrowthGate (H.regionSites V hV) where
  support := sites hV p.support
  kept := sites hV p.B
  fresh := sites hV p.C
  small := sites hV q.input
  disjoint := Finset.disjoint_left.mpr fun i hb hc =>
    Set.disjoint_left.mp p.disjoint_BC ((mem_sites hV _ i).mp hb).2 ((mem_sites hV _ i).mp hc).2
  kept_subset := sites_mono hV p.B_subset_support
  fresh_subset := sites_mono hV p.C_subset_support
  kept_small := kept_small hV h
  support_host := sites_subset hV _
  patchRef := hostReference hV w hw (Finset.union_subset (sites_subset hV _) (sites_subset hV _))
  smallRef := hostReference hV w hw (sites_subset hV _)
  largeRef := hostReference hV w hw (Finset.union_subset (sites_subset hV _)
    (Finset.union_subset (sites_subset hV _) (sites_subset hV _)))
  eqSupp := hsupp _ _
  cover := by
    intro i hi
    have hiW : K.support i ⊆ H.regionSites V hV := hi.trans (Finset.union_subset
      Finset.sdiff_subset (Finset.union_subset (sites_subset hV _) (sites_subset hV _)))
    by_cases hl : K.support i ⊆ (H.regionSites V hV \ sites hV p.support) ∪ sites hV p.B
    · exact Or.inl hl
    obtain ⟨x, hx, hxn⟩ := Finset.not_subset.mp hl
    have hxC : x ∈ sites (H:=H) hV p.C := by
      rcases Finset.mem_union.mp (hi hx) with h1 | h2
      · exact (hxn (Finset.mem_union_left _ h1)).elim
      · rcases Finset.mem_union.mp h2 with hb | hc
        · exact (hxn (Finset.mem_union_right _ hb)).elim
        · exact hc
    right
    intro y hy
    have hyS : H.position y ∈ p.support :=
      hgap _ ((mem_sites hV _ x).mp hxC).2 _ (hdiam i hiW x hx y hy)
    rcases Finset.mem_union.mp (hi hy) with h1 | h2
    · exact ((Finset.mem_sdiff.mp h1).2
        ((mem_sites hV _ y).mpr ⟨(H.mem_regionSites V hV y).mp (hiW hy), hyS⟩)).elim
    · exact h2

/-- One geometric layer, with each gate replaced by a thinning, as a
parallel layer of growth gates between the same physical regions. -/
theorem exists_growthLayer {rH : ℝ}
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    {L : Layer E} {Y T : Set E} (hL : L.Transforms Y T)
    (hthin : ∀ i : Fin L.count, ∃ (p q : Configuration E) (h : p.Stronger q),
      L.gate i = q.toGate ∧ (∀ x ∈ p.C, ∀ y, dist x y ≤ rH → y ∈ p.support) ∧
      ThinSupportCondition hV K p q h) :
    ∃ P : K.GrowthLayer (H.regionSites V hV) (sites hV Y) (sites hV T),
      P.layer = L.pullback H.position := by
  classical
  choose p q h hgate hgap hsupp using hthin
  have ht := (L.transforms_iff Y T).mp hL
  let gate : Fin L.count → K.GrowthGate (H.regionSites V hV) := fun i =>
    thinGate hV (p i) (q i) (h i) (hgap i) hdiam w hw (hsupp i)
  have hfoot (i : Fin L.count) : ((gate i).footprint : Set H.Site) ⊆
      H.position ⁻¹' (L.gate i).support := by
    intro x hx
    change H.position x ∈ (L.gate i).support
    rw [hgate i]
    change H.position x ∈ (q i).support
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hs | hs
    · have hs' : x ∈ sites (H:=H) hV (p i).support := hs
      exact (h i).support_subset ((mem_sites hV _ x).mp hs').2
    · have hs' : x ∈ sites (H:=H) hV (q i).input := hs
      exact (q i).input_subset_support ((mem_sites hV _ x).mp hs').2
  have hpair : (List.ofFn gate).Pairwise (fun g k => Disjoint g.footprint k.footprint) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    have hd := L.disjoint (ne_of_lt hij)
    exact Finset.disjoint_left.mpr fun x hi hj =>
      Set.disjoint_left.mp hd (hfoot i (Finset.mem_coe.mpr hi)) (hfoot j (Finset.mem_coe.mpr hj))
  have hout (i : Fin L.count) {x : H.Site} (hx : x ∈ sites (H:=H) hV T)
      (hs : H.position x ∈ (L.gate i).support) : H.position x ∈ (q i).output := by
    have ho := ht.2.1 i ⟨((mem_sites hV T x).mp hx).2, hs⟩
    rwa [hgate i] at ho
  have hin (i : Fin L.count) : (q i).input ⊆ Y := by
    have hi := ht.1 i
    rw [hgate i] at hi
    exact hi
  refine ⟨{
    layer := L.pullback H.position
    gate := gate
    footprint_subset := hfoot
    available := fun i => sites_mono hV (hin i)
    source_subset := sites_subset hV Y
    target_available := ?_ }, rfl⟩
  apply GrowthGate.target_subset_runMax _ hpair
  · intro g hg x hx hxg
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    have hxs : x ∈ sites (H:=H) hV (p i).support := hxg
    have hps := ((mem_sites hV _ x).mp hxs).2
    have hqs : H.position x ∈ (L.gate i).support := by
      rw [hgate i]
      exact (h i).support_subset hps
    have hxV := ((mem_sites hV _ x).mp hxs).1
    rcases stronger_output_of_support (h i) (hout i hx hqs) hps with hb | hc
    · exact Finset.mem_union_left _ ((mem_sites hV _ x).mpr ⟨hxV, hb⟩)
    · exact Finset.mem_union_right _ ((mem_sites hV _ x).mpr ⟨hxV, hc⟩)
  · intro x hx hxout
    have hxV := ((mem_sites hV T x).mp hx).1
    refine (mem_sites hV Y x).mpr ⟨hxV, ?_⟩
    by_cases hh : ∃ i, H.position x ∈ (L.gate i).support
    · obtain ⟨i, hi⟩ := hh
      have hnp : H.position x ∉ (p i).support := fun hp =>
        hxout (gate i) (List.mem_ofFn.mpr ⟨i, rfl⟩) ((mem_sites hV _ x).mpr ⟨hxV, hp⟩)
      exact hin i (stronger_input_of_not_support (h i) (hout i hx hi) hnp)
    · have hn : H.position x ∉ L.combined.support := by
        simpa only [Layer.combined, Set.mem_iUnion] using hh
      exact (ht.2.2 ⟨((mem_sites hV T x).mp hx).2, hn⟩).1

/-- A geometric circuit whose gates all admit thinnings compiles, layer by
layer, into a circuit of growth gates between the physical regions of the
same run. The compiled channel sends ground states to ground states. -/
theorem exists_growthSequence {rH : ℝ}
    (hdiam : ∀ i, K.support i ⊆ H.regionSites V hV → ∀ x ∈ K.support i, ∀ y ∈ K.support i,
      dist (H.position x) (H.position y) ≤ rH)
    (w : QState (Basis H.siteBasis (H.regionSites V hV))) (hw : K.ZeroEnergy w)
    {C : Circuit E} {Y Z : Set E} (hC : C.Transforms Y Z)
    (hthin : ∀ L ∈ C, ∀ i : Fin L.count, ∃ (p q : Configuration E) (h : p.Stronger q),
      L.gate i = q.toGate ∧ (∀ x ∈ p.C, ∀ y, dist x y ≤ rH → y ∈ p.support) ∧
      ThinSupportCondition hV K p q h) :
    ∃ plan : K.GrowthSequence (H.regionSites V hV) (sites hV Y) (sites hV Z),
      plan.geometric = C.pullback H.position := by
  induction hC with
  | nil Y => exact ⟨.nil _, rfl⟩
  | @cons L C Y T Z hL hC ih =>
    obtain ⟨P, hP⟩ := exists_growthLayer hV hdiam w hw hL (fun i => hthin L (by simp) i)
    obtain ⟨tail, htail⟩ := ih (fun L hL i => hthin L (by simp [hL]) i)
    refine ⟨.cons P tail, ?_⟩
    change P.layer :: tail.geometric = L.pullback H.position :: C.pullback H.position
    rw [hP, htail]

end ExtendibilityPaper.SectionTen

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_gap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.thickening_thin_input_subset,
      ``ExtendibilityPaper.SectionTen.thinSupportCondition_of_ltqo,
      ``ExtendibilityPaper.SectionTen.thinGate,
      ``ExtendibilityPaper.SectionTen.exists_growthLayer,
      ``ExtendibilityPaper.SectionTen.exists_growthSequence] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
