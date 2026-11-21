import ExtendibilityPaper.Geometry.OneDimensionalIntervals

/-! One-sided interval growth with complete microscopic supports contained
in the target reference. The endpoint neighborhoods are disjoint at every
growth step, so no overlap is repeatedly discarded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

def singleLayer (g : Gate (Ambient 1)) : Layer (Ambient 1) where
  count := 1
  gate _ := g
  disjoint _i _j hij := (hij (Subsingleton.elim _ _)).elim

theorem singleLayer_combined (g : Gate (Ambient 1)) : (singleLayer g).combined = g := by
  cases g
  simp only [singleLayer, Layer.combined, iUnion_const]

def emptyLayer : Layer (Ambient 1) where
  count := 0
  gate := Fin.elim0
  disjoint := by intro i; exact Fin.elim0 i

theorem emptyLayer_transforms {Y Z : Set (Ambient 1)} (h : Z ⊆ Y) :
    emptyLayer.Transforms Y Z := by
  change emptyLayer.combined.Transforms Y Z
  simp only [Gate.Transforms, emptyLayer, Layer.combined, iUnion_of_empty,
    empty_subset, inter_empty, sdiff_empty, true_and]
  exact h

/-- Advance the right endpoint by at most one microscopic thickness. The
local input is the open interval ending at the old frontier; its output
includes the new frontier. The whole original BCDE patch stays in the host. -/
theorem exists_advance (c n : Ambient 1) (hn : ‖n‖ = 1)
    {micro r A b z W : ℝ} (hmicro : 0 < micro) (hsmall : 4*micro ≤ r)
    (hleft : A ≤ b-2*micro) (hstart : b ≤ z) (hstep : z ≤ b+micro)
    (hright : z+2*micro ≤ W) :
    ∃ cfg ∈ standardScheduledConfigurations 1 micro r,
      cfg.toGate.Transforms (line c n hn '' Ioo A b) (line c n hn '' Ioc A z) ∧
        cfg.support ⊆ line c n hn '' Ioo A W := by
  have hlu : b-micro < z+micro := by linarith
  have hgap : (z+micro)-(b-micro)+micro ≤ r := by linarith
  let p := recipe c n hn (b-micro) (z+micro) micro r hlu hmicro hgap
  refine ⟨p.configuration,recipe_mem c n hn _ _ _ _ hlu hmicro hgap,?_,?_⟩
  · rw [Gate.transforms_iff]
    constructor
    · change p.configuration.input ⊆ _
      rw [recipe_input]
      apply image_mono
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    · change line c n hn '' Ioc A z ⊆
        (line c n hn '' Ioo A b \ p.configuration.support) ∪ p.configuration.output
      rw [recipe_support,recipe_output,← image_sdiff (line c n hn).injective,← image_union]
      apply image_mono
      intro x hx
      by_cases hxl : b-micro-micro < x
      · exact Or.inr ⟨hxl,by linarith [hx.2]⟩
      · refine Or.inl ⟨⟨hx.1,by linarith⟩,?_⟩
        intro h
        exact hxl h.1
  · rw [recipe_support]
    apply image_mono
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

/-- A finite interval run, with every gate a literal original-scale recipe
and every complete local reference contained in the displayed host. -/
theorem exists_interval_circuit (c n : Ambient 1) (hn : ‖n‖ = 1)
    {micro r A b z W : ℝ} (hmicro : 0 < micro) (hsmall : 4*micro ≤ r)
    (hleft : A ≤ b-2*micro) (hright : z+2*micro ≤ W) :
    ∃ C : Circuit (Ambient 1),
      C.Transforms (line c n hn '' Ioo A b) (line c n hn '' Ioc A z) ∧
      ∀ L ∈ C, ∀ i, ∃ cfg ∈ standardScheduledConfigurations 1 micro r,
        L.gate i = cfg.toGate ∧ cfg.support ⊆ line c n hn '' Ioo A W := by
  have hshort : ∀ b : ℝ, A ≤ b-2*micro → z ≤ b+micro →
      ∃ C : Circuit (Ambient 1),
        C.Transforms (line c n hn '' Ioo A b) (line c n hn '' Ioc A z) ∧
        ∀ L ∈ C, ∀ i, ∃ cfg ∈ standardScheduledConfigurations 1 micro r,
          L.gate i = cfg.toGate ∧ cfg.support ⊆ line c n hn '' Ioo A W := by
      intro b hleft hstep
      by_cases hzb : z < b
      · refine ⟨[emptyLayer],.cons (emptyLayer_transforms (image_mono ?_)) (.nil _),?_⟩
        · intro x hx
          exact ⟨hx.1,hx.2.trans_lt hzb⟩
        · intro L hL i
          have : L = emptyLayer := by simpa only [List.mem_singleton] using hL
          subst L
          exact Fin.elim0 i
      · have hstart : b ≤ z := le_of_not_gt hzb
        obtain ⟨cfg,hcfg,htrans,hs⟩ := exists_advance c n hn hmicro hsmall hleft hstart hstep hright
        refine ⟨[singleLayer cfg.toGate],.cons ?_ (.nil _),?_⟩
        · change (singleLayer cfg.toGate).combined.Transforms _ _
          rw [singleLayer_combined]
          exact htrans
        · intro L hL i
          have : L = singleLayer cfg.toGate := by simpa only [List.mem_singleton] using hL
          subst L
          exact ⟨cfg,hcfg,rfl,hs⟩
  have hbounded : ∀ k : ℕ, ∀ b : ℝ, A ≤ b-2*micro → z-b ≤ k*micro →
      ∃ C : Circuit (Ambient 1),
        C.Transforms (line c n hn '' Ioo A b) (line c n hn '' Ioc A z) ∧
        ∀ L ∈ C, ∀ i, ∃ cfg ∈ standardScheduledConfigurations 1 micro r,
          L.gate i = cfg.toGate ∧ cfg.support ⊆ line c n hn '' Ioo A W := by
    intro k
    induction k with
    | zero =>
      intro b hleft hz
      exact hshort b hleft (by simp only [Nat.cast_zero,zero_mul] at hz; linarith)
    | succ k ih =>
      intro b hleft hz
      by_cases hstop : z ≤ b+micro
      · exact hshort b hleft hstop
      · have hbz : b+micro < z := lt_of_not_ge hstop
        obtain ⟨cfg,hcfg,htrans,hs⟩ := exists_advance c n hn hmicro hsmall hleft
          (by linarith : b ≤ b+micro) (le_refl _) (by linarith : b+micro+2*micro ≤ W)
        obtain ⟨C,hC,hprov⟩ := ih (b+micro) (by linarith)
          (by push_cast at hz; nlinarith)
        refine ⟨singleLayer cfg.toGate :: C,.cons ?_ hC,?_⟩
        · change (singleLayer cfg.toGate).combined.Transforms _ _
          rw [singleLayer_combined]
          exact htrans.mono subset_rfl (image_mono Ioo_subset_Ioc_self)
        · intro L hL i
          rcases List.mem_cons.mp hL with hL | hL
          · subst L
            exact ⟨cfg,hcfg,rfl,hs⟩
          · exact hprov L hL i
  obtain ⟨k,hk⟩ := exists_nat_gt ((z-b)/micro)
  exact hbounded k b hleft ((div_lt_iff₀ hmicro).mp hk).le

end ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe
open OneDimensional

/-- Every larger point recipe is generated by actual original-scale gates.
All complete gate supports lie in this target's original BCDE support. -/
theorem exists_microscopic_circuit {micro r a R : ℝ}
    (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)
    (hmicro : 0 < micro) (hsmall : 4*micro ≤ r) (hthickness : micro ≤ a) :
    ∃ C : Circuit (Ambient 1), C.Transforms p.configuration.input p.configuration.output ∧
      ∀ L ∈ C, ∀ i, ∃ cfg ∈ standardScheduledConfigurations 1 micro r,
        L.gate i = cfg.toGate ∧ cfg.support ⊆ p.configuration.support := by
  obtain ⟨C,hC,hprov⟩ := exists_interval_circuit p.lowerEndpoint p.direction p.direction_norm
    (A := -a) (b := a) (z := p.endpointGap-a) (W := p.endpointGap+a)
    hmicro hsmall (by linarith) (by linarith)
  refine ⟨C,?_,?_⟩
  · rw [p.configuration_input_interval,p.configuration_output_interval]
    exact hC
  · intro L hL i
    obtain ⟨cfg,hcfg,he,hs⟩ := hprov L hL i
    refine ⟨cfg,hcfg,he,?_⟩
    rw [p.configuration_support_interval]
    exact hs

end ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional.line_isometry,
      ``ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional.recipe_mem,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_input_interval,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_output_interval,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.configuration_support_interval,
      ``ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional.exists_advance,
      ``ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional.exists_interval_circuit,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe.exists_microscopic_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
