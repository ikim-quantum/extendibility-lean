import ExtendibilityPaper.SectionSeven.CommutingLayer

/-! Geometric circuit invariance for locally finite commuting layers, with
overlapping gate supports and the original depth and scale constants. -/
noncomputable section
namespace ExtendibilityPaper.SectionSeven.CommutingCircuit
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.CircuitInvariance CircuitGlobal
open _root_.ExtendibilityPaper.Geometry Geometry.MicroRecipe ManuscriptLargeScale
universe u
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- Metric support diameter and light-cone locality are equivalent, even
when several distinct spins occupy the same physical point. -/
theorem local_iff_diameter {E : Type*} [MetricSpace E] [ProperSpace E]
    (A : AmbientSpinSystem E) (g : GlobalGate A.siteBasis) {s : ℝ} (hs : 0 ≤ s) :
    g.Local (siteCone A s hs) ↔
      ∀ i∈g.supp, ∀ j∈g.supp, dist (A.position i) (A.position j) ≤ s := by
  constructor
  · intro h i hi j hj
    have hit : (g.supp ∩ {j}).Nonempty := ⟨j, Finset.mem_inter.mpr ⟨hj,Finset.mem_singleton_self _⟩⟩
    obtain ⟨k,hk,hik⟩ := (mem_siteCone_nb hs).mp (h {j} hit hi)
    simpa only [Finset.mem_singleton.mp hk] using hik
  · intro h X hit i hi
    obtain ⟨j,hj⟩ := hit
    have hmem := Finset.mem_inter.mp hj
    exact (mem_siteCone_nb hs).mpr ⟨j,hmem.2,h i hi j hmem.1⟩

def windows (c : List (SpatialLayer H)) : WindowCircuit H :=
  ⟨c.length, fun V => c.map (fun L => L.restrict V), fun _ => List.length_map _⟩

def evolve (c : List (SpatialLayer H)) (V : Finset Ω) (σ : QState (Basis H V)) :
    QState (Basis H V) := Layer.applyCircuit ((windows c).layers V) σ

theorem windows_local {lc : LightCone Ω} {c : List (SpatialLayer H)}
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) : (windows c).Local lc := by
  intro V L hL
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hL
  exact l.restrict_local (hc l hl) V

theorem evolve_marginal {lc : LightCone Ω} (c : List (SpatialLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) {T U V : Finset Ω} (hTU : T ⊆ U) (hUV : U ⊆ V)
    (hit : lc.iter c.length T ⊆ U) (σ : QState (Basis H V)) :
    restrictState (hTU.trans hUV) (evolve c V σ) =
      restrictState hTU (evolve c U (restrictState hUV σ)) := by
  induction c using List.reverseRecOn generalizing T with
  | nil =>
    simp only [evolve, windows, List.map_nil, Layer.applyCircuit_nil, restrictState_trans]
  | append_singleton c L ih =>
    have hev : ∀ (W : Finset Ω) (ρ : QState (Basis H W)),
        evolve (c ++ [L]) W ρ = (L.restrict W).apply (evolve c W ρ) := by
      intro W ρ
      simp [evolve, windows, Layer.applyCircuit, Layer.apply, List.foldl_append]
    have hcc : ∀ L' ∈ c, ∀ g ∈ L'.gates, g.Local lc :=
      fun L' hL' => hc L' (List.mem_append_left _ hL')
    have hLL : ∀ g ∈ L.gates, g.Local lc :=
      hc L (List.mem_append_right _ (List.mem_singleton_self _))
    have hit' : lc.iter c.length (lc.nb T) ⊆ U := by
      rw [← LightCone.iter_succ]
      simpa using hit
    have hTQ : T ⊆ lc.nb T := lc.subset_nb T
    have hQU : lc.nb T ⊆ U := (lc.subset_iter c.length (lc.nb T)).trans hit'
    rw [hev, hev, L.layer_marginal hLL hTQ (hQU.trans hUV) (Finset.Subset.refl _) _,
      ih hcc hQU hit']
    rw [L.layer_marginal hLL hTQ hQU (Finset.Subset.refl _) _]

/-- The image of a global state under a finite-depth circuit, defined marginal by marginal:
the `X`-marginal is that of the circuit applied on `X^{+ℓ}`. -/
def circuitImage (lc : LightCone Ω) (c : List (SpatialLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) (g : GlobalState H) : GlobalState H where
  state X := restrictState (lc.subset_iter c.length X)
    (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
  consistent := by
    intro Y X h
    show restrictState h (restrictState (lc.subset_iter c.length Y)
      (evolve c (lc.iter c.length Y) (g.state (lc.iter c.length Y)))) =
      restrictState (lc.subset_iter c.length X)
        (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
    rw [restrictState_trans]
    rw [evolve_marginal c hc (T := X) (lc.subset_iter c.length X)
      (lc.iter_mono c.length h) (Finset.Subset.refl _)]
    rw [g.consistent]

theorem circuitImage_isCircuitImage (lc : LightCone Ω) (c : List (SpatialLayer H))
    (hc : ∀ L ∈ c, ∀ g ∈ L.gates, g.Local lc) (g : GlobalState H) :
    (windows c).IsImage lc g (circuitImage lc c hc g) := by
  intro V X hXV hit
  change lc.iter c.length X ⊆ V at hit
  show restrictState hXV (evolve c V (g.state V)) = restrictState (lc.subset_iter c.length X)
    (evolve c (lc.iter c.length X) (g.state (lc.iter c.length X)))
  rw [evolve_marginal c hc (T := X) (lc.subset_iter c.length X) hit (Finset.Subset.refl _)]
  exact congrArg (fun ρ => restrictState (lc.subset_iter c.length X) (evolve c _ ρ))
    (g.consistent hit)

/-- The image under a circuit is unique. -/
theorem image_unique {lc : LightCone Ω} {c : List (SpatialLayer H)}
    {g g₁ g₂ : GlobalState H} (h₁ : (windows c).IsImage lc g g₁) (h₂ : (windows c).IsImage lc g g₂) :
    g₁ = g₂ := by
  apply GlobalState.ext
  intro X
  rw [← h₁ (lc.iter c.length X) X (lc.subset_iter c.length X) (Finset.Subset.refl _),
    ← h₂ (lc.iter c.length X) X (lc.subset_iter c.length X) (Finset.Subset.refl _)]


/-- Circuit invariance at the manuscript scale for the constructed global
output of any spatial circuit, with commuting gates in each layer. -/
theorem invariance (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (D : SphereDegree (Ambient (n + 1))) (H : AmbientSpinSystem.{0,u} (Ambient (n + 1)))
      (g : GlobalState H.siteBasis) (r₀ r₁ : ℝ), 0 < r₀ → 0 < r₁ →
      r₀ ≤ (MainScales.constants (n + 1)).microscopic * r₁ →
      ManuscriptMicroExtendible D H g r₀ r₁ →
    ∀ (s rU : ℝ) (hs : 0 ≤ s) (c : List (SpatialLayer H.siteBasis))
      (hc : ∀ L ∈ c, ∀ γ ∈ L.gates, γ.Local (siteCone H s hs)),
      s ≤ rU → c.length * s ≤ rU →
    ∀ r₀' r₁' : ℝ, 0 < r₁' → r₀' / r₁' = r₀ / r₁ →
      (2*C / (r₀/r₁))*r₀ ≤ r₀' → 6*rU ≤ r₀' →
      ManuscriptMicroExtendible D H (circuitImage (siteCone H s hs) c hc g) r₀' r₁' := by
  obtain ⟨C, hC, hmain⟩ := WindowCircuit.invariance_at_scales.{u} n
  refine ⟨C,hC,?_⟩
  intro D H g r₀ r₁ hr₀ hr₁ hm hg s rU hs c hc hsr hρ
  exact hmain D H g r₀ r₁ hr₀ hr₁ hm hg s rU hs (windows c) (windows_local hc) hsr hρ _
    (circuitImage_isCircuitImage _ c hc g)

theorem invariant_class {n : ℕ} (D : SphereDegree (Ambient (n + 1)))
    (H : AmbientSpinSystem.{0,u} (Ambient (n + 1))) (g : GlobalState H.siteBasis)
    (s rU : ℝ) (hs : 0 ≤ s) (c : List (SpatialLayer H.siteBasis))
    (hc : ∀ L ∈ c, ∀ γ ∈ L.gates, γ.Local (siteCone H s hs))
    (hsr : s ≤ rU) (hρ : c.length*s ≤ rU) (hg : ExtendibleOnSomeScale D H g) :
    ExtendibleOnSomeScale D H (circuitImage (siteCone H s hs) c hc g) :=
  WindowCircuit.invariant_class D H g s rU hs (windows c) (windows_local hc) hsr hρ _
    (circuitImage_isCircuitImage _ c hc g) hg

end ExtendibilityPaper.SectionSeven.CommutingCircuit
