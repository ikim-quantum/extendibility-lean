import ExtendibilityPaper.Quantum.TameMacroRecovery

/-!
# Tame macro circuits retaining their original source geometry

The geometric construction is retained before its placement in the working
completion and before finite occurrence factors are extracted. Its support
strip, protected core, metric support bound, and parallel depth remain
available beside the exact source and finite-circuit transfer identities.
-/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.TameMacroCircuit

open Geometry Geometry.TameParameterSpace Geometry.WorkingCollar
open Geometry.TameGrowth Geometry.MicroRecipe TameStateFamily ImmersedConstraints

universe u v w

private theorem gate_ext {X : Type*} {g h : Geometry.Gate X}
    (hs : g.support = h.support) (hi : g.input = h.input)
    (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

variable {d : ℕ} [NeZero d]
variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type w} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
variable [CompactSpace M] [T2Space M]
variable {b : SmoothBoundary d M N} {R : ℝ}
variable {H : AmbientSpinSystem.{0,u} (Ambient d)} {U : Set (Ambient d)}

/-- The exact width-eight transfer into the common fixed-boundary source. -/
def transfer (p : Point b R) (r : ℝ) (hw : 0 ≤ 8*r) (hwR : 8*r < R)
    (C₀ : Geometry.Circuit (N × ℝ)) : Geometry.Circuit (Completion b (8*r)) :=
  p.boundary_eq ▸ transferCircuit p.collar (8*r) (8*r) hw hwR C₀

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] in
@[simp] theorem transfer_length (p : Point b R) (r : ℝ) (hw : 0 ≤ 8*r) (hwR : 8*r < R)
    (C₀ : Geometry.Circuit (N × ℝ)) : (transfer p r hw hwR C₀).length = C₀.length := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_length hu.some (8*r) (8*r) hw hwR C₀

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem transfer_counts (p : Point b R) (r : ℝ) (hw : 0 ≤ 8*r) (hwR : 8*r < R)
    (C₀ : Geometry.Circuit (N × ℝ)) :
    (transfer p r hw hwR C₀).map Geometry.Layer.count = C₀.map Geometry.Layer.count := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_counts hu.some (8*r) (8*r) hw hwR C₀

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N]
  [CompactSpace M] [T2Space M] in
theorem transfer_transforms (p : Point b R) (r : ℝ) (hw : 0 ≤ 8*r) (hwR : 8*r < R)
    {C₀ : Geometry.Circuit (N × ℝ)}
    (hC : C₀.Transforms {z | z.2 ≤ -2*r} {z | z.2 ≤ 3*r}) :
    (transfer p r hw hwR C₀).Transforms
      (TameMacroRecovery.cut p (8*r) (-2*r)) (TameMacroRecovery.cut p (8*r) (3*r)) := by
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  exact transferCircuit_transforms hu.some (8*r) (8*r) hw hwR hC

/-- The original source circuit and all geometric estimates, together with
admitted provenance for exactly its completed-source transfer. -/
structure GeometricData (p : Point b R) (r micro : ℝ) (hr : 0 < r) (hscale : 256*r ≤ R) where
  raw : Geometry.Circuit (N × ℝ)
  length : raw.length = 61440*(packingBound d 32)^2
  transforms : raw.Transforms {z | z.2 ≤ -2*r} {z | z.2 ≤ 3*r}
  standard : ∀ L ∈ raw, ∀ j, p.f.StandardBallRealization p.normal micro r (L.gate j)
  support_band : ∀ L ∈ raw, ∀ j, (L.gate j).support ⊆
    univ ×ˢ Icc (-2*r-r/2) (3*r+r/2)
  protected_core : ∀ L ∈ raw, ∀ j,
    Disjoint {z : N × ℝ | z.2 ≤ -3*r} (L.gate j).support
  supportBound : letI : CompactSpace N := b.compactSpace
    letI : T2Space N := b.embedding.t2Space
    letI : MetricSpace N := p.f.boundaryMetric R p.positive
    ∀ L ∈ raw, L.SupportBound (16*macroNetScale r)
  admitted : HasAdmittedRecipeProvenance
    (workingSource H p (8*r) (by linarith) (by linarith)) (U:=U) (R:=R)
    univ r (standardScheduledConfigurations d micro r)
    (transfer p r (by linarith) (by linarith) raw)

/-- Tameness constructs the retained raw circuit; full data buffering admits
every actual reference-ball branch after its exact width-eight placement. -/
theorem exists_geometricData (p : Point b R) {r micro : ℝ}
    (hr : 0 < r) (hscale : 256*r ≤ R) (hmicro : 0 < micro)
    (hmicroMax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2))
    (hbuffer : p.HasDataBuffer U (8*r)) :
    Nonempty (GeometricData (H:=H) (U:=U) p r micro hr hscale) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  rcases p with ⟨f,h,n,hR,hc,hu⟩
  cases h
  obtain ⟨C₀,hlen,hrun,hgate,hband,hcore,hbound⟩ :=
    hc.exists_standard_macro_circuit hr hscale hmicro hmicroMax
  refine ⟨{
    raw := C₀
    length := hlen
    transforms := hrun
    standard := hgate
    support_band := hband
    protected_core := hcore
    supportBound := hbound
    admitted := ?_ }⟩
  intro L hL j
  obtain ⟨L₀,hL₀,rfl⟩ := transferCircuit_gate_provenance hu.some (8*r) (8*r)
    (by linarith) (by linarith) C₀ hL
  have hg := transferGate_standardBallRealization hu.some (8*r) (8*r) hr
    le_rfl le_rfl (by linarith) (hgate L₀ hL₀ j)
  obtain ⟨cfg,hcfg,c,_,hsupp,branch,hopen,hright,hs,hi,ho⟩ := hg.exists_exact_branch
  let p : Point f.boundary R := ⟨f,rfl,n,hR,hc,hu⟩
  let s := workingSource H p (8*r) (by linarith) (by linarith)
  let branch' : BallSection s c r := ⟨branch,hopen,hright⟩
  let q : AdmittedRecipe s (U:=U) (R:=R) univ r
      (standardScheduledConfigurations d micro r) := {
    query := ⟨c,branch',subset_univ _,branch_data_admitted (8*r) (by linarith)
      (by linarith) hr p hbuffer branch'⟩
    configuration := cfg
    allowed := hcfg
    enclosed := hsupp }
  refine ⟨q,gate_ext hs.symm hi.symm ho.symm⟩

namespace GeometricData

variable {p : Point b R} {r micro : ℝ} {hr : 0 < r} {hscale : 256*r ≤ R}
variable (g : GeometricData (H:=H) (U:=U) p r micro hr hscale)

/-- The full original gate lies inside the working band, so transfer clips
none of its physical support, input, or output. -/
theorem support_in_working_band : ∀ L ∈ g.raw, ∀ j,
    (L.gate j).support ⊆ sourceBand (8*r) (8*r) := by
  intro L hL j z hz
  have h := (g.support_band L hL j hz).2
  change - (8*r) ≤ z.2 ∧ z.2 ≤ 8*r
  constructor <;> linarith [h.1,h.2]

theorem gate_unclipped : ∀ L ∈ g.raw, ∀ j,
    ((L.gate j).pullback (bandProjection (8*r) (8*r))).image
      (bandProjection (8*r) (8*r)) = L.gate j := by
  intro L hL j
  exact gate_restriction_unclipped (8*r) (8*r) (L.gate j) (g.support_in_working_band L hL j)

/-- Canonical compilation of the exact transferred source circuit. -/
def compile (data : BallDataOn H U R) :
    (admittedRecipeFamily (workingSource H p (8*r) (by linarith) (by linarith))
      data univ r (standardScheduledConfigurations d micro r)).SourceLayerCircuit
      (TameMacroRecovery.cut p (8*r) (-2*r)) (TameMacroRecovery.cut p (8*r) (3*r)) :=
  compileAdmittedCircuit _ data (transfer_transforms p r (by linarith) (by linarith) g.transforms)
    g.admitted (subset_univ _) (subset_univ _)

@[simp] theorem compile_geometric (data : BallDataOn H U R) :
    (g.compile data).geometric = transfer p r (by linarith) (by linarith) g.raw :=
  compileAdmittedCircuit_geometric _ _ _ _ _ _

theorem compile_length (data : BallDataOn H U R) :
    (g.compile data).geometric.length = 61440*(packingBound d 32)^2 := by
  rw [g.compile_geometric,transfer_length,g.length]

theorem compile_counts (data : BallDataOn H U R) :
    (g.compile data).geometric.map Geometry.Layer.count = g.raw.map Geometry.Layer.count := by
  rw [g.compile_geometric,transfer_counts]

/-- Extraction of finite occurrence factors also retains the exact source
transfer, so later finite cone arguments can use the original raw bounds. -/
theorem compile_finite_geometric (data : BallDataOn H U R) (hrR : r ≤ R) :
    ((g.compile data).toFiniteCircuit hrR).geometric =
      (workingSource H p (8*r) (by linarith) (by linarith)).occurrenceCircuit
        (transfer p r (by linarith) (by linarith) g.raw) := by
  rw [(g.compile data).toFiniteCircuit_geometric,g.compile_geometric]

end GeometricData

end ExtendibilityPaper.TameMacroCircuit

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.TameMacroCircuit.transfer_transforms,
      ``ExtendibilityPaper.TameMacroCircuit.exists_geometricData,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.support_in_working_band,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.gate_unclipped,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_geometric,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_length,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_counts,
      ``ExtendibilityPaper.TameMacroCircuit.GeometricData.compile_finite_geometric] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
