import ExtendibilityPaper.SectionEight.ShellSchedule
import ExtendibilityPaper.Geometry.TameGrowthSelectedReconstruction

/-! Restricting an oriented-shell circuit to any union of whole boundary
components retains the entire reference ball of every surviving gate. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.TameGrowth Geometry.MicroRecipe Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r micro : ℝ}

/-- Both the gate and the source branch lie on selected components. -/
def SelectedShellGate (K : Set N) (f : ImmersedRegion d M N) (n : f.UnitNormal)
    (micro r : ℝ) (gate : Gate (N × ℝ)) : Prop :=
  ∃ cfg ∈ standardScheduledConfigurations d micro r,
    gate.image (f.sourceOffsetMap n) = cfg.toGate ∧
    ∃ (center : Ambient d) (B : ball center r → N × ℝ), IsOpenEmbedding B ∧
      (∀ z, f.sourceOffsetMap n (B z) = z.val) ∧ gate.support ⊆ range B ∧
      (∀ z, (B z).1 ∈ K ∧ (B z).2 ∈ Ioo (-r) (2*r))

theorem selected_shell_schedule [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound n R) (hr : 0 < r) (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) {K : Set N} (hK : IsClopen K) :
    ∃ C : Circuit (N × ℝ),
      C.Transforms ({z | z.2 ≤ 0} \ fixedCylinder Kᶜ) ({z | z.2 ≤ r} \ fixedCylinder Kᶜ) ∧
      ∀ L ∈ C, ∀ i, SelectedShellGate K f n micro r (L.gate i) := by
  obtain ⟨C,run,gates⟩ := positive_shell_schedule hc hr hscale hμ hmax
  let F := fixedCylinder Kᶜ
  have confinement (L) (hL : L ∈ C) (i) : (L.gate i).support ⊆ F ∨ Disjoint (L.gate i).support F := by
    obtain ⟨_,_,_,_,_,_,B,hB,_,hs,_,_⟩ := gates L hL i
    rcases ballBranch_clopen_dichotomy B hB.continuous hK.compl with h | h
    · exact Or.inl (hs.trans h)
    · exact Or.inr (h.mono_left hs)
  refine ⟨C.outside F,?_,?_⟩
  · simpa only [union_empty] using Circuit.outside_transforms F ∅ (empty_subset _) confinement run
  · intro L hL i
    obtain ⟨T,hT,rfl⟩ := C.outside_layer_provenance F hL
    obtain ⟨j,he,hd⟩ := T.outside_gate_provenance F i
    rw [he]
    obtain ⟨cfg,hcfg,hphy,hn,_,c,B,hB,hphys,hs,hdepth,_⟩ := gates T hT j
    refine ⟨cfg,hcfg,hphy,c,B,hB,hphys,hs,?_⟩
    rcases ballBranch_clopen_dichotomy B hB.continuous hK.compl with h | h
    · obtain ⟨p,hp⟩ := hn
      exact False.elim (disjoint_left.mp hd hp (h (hs hp)))
    · intro z
      have hn : (B z).1 ∉ Kᶜ := fun hz => disjoint_left.mp h (mem_range_self z) hz
      exact ⟨not_not.mp hn,hdepth z⟩

end ExtendibilityPaper.SectionEight
