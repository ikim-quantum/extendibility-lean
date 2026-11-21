import ExtendibilityPaper.SectionEight.ShellComponents
import ExtendibilityPaper.Geometry.TameGrowthPhysicalCircuit
import ExtendibilityPaper.Quantum.ImmersedAdmittedCircuit

/-! Place the three oriented shells in their physical spin source. Only injectivity
on the shell and openness on its interior are needed. A shared channel preserves
arbitrary external correlations for every reference-consistent shell witness. -/
noncomputable section
namespace ExtendibilityPaper.SectionEight
open Geometry Geometry.ImmersedRegion Geometry.TameGrowth Geometry.MicroRecipe
  ImmersedConstraints Set Metric Topology
open scoped Manifold ContDiff
variable {d : ℕ} [NeZero d]
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  {f : ImmersedRegion d M N} {n : f.UnitNormal} {R r micro : ℝ}
variable {P : Type*} [TopologicalSpace P] [CompactSpace P] {H : AmbientSpinSystem (Ambient d)}
  (s : Source H P) {K : Set N}

private theorem gates_equal {X : Type*} {g h : Gate X} (hs : g.support = h.support)
    (hi : g.input = h.input) (ho : g.output = h.output) : g = h := by
  cases g
  cases h
  cases hs
  cases hi
  cases ho
  rfl

private theorem branch_piece {c : Ambient d} (b : BallSection s c r) (φ : N × ℝ → P)
    (J : Set (N × ℝ)) (hp : ∀ z ∈ J, φ z ∈ b.patch)
    (phys : ∀ z ∈ J, s.map (φ z) = f.sourceOffsetMap n z) :
    b.patch ∩ s.map ⁻¹' (f.sourceOffsetMap n '' J) = φ '' J := by
  ext y
  constructor
  · rintro ⟨hy,z,hz,he⟩
    exact ⟨z,hz,b.map_injective_on_patch (hp z hz) hy ((phys z hz).trans he)⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨hp z hz,z,hz,(phys z hz).symm⟩

def shellCut (V : Set (N × ℝ)) (φ : N × ℝ → P) (t : ℝ) : Set P :=
  φ '' (V ∩ {z | z.2 ≤ t})

theorem placed_shell_circuit [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N]
    (hc : f.CurvatureBound n R) (hr : 0 < r) (hscale : 256*r ≤ R) (hμ : 0 < micro)
    (hmax : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) (hK : IsClopen K)
    (V : Set (N × ℝ)) (inside : K ×ˢ Ioo (-r) (2*r) ⊆ V) (marked : V ⊆ fixedCylinder K)
    (φ : N × ℝ → P) (hinj : InjOn φ V)
    (hop : IsOpenEmbedding (fun z : ↥(K ×ˢ Ioo (-r) (2*r)) => φ z.val))
    (phys : ∀ z ∈ V, s.map (φ z) = f.sourceOffsetMap n z)
    (U : Set (Ambient d)) (dataRadius : ℝ) (buffer : ∀ z ∈ V, ball (f.sourceOffsetMap n z) dataRadius ⊆ U) :
    ∃ C : Circuit P, C.Transforms (shellCut V φ 0) (shellCut V φ r) ∧
      HasAdmittedRecipeProvenance s (U := U) (R := dataRadius) (φ '' V) r
        (standardScheduledConfigurations d micro r) C := by
  obtain ⟨C,run,gates⟩ := selected_shell_schedule hc hr hscale hμ hmax hK
  have memV (L) (hL : L ∈ C) (i) : (L.gate i).support ⊆ V := by
    obtain ⟨_,_,_,_,B,_,_,hs,hv⟩ := gates L hL i
    intro z hz
    obtain ⟨w,rfl⟩ := hs hz
    exact inside (hv w)
  have cuts (t : ℝ) : V ∩ ({z | z.2 ≤ t} \ fixedCylinder Kᶜ) = V ∩ {z | z.2 ≤ t} := by
    ext z
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hn => hn (marked h.1)⟩⟩
  refine ⟨C.imageOn V φ hinj,?_,?_⟩
  · simpa only [shellCut,cuts] using run.imageOn V φ hinj
  · intro L hL i
    obtain ⟨T,hT,j,eq⟩ := C.imageOn_gate_provenance V φ hinj memV hL i
    obtain ⟨cfg,hcfg,hphy,c,B,hB,hInv,hs,hv⟩ := gates T hT j
    let B' : ball c r → ↥(K ×ˢ Ioo (-r) (2*r)) := fun w => ⟨B w,hv w⟩
    have hB' : IsOpenEmbedding B' := by
      exact IsOpenEmbedding.of_comp B' (hK.isOpen.prod isOpen_Ioo).isOpenEmbedding_subtypeVal hB
    let q : BallSection s c r := {
      «section» := φ ∘ B
      isOpenEmbedding_section := hop.comp hB'
      right_inverse := fun w => (phys _ (inside (hv w))).trans (hInv w) }
    have hpatch : ∀ z ∈ (T.gate j).support, φ z ∈ q.patch := by
      intro z hz
      obtain ⟨v,rfl⟩ := hs hz
      exact ⟨v,rfl⟩
    have hImg (J : Set (N × ℝ)) (hJ : J ⊆ (T.gate j).support) :=
      branch_piece s q φ J (fun z hz => hpatch z (hJ hz)) (fun z hz => phys z (memV T hT j (hJ hz)))
    have hreg : q.patch ⊆ φ '' V := by rintro _ ⟨w,rfl⟩; exact ⟨B w,inside (hv w),rfl⟩
    let w : ball c r := ⟨c,mem_ball_self hr⟩
    have hadmit : ball c dataRadius ⊆ U := by
      have he := hInv w
      change f.sourceOffsetMap n (B w) = c at he
      rw [← he]; exact buffer _ (inside (hv w))
    have hencl : cfg.support ⊆ ball c r := by
      intro p hp
      have hi := congrArg Gate.support hphy
      change f.sourceOffsetMap n '' (T.gate j).support = cfg.support at hi
      obtain ⟨z,hz,rfl⟩ := hi.symm ▸ hp
      obtain ⟨w,rfl⟩ := hs hz
      rw [hInv]; exact w.property
    refine ⟨⟨⟨c,q,hreg,hadmit⟩,cfg,hcfg,hencl⟩,?_⟩
    change q.sourceGate cfg.toGate = L.gate i
    rw [← hphy,eq]
    exact gates_equal (hImg _ Subset.rfl) (hImg _ (T.gate j).input_subset) (hImg _ (T.gate j).output_subset)

end ExtendibilityPaper.SectionEight
