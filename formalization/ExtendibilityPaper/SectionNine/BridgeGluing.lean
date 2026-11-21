import ExtendibilityPaper.SectionNine.Reverse

/-! # Independent end gluings on a bridge

Given the two boundary gluing channels and the fixed-boundary singleton
fibers, construct the doubled state needed for reverse recovery. Each gluing
may keep an entangled spectator. Tracing out the opposite end removes its
channel from the marginal.
-/

noncomputable section
open Matrix
namespace ExtendibilityPaper.SectionNine
open MarkovTensor LocalPurifiabilityEntropy ImmersedStateRecovery
variable {A B C D E X Y L R : Type*}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- Attach the two independent caps using physical channels on the two ends. -/
def glueEnds (K₁ : QChannel X L) (K₂ : QChannel Y R) : QChannel (X × Y) (L × R) :=
  (K₂.ancilla L).comp (amplifyLeft K₁)

private theorem glueEnds_left (K₁ : QChannel X L) (K₂ : QChannel Y R) :
    (QChannel.traceRight L R).comp (glueEnds K₁ K₂) =
      K₁.comp (QChannel.traceRight X Y) := by
  apply QChannel.ext
  apply LinearMap.ext
  intro Z
  change partialTraceRight ((K₂.ancilla L).toLinearMap ((amplifyLeft K₁).toLinearMap Z)) =
    K₁.toLinearMap (partialTraceRight Z)
  rw [FiniteSystem.ancilla_traceRight]
  exact FiniteSystem.ancilla_traceLeft K₁
    ((QChannel.reindex (Equiv.prodComm X Y)).toLinearMap Z)

private theorem glueEnds_right (K₁ : QChannel X L) (K₂ : QChannel Y R) :
    (QChannel.traceLeft L R).comp (glueEnds K₁ K₂) =
      K₂.comp (QChannel.traceLeft X Y) := by
  apply QChannel.ext
  apply LinearMap.ext
  intro Z
  change (QChannel.traceLeft L R).toLinearMap
    ((K₂.ancilla L).toLinearMap ((amplifyLeft K₁).toLinearMap Z)) =
    K₂.toLinearMap ((QChannel.traceLeft X Y).toLinearMap Z)
  rw [QChannel.traceLeft_apply, QChannel.traceLeft_apply, FiniteSystem.ancilla_traceLeft]
  apply congrArg K₂.toLinearMap
  exact FiniteSystem.ancilla_traceRight K₁
    ((QChannel.reindex (Equiv.prodComm X Y)).toLinearMap Z)

/-- Construct the doubly capped bridge from the uncapped bridge and its two
gluing channels. The two resulting singly capped marginals are identified with
the reference by the singleton property of the respective annular fibers. -/
theorem reverseExtendible_of_boundary_gluings
    (σ : QState (B × C × D × E)) (ψ : QState (A × B × C × D × E))
    (hp : IsPure ψ) (hm : partialTraceLeft ψ.val = σ.val)
    (ω : QState (C × X × Y))
    (K₁ : QChannel X (B × A)) (K₂ : QChannel Y (A × D))
    (S₁ : Set (QState (C × B × A))) (S₂ : Set (QState (C × A × D)))
    (h₁ : S₁.Subsingleton) (h₂ : S₂.Subsingleton)
    (hglue₁ : (K₁.ancilla C).mapState
      (((QChannel.traceRight X Y).ancilla C).mapState ω) ∈ S₁)
    (hglue₂ : (K₂.ancilla C).mapState
      (((QChannel.traceLeft X Y).ancilla C).mapState ω) ∈ S₂)
    (href₁ : (readBC.ancilla C).mapState (relabel swapAC ψ) ∈ S₁)
    (href₂ : originalACD.mapState (relabel swapAC ψ) ∈ S₂) :
    ReverseExtendible σ := by
  apply (reverseExtendible_iff_doubled σ ψ hp hm).mpr
  let cap := ((glueEnds K₁ K₂).ancilla C).mapState ω
  let τ := relabel (Equiv.prodCongr (Equiv.refl C) (Equiv.prodAssoc B A (A × D))) cap
  refine ⟨τ, ?_, ?_⟩
  · have hread : doubledABC.mapState τ =
        ((QChannel.traceRight (B × A) (A × D)).ancilla C).mapState cap := by
      apply QState.ext
      ext ⟨c,b,a⟩ ⟨c',b',a'⟩
      rw [show (doubledABC.mapState τ).val = doubledABC.toLinearMap τ.val from rfl,
        doubledABC_apply]
      change _ = ∑ z : A × D, cap.val (c,(b,a),z) (c',(b',a'),z)
      rw [Fintype.sum_prod_type]
      rfl
    rw [hread]
    dsimp only [cap]
    rw [← QChannel.mapState_ancilla_comp, glueEnds_left, QChannel.mapState_ancilla_comp]
    exact h₁ hglue₁ href₁
  · have hread : doubledACD.mapState τ =
        ((QChannel.traceLeft (B × A) (A × D)).ancilla C).mapState cap := by
      apply QState.ext
      ext ⟨c,a,d⟩ ⟨c',a',d'⟩
      rw [show (doubledACD.mapState τ).val = doubledACD.toLinearMap τ.val from rfl,
        doubledACD_apply]
      change _ = ∑ z : B × A, cap.val (c,z,a,d) (c',z,a',d')
      rw [Fintype.sum_prod_type]
      rfl
    rw [hread]
    dsimp only [cap]
    rw [← QChannel.mapState_ancilla_comp, glueEnds_right, QChannel.mapState_ancilla_comp]
    exact h₂ hglue₂ href₂

end ExtendibilityPaper.SectionNine
