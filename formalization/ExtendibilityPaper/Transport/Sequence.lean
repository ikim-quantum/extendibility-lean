import ExtendibilityPaper.Transport.Local

/-!
# Finite assembly and grid coherence

Composition is performed on the constrained fibres. The square theorem removes
all interior edges of a rectangular mesh using only its local square laws.
-/
noncomputable section
namespace ExtendibilityPaper.Transport

universe v w

/-- Compose the first `n` equivalences of a sequence of possibly different fibres. -/
def sequenceEquiv {F : ℕ → Type v} (e : ∀ n, F n ≃ F (n + 1)) : ∀ n, F 0 ≃ F n
  | 0 => Equiv.refl _
  | n + 1 => (sequenceEquiv e n).trans (e n)

@[simp] theorem sequenceEquiv_zero {F : ℕ → Type v} (e : ∀ n, F n ≃ F (n + 1)) :
    sequenceEquiv e 0 = Equiv.refl _ := rfl
@[simp] theorem sequenceEquiv_succ {F : ℕ → Type v} (e : ∀ n, F n ≃ F (n + 1)) (n : ℕ) :
    sequenceEquiv e (n + 1) = (sequenceEquiv e n).trans (e n) := rfl

/-- A finite strip of commuting squares has a commuting outer boundary. -/
theorem sequenceEquiv_naturality {F : ℕ → Type v} {G : ℕ → Type w}
    (e : ∀ n, F n ≃ F (n + 1)) (f : ∀ n, G n ≃ G (n + 1))
    (v : ∀ n, F n ≃ G n)
    (h : ∀ n, (e n).trans (v (n + 1)) = (v n).trans (f n)) (n : ℕ) :
    (sequenceEquiv e n).trans (v n) = (v 0).trans (sequenceEquiv f n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [sequenceEquiv_succ, Equiv.trans_assoc, h]
      rw [← Equiv.trans_assoc, ih, Equiv.trans_assoc]

/-- Rectangle coherence follows by applying strip coherence twice. No topology,
nonemptiness assumption, or globally chosen transport is needed. -/
theorem rectangle_coherence {F : ℕ → ℕ → Type v}
    (horizontal : ∀ i j, F i j ≃ F i (j + 1))
    (vertical : ∀ i j, F i j ≃ F (i + 1) j)
    (square : ∀ i j, (horizontal i j).trans (vertical i (j + 1)) =
      (vertical i j).trans (horizontal (i + 1) j)) (m n : ℕ) :
    (sequenceEquiv (horizontal 0) n).trans (sequenceEquiv (fun i ↦ vertical i n) m) =
      (sequenceEquiv (fun i ↦ vertical i 0) m).trans (sequenceEquiv (horizontal m) n) := by
  have strip (i : ℕ) := sequenceEquiv_naturality (horizontal i) (horizontal (i + 1))
    (vertical i) (square i) n
  exact (sequenceEquiv_naturality (fun i ↦ vertical i 0) (fun i ↦ vertical i n)
    (fun i ↦ sequenceEquiv (horizontal i) n) (fun i ↦ (strip i).symm) m).symm

namespace LocalTransport
variable {X : Type*} [TopologicalSpace X] {F : X → Type v} (L : LocalTransport X F)

/-- Four corners in one comparison neighbourhood give a commuting square. -/
theorem local_square (c a b d e : X)
    (ha : a ∈ L.neighbourhood c) (hb : b ∈ L.neighbourhood c)
    (hd : d ∈ L.neighbourhood c) (he : e ∈ L.neighbourhood c) :
    (L.identify ⟨c, ha, hb⟩).trans (L.identify ⟨c, hb, he⟩) =
    (L.identify ⟨c, ha, hd⟩).trans (L.identify ⟨c, hd, he⟩) := by
  exact (L.identify_triangle c a b e ha hb he).trans
    (L.identify_triangle c a d e ha hd he).symm

/-- A row of vertices gives a composed local comparison. -/
def sequence (x : ℕ → X) (h : ∀ n, L.Near (x n) (x (n + 1))) (n : ℕ) :
    F (x 0) ≃ F (x n) := sequenceEquiv (fun i ↦ L.identify (h i)) n

/-- A mesh of four-corner local comparisons has coherent boundary actions. -/
theorem grid_coherence (x : ℕ → ℕ → X)
    (hh : ∀ i j, L.Near (x i j) (x i (j + 1)))
    (hv : ∀ i j, L.Near (x i j) (x (i + 1) j))
    (hc : ∀ i j, ∃ c, x i j ∈ L.neighbourhood c ∧
      x i (j + 1) ∈ L.neighbourhood c ∧
      x (i + 1) j ∈ L.neighbourhood c ∧
      x (i + 1) (j + 1) ∈ L.neighbourhood c) (m n : ℕ) :
    (L.sequence (x 0) (hh 0) n).trans
      (L.sequence (fun i ↦ x i n) (fun i ↦ hv i n) m) =
    (L.sequence (fun i ↦ x i 0) (fun i ↦ hv i 0) m).trans
      (L.sequence (x m) (hh m) n) := by
  exact rectangle_coherence (F := fun i j ↦ F (x i j))
    (fun i j ↦ L.identify (hh i j)) (fun i j ↦ L.identify (hv i j)) (by
      intro i j
      obtain ⟨c, ha, hb, hd, he⟩ := hc i j
      exact L.local_square c _ _ _ _ ha hb hd he) m n

end LocalTransport
end ExtendibilityPaper.Transport
