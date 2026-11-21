import ExtendibilityPaper.Transport.AtlasPullback

/-! A common subdivision compares two transport atlases on the same
parameter space from pointwise agreement on a neighborhood of each point. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.GeometricCollar
open Transport Set
variable {X : Type*} [TopologicalSpace X] {F G : X → Type*} {I J : Type*}
  (L : AtlasTransport X F I) (D : AtlasTransport X G J) (e : ∀ x, F x → G x)

private theorem compose_steps (z : ℕ → X)
    (u : ∀ n, F (z n) ≃ F (z (n+1))) (v : ∀ n, G (z n) ≃ G (z (n+1)))
    (step : ∀ n a, e _ (u n a)=v n (e _ a))
    (n : ℕ) {x y : X} (hx : z 0=x) (hy : z n=y) (a : F x) :
    e y (normalizedSequence z u n hx hy a)=normalizedSequence z v n hx hy (e x a) := by
  subst x y
  change e _ (sequenceEquiv u n a)=sequenceEquiv v n (e _ a)
  induction n with
  | zero => rfl
  | succ n ih => rw [sequenceEquiv_succ,sequenceEquiv_succ,Equiv.trans_apply,Equiv.trans_apply,step,ih]

theorem path_actions_agree (loc : ∀ x : X, ∃ (i : I) (j : J) (V : Set X), IsOpen V ∧ x∈V ∧
    ∃ (hL : V ⊆ L.domain i) (hD : V ⊆ D.domain j),
      ∀ y z (hy : y∈V) (hz : z∈V) (a : F y),
        e z (L.identify i (hL hy) (hL hz) a)=D.identify j (hD hy) (hD hz) (e y a))
    {x y : X} (γ : Path x y) (a : F x) :
    e y (L.pathAction γ a)=D.pathAction γ (e x a) := by
  choose i j V hopen contains left right agrees using loc
  let S := Classical.choice (atlasSubdivision_nonempty V hopen (fun z => ⟨z,contains z⟩) γ.toContinuousMap)
  let c (n : ℕ) := (S.covered n).choose
  have cover (n : ℕ) := (S.covered n).choose_spec
  have lc (n : ℕ) : L.Covered γ.toContinuousMap (S.time n) (S.time (n+1)) :=
    ⟨i (c n),fun s hs => left _ (cover n s hs)⟩
  have dc (n : ℕ) : D.Covered γ.toContinuousMap (S.time n) (S.time (n+1)) :=
    ⟨j (c n),fun s hs => right _ (cover n s hs)⟩
  let SL : AtlasSubdivision L.domain γ := { S with covered := lc }
  let SD : AtlasSubdivision D.domain γ := { S with covered := dc }
  rw [L.pathAction_eq γ SL,D.pathAction_eq γ SD]
  apply compose_steps
  intro n z
  rw [L.segment_eq γ.toContinuousMap _ _ _ (lc n) (i (c n)) (fun s hs => left _ (cover n s hs)),
      D.segment_eq γ.toContinuousMap _ _ _ (dc n) (j (c n)) (fun s hs => right _ (cover n s hs))]
  exact agrees _ _ _ (cover n _ ⟨le_rfl,S.monotone_time n.le_succ⟩)
    (cover n _ ⟨S.monotone_time n.le_succ,le_rfl⟩) z

end ExtendibilityPaper.SectionNine.GeometricCollar
