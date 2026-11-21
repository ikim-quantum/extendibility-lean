import ExtendibilityPaper.Geometry.WorkingCollarLiftInverse

/-! Source transitions through one common embedded reference source. The
transition maps use unique source preimages, and their triangle identity
retains the source sheet even for physically immersed regions. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.WorkingCollar
variable {d : ℕ} [NeZero d]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d - 1)) N]
variable {b : SmoothBoundary d M N} {r : ℝ}

/-- Retype a source point into a smaller completed collar using its actual
height. The underlying source coordinates are unchanged. -/
def narrowCompletion {a e : ℝ} (z : Completion b a) (hz : -e ≤ z.val.2) : Completion b e :=
  ⟨z.val,by
    rcases z.property with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.1,hz,h.2.2⟩⟩

@[simp] theorem narrowCompletion_val {a e : ℝ} (z : Completion b a) (hz : -e ≤ z.val.2) :
    (narrowCompletion z hz).val = z.val := rfl

@[simp] theorem inclusion_narrowCompletion {a e : ℝ} (hea : e ≤ a)
    (z : Completion b a) (hz : -e ≤ z.val.2) : inclusion hea (narrowCompletion z hz) = z :=
  Subtype.ext rfl

variable {P : Type*} (E : P → Completion b (4*r) → Completion b (8*r))
variable (hr : 0 < r)
variable (hcover : ∀ q, range (inclusion (b := b) (show 7*r/2 ≤ 8*r by linarith)) ⊆ range (E q))
variable (hheight : ∀ q x, |(E q x).val.2-x.val.2| < r/4)

def anchoredTarget (s : P) (x : Completion b (3*r)) : Completion b (7*r/2) :=
  narrowCompletion (E s (inclusion (by linarith : 3*r ≤ 4*r) x)) (by
    have hl := height_lower_bound (by positivity : 0 ≤ 3*r) x
    have hh := (abs_lt.mp (hheight s (inclusion (by linarith : 3*r ≤ 4*r) x))).1
    change -(r/4) < (E s (inclusion (by linarith) x)).val.2-x.val.2 at hh
    linarith)

def anchoredTransition (q s : P) (x : Completion b (3*r)) : Completion b (4*r) :=
  inverseLift (E q) (by linarith : 7*r/2 ≤ 8*r) (hcover q) (anchoredTarget E hr hheight s x)

theorem anchoredTransition_right (q s : P) (x : Completion b (3*r)) :
    E q (anchoredTransition E hr hcover hheight q s x) =
      E s (inclusion (by linarith : 3*r ≤ 4*r) x) := by
  unfold anchoredTransition
  rw [inverseLift_right (E q)]
  exact inclusion_narrowCompletion _ _ _

theorem anchoredTransition_diagonal (hinj : ∀ q, Function.Injective (E q))
    (q : P) (x : Completion b (3*r)) :
    anchoredTransition E hr hcover hheight q q x = inclusion (by linarith) x :=
  hinj q (anchoredTransition_right E hr hcover hheight q q x)

theorem anchoredTransition_injective (hinj : ∀ q, Function.Injective (E q)) (q s : P) :
    Function.Injective (anchoredTransition E hr hcover hheight q s) := by
  intro x y h
  apply inclusion_injective (by linarith : 3*r ≤ 4*r)
  apply hinj s
  simpa only [anchoredTransition_right] using congrArg (E q) h

theorem anchoredTransition_height (q s : P) (x : Completion b (3*r)) :
    |(anchoredTransition E hr hcover hheight q s x).val.2-x.val.2| < r/2 := by
  have hq := hheight q (anchoredTransition E hr hcover hheight q s x)
  rw [anchoredTransition_right E] at hq
  have hs := hheight s (inclusion (by linarith : 3*r ≤ 4*r) x)
  rw [abs_lt] at hq hs ⊢
  change -(r/4) < (E s (inclusion (by linarith) x)).val.2-x.val.2 ∧
    (E s (inclusion (by linarith) x)).val.2-x.val.2 < r/4 at hs
  constructor <;> linarith [hq.1,hq.2,hs.1,hs.2]

/-- On the width-r source, a transition remains in the input domain of
every other transition. -/
def anchoredTransitionInner (q s : P) (x : Completion b r) : Completion b (3*r) :=
  narrowCompletion
    (anchoredTransition E hr hcover hheight q s (inclusion (by linarith : r ≤ 3*r) x)) (by
      have hl := height_lower_bound hr.le x
      have hh := (abs_lt.mp (anchoredTransition_height E hr hcover hheight q s
        (inclusion (by linarith : r ≤ 3*r) x))).1
      change -(r/2) < (anchoredTransition E hr hcover hheight q s
        (inclusion (by linarith) x)).val.2-x.val.2 at hh
      linarith)

@[simp] theorem inclusion_anchoredTransitionInner (q s : P) (x : Completion b r) :
    inclusion (by linarith : 3*r ≤ 4*r) (anchoredTransitionInner E hr hcover hheight q s x) =
      anchoredTransition E hr hcover hheight q s (inclusion (by linarith) x) :=
  inclusion_narrowCompletion _ _ _

/-- The exact triangle law on a common source neighborhood, simultaneously
for every triple of parameters. -/
theorem anchoredTransition_triangle (hinj : ∀ q, Function.Injective (E q))
    (q s t : P) (x : Completion b r) :
    anchoredTransition E hr hcover hheight q s (anchoredTransitionInner E hr hcover hheight s t x) =
      anchoredTransition E hr hcover hheight q t (inclusion (by linarith) x) := by
  apply hinj q
  rw [anchoredTransition_right E,inclusion_anchoredTransitionInner,
    anchoredTransition_right E,anchoredTransition_right E]

theorem anchoredTransition_inverse (hinj : ∀ q, Function.Injective (E q))
    (q s : P) (x : Completion b r) :
    anchoredTransition E hr hcover hheight q s (anchoredTransitionInner E hr hcover hheight s q x) =
      inclusion (by linarith : r ≤ 4*r) x := by
  rw [anchoredTransition_triangle E hr hcover hheight hinj,
    anchoredTransition_diagonal E hr hcover hheight hinj,inclusion_trans]

theorem anchoredTransition_witness (q s : P) :
    anchoredTransition E hr hcover hheight q s '' witnessRegion b (3*r) (2*r) ⊆
      witnessRegion b (4*r) (3*r) := by
  have h := image_witnessRegion_subset_of_height_close
    (anchoredTransition E hr hcover hheight q s)
    (anchoredTransition_height E hr hcover hheight q s) (2*r)
  exact h.trans (witnessRegion_mono b (4*r) (by linarith))

theorem anchoredTransition_visible (q s : P) :
    anchoredTransition E hr hcover hheight q s '' visibleRegion b (3*r) ⊆
      witnessRegion b (4*r) r :=
  (image_visibleRegion_subset_of_height_close _ (anchoredTransition_height E hr hcover hheight q s)).trans
    (witnessRegion_mono b (4*r) (by linarith))

variable [TopologicalSpace P]
variable [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d - 1)) ∞ N]
variable [CompactSpace M] [T2Space M]

theorem continuous_anchoredTarget
    (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2)) :
    Continuous (fun sx : P × Completion b (3*r) => anchoredTarget E hr hheight sx.1 sx.2) := by
  exact (continuous_subtype_val.comp
    (hE.comp (continuous_fst.prodMk
      ((continuous_inclusion (by linarith : 3*r ≤ 4*r)).comp continuous_snd)))).subtype_mk _

theorem continuous_anchoredTransition
    (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) :
    Continuous (fun qsx : (P × P) × Completion b (3*r) =>
      anchoredTransition E hr hcover hheight qsx.1.1 qsx.1.2 qsx.2) := by
  have hi := continuous_inverseLift_joint E (by linarith : 7*r/2 ≤ 8*r) hcover hE hinj
  have ht := (continuous_anchoredTarget E hr hheight hE).comp
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd :
      Continuous (fun qsx : (P × P) × Completion b (3*r) => (qsx.1.2,qsx.2)))
  exact hi.comp ((continuous_fst.comp continuous_fst).prodMk ht)

theorem anchoredTransition_isClosedEmbedding
    (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) (q s : P) :
    IsClosedEmbedding (anchoredTransition E hr hcover hheight q s) := by
  have hc : Continuous (anchoredTransition E hr hcover hheight q s) :=
    (continuous_anchoredTransition E hr hcover hheight hE hinj).comp
      (show Continuous (fun x : Completion b (3*r) => ((q,s),x)) from
        continuous_const.prodMk continuous_id)
  exact hc.isClosedEmbedding (anchoredTransition_injective E hr hcover hheight hinj q s)

theorem continuous_anchoredTransitionInner
    (hE : Continuous (fun qx : P × Completion b (4*r) => E qx.1 qx.2))
    (hinj : ∀ q, Function.Injective (E q)) :
    Continuous (fun qsx : (P × P) × Completion b r =>
      anchoredTransitionInner E hr hcover hheight qsx.1.1 qsx.1.2 qsx.2) := by
  exact (continuous_subtype_val.comp
    ((continuous_anchoredTransition E hr hcover hheight hE hinj).comp
      (continuous_fst.prodMk ((continuous_inclusion (by linarith : r ≤ 3*r)).comp
        continuous_snd)))).subtype_mk _

theorem anchoredTransition_physical {R : ℝ} (p : TameParameterSpace.Point b R)
    (Q : P → TameParameterSpace.Point b R)
    (hphysical : ∀ q x, p.completedMap (8*r) (E q x) = (Q q).completedMap (4*r) x)
    (q s : P) (x : Completion b (3*r)) :
    (Q q).completedMap (4*r) (anchoredTransition E hr hcover hheight q s x) =
      (Q s).completedMap (3*r) x := by
  rw [← hphysical,anchoredTransition_right E,hphysical,(Q s).completedMap_inclusion]

end ExtendibilityPaper.Geometry.WorkingCollar

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_right,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_diagonal,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_injective,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_height,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_triangle,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_inverse,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_witness,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_visible,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_anchoredTransition,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_isClosedEmbedding,
      ``ExtendibilityPaper.Geometry.WorkingCollar.continuous_anchoredTransitionInner,
      ``ExtendibilityPaper.Geometry.WorkingCollar.anchoredTransition_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
