import ExtendibilityPaper.Transport.Atlas

/-! Geometry-only subdivisions and their chart-independent finite actions. -/
noncomputable section
namespace ExtendibilityPaper.Transport
open scoped unitInterval
universe u v w
variable {X : Type u} [TopologicalSpace X] {F : X → Type v} {ι : Type w}

/-- This subdivision contains only the base cover and path geometry.
It can be reused unchanged for every spectator and every constrained fibre. -/
structure AtlasSubdivision (U : ι → Set X) (γ : unitInterval → X) where
  time : ℕ → unitInterval
  time_zero : time 0 = 0
  monotone_time : Monotone time
  length : ℕ
  time_last : time length = 1
  covered : ∀ n, ∃ c, ∀ t ∈ Set.Icc (time n) (time (n+1)), γ t ∈ U c

theorem atlasSubdivision_nonempty (U : ι → Set X) (hU : ∀ c, IsOpen (U c))
    (hcover : ∀ x, ∃ c, x ∈ U c) (γ : C(unitInterval,X)) :
    Nonempty (AtlasSubdivision U γ) := by
  obtain ⟨t,h0,hm,⟨N,hN⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun c => (hU c).preimage γ.continuous)
    (fun s _ => Set.mem_iUnion.mpr (hcover (γ s)))
  exact ⟨⟨t,h0,hm,N,hN N le_rfl,hc⟩⟩

/-- Endpoint-normalized composition of arbitrary finite equivalences. -/
def normalizedSequence (x : ℕ → X) (e : ∀ n, F (x n) ≃ F (x (n+1)))
    (n : ℕ) {a b : X} (ha : x 0 = a) (hb : x n = b) : F a ≃ F b := by
  subst a b
  exact sequenceEquiv e n

omit [TopologicalSpace X] in
theorem normalizedSequence_congr (x y : ℕ → X)
    (e : ∀ n, F (x n) ≃ F (x (n+1))) (f : ∀ n, F (y n) ≃ F (y (n+1)))
    (n : ℕ) {a b : X} (hx0 : x 0 = a) (hxn : x n = b)
    (hy0 : y 0 = a) (hyn : y n = b)
    (hxy : ∀ i, x i = y i) (hef : ∀ i, HEq (e i) (f i)) :
    normalizedSequence x e n hx0 hxn = normalizedSequence y f n hy0 hyn := by
  have hxy' := funext hxy
  subst y
  have hef' : e = f := funext (fun i => eq_of_heq (hef i))
  subst f
  rfl

omit [TopologicalSpace X] in
theorem normalizedRectangle (x : ℕ → ℕ → X)
    (horizontal : ∀ i j, F (x i j) ≃ F (x i (j+1)))
    (vertical : ∀ i j, F (x i j) ≃ F (x (i+1) j))
    (square : ∀ i j, (horizontal i j).trans (vertical i (j+1)) =
      (vertical i j).trans (horizontal (i+1) j)) (m n : ℕ)
    {a b c d : X} (ha : x 0 0 = a) (hb : x 0 n = b)
    (hc : x m 0 = c) (hd : x m n = d) :
    (normalizedSequence (x 0) (horizontal 0) n ha hb).trans
      (normalizedSequence (fun i => x i n) (fun i => vertical i n) m hb hd) =
    (normalizedSequence (fun i => x i 0) (fun i => vertical i 0) m ha hc).trans
      (normalizedSequence (x m) (horizontal m) n hc hd) := by
  subst a b c d
  exact rectangle_coherence horizontal vertical square m n

namespace AtlasTransport
variable (L : AtlasTransport X F ι)

def Covered (γ : unitInterval → X) (a b : unitInterval) : Prop :=
  ∃ c, ∀ t ∈ Set.Icc a b, γ t ∈ L.domain c

/-- A continuous covered segment has a chart-independent endpoint action. -/
def segment (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) : F (γ a) ≃ F (γ b) :=
  L.identify h.choose (h.choose_spec a ⟨le_rfl,hab⟩)
    (h.choose_spec b ⟨hab,le_rfl⟩)

theorem segment_eq (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) (c : ι) (hc : ∀ t ∈ Set.Icc a b, γ t ∈ L.domain c) :
    L.segment γ a b hab h = L.identify c (hc a ⟨le_rfl,hab⟩) (hc b ⟨hab,le_rfl⟩) :=
  L.identify_eq_on_interval γ hab h.choose c h.choose_spec hc

theorem segment_refl (γ : C(unitInterval,X)) (a : unitInterval) (h : L.Covered γ a a) :
    L.segment γ a a le_rfl h = Equiv.refl (F (γ a)) := L.identify_self _ _ _

theorem segment_square (γ : C(unitInterval,X)) {a b c d : unitInterval}
    (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d) (hcd : c ≤ d)
    (h₁ : L.Covered γ a b) (h₂ : L.Covered γ b d)
    (h₃ : L.Covered γ a c) (h₄ : L.Covered γ c d) (h : L.Covered γ a d) :
    (L.segment γ a b hab h₁).trans (L.segment γ b d hbd h₂) =
      (L.segment γ a c hac h₃).trans (L.segment γ c d hcd h₄) := by
  obtain ⟨z,hz⟩ := h
  rw [L.segment_eq γ a b hab h₁ z (fun t ht => hz t ⟨ht.1,ht.2.trans hbd⟩),
    L.segment_eq γ b d hbd h₂ z (fun t ht => hz t ⟨hab.trans ht.1,ht.2⟩),
    L.segment_eq γ a c hac h₃ z (fun t ht => hz t ⟨ht.1,ht.2.trans hcd⟩),
    L.segment_eq γ c d hcd h₄ z (fun t ht => hz t ⟨hac.trans ht.1,ht.2⟩)]
  rw [L.identify_triangle,L.identify_triangle]

def intervalSequence (γ : C(unitInterval,X)) (t : ℕ → unitInterval) (hm : Monotone t)
    (hc : ∀ n, L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) : F a ≃ F b :=
  normalizedSequence (fun i => γ (t i))
    (fun i => L.segment γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n ha hb

theorem intervalSequence_congr (γ : C(unitInterval,X)) (t s : ℕ → unitInterval)
    (ht : Monotone t) (hs : Monotone s)
    (htc : ∀ n, L.Covered γ (t n) (t (n+1)))
    (hsc : ∀ n, L.Covered γ (s n) (s (n+1))) (n : ℕ) {a b : X}
    (ht0 : γ (t 0) = a) (htn : γ (t n) = b)
    (hs0 : γ (s 0) = a) (hsn : γ (s n) = b) (hts : ∀ i, t i = s i) :
    L.intervalSequence γ t ht htc n ht0 htn = L.intervalSequence γ s hs hsc n hs0 hsn := by
  have he := funext hts
  subst s
  rfl

theorem intervalSequence_congr_curve (γ δ : C(unitInterval,X))
    (t : ℕ → unitInterval) (ht : Monotone t)
    (hγ : ∀ n, L.Covered γ (t n) (t (n+1)))
    (hδ : ∀ n, L.Covered δ (t n) (t (n+1))) (n : ℕ) {a b : X}
    (hγ0 : γ (t 0) = a) (hγn : γ (t n) = b)
    (hδ0 : δ (t 0) = a) (hδn : δ (t n) = b) (heq : ∀ s, γ s = δ s) :
    L.intervalSequence γ t ht hγ n hγ0 hγn = L.intervalSequence δ t ht hδ n hδ0 hδn := by
  have h := ContinuousMap.ext heq
  subst δ
  rfl

theorem intervalSequence_const (γ : C(unitInterval,X)) (a : unitInterval) (n : ℕ)
    (hc : ∀ _i : ℕ, L.Covered γ a a) :
    L.intervalSequence γ (fun _ => a) monotone_const hc n rfl rfl = Equiv.refl (F (γ a)) := by
  change sequenceEquiv (fun i => L.segment γ a a le_rfl (hc i)) n = _
  induction n with
  | zero => rfl
  | succ n ih => rw [sequenceEquiv_succ,ih,L.segment_refl,Equiv.refl_trans]

namespace AtlasSubdivision
variable {L} {γ : C(unitInterval,X)} (D : AtlasSubdivision L.domain γ)

def action : F (γ 0) ≃ F (γ 1) :=
  L.intervalSequence γ D.time D.monotone_time D.covered D.length
    (congrArg γ D.time_zero) (congrArg γ D.time_last)

/-- The full interval between the extreme corners of a min-grid cell
lies in one chart; this controls each edge, not just its endpoints. -/
theorem min_cell (E : AtlasSubdivision L.domain γ) (i j : ℕ) :
    L.Covered γ (min (D.time i) (E.time j)) (min (D.time (i+1)) (E.time (j+1))) := by
  rcases le_total (D.time i) (E.time j) with h | h
  · obtain ⟨c,hc⟩ := D.covered i
    refine ⟨c,fun t ht => hc t ⟨?_,ht.2.trans (min_le_left _ _)⟩⟩
    exact (min_eq_left h ▸ ht.1)
  · obtain ⟨c,hc⟩ := E.covered j
    refine ⟨c,fun t ht => hc t ⟨?_,ht.2.trans (min_le_right _ _)⟩⟩
    exact (min_eq_right h ▸ ht.1)

/-- Every choice of subdivision gives the same endpoint action. The
min-grid proof compares entire common segments on chart overlaps. -/
theorem action_eq (E : AtlasSubdivision L.domain γ) :
    action (L := L) D = action (L := L) E := by
  let t (i j : ℕ) := min (D.time i) (E.time j)
  have hr (i : ℕ) : Monotone (t i) := monotone_const.min E.monotone_time
  have hv (j : ℕ) : Monotone (fun i => t i j) := D.monotone_time.min monotone_const
  have hc (i j : ℕ) : L.Covered γ (t i j) (t (i+1) (j+1)) := min_cell (L := L) D E i j
  have hh (i j : ℕ) : L.Covered γ (t i j) (t i (j+1)) := by
    obtain ⟨c,hc⟩ := hc i j
    exact ⟨c,fun s hs => hc s ⟨hs.1,hs.2.trans (hv (j+1) i.le_succ)⟩⟩
  have vv (i j : ℕ) : L.Covered γ (t i j) (t (i+1) j) := by
    obtain ⟨c,hc⟩ := hc i j
    exact ⟨c,fun s hs => hc s ⟨hs.1,hs.2.trans (hr (i+1) j.le_succ)⟩⟩
  let x (i j : ℕ) := γ (t i j)
  let horizontal (i j : ℕ) := L.segment γ (t i j) (t i (j+1)) (hr i j.le_succ) (hh i j)
  let vertical (i j : ℕ) := L.segment γ (t i j) (t (i+1) j) (hv j i.le_succ) (vv i j)
  have hsquare : ∀ i j, (horizontal i j).trans (vertical i (j+1)) =
      (vertical i j).trans (horizontal (i+1) j) := by
    intro i j
    exact L.segment_square γ (hr i j.le_succ) (hv j i.le_succ)
      (hv (j+1) i.le_succ) (hr (i+1) j.le_succ)
      (hh i j) (vv i (j+1)) (vv i j) (hh (i+1) j) (hc i j)
  have ha : x 0 0 = γ 0 := by simp [x,t,D.time_zero,E.time_zero]
  have hb : x 0 E.length = γ 0 := by simp [x,t,D.time_zero,E.time_last]
  have hc' : x D.length 0 = γ 0 := by simp [x,t,D.time_last,E.time_zero]
  have hd : x D.length E.length = γ 1 := by simp [x,t,D.time_last,E.time_last]
  have hg := normalizedRectangle x horizontal vertical hsquare D.length E.length ha hb hc' hd
  have hzero : L.Covered γ 0 0 := by
    obtain ⟨c,hc⟩ := L.covers (γ 0)
    exact ⟨c,fun s hs => by simpa only [Set.mem_Icc, le_antisymm hs.2 hs.1] using hc⟩
  have htop : normalizedSequence (x 0) (horizontal 0) E.length ha hb = Equiv.refl _ := by
    change L.intervalSequence γ (t 0) (hr 0) (hh 0) E.length ha hb = _
    calc
      _ = L.intervalSequence γ (fun _ => 0) monotone_const (fun _ => hzero) E.length rfl rfl :=
        L.intervalSequence_congr _ _ _ _ _ _ _ _ _ _ _ _ (by intro i; simp [t,D.time_zero])
      _ = _ := L.intervalSequence_const _ _ _ _
  have hleft : normalizedSequence (fun i => x i 0) (fun i => vertical i 0)
      D.length ha hc' = Equiv.refl _ := by
    change L.intervalSequence γ (fun i => t i 0) (hv 0) (fun i => vv i 0) D.length ha hc' = _
    calc
      _ = L.intervalSequence γ (fun _ => 0) monotone_const (fun _ => hzero) D.length rfl rfl :=
        L.intervalSequence_congr _ _ _ _ _ _ _ _ _ _ _ _ (by intro i; simp [t,E.time_zero])
      _ = _ := L.intervalSequence_const _ _ _ _
  have hright : normalizedSequence (fun i => x i E.length) (fun i => vertical i E.length)
      D.length hb hd = action (L := L) D := by
    change L.intervalSequence γ (fun i => t i E.length) (hv E.length)
      (fun i => vv i E.length) D.length hb hd = _
    exact L.intervalSequence_congr _ _ _ _ _ _ _ _ _ _ _ _
      (by intro i; simp [t,E.time_last,min_eq_left (show D.time i ≤ 1 from le_top)])
  have hbottom : normalizedSequence (x D.length) (horizontal D.length)
      E.length hc' hd = action (L := L) E := by
    change L.intervalSequence γ (t D.length) (hr D.length) (hh D.length) E.length hc' hd = _
    exact L.intervalSequence_congr _ _ _ _ _ _ _ _ _ _ _ _
      (by intro i; simp [t,D.time_last,min_eq_right (show E.time i ≤ 1 from le_top)])
  simpa only [htop,hleft,hright,hbottom,Equiv.refl_trans] using hg

end AtlasSubdivision

/-- Compactness chooses only the base subdivision geometry. -/
def subdivision (γ : C(unitInterval,X)) : AtlasSubdivision L.domain γ :=
  Classical.choice (atlasSubdivision_nonempty L.domain L.isOpen_domain L.covers γ)

def along (γ : C(unitInterval,X)) : F (γ 0) ≃ F (γ 1) :=
  AtlasSubdivision.action (L := L) (L.subdivision γ)

theorem along_eq (γ : C(unitInterval,X)) (D : AtlasSubdivision L.domain γ) :
    L.along γ = AtlasSubdivision.action (L := L) D := AtlasSubdivision.action_eq _ D

end AtlasTransport
end ExtendibilityPaper.Transport
