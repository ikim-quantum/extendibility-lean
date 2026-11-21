import ExtendibilityPaper.SectionTen.RoundPassActivityCount

/-! The round preparation circuit assembled from shell-supported passes.
Pass `k` acts within four advances of the sphere of radius `r-step+k*step`,
so every point of space meets at most nine passes, whatever the target. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.SectionTen
open Geometry Geometry.TameGrowth Geometry.MicroRecipe Geometry.RoundBall

open Classical in
theorem siteActivity_cons {X : Type*} (L : Layer X) (C : Circuit X) (x : X) :
    siteActivity (L :: C) x =
      (if ∃ j, x ∈ (L.gate j).support then 1 else 0) + siteActivity C x := by
  by_cases h : ∃ j, x ∈ (L.gate j).support
  · simp only [siteActivity, List.filter_cons, h, decide_true, ite_true, List.length_cons]
    omega
  · simp [siteActivity, h]

/-- A layerwise relabelling that keeps the question "is this point touched"
keeps the number of touched layers. -/
theorem siteActivity_map {X Y : Type*} (C : Circuit X) (F : Layer X → Layer Y) (x : X) (y : Y)
    (h : ∀ L ∈ C, (∃ j, y ∈ ((F L).gate j).support) ↔ ∃ j, x ∈ (L.gate j).support) :
    siteActivity (C.map F) y = siteActivity C x := by
  classical
  induction C with
  | nil => rfl
  | cons L C ih =>
    rw [List.map_cons, siteActivity_cons, siteActivity_cons,
      ih (fun K hK => h K (List.mem_cons_of_mem _ hK))]
    congr 1
    exact if_congr (h L List.mem_cons_self) rfl rfl

/-- An injective placement of the circuit transports the count with the point. -/
theorem siteActivity_image {X Y : Type*} (C : Circuit X) (e : X → Y)
    (he : Function.Injective e) (x : X) :
    siteActivity (C.image e he) (e x) = siteActivity C x := by
  apply siteActivity_map
  intro L _
  exact exists_congr fun j => he.mem_set_image

/-- A site is touched in exactly the layers that touch its physical position.
Several sites may share one position. -/
theorem siteActivity_pullback {X Y : Type*} (C : Circuit Y) (f : X → Y) (i : X) :
    siteActivity (C.pullback f) i = siteActivity C (f i) := by
  apply siteActivity_map
  intro L _
  exact Iff.rfl

variable {d : ℕ} [NeZero d]

/-- The circuit of `round_preparation_depth`, built from the shell-supported
passes. It has the same depth, run and canonical gate provenance, and every
point of space lies in the support of a gate in at most `9*m` layers. The
bound does not involve the target radius. -/
theorem round_preparation_sequential_circuit (center : Ambient d) {r target micro : ℝ}
    (hr : 0 < r) (hT : r ≤ target) (hμ : 0 < micro)
    (hμ' : micro ≤ r/(294912*(packingBound d 32 : ℝ)^2)) :
    let m := packingBound d 32
    let step := scheduleGrowth m (macroNetScale r)
    0 < step ∧ step < r ∧ ∃ C : Circuit (Ambient d),
      C.length = (⌈(target-r)/step⌉₊+1)*m ∧
      C.Transforms (closedBall center (r-step)) (closedBall center target) ∧
      (∀ L ∈ C, ∀ j, StandardGateInCenteredBall center micro r target (L.gate j)) ∧
      ∀ x, siteActivity C x ≤ 9*m := by
  classical
  let m := packingBound d 32
  let step := scheduleGrowth m (macroNetScale r)
  have hm : 1 ≤ m := one_le_packingBound_thirtyTwo d
  have hs : 0 < step := scheduleGrowth_pos hm (macroNetScale_pos hr)
  have hμ'' : micro ≤ scheduleMicro m (macroNetScale r) := by
    rwa [scheduleMicro_macroNetScale_eq]
  have hbudget := RoundSphere.round_schedule_budgets hm hr (le_refl r) hμ.le hμ''
    (start := (0:ℝ)) (by simpa using hs.le)
  have hsr : step < r := hbudget.2.2.2.2.2.2.2.2.2.1
  let N := ⌈(target-r)/step⌉₊
  let a := r-step
  let Y (k : ℕ) := closedBall (0:Ambient d) (a+k*step)
  let P := StandardGateInBall (d:=d) micro r target
  have pass (k : Fin (N+1)) : ∃ C : Circuit (Ambient d), C.length = m ∧
      C.Transforms (Y k.val) (Y (k.val+1)) ∧ ∀ L ∈ C, ∀ j, P (L.gate j) ∧
        ∀ x ∈ (L.gate j).support, |‖x‖-(a+k.val*step)| ≤ 4*step := by
    by_cases hk : k.val = 0
    · obtain ⟨C,hlen,hC,hg⟩ := exists_radially_supported_pass (d:=d) hr (le_refl r) hT hμ hμ''
        (start := -step) (by simpa only [abs_neg,abs_of_pos hs] using le_refl step)
      refine ⟨C,hlen,?_,?_⟩
      · convert hC using 1 <;> simp [Y,a,hk,step] <;> congr 1 <;> ring
      · intro L hL j
        refine ⟨(hg L hL j).1,fun x hx => ?_⟩
        have h := (hg L hL j).2 x hx
        simpa [a,hk,sub_eq_add_neg] using h
    · let j := k.val-1
      have he : k.val = j+1 := by dsimp [j]; omega
      have hj : j < N := by have := k.isLt; omega
      have hlow : r ≤ r+(j:ℝ)*step := le_add_of_nonneg_right (by positivity)
      have hhigh := (lt_div_iff₀ hs).mp (Nat.lt_ceil.mp hj)
      obtain ⟨C,hlen,hC,hg⟩ := exists_radially_supported_pass (d:=d) hr hlow
        (by linarith : r+j*step ≤ target) hμ hμ'' (start := 0) (by simpa using hs.le)
      have eq : r+(j:ℝ)*step+0 = a+(k.val:ℝ)*step := by
        rw [he]; push_cast; dsimp only [a]; ring
      refine ⟨C,hlen,?_,?_⟩
      · convert hC using 1 <;> simp [Y,a,he,step] <;> congr 1 <;> ring
      · intro L hL i
        refine ⟨(hg L hL i).1,fun x hx => ?_⟩
        have h := (hg L hL i).2 x hx
        rwa [eq] at h
  choose C₀ depth run gates using pass
  let D : ℕ → Circuit (Ambient d) := fun k => if h : k < N+1 then C₀ ⟨k,h⟩ else []
  have hD (k : ℕ) (hk : k < N+1) : D k = C₀ ⟨k,hk⟩ := by simp only [D, hk, ↓reduceDIte]
  let C := Circuit.passes D (N+1)
  have hlen : C.length = (N+1)*m := Circuit.passes_length D (N+1) m (fun k hk => by
    rw [hD k hk]; exact depth ⟨k,hk⟩)
  have hC : C.Transforms (Y 0) (Y (N+1)) := Circuit.passes_transforms D Y (N+1) (fun k hk => by
    rw [hD k hk]; exact run ⟨k,hk⟩)
  have hg : ∀ L ∈ C, ∀ j, P (L.gate j) := fun L hL j =>
    Circuit.passes_gate_property D (N+1) P (fun k hk L hL j => by
      rw [hD k hk] at hL; exact (gates ⟨k,hk⟩ L hL j).1) hL j
  have hact : ∀ x, siteActivity C x ≤ 9*m := activity_of_radial_passes D (N+1) m a hs
    (fun k hk => by rw [hD k hk]; exact (depth ⟨k,hk⟩).le)
    (fun k hk L hL j x hx => by
      rw [hD k hk] at hL; exact (gates ⟨k,hk⟩ L hL j).2 x hx)
  have hne : C ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  have hhi := (div_le_iff₀ hs).mp (Nat.le_ceil ((target-r)/step))
  have hfinal : closedBall (0:Ambient d) target ⊆ Y (N+1) := by
    apply closedBall_subset_closedBall
    change target ≤ r-step+((N+1:ℕ):ℝ)*step
    push_cast
    change target-r ≤ (N:ℝ)*step at hhi
    linarith
  have hC' := (hC.mono_target hne hfinal).image (fun x : Ambient d => center+x)
    (add_right_injective _)
  refine ⟨hs,hsr,C.image (fun x => center+x) (add_right_injective _),by simpa using hlen,?_,?_,?_⟩
  · simpa [Y,a,image_closedBall_translate] using hC'
  · intro L hL j
    obtain ⟨L',hL',rfl⟩ := List.mem_map.mp hL
    exact (hg L' hL' j).translate center
  · intro x
    have h := siteActivity_image C (fun y : Ambient d => center+y) (add_right_injective _) (x-center)
    rw [show center+(x-center) = x by abel] at h
    rw [h]
    exact hact _

end ExtendibilityPaper.SectionTen
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionTen.siteActivity_pullback,
      ``ExtendibilityPaper.SectionTen.round_preparation_sequential_circuit] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
