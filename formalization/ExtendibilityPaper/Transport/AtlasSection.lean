import ExtendibilityPaper.Transport.AtlasQuantum

/-! The retained atlas path action carries an actual fiber section whenever
its original chart comparisons carry that section on the path's region. -/
noncomputable section
namespace ExtendibilityPaper.Transport.AtlasTransport
open scoped unitInterval
universe u v w
variable {X : Type u} [TopologicalSpace X] {F : X→Type v} {ι : Type w}
variable (L : AtlasTransport X F ι) {Y : Set X}
variable (sec : ∀x, x∈Y → F x)
variable (hsec : ∀c x y (hx : x∈Y) (hy : y∈Y)
  (hxc : x∈L.domain c) (hyc : y∈L.domain c), L.identify c hxc hyc (sec x hx)=sec y hy)

include hsec in
theorem intervalSequence_section (γ : C(unitInterval,X)) (hγ : ∀t,γ t∈Y)
    (t : ℕ→unitInterval) (hm : Monotone t)
    (hc : ∀n,L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0)=a) (hb : γ (t n)=b) (hya : a∈Y) (hyb : b∈Y) :
    L.intervalSequence γ t hm hc n ha hb (sec a hya)=sec b hyb := by
  subst a b
  change sequenceEquiv (fun i => L.segment γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n
    (sec (γ (t 0)) hya)=sec (γ (t n)) hyb
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sequenceEquiv_succ,Equiv.trans_apply,ih (hγ (t n))]
    exact hsec (hc n).choose _ _ _ _ _ _

include hsec in
/-- No subdivision or channel is chosen anew. -/
theorem pathAction_section {a b : X} (p : Path a b) (hp : ∀t,p t∈Y)
    (ha : a∈Y) (hb : b∈Y) : L.pathAction p (sec a ha)=sec b hb := by
  rw [L.pathAction_eq p (L.subdivision p.toContinuousMap)]
  exact L.intervalSequence_section sec hsec p.toContinuousMap hp _ _ _ _ _ _ ha hb
end ExtendibilityPaper.Transport.AtlasTransport
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Transport.AtlasTransport.intervalSequence_section,
    ``ExtendibilityPaper.Transport.AtlasTransport.pathAction_section] do
    unless (←getEnv).contains decl do throwError "Missing required declaration {decl}"
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
