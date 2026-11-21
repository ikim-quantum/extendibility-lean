import ExtendibilityPaper.Transport.AtlasQuantum
import ExtendibilityPaper.Quantum.Ancilla

/-!
# Spectator naturality of the retained physical path channels

The joint atlas uses the same cover and chart channels tensored with the
spectator identity. The resulting path channels are exactly the ancilla
extensions of the original path channels, on all ambient operators.
-/
noncomputable section
namespace ExtendibilityPaper.Transport
open scoped unitInterval

private theorem channel_ext {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] {Φ Ψ : QChannel B C}
    (h : Φ.toLinearMap = Ψ.toLinearMap) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  rfl

theorem channel_ancilla_id (A B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] :
    (QChannel.id : QChannel B B).ancilla A = (QChannel.id : QChannel (A × B) (A × B)) :=
  channel_ext Matrix.idTensorMapLM_id

theorem channel_ancilla_comp (A : Type*) [Fintype A] [DecidableEq A]
    {B C D : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] (Ψ : QChannel C D) (Φ : QChannel B C) :
    (Ψ.comp Φ).ancilla A = (Ψ.ancilla A).comp (Φ.ancilla A) :=
  channel_ext (Matrix.idTensorMapLM_comp Φ.toLinearMap Ψ.toLinearMap)

section Sequence
variable (A : Type*) [Fintype A] [DecidableEq A]
variable {B : ℕ → Type*} [∀ n,Fintype (B n)] [∀ n,DecidableEq (B n)]
variable {S : ∀ n,StateSet (B n)} {SA : ∀ n,StateSet (A × B n)}
variable (R : ∀ n,ChannelIso (S n) (S (n+1)))
variable (RA : ∀ n,ChannelIso (SA n) (SA (n+1)))

theorem sequenceComparison_forward_ancilla
    (hR : ∀ n,(RA n).forward = (R n).forward.ancilla A) (n : ℕ) :
    (sequenceComparison RA n).forward = (sequenceComparison R n).forward.ancilla A := by
  induction n with
  | zero => exact (channel_ancilla_id A (B 0)).symm
  | succ n ih =>
    change (RA n).forward.comp (sequenceComparison RA n).forward =
      ((R n).forward.comp (sequenceComparison R n).forward).ancilla A
    rw [hR,ih,channel_ancilla_comp]

theorem sequenceComparison_backward_ancilla
    (hR : ∀ n,(RA n).backward = (R n).backward.ancilla A) (n : ℕ) :
    (sequenceComparison RA n).backward = (sequenceComparison R n).backward.ancilla A := by
  induction n with
  | zero => exact (channel_ancilla_id A (B 0)).symm
  | succ n ih =>
    change (sequenceComparison RA n).backward.comp (RA n).backward =
      ((sequenceComparison R n).backward.comp (R n).backward).ancilla A
    rw [hR,ih,channel_ancilla_comp]
end Sequence

private theorem chosen_chart_eq {ι : Type*} {P Q : ι → Prop}
    (hPQ : P = Q) (hP : ∃ c,P c) (hQ : ∃ c,Q c) : hP.choose = hQ.choose := by
  subst Q
  rfl

private theorem chosen_subdivision_time_eq {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U V : ι → Set X) (hUV : U = V) (hU : ∀ c,IsOpen (U c)) (hV : ∀ c,IsOpen (V c))
    (hUc : ∀ x,∃ c,x ∈ U c) (hVc : ∀ x,∃ c,x ∈ V c) (γ : C(unitInterval,X)) :
    (Classical.choice (atlasSubdivision_nonempty U hU hUc γ)).time =
      (Classical.choice (atlasSubdivision_nonempty V hV hVc γ)).time := by
  subst V
  rfl

private theorem chosen_subdivision_length_eq {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U V : ι → Set X) (hUV : U = V) (hU : ∀ c,IsOpen (U c)) (hV : ∀ c,IsOpen (V c))
    (hUc : ∀ x,∃ c,x ∈ U c) (hVc : ∀ x,∃ c,x ∈ V c) (γ : C(unitInterval,X)) :
    (Classical.choice (atlasSubdivision_nonempty U hU hUc γ)).length =
      (Classical.choice (atlasSubdivision_nonempty V hV hVc γ)).length := by
  subst V
  rfl

namespace AtlasTransport
variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable {B : X → Type*} [∀ x,Fintype (B x)] [∀ x,DecidableEq (B x)]
variable (A : Type*) [Fintype A] [DecidableEq A]
variable {S : ∀ x,StateSet (B x)} {SA : ∀ x,StateSet (A × B x)}
variable (L : AtlasTransport X (fun x => S x) ι) (LA : AtlasTransport X (fun x => SA x) ι)
variable (hDomain : LA.domain = L.domain)
variable (R : ∀ c x y,x ∈ L.domain c → y ∈ L.domain c → ChannelIso (S x) (S y))
variable (RA : ∀ c x y,x ∈ LA.domain c → y ∈ LA.domain c → ChannelIso (SA x) (SA y))

include hDomain

theorem segmentComparison_forward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).forward = (R c x y hx hy).forward.ancilla A)
    (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) (hA : LA.Covered γ a b) :
    (LA.segmentComparison RA γ a b hab hA).forward =
      (L.segmentComparison R γ a b hab h).forward.ancilla A := by
  have hc : hA.choose = h.choose := chosen_chart_eq (by rw [hDomain]) hA h
  simp only [segmentComparison, hc]
  exact hR _ _ _ _ _ _ _

theorem segmentComparison_backward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).backward = (R c x y hx hy).backward.ancilla A)
    (γ : C(unitInterval,X)) (a b : unitInterval) (hab : a ≤ b)
    (h : L.Covered γ a b) (hA : LA.Covered γ a b) :
    (LA.segmentComparison RA γ a b hab hA).backward =
      (L.segmentComparison R γ a b hab h).backward.ancilla A := by
  have hc : hA.choose = h.choose := chosen_chart_eq (by rw [hDomain]) hA h
  simp only [segmentComparison, hc]
  exact hR _ _ _ _ _ _ _

theorem intervalComparison_forward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).forward = (R c x y hx hy).forward.ancilla A)
    (γ : C(unitInterval,X)) (t : ℕ → unitInterval) (hm : Monotone t)
    (hc : ∀ n,L.Covered γ (t n) (t (n+1)))
    (hcA : ∀ n,LA.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) :
    (LA.intervalComparison RA γ t hm hcA n ha hb).forward =
      (L.intervalComparison R γ t hm hc n ha hb).forward.ancilla A := by
  subst a b
  exact sequenceComparison_forward_ancilla A _ _
    (fun i => L.segmentComparison_forward_ancilla A LA hDomain R RA hR γ (t i) (t (i+1)) (hm i.le_succ) (hc i) (hcA i)) n

theorem intervalComparison_backward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).backward = (R c x y hx hy).backward.ancilla A)
    (γ : C(unitInterval,X)) (t : ℕ → unitInterval) (hm : Monotone t)
    (hc : ∀ n,L.Covered γ (t n) (t (n+1)))
    (hcA : ∀ n,LA.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b) :
    (LA.intervalComparison RA γ t hm hcA n ha hb).backward =
      (L.intervalComparison R γ t hm hc n ha hb).backward.ancilla A := by
  subst a b
  exact sequenceComparison_backward_ancilla A _ _
    (fun i => L.segmentComparison_backward_ancilla A LA hDomain R RA hR γ (t i) (t (i+1)) (hm i.le_succ) (hc i) (hcA i)) n

theorem subdivision_time_eq (γ : C(unitInterval,X)) :
    (LA.subdivision γ).time = (L.subdivision γ).time :=
  chosen_subdivision_time_eq _ _ hDomain LA.isOpen_domain L.isOpen_domain LA.covers L.covers γ

theorem subdivision_length_eq (γ : C(unitInterval,X)) :
    (LA.subdivision γ).length = (L.subdivision γ).length :=
  chosen_subdivision_length_eq _ _ hDomain LA.isOpen_domain L.isOpen_domain LA.covers L.covers γ

/-- The actual joint forward path channel is the identity spectator
extension of the physical channel fixed before that spectator. -/
theorem pathComparison_forward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).forward = (R c x y hx hy).forward.ancilla A)
    {a b : X} (p : Path a b) :
    (LA.pathComparison RA p).forward = (L.pathComparison R p).forward.ancilla A := by
  unfold pathComparison
  dsimp only
  simp only [L.subdivision_time_eq A LA hDomain, L.subdivision_length_eq A LA hDomain]
  exact L.intervalComparison_forward_ancilla A LA hDomain R RA hR _ _ _ _ _ _ _ _

/-- The same identity holds for the retained physical backward channel. -/
theorem pathComparison_backward_ancilla
    (hR : ∀ c x y hx hy hxA hyA,
      (RA c x y hxA hyA).backward = (R c x y hx hy).backward.ancilla A)
    {a b : X} (p : Path a b) :
    (LA.pathComparison RA p).backward = (L.pathComparison R p).backward.ancilla A := by
  unfold pathComparison
  dsimp only
  simp only [L.subdivision_time_eq A LA hDomain, L.subdivision_length_eq A LA hDomain]
  exact L.intervalComparison_backward_ancilla A LA hDomain R RA hR _ _ _ _ _ _ _ _

end AtlasTransport
end ExtendibilityPaper.Transport

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Transport.sequenceComparison_forward_ancilla,
      ``ExtendibilityPaper.Transport.sequenceComparison_backward_ancilla,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathComparison_forward_ancilla,
      ``ExtendibilityPaper.Transport.AtlasTransport.pathComparison_backward_ancilla] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
