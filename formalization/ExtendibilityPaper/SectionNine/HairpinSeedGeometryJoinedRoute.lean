import ExtendibilityPaper.SectionNine.HairpinJoinedWindow
import ExtendibilityPaper.Quantum.ImmersedSourceEmbedding

/-! An exact register on the joined material source. The marked part in
the physical tube uses physical coordinates. Every other proximal sheet
retains its occurrence in the terminal seed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
open Set
namespace ExtendibilityPaper.SectionNine.HairpinSeedGeometry.JoinedRoute
open HairpinJoin SectionEight ImmersedConstraints
variable {d : ℕ} {H : AmbientSpinSystem (Hairpin.Ambient d)}
variable {M P : Type*} [TopologicalSpace M] [TopologicalSpace P]
variable (s : Source H M) (Q : Set M) (tube : Set (Hairpin.Ambient d)) {a b : ℝ} (he : InjOn s.map Q) (ha : 0<a) (hab : a≤b)
variable (t : Source H P) (ι : SourceEmbedding (proximalSource s Q tube b) t)
local notation "l" => toProximal s Q tube a b
local notation "k" => toDistal s Q tube a b he

def marked (x : proximal s Q tube b) : Prop := x.val∈Q ∧ s.map x.val∈tube

def leftRoute (x : proximal s Q tube b) : P ⊕ Hairpin.Ambient d := by
  classical
  exact if marked s Q tube x then Sum.inr (s.map x.val) else Sum.inl (ι.map x)

private theorem agree (z : overlap s Q tube a b) :
    leftRoute s Q tube t ι (l z)=Sum.inr (k z).val := by
  have h : marked s Q tube (l z) := z.property.1
  unfold leftRoute; rw [if_pos h]; rfl

def point : Glued l k → P⊕Hairpin.Ambient d := Glued.physicalMap l k (leftRoute s Q tube t ι)
  (fun y => Sum.inr y.val) (agree s Q tube he t ι)

theorem left_unmarked (x : proximal s Q tube b) (hx : ¬marked s Q tube x) :
    point s Q tube he t ι (Glued.left l k x)=Sum.inl (ι.map x) := by
  change leftRoute s Q tube t ι x=_; simp [leftRoute,hx]

theorem left_marked (x : proximal s Q tube b) (hx : marked s Q tube x) :
    point s Q tube he t ι (Glued.left l k x)=Sum.inr (s.map x.val) := by
  change leftRoute s Q tube t ι x=_; simp [leftRoute,hx]

theorem right (y : distal tube a) :
    point s Q tube he t ι (Glued.right l k y)=Sum.inr y.val := rfl

include ha hab in
private theorem left_right (x : proximal s Q tube b) (y : distal tube a)
    (hx : marked s Q tube x) (eq : s.map x.val=y.val) : Glued.left l k x=Glued.right l k y := by
  have hb : s.map x.val 0≤b := by
    rcases x.property with h|h
    · exact h.trans (ha.le.trans hab)
    · exact h.2
  apply (Glued.left_eq_right_iff l k).mpr
  exact ⟨⟨x.val,hx,eq ▸ y.property.2,hb⟩,Subtype.ext rfl,Subtype.ext eq⟩

include ha hab in
theorem point_injective : Function.Injective (point (a:=a) s Q tube he t ι) := by
  intro u v
  induction u using Quotient.inductionOn with | _ u => _
  induction v using Quotient.inductionOn with | _ v => _
  rcases u with x|x <;> rcases v with y|y
  · intro e
    change leftRoute s Q tube t ι x=leftRoute s Q tube t ι y at e
    unfold leftRoute at e
    split at e <;> split at e
    · rename_i hx hy
      exact congrArg (Glued.left l k) (Subtype.ext (he hx.1 hy.1 (Sum.inr.inj e)))
    · contradiction
    · contradiction
    · exact congrArg (Glued.left l k) (ι.injective (Sum.inl.inj e))
  · intro e
    change leftRoute s Q tube t ι x=Sum.inr y.val at e
    unfold leftRoute at e
    split at e
    · rename_i hx; exact left_right s Q tube he ha hab x y hx (Sum.inr.inj e)
    · contradiction
  · intro e
    change Sum.inr x.val=leftRoute s Q tube t ι y at e
    unfold leftRoute at e
    split at e
    · rename_i hy; exact (left_right s Q tube he ha hab y x hy (Sum.inr.inj e.symm)).symm
    · contradiction
  · intro e
    exact congrArg (Glued.right l k) (Subtype.ext (Sum.inr.inj e))

local notation "f" => Glued.physicalMap l k (fun x : proximal s Q tube b => s.map x.val)
  (fun y : distal tube a => y.val) (fun _ => rfl)

theorem point_physical (x : Glued l k) : Sum.elim t.map id (point s Q tube he t ι x)=f x := by
  induction x using Quotient.inductionOn with | _ x => _
  rcases x with u|v
  · change Sum.elim t.map id (leftRoute s Q tube t ι u)=s.map u.val
    unfold leftRoute
    split
    · rfl
    · exact ι.physical _
  · rfl

end ExtendibilityPaper.SectionNine.HairpinSeedGeometry.JoinedRoute
open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.JoinedRoute.point_injective,
      ``ExtendibilityPaper.SectionNine.HairpinSeedGeometry.JoinedRoute.point_physical] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
