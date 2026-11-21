import ExtendibilityPaper.SectionNine.BridgeFrameRoundAmbient

/-! Composition and reversal of smooth ambient motions of marked cap pairs
without loss of their physical filling clearance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ}

structure MaterialEndProfile (d : ℕ) where
  filling : Set (Ambient d)
  shell : Set (Ambient d)
  mark : Ambient d

def RoundMarkedEnd.profile (a : RoundMarkedEnd d) : MaterialEndProfile d := ⟨a.filled,a.shell,a.mark⟩

structure EndProfileMatch (A : Ambient d ≃ₘ[ℝ] Ambient d) (a b : MaterialEndProfile d) : Prop where
  filling : A '' a.filling=b.filling
  shell : A '' a.shell=b.shell
  mark : A a.mark=b.mark

namespace EndProfileMatch
theorem trans {A B : Ambient d ≃ₘ[ℝ] Ambient d} {a b c : MaterialEndProfile d}
    (h : EndProfileMatch A a b) (h' : EndProfileMatch B b c) : EndProfileMatch (A.trans B) a c := by
  constructor
  · exact (image_comp B A _).trans ((congrArg (B '' ·) h.filling).trans h'.filling)
  · exact (image_comp B A _).trans ((congrArg (B '' ·) h.shell).trans h'.shell)
  · exact (congrArg B h.mark).trans h'.mark

theorem symm {A : Ambient d ≃ₘ[ℝ] Ambient d} {a b : MaterialEndProfile d}
    (h : EndProfileMatch A a b) : EndProfileMatch A.symm b a := by
  have hinv (S : Set (Ambient d)) : A.symm '' (A '' S)=S := by
    rw [←image_comp]
    exact (show (A.symm ∘ A : Ambient d → Ambient d)=id from funext A.symm_apply_apply) ▸ image_id S
  exact ⟨h.filling ▸ hinv _,h.shell ▸ hinv _,h.mark ▸ A.symm_apply_apply _⟩
end EndProfileMatch

structure AmbientPairPlacement (a b c e : MaterialEndProfile d) (δ : ℝ) where
  motion : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  smooth : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => motion z.1 z.2)
  start : ∀ x, motion 0 x=x
  first : EndProfileMatch (motion 1) a c
  last : EndProfileMatch (motion 1) b e
  clearance : ∀ t∈Icc (0:ℝ) 1, ∀ x∈motion t '' a.filling, ∀ y∈motion t '' b.filling, δ≤dist x y

namespace AmbientPairPlacement
variable {a b c e u v : MaterialEndProfile d} {δ : ℝ}

def trans (P : AmbientPairPlacement a b c e δ) (Q : AmbientPairPlacement c e u v δ) :
    AmbientPairPlacement a b u v δ where
  motion t := (P.motion (leadClock t)).trans (Q.motion (frameClock t))
  smooth := Q.smooth.comp ((smooth_frameClock.comp contDiff_fst).prodMk
    (P.smooth.comp ((smooth_leadClock.comp contDiff_fst).prodMk contDiff_snd)))
  start x := by simp [P.start,Q.start]
  first := by simpa using P.first.trans Q.first
  last := by simpa using P.last.trans Q.last
  clearance := by
    intro t _ x hx y hy
    change x∈(Q.motion (frameClock t) ∘ P.motion (leadClock t)) '' a.filling at hx
    change y∈(Q.motion (frameClock t) ∘ P.motion (leadClock t)) '' b.filling at hy
    by_cases ht : t≤1/2
    · have hf : frameClock t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have eq : (Q.motion 0 : Ambient d → Ambient d)=id := funext Q.start
      rw [hf,eq,id_comp] at hx hy
      exact P.clearance _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩ _ hx _ hy
    · have hl : leadClock t=1 := Real.smoothTransition.one_of_one_le (by linarith)
      rw [hl,image_comp,P.first.filling] at hx
      rw [hl,image_comp,P.last.filling] at hy
      exact Q.clearance _ (frameClock_mem _) _ hx _ hy

def symm (P : AmbientPairPlacement a b c e δ) : AmbientPairPlacement c e a b δ where
  motion t := (P.motion 1).symm.trans (P.motion (1-t))
  smooth := P.smooth.comp (((contDiff_const (c:=(1:ℝ))).sub contDiff_fst).prodMk ((P.motion 1).symm.contDiff.comp contDiff_snd))
  start x := by simp
  first := by
    have hh : (P.motion 1).symm.trans (P.motion (1-1))=(P.motion 1).symm := by ext x; simp [P.start]
    rw [hh]; exact P.first.symm
  last := by
    have hh : (P.motion 1).symm.trans (P.motion (1-1))=(P.motion 1).symm := by ext x; simp [P.start]
    rw [hh]; exact P.last.symm
  clearance := by
    intro t ht
    change ∀ x∈(P.motion (1-t) ∘ (P.motion 1).symm) '' c.filling,
      ∀ y∈(P.motion (1-t) ∘ (P.motion 1).symm) '' e.filling, _
    rw [image_comp,image_comp,P.first.symm.filling,P.last.symm.filling]
    exact P.clearance _ ⟨by linarith [ht.2],by linarith [ht.1]⟩

end AmbientPairPlacement

theorem round_pair_placement (hd : 2≤d) (e f e' f' : RoundMarkedEnd d) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈e.filled, ∀ y∈f.filled, δ≤dist x y)
    (hsep' : ∀ x∈e'.filled, ∀ y∈f'.filled, δ≤dist x y) :
    Nonempty (AmbientPairPlacement e.profile f.profile e'.profile f'.profile δ) := by
  obtain ⟨A,hA,h₀,hm,hm',hF,hF',hS,hS',hgap⟩ := place_round_pair_ambient hd e f e' f' hδ hsep hsep'
  exact ⟨⟨A,hA,h₀,⟨hF,hS,hm⟩,⟨hF',hS',hm'⟩,hgap⟩⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
