import ExtendibilityPaper.SectionNine.BridgeFrameJoin
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialPlacement

/-! Real-time regular material paths with jointly smooth ambient maps
carrying both complete marked ends throughout chronological composition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]

structure TrackedMaterialPath (f : ImmersedRegion d M N) (U V : Set M) (F D : Set (Ambient d)) (δ : ℝ) where
  region : ℝ → ImmersedRegion d M N
  first : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  last : ℝ → Ambient d ≃ₘ[ℝ] Ambient d
  boundary : ∀ t, (region t).boundary=f.boundary
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : ℝ × M => (region z.1).map z.2)
  first_smooth : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => first z.1 z.2)
  last_smooth : ContDiff ℝ ∞ (fun z : ℝ × Ambient d => last z.1 z.2)
  start : ∀ x, (region 0).map x=f.map x
  first_start : ∀ x, first 0 x=x
  last_start : ∀ x, last 0 x=x
  at_first : ∀ t x, x∈U → (region t).map x=first t (f.map x)
  at_last : ∀ t x, x∈V → (region t).map x=last t (f.map x)
  gap : ∀ t∈Icc (0:ℝ) 1, ∀ x∈first t '' F, ∀ y∈last t '' D, δ≤dist x y

namespace TrackedMaterialPath
variable {f : ImmersedRegion d M N} {U V : Set M} {F D F' D' : Set (Ambient d)} {δ : ℝ}

def ambient (f : ImmersedRegion d M N) (U V : Set M) {a b c e : MaterialEndProfile d}
    (P : AmbientPairPlacement a b c e δ) : TrackedMaterialPath f U V a.filling b.filling δ :=
  ⟨fun t => f.postcompose (P.motion t),P.motion,P.motion,fun _ => rfl,
    f.contMDiff_postcompose_family _ P.smooth,P.smooth,P.smooth,fun x => P.start (f.map x),P.start,P.start,
    fun _ _ _ => rfl,fun _ _ _ => rfl,P.clearance⟩

/-- Match the next material starting map and its two physical fillings
to the actual endpoint. Both cap tracks are composed as smooth ambient
isotopies, so their marked disk maps are jointly continuous in real time. -/
def append (P : TrackedMaterialPath f U V F D δ) {g : ImmersedRegion d M N}
    (Q : TrackedMaterialPath g U V F' D' δ) (hb : g.boundary=f.boundary)
    (hm : ∀ x, (P.region 1).map x=g.map x) (hF : P.first 1 '' F=F') (hD : P.last 1 '' D=D') :
    TrackedMaterialPath f U V F D δ := by
  let a := firstJoinClock
  let b := lastJoinClock
  have ha : ContDiff ℝ ∞ a := by change ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3*t)); fun_prop
  have hb' : ContDiff ℝ ∞ b := by change ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (3*t-2)); fun_prop
  have a1 {t : ℝ} (ht : ¬t≤1/2) : a t=1 := Real.smoothTransition.one_of_one_le (by linarith)
  have b0 {t : ℝ} (ht : t≤1/2) : b t=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have a0 : a 0=0 := by norm_num [a,firstJoinClock]
  have ba0 : b 0=0 := by norm_num [b,lastJoinClock]
  let H (t : ℝ) := (P.first (a t)).trans (Q.first (b t))
  let J (t : ℝ) := (P.last (a t)).trans (Q.last (b t))
  let p := joinedMaterialPath P.region Q.region
  have hp : ∀ t, p t=if t≤1/2 then P.region (a t) else Q.region (b t) := fun _ => rfl
  have track (K L : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (S : Set M)
      (hk : ∀ t x, x∈S → (P.region t).map x=K t (f.map x))
      (hl : ∀ t x, x∈S → (Q.region t).map x=L t (g.map x)) (hz : ∀ x, L 0 x=x)
      (t : ℝ) (x : M) (hx : x∈S) : (p t).map x=L (b t) (K (a t) (f.map x)) := by
    rw [hp]; split_ifs with ht
    · rw [b0 ht,hz,hk _ _ hx]
    · rw [a1 ht,←hk 1 x hx,hm,hl _ _ hx]
  refine ⟨p,H,J,?_,smooth_joinedMaterialPath _ _ P.smooth Q.smooth (fun x => (hm x).trans (Q.start x).symm),
    Q.first_smooth.comp ((hb'.comp contDiff_fst).prodMk (P.first_smooth.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))),
    Q.last_smooth.comp ((hb'.comp contDiff_fst).prodMk (P.last_smooth.comp ((ha.comp contDiff_fst).prodMk contDiff_snd))),
    ?_,?_,?_,track _ _ _ P.at_first Q.at_first Q.first_start,track _ _ _ P.at_last Q.at_last Q.last_start,?_⟩
  · intro t; rw [hp]; split_ifs
    · exact P.boundary _
    · exact (Q.boundary _).trans hb
  · intro x; rw [hp,ite_eq_left (by norm_num),a0,P.start]
  · intro x; change Q.first (b 0) (P.first (a 0) x)=x; rw [ba0,a0,P.first_start,Q.first_start]
  · intro x; change Q.last (b 0) (P.last (a 0) x)=x; rw [ba0,a0,P.last_start,Q.last_start]
  · intro t _
    change ∀ x∈(Q.first (b t) ∘ P.first (a t)) '' F, ∀ y∈(Q.last (b t) ∘ P.last (a t)) '' D, _
    by_cases ht : t≤1/2
    · rw [b0 ht,show (Q.first 0 : Ambient d → Ambient d)=id from funext Q.first_start,
        show (Q.last 0 : Ambient d → Ambient d)=id from funext Q.last_start,id_comp,id_comp]
      exact P.gap _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    · rw [a1 ht,image_comp,image_comp,hF,hD]
      exact Q.gap _ ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

end TrackedMaterialPath
end ExtendibilityPaper.SectionNine.BridgeFrame
