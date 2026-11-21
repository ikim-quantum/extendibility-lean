import ExtendibilityPaper.SectionNine.BridgeFramePlacement
import ExtendibilityPaper.SectionNine.BridgeFrameMaterialRoundify

/-! One smooth whole-space isotopy matches an arbitrary pair of separated
material annuli to a second pair, while matching the chosen attaching
centers and preserving the full filling clearance. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d]
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace d) M']
  {N N' : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [TopologicalSpace N'] [ChartedSpace (Ambient (d-1)) N']
  {f : ImmersedRegion d M N} {f' : ImmersedRegion d M' N'}

def MarkedAnnularEnd.profile (a : MarkedAnnularEnd f) (n : RoundBall.Boundary d) : MaterialEndProfile d :=
  ⟨a.outer.image,range a.annulus.map,a.annulus.map (n,0)⟩

private theorem mark_and_round (a : MarkedAnnularEnd f) (n : RoundBall.Boundary d) :
    ∃ (H : ℝ → Ambient d ≃ₘ[ℝ] Ambient d) (e : RoundMarkedEnd d),
      ContDiff ℝ ∞ (fun z : ℝ × Ambient d => H z.1 z.2) ∧ (∀ x, H 0 x=x) ∧
      (∀ t, H t '' a.outer.image⊆a.outer.image) ∧ EndProfileMatch (H 1) (a.profile n) e.profile := by
  obtain ⟨H,c,r,hr,hs,_,h₀,hconf,hF,hS,_,hf,_,_⟩ :=
    RoundShellStraightening.exists_confined_material_annulus a.annulus a.embedded a.outer a.contained a.outer_face
  have hmark : H 1 (a.annulus.map (n,0))∈sphere c (r/2) := hf ▸ mem_range_self n
  let e : RoundMarkedEnd d := ⟨c,r,hr,_,hmark⟩
  exact ⟨H,e,hs,h₀,hconf,⟨hF,by change H 1 '' range a.annulus.map=_; rwa [range_comp] at hS,rfl⟩⟩

private theorem match_on_fill (a : MarkedAnnularEnd f) (n : RoundBall.Boundary d) (e : RoundMarkedEnd d)
    (A H : Ambient d ≃ₘ[ℝ] Ambient d) (he : EqOn A H a.outer.image)
    (h : EndProfileMatch H (a.profile n) e.profile) : EndProfileMatch A (a.profile n) e.profile :=
  ⟨he.image_eq.trans h.filling,(he.mono a.contained).image_eq.trans h.shell,
    (he (a.contained (mem_range_self (n,0)))).trans h.mark⟩

/-- Each arbitrary smooth marked pair admits a single ambient
roundification, including its full material tube, at positive clearance. -/
theorem roundify_separated_pair (a b : MarkedAnnularEnd f) (n m : RoundBall.Boundary d)
    {δ : ℝ} (hδ : 0<δ) (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y) :
    ∃ e v : RoundMarkedEnd d, Nonempty (AmbientPairPlacement (a.profile n) (b.profile m) e.profile v.profile δ) := by
  obtain ⟨H,e,hH,hH₀,hconf,h⟩ := mark_and_round a n
  obtain ⟨J,v,hJ,hJ₀,hconf',h'⟩ := mark_and_round b m
  have hdis : Disjoint a.outer.image b.outer.image := disjoint_left.mpr (fun x hx hy =>
    (not_le_of_gt hδ) (by simpa using hsep x hx x hy))
  obtain ⟨A,hA,hA₀,htrack⟩ := simultaneous_tracking H J
    (isCompact_range a.outer.map.contMDiff.continuous) (isCompact_range b.outer.map.contMDiff.continuous)
    hH hJ (fun t _ => hdis.mono (hconf t) (hconf' t))
  have hL (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (A t) (H t) a.outer.image :=
    fun x hx => by simpa only [hH₀] using (htrack t ht).1 x hx
  have hR (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (A t) (J t) b.outer.image :=
    fun x hx => by simpa only [hJ₀] using (htrack t ht).2 x hx
  have h1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨e,v,⟨⟨A,hA,hA₀,match_on_fill a n e _ _ (hL 1 h1) h,
    match_on_fill b m v _ _ (hR 1 h1) h',?_⟩⟩⟩
  intro t ht
  change ∀ x∈A t '' a.outer.image, ∀ y∈A t '' b.outer.image, _
  rw [(hL t ht).image_eq,(hR t ht).image_eq]
  exact fun x hx y hy => hsep _ (hconf _ hx) _ (hconf' _ hy)

/-- Both filled balls, both occupied annuli and the two specified inner
points are matched from raw material annuli on arbitrary sources. Every
intermediate spatial map is a *single* global smooth diffeomorphism. -/
theorem place_material_annuli (hd : 2≤d) (a b : MarkedAnnularEnd f) (a' b' : MarkedAnnularEnd f')
    (n m n' m' : RoundBall.Boundary d) {δ : ℝ} (hδ : 0<δ)
    (hsep : ∀ x∈a.outer.image, ∀ y∈b.outer.image, δ≤dist x y)
    (hsep' : ∀ x∈a'.outer.image, ∀ y∈b'.outer.image, δ≤dist x y) :
    Nonempty (AmbientPairPlacement (a.profile n) (b.profile m) (a'.profile n') (b'.profile m') δ) := by
  obtain ⟨e,v,⟨P⟩⟩ := roundify_separated_pair a b n m hδ hsep
  obtain ⟨e',v',⟨Q⟩⟩ := roundify_separated_pair a' b' n' m' hδ hsep'
  have hs (e v : RoundMarkedEnd d) {a b : MaterialEndProfile d}
      (T : AmbientPairPlacement a b e.profile v.profile δ) :
      ∀ x∈e.filled, ∀ y∈v.filled, δ≤dist x y := by
    change ∀ x∈e.profile.filling, ∀ y∈v.profile.filling, _
    rw [←T.first.filling,←T.last.filling]
    exact T.clearance 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨J⟩ := round_pair_placement hd e v e' v' hδ (hs _ _ P) (hs _ _ Q)
  exact ⟨(P.trans J).trans Q.symm⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
