import ExtendibilityPaper.SectionNine.FilledDiskIsotopy
import ExtendibilityPaper.SectionNine.SeparatedBalls
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! Paths of ordered pairs of smoothly filled disks with prescribed clearance.
The topology on the compact physical regions is the Vietoris topology. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.BridgeDisk
open Geometry Set Metric Topology TopologicalSpace
open scoped unitInterval Manifold ContDiff
variable {d : ℕ} [NeZero d]

private def compactSlice {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (f : T × X → Y) (hf : Continuous f) (t : T) :
    Compacts Y := (({t} : Compacts T) ×ˢ (⊤ : Compacts X)).map f hf

private theorem compactSlice_continuous {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (f : T × X → Y) (hf : Continuous f) :
    Continuous (compactSlice f hf) :=
  hf.compacts_map.comp (Compacts.continuous_prod.comp (Compacts.continuous_singleton.prodMk continuous_const))

private theorem coe_compactSlice {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] (f : T × X → Y) (hf : Continuous f) (t : T) :
    (compactSlice f hf t : Set Y) = range (fun x => f (t,x)) := by
  ext z
  change z ∈ f '' (({t} : Set T) ×ˢ (univ : Set X)) ↔ _
  constructor
  · rintro ⟨⟨v,x⟩,⟨rfl : v = t,_⟩,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(t,x),⟨rfl,trivial⟩,rfl⟩

def filledCompact (F : SmoothDiskEmbedding d) : Compacts (Ambient d) :=
  ⟨F.image,isCompact_range F.map.contMDiff.continuous⟩

def filledPairs (d : ℕ) [NeZero d] (δ : ℝ) : Set (Compacts (Ambient d) × Compacts (Ambient d)) :=
  {p | (∃ F : SmoothDiskEmbedding d, p.1 = filledCompact F) ∧
       (∃ G : SmoothDiskEmbedding d, p.2 = filledCompact G) ∧
       ∀ x ∈ p.1, ∀ y ∈ p.2, δ ≤ dist x y}

private abbrev BallData (d : ℕ) := (Ambient d × ℝ) × (Ambient d × ℝ)

private def roundParam (p : (Ambient d × ℝ) × RoundBall.Source d) : Ambient d :=
  p.1.1 + p.1.2 • p.2.val

omit [NeZero d] in
private theorem continuous_roundParam : Continuous (roundParam (d := d)) := by
  unfold roundParam
  fun_prop

private def roundRegion := compactSlice (roundParam (d := d)) continuous_roundParam

private theorem roundRegion_eq (c : Ambient d) {r : ℝ} (hr : 0 < r) :
    roundRegion (c,r) = filledCompact (SmoothDiskEmbedding.round c r hr) := by
  apply SetLike.coe_injective
  exact coe_compactSlice _ _ _

private def roundPairRegion (p : BallData d) := (roundRegion p.1,roundRegion p.2)

private theorem continuous_roundPairRegion : Continuous (roundPairRegion (d := d)) :=
  ((compactSlice_continuous _ continuous_roundParam).comp continuous_fst).prodMk
    ((compactSlice_continuous _ continuous_roundParam).comp continuous_snd)

omit [NeZero d] in
private theorem centers_of_clearance {c e : Ambient d} {a b δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ : 0 < δ)
    (h : ∀ x ∈ closedBall c a, ∀ y ∈ closedBall e b, δ ≤ dist x y) :
    a + b + δ ≤ dist c e := by
  have hdis : Disjoint (ball c (δ+a)) (closedBall e b) := by
    rw [Set.disjoint_left]
    intro y hy hye
    obtain ⟨x,hx,hxy⟩ := exists_dist_le_lt ha hδ (by simpa [dist_comm] using (mem_ball.mp hy) : dist c y < δ+a)
    exact hxy.not_ge (h x (mem_closedBall.mpr (by rwa [dist_comm])) y hye)
  linarith [(disjoint_ball_closedBall_iff (add_pos_of_pos_of_nonneg hδ ha) hb).mp hdis]

private theorem roundify_pair (F G : SmoothDiskEmbedding d) (δ : ℝ)
    (hsep : ∀ x ∈ F.image, ∀ y ∈ G.image, δ ≤ dist x y) :
    ∃ p : BallData d, 0 < p.1.2 ∧ 0 < p.2.2 ∧
      (0 < δ → p.1.2 + p.2.2 + δ ≤ dist p.1.1 p.2.1) ∧
      JoinedIn (filledPairs d δ) (filledCompact F,filledCompact G) (roundPairRegion p) := by
  obtain ⟨H,a,ha,hH,h0,hsub,h1⟩ := exists_filledDisk_isotopy F
  obtain ⟨K,b,hb,hK,k0,ksub,k1⟩ := exists_filledDisk_isotopy G
  let p : BallData d := ((F.map center,a),(G.map center,b))
  refine ⟨p,ha,hb,fun hδ => centers_of_clearance ha.le hb.le hδ ?_,?_⟩
  · intro x hx y hy
    exact hsep x (hsub 1 (h1.symm ▸ hx)) y (ksub 1 (k1.symm ▸ hy))
  let u := compactSlice (fun z : I × RoundBall.Source d => (H z.1).map z.2) hH
  let v := compactSlice (fun z : I × RoundBall.Source d => (K z.1).map z.2) hK
  have hu (t : I) : u t = filledCompact (H t) := SetLike.coe_injective (coe_compactSlice _ _ _)
  have hv (t : I) : v t = filledCompact (K t) := SetLike.coe_injective (coe_compactSlice _ _ _)
  refine ⟨⟨⟨fun t => (u t,v t),(compactSlice_continuous _ hH).prodMk (compactSlice_continuous _ hK)⟩,?_,?_⟩,?_⟩
  · exact Prod.ext ((hu 0).trans (SetLike.coe_injective (congrArg range (funext h0))))
      ((hv 0).trans (SetLike.coe_injective (congrArg range (funext k0))))
  · apply Prod.ext
    · exact (hu 1).trans ((SetLike.coe_injective (h1.trans (SmoothDiskEmbedding.round_image _ _ ha).symm)).trans (roundRegion_eq _ ha).symm)
    · exact (hv 1).trans ((SetLike.coe_injective (k1.trans (SmoothDiskEmbedding.round_image _ _ hb).symm)).trans (roundRegion_eq _ hb).symm)
  · intro t
    refine ⟨⟨H t,hu t⟩,⟨K t,hv t⟩,?_⟩
    change ∀ x ∈ u t, ∀ y ∈ v t, δ ≤ dist x y
    rw [hu,hv]
    exact fun x hx y hy => hsep x (hsub t hx) y (ksub t hy)

/-- The full filled-ball configuration in the clearance clause of Lemma 9.4,
including equality at the prescribed clearance and the case of zero clearance. -/
theorem joined_filledPairs (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 ≤ δ)
    {P Q : Compacts (Ambient d) × Compacts (Ambient d)}
    (hP : P ∈ filledPairs d δ) (hQ : Q ∈ filledPairs d δ) : JoinedIn (filledPairs d δ) P Q := by
  obtain ⟨⟨F,hF⟩,⟨G,hG⟩,hp⟩ := hP
  obtain ⟨⟨U,hU⟩,⟨V,hV⟩,hq⟩ := hQ
  rw [hF,hG] at hp
  rw [hU,hV] at hq
  obtain ⟨p,hpa,hpb,hpc,hpath⟩ := roundify_pair F G δ hp
  obtain ⟨q,hqa,hqb,hqc,hqpath⟩ := roundify_pair U V δ hq
  rw [show P = (filledCompact F, filledCompact G) from Prod.ext hF hG,
    show Q = (filledCompact U, filledCompact V) from Prod.ext hU hV]
  apply hpath.trans
  apply JoinedIn.trans _ hqpath.symm
  let Pos : Set (Ambient d × ℝ) := univ ×ˢ Ioi 0
  let good := (Pos ×ˢ Pos) ∩ {z : BallData d | 0 < δ → z.1.2 + z.2.2 + δ ≤ dist z.1.1 z.2.1}
  have hmid : JoinedIn good p q := by
    by_cases hdlt : 0 < δ
    · let r := min (min p.1.2 p.2.2) (min q.1.2 q.2.2)
      have hr : 0 < r := lt_min (lt_min hpa hpb) (lt_min hqa hqb)
      have hm := joined_roundPairs hd hδ hr (p:=p) (q:=q)
        ⟨(min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),hpc hdlt⟩
        ⟨(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),hqc hdlt⟩
      exact hm.mono (fun _ hz => ⟨⟨⟨trivial,hr.trans_le hz.1⟩,⟨trivial,hr.trans_le hz.2.1⟩⟩,fun _ => hz.2.2⟩)
    · have hc : Convex ℝ Pos := convex_univ.prod (convex_Ioi _)
      have hpp : p ∈ Pos ×ˢ Pos := ⟨⟨trivial,hpa⟩,⟨trivial,hpb⟩⟩
      have hqq : q ∈ Pos ×ˢ Pos := ⟨⟨trivial,hqa⟩,⟨trivial,hqb⟩⟩
      exact ((hc.prod hc).isPathConnected ⟨p,hpp⟩ |>.joinedIn p hpp q hqq).mono
        (fun _ hz => ⟨hz,fun h => (hdlt h).elim⟩)
  apply (hmid.map continuous_roundPairRegion.continuousOn).mono
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨⟨⟨_,ha⟩,⟨_,hb⟩⟩,hc⟩ := hz
  have he := roundRegion_eq z.1.1 ha
  have he' := roundRegion_eq z.2.1 hb
  refine ⟨⟨_,he⟩,⟨_,he'⟩,?_⟩
  intro x hx y hy
  by_cases hpδ : 0 < δ
  · apply point_clearance (p:=z) (r:=0) ⟨ha.le,hb.le,hc hpδ⟩
    · change x ∈ roundRegion z.1 at hx
      rw [he] at hx
      exact (SmoothDiskEmbedding.round_image z.1.1 _ ha) ▸ hx
    · change y ∈ roundRegion z.2 at hy
      rw [he'] at hy
      exact (SmoothDiskEmbedding.round_image z.2.1 _ hb) ▸ hy
  · exact (le_of_not_gt hpδ).trans dist_nonneg

end ExtendibilityPaper.SectionNine.BridgeDisk
