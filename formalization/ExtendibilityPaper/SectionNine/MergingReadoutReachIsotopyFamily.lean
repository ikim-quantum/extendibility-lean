import ExtendibilityPaper.SectionNine.MergingReadoutReachIsotopy
import ExtendibilityPaper.SectionNine.MergingAsymmetricReadout
import ExtendibilityPaper.Geometry.PositiveStepPropagation

/-! The asymmetric readout regions of Theorem 9.16 over a window of cap
heights `h` and band clearances `m`. Regions at comparable parameters are
nested and close in Hausdorff distance, and all have reach `a/4096`. Their
regularized distance sublevels at one width and kernel are therefore
related by compactly supported ambient diffeomorphisms throughout every
window with a positive margin, and exact roundifiability at a center is
independent of the parameters. No region is shown to be a disk here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging AsymmetricReadout
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
local notation "Γ" => F.boundaryMap '' band i

/-- The physical hypotheses: dimension at least two, a sphere tame at `s`,
rims of reach `s`, caps separated by `s`, and thickness scale `a ≤ s/4`. -/
structure Physical (s a : ℝ) : Prop where
  dim : 2 ≤ d
  tame : F.IsTameBoundary s
  rims : ∀ j, HasReach (F.boundaryMap '' rim i j) s
  sep : ∀ p∈capImage F i false, ∀ q∈capImage F i true, s ≤ dist p q
  ha : 0 < a
  has : a ≤ s/4

/-- The parameter window with margin `μ`. -/
def Window (a μ h m : ℝ) : Prop := h/2+a/16+μ ≤ m ∧ m+a/4+μ ≤ h ∧ h ≤ 5*a/4

theorem Window.segment {a μ h₀ m₀ h₁ m₁ : ℝ} (W₀ : Window a μ h₀ m₀) (W₁ : Window a μ h₁ m₁)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : Window a μ (h₀+t*(h₁-h₀)) (m₀+t*(m₁-m₀)) := by
  obtain ⟨a0,b0,c0⟩ := W₀
  obtain ⟨a1,b1,c1⟩ := W₁
  have t0 := ht.1
  have t1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  refine ⟨?_,?_,?_⟩
  · nlinarith [mul_nonneg t0 (sub_nonneg.mpr a1),mul_nonneg t1 (sub_nonneg.mpr a0)]
  · nlinarith [mul_nonneg t0 (sub_nonneg.mpr b1),mul_nonneg t1 (sub_nonneg.mpr b0)]
  · nlinarith [mul_nonneg t0 (sub_nonneg.mpr c1),mul_nonneg t1 (sub_nonneg.mpr c0)]

/-- A property transported between any two close points of a window holds
throughout the window once it holds at one point. -/
theorem window_chain {Q : ℝ → ℝ → Prop} {a μ step : ℝ} (hstep : 0 < step)
    (near : ∀ h m h' m', Window a μ h m → Window a μ h' m' → |h'-h|+|m'-m| ≤ step →
      Q h m → Q h' m')
    {h₀ m₀ h₁ m₁ : ℝ} (W₀ : Window a μ h₀ m₀) (W₁ : Window a μ h₁ m₁) (start : Q h₀ m₀) :
    Q h₁ m₁ := by
  set L := |h₁-h₀|+|m₁-m₀|+1 with hLdef
  have hL : 0 < L := by positivity
  have key := PositiveStepPropagation.propagate
    (P:=fun t => Q (h₀+t*(h₁-h₀)) (m₀+t*(m₁-m₀))) (v:=0) (w:=1) (δ:=step/L) zero_le_one
    (div_pos hstep hL) (by simpa using start) (by
      intro t₁ ht₁ t₂ ht₂ le small Qa
      refine near _ _ _ _ (W₀.segment W₁ ht₁) (W₀.segment W₁ ht₂) ?_ Qa
      rw [show h₀+t₂*(h₁-h₀)-(h₀+t₁*(h₁-h₀))=(t₂-t₁)*(h₁-h₀) by ring,
        show m₀+t₂*(m₁-m₀)-(m₀+t₁*(m₁-m₀))=(t₂-t₁)*(m₁-m₀) by ring,abs_mul,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr le),←mul_add]
      have bound := (le_div_iff₀ hL).mp small
      nlinarith [mul_nonneg (sub_nonneg.mpr le) (show (0:ℝ) ≤ 1 by norm_num),
        abs_nonneg (h₁-h₀),abs_nonneg (m₁-m₀)])
  simpa using key

theorem readoutBody_mono {h h' m m' : ℝ} (hh : h ≤ h') (hm : m' ≤ m) :
    readoutBody F i h m ⊆ readoutBody F i h' m' := fun _ hx =>
  ⟨hx.1.imp id (fun mem => cthickening_mono hh _ mem),fun mem => hx.2 (thickening_mono hm _ mem)⟩

variable {s a : ℝ} (P : Physical F i s a)
include P

theorem Physical.hasReach {h m : ℝ} (W : Window a 0 h m) :
    HasReach (readoutBody F i h m) (a/4096) :=
  readoutBody_hasReach F i P.dim P.tame P.rims P.sep P.ha P.has (by linarith [W.1])
    (by linarith [W.2.1]) W.2.2

theorem Physical.nonempty {h m : ℝ} (W : Window a 0 h m) : (readoutBody F i h m).Nonempty := by
  have ha := P.ha
  have hh0 : 0 ≤ h := by linarith [W.1,W.2.1]
  obtain ⟨x,hx⟩ := readoutBody_nonempty F i P.tame hh0 (by linarith [W.2.2,P.has] : h < s)
  exact ⟨x,hx.1,fun mem => hx.2 (thickening_mono (by linarith [W.2.1]) _ mem)⟩

/-- Raising the cap height and lowering the band clearance by a small
amount moves the region by at most a fixed multiple of the change. -/
theorem Physical.close {h m h' m' : ℝ} (W : Window a 0 h m) (hh : h ≤ h') (hm : m' ≤ m)
    (small : (h'-h)+(m-m') ≤ a/1048576) :
    readoutBody F i h' m' ⊆ cthickening (14*(h'-h)+15*(m-m')) (readoutBody F i h m) := by
  obtain ⟨hs,ν,-,tube⟩ := id P.tame
  have H : ReadoutData F i (F.outwardNormal ν hs tube) s a h m :=
    ⟨P.dim,hs,F.outwardNormal_normalTube_injOn ν hs tube,
      fun p t bound => F.outwardNormal_mem_image_iff ν hs tube p bound,P.rims,P.ha,P.has,
      by linarith [W.1],by linarith [W.2.1],W.2.2⟩
  have ha := P.ha
  have hh'0 : 0 ≤ h' := by linarith [W.1,W.2.1]
  intro x hx
  obtain ⟨cap,bandOK⟩ := (mem_readoutBody_iff F i P.dim hh'0).mp hx
  obtain ⟨y,hy,near⟩ := exists_near_point F i _ H (δ₁:=h'-h) (δ₂:=m-m') (by linarith)
    (by linarith) small (cap.imp id (fun c => by linarith)) (by linarith)
  exact mem_cthickening_of_dist_le x y _ _ hy near

/-- Two regions at comparable nearby parameters form a nested pair. -/
theorem Physical.nestedPair {h m h' m' : ℝ} (W : Window a 0 h m) (W' : Window a 0 h' m')
    (hh : h ≤ h') (hm : m' ≤ m) (small : (h'-h)+(m-m') ≤ a/1048576) :
    NestedPair (readoutBody F i h m) (readoutBody F i h' m') (a/4096)
      (14*(h'-h)+15*(m-m')) :=
  ⟨isCompact_readoutBody F i h m,isCompact_readoutBody F i h' m',P.nonempty F i W,
    readoutBody_mono F i hh hm,P.hasReach F i W,P.hasReach F i W',by linarith,
    P.close F i W hh hm small⟩

variable {w ρ η : ℝ} (hw : 0 < w) (hwa : w ≤ a/32768) (hρ : 0 < ρ) (hρw : ρ ≤ w/16384)
  (hη : 0 < η) (hηρ : η ≤ ρ)

include hw hwa hρ hρw hηρ in
/-- **Transport between nearby parameters.** For two points of a window
with margin `μ` whose parameters differ in total by at most `μ` and `2ρ/3`,
an ambient diffeomorphism fixing the complement of a compact neighborhood
of the filled sphere sends the closed and strict sublevels at the first
point onto those at the second, and roundifiability passes along. -/
theorem Physical.near_transport {μ h m h' m' : ℝ} (W : Window a μ h m) (W' : Window a μ h' m')
    (stepμ : |h'-h|+|m'-m| ≤ μ) (stepρ : |h'-h|+|m'-m| ≤ 2*ρ/3) :
    (∃ D : Ambient d ≃ₘ[ℝ] Ambient d,
      D '' smoothDistanceSublevel (readoutBody F i h m) w η hη=
        smoothDistanceSublevel (readoutBody F i h' m') w η hη ∧
      D '' {z | smoothDistance (readoutBody F i h m) η hη z < w}=
        {z | smoothDistance (readoutBody F i h' m') η hη z < w} ∧
      ∀ z, z∉cthickening (2*w) (cthickening (5*a/4) F.image) → D z=z) ∧
    ∀ c : Ambient d,
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (readoutBody F i h m) w η hη)
        {z | smoothDistance (readoutBody F i h m) η hη z < w} c →
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (readoutBody F i h' m') w η hη)
        {z | smoothDistance (readoutBody F i h' m') η hη z < w} c := by
  have ha := P.ha
  have dh := abs_le.mp (show |h'-h| ≤ μ by linarith [abs_nonneg (m'-m)])
  have ah := abs_nonneg (h'-h)
  have am := abs_nonneg (m'-m)
  have lh := le_abs_self (h'-h)
  have lm := le_abs_self (m'-m)
  have nh := neg_abs_le (h'-h)
  have nm := neg_abs_le (m'-m)
  have hmin : h-|h'-h| ≤ min h h' ∧ h'-|h'-h| ≤ min h h' :=
    ⟨le_min (by linarith) (by linarith),le_min (by linarith) (by linarith)⟩
  have mmax : max m m' ≤ m+|m'-m| ∧ max m m' ≤ m'+|m'-m| :=
    ⟨max_le (by linarith) (by linarith),max_le (by linarith) (by linarith)⟩
  have Wmeet : Window a 0 (min h h') (max m m') := by
    obtain ⟨a0,b0,c0⟩ := W
    obtain ⟨a1,b1,c1⟩ := W'
    refine ⟨?_,?_,(min_le_left _ _).trans c0⟩
    · linarith [min_le_left h h',le_max_left m m']
    · rcases max_choice m m' with e|e <;> rw [e] <;>
        rcases min_choice h h' with e'|e' <;> rw [e'] <;> linarith
  have Wp : Window a 0 h m := ⟨by linarith [W.1],by linarith [W.2.1],W.2.2⟩
  have Wp' : Window a 0 h' m' := ⟨by linarith [W'.1],by linarith [W'.2.1],W'.2.2⟩
  have tiny : 2*ρ/3 ≤ a/1048576 := by linarith
  have N₁ := P.nestedPair F i Wmeet Wp (min_le_left h h') (le_max_left m m') (by linarith)
  have N₂ := P.nestedPair F i Wmeet Wp' (min_le_right h h') (le_max_right m m') (by linarith)
  have hwR : w ≤ a/4096/8 := by linarith
  have δ₁ : 14*(h-min h h')+15*(max m m'-m) ≤ 10*ρ := by linarith
  have δ₂ : 14*(h'-min h h')+15*(max m m'-m') ≤ 10*ρ := by linarith
  have support {A : Set (Ambient d)} {k n : ℝ} (hk : 0 ≤ k) (hk5 : k ≤ 5*a/4)
      (sub : A ⊆ readoutBody F i k n) {z : Ambient d}
      (hz : z∉cthickening (2*w) (cthickening (5*a/4) F.image)) : z∉cthickening (2*w) A :=
    fun mem => hz (cthickening_subset_of_subset _ (sub.trans
      ((readoutBody_subset_cthickening_image F i hk n).trans (cthickening_mono hk5 _))) mem)
  have hh0 : 0 ≤ h := by linarith [Wp.1,Wp.2.1]
  have hmeet0 : 0 ≤ min h h' := by linarith [Wmeet.1,Wmeet.2.1]
  constructor
  · obtain ⟨I₁,-,-,-,fix₁,closed₁,strict₁⟩ := N₁.exists_isotopy_shrink hw hwR hρ hρw hη hηρ δ₁
    obtain ⟨I₂,-,-,-,fix₂,closed₂,strict₂⟩ := N₂.exists_isotopy_grow hw hwR hρ hρw hη hηρ δ₂
    refine ⟨(I₁ 1).trans (I₂ 1),?_,?_,?_⟩
    · change (fun z => I₂ 1 (I₁ 1 z)) '' _=_
      rw [←image_image (I₂ 1) (I₁ 1),closed₁,closed₂]
    · change (fun z => I₂ 1 (I₁ 1 z)) '' _=_
      rw [←image_image (I₂ 1) (I₁ 1),strict₁,strict₂]
    · intro z hz
      change I₂ 1 (I₁ 1 z)=z
      rw [fix₁ 1 z (support hh0 Wp.2.2 subset_rfl hz),
        fix₂ 1 z (support hmeet0 Wmeet.2.2 subset_rfl hz)]
  · intro c round
    exact (N₂.roundifiable_iff hw hwR hρ hρw hη hηρ δ₂ c).mp
      ((N₁.roundifiable_iff hw hwR hρ hρw hη hηρ δ₁ c).mpr round)

include hw hwa hρ hρw hηρ in
/-- **Ambient diffeomorphism across a window.** -/
theorem Physical.window_diffeomorph {μ h₀ m₀ h₁ m₁ : ℝ} (hμ : 0 < μ) (W₀ : Window a μ h₀ m₀)
    (W₁ : Window a μ h₁ m₁) :
    ∃ D : Ambient d ≃ₘ[ℝ] Ambient d,
      D '' smoothDistanceSublevel (readoutBody F i h₀ m₀) w η hη=
        smoothDistanceSublevel (readoutBody F i h₁ m₁) w η hη ∧
      D '' {z | smoothDistance (readoutBody F i h₀ m₀) η hη z < w}=
        {z | smoothDistance (readoutBody F i h₁ m₁) η hη z < w} ∧
      ∀ z, z∉cthickening (2*w) (cthickening (5*a/4) F.image) → D z=z := by
  apply window_chain (a:=a) (μ:=μ) (step:=min μ (2*ρ/3)) (lt_min hμ (by positivity))
    (Q:=fun h m => ∃ D : Ambient d ≃ₘ[ℝ] Ambient d,
      D '' smoothDistanceSublevel (readoutBody F i h₀ m₀) w η hη=
        smoothDistanceSublevel (readoutBody F i h m) w η hη ∧
      D '' {z | smoothDistance (readoutBody F i h₀ m₀) η hη z < w}=
        {z | smoothDistance (readoutBody F i h m) η hη z < w} ∧
      ∀ z, z∉cthickening (2*w) (cthickening (5*a/4) F.image) → D z=z) ?_ W₀ W₁
    ⟨Diffeomorph.refl _ _ _,image_id _,image_id _,fun _ _ => rfl⟩
  rintro h m h' m' W W' step ⟨D,closed,strict,fixed⟩
  obtain ⟨⟨D',closed',strict',fixed'⟩,-⟩ := P.near_transport F i hw hwa hρ hρw hη hηρ W W'
    (step.trans (min_le_left _ _)) (step.trans (min_le_right _ _))
  refine ⟨D.trans D',?_,?_,?_⟩
  · change (fun z => D' (D z)) '' _=_
    rw [←image_image D' D,closed,closed']
  · change (fun z => D' (D z)) '' _=_
    rw [←image_image D' D,strict,strict']
  · intro z hz
    change D' (D z)=z
    rw [fixed z hz,fixed' z hz]

include hw hwa hρ hρw hηρ in
/-- **Roundifiability is constant on a window.** -/
theorem Physical.window_roundifiable_iff {μ h₀ m₀ h₁ m₁ : ℝ} (hμ : 0 < μ)
    (W₀ : Window a μ h₀ m₀) (W₁ : Window a μ h₁ m₁) (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (readoutBody F i h₀ m₀) w η hη)
        {z | smoothDistance (readoutBody F i h₀ m₀) η hη z < w} c ↔
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (readoutBody F i h₁ m₁) w η hη)
        {z | smoothDistance (readoutBody F i h₁ m₁) η hη z < w} c := by
  have one {k₀ n₀ k₁ n₁ : ℝ} (V₀ : Window a μ k₀ n₀) (V₁ : Window a μ k₁ n₁)
      (round : SmoothRoundIsotopy.Roundifiable
        (smoothDistanceSublevel (readoutBody F i k₀ n₀) w η hη)
        {z | smoothDistance (readoutBody F i k₀ n₀) η hη z < w} c) :
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (readoutBody F i k₁ n₁) w η hη)
        {z | smoothDistance (readoutBody F i k₁ n₁) η hη z < w} c := by
    apply window_chain (a:=a) (μ:=μ) (step:=min μ (2*ρ/3)) (lt_min hμ (by positivity))
      (Q:=fun h m => SmoothRoundIsotopy.Roundifiable
        (smoothDistanceSublevel (readoutBody F i h m) w η hη)
        {z | smoothDistance (readoutBody F i h m) η hη z < w} c) ?_ V₀ V₁ round
    intro h m h' m' W W' step r
    exact (P.near_transport F i hw hwa hρ hρw hη hηρ W W' (step.trans (min_le_left _ _))
      (step.trans (min_le_right _ _))).2 c r
  exact ⟨one W₀ W₁,one W₁ W₀⟩

include hw hwa hρ hρw hηρ in
/-- **Transport of a disk parametrization.** If the smoothed region at one
point of a window is the image of a smooth disk, so is the smoothed region
at every other point, and that disk is tame at `w/128`. The existence of a
disk at some point is a hypothesis. -/
theorem Physical.window_disk {μ h₀ m₀ h₁ m₁ : ℝ} (hμ : 0 < μ) (W₀ : Window a μ h₀ m₀)
    (W₁ : Window a μ h₁ m₁) (D₀ : SmoothDiskEmbedding d)
    (image : D₀.image=smoothDistanceSublevel (readoutBody F i h₀ m₀) w η hη) :
    ∃ D₁ : SmoothDiskEmbedding d,
      D₁.image=smoothDistanceSublevel (readoutBody F i h₁ m₁) w η hη ∧
      D₁.IsTameBoundary (w/128) := by
  obtain ⟨D,closed,-,-⟩ := P.window_diffeomorph F i hw hwa hρ hρw hη hηρ hμ W₀ W₁
  have image₁ : (D₀.postcompose D).image=smoothDistanceSublevel (readoutBody F i h₁ m₁) w η hη := by
    rw [SmoothDiskEmbedding.postcompose_image,image,closed]
  obtain ⟨-,-,-,-,tame,-,-⟩ := smoothed_readout_regular F i P.dim P.tame P.rims P.sep P.ha P.has
    (h:=h₁) (m:=m₁) (by linarith [W₁.1]) (by linarith [W₁.2.1]) W₁.2.2 hη
    (by linarith : η ≤ w/64) hw hwa
  exact ⟨_,image₁,tame _ image₁⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.Physical.window_diffeomorph
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.Physical.window_roundifiable_iff
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.Physical.window_disk
