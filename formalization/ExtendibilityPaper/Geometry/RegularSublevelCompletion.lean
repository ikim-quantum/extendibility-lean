import ExtendibilityPaper.Geometry.RegularSublevelCollar
import ExtendibilityPaper.Geometry.WorkingCollar
import ExtendibilityPaper.Geometry.ThickeningFrontier

/-!
# The actual outer completion of a regular closed sublevel

The original literal sublevel and its outer normal strip meet only at the
seam. Thus actual normal-tube injectivity gives global injectivity of the
completed source; compactness then gives a closed embedding.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold

namespace ExtendibilityPaper.Geometry.SmoothSublevel

variable {d : ℕ} [NeZero d] {f : Ambient d → ℝ} {a r b : ℝ}
  (hf : ContDiff ℝ ∞ f)
  (hreg : ∀ x : {z : Ambient d | f z=a}, 0 < ‖fderiv ℝ f x.val‖)
  (hinj : InjOn (NormalTube.normalMap
    (Subtype.val : {x : Ambient d | f x=a} → Ambient d)
    (fun x => SmoothLevel.normal f x.val)) (univ ×ˢ Ioo (-r) r))
  (hb : 0 ≤ b) (hbr : b < r)

include hb hbr in
private theorem outer_height_mem (t : Icc (-b) 0) : -t.val ∈ Ioo (-r) r := by
  have ht0 := t.property.1
  have ht1 := t.property.2
  constructor <;> linarith

include hinj hb hbr in
/-- The completed source is globally injective, including its closed outer
endpoint and its identified seam. No global source conclusion is assumed. -/
theorem extendedMap_injective :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    Function.Injective (WorkingCollar.extendedMap (immersedRegion hf hreg)
      (unitNormal hf hreg) b) := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  let F := immersedRegion hf hreg
  let n := unitNormal hf hreg
  have hcross (x : {z : Ambient d | f z≤a})
      (q : {z : Ambient d | f z=a} × Icc (-b) 0)
      (he : F.map x = F.boundaryMap q.1-q.2.val • n.map q.1) :
      WorkingCollar.original F.boundary b x = WorkingCollar.outer F.boundary b q := by
    change x.val = q.1.val-q.2.val • SmoothLevel.normal f q.1.val at he
    have hh : f (q.1.val+(-q.2.val) • SmoothLevel.normal f q.1.val) ≤ a := by
      rw [neg_smul, ← sub_eq_add_neg]
      rw [← he]
      exact x.property
    have hq := (SmoothLevel.normal_offset_le_iff hf hreg (hb.trans_lt hbr)
      hinj q.1 (-q.2.val) (abs_lt.mpr (outer_height_mem hb hbr q.2))).mp hh
    have hzero : q.2.val=0 := le_antisymm q.2.property.2 (by linarith)
    apply (WorkingCollar.original_eq_outer_iff F.boundary b x q).mpr
    refine ⟨Subtype.ext ?_,hzero⟩
    change x.val = q.1.val
    simpa only [hzero,zero_smul,sub_zero] using he
  change Function.Injective (WorkingCollar.extendedMap F n b)
  intro z w he
  obtain ⟨z,rfl⟩ := WorkingCollar.cover_surjective F.boundary b z
  obtain ⟨w,rfl⟩ := WorkingCollar.cover_surjective F.boundary b w
  cases z with
  | inl x =>
    cases w with
    | inl y =>
      apply congrArg (WorkingCollar.original F.boundary b)
      apply Subtype.ext
      change WorkingCollar.extendedMap F n b (WorkingCollar.original F.boundary b x) =
        WorkingCollar.extendedMap F n b (WorkingCollar.original F.boundary b y) at he
      rw [WorkingCollar.extendedMap_original F n b x,
        WorkingCollar.extendedMap_original F n b y] at he
      exact he
    | inr q =>
      exact hcross x q (by simpa only [WorkingCollar.cover,Sum.elim_inl,Sum.elim_inr,
        WorkingCollar.extendedMap_original,WorkingCollar.extendedMap_outer] using he)
  | inr p =>
    cases w with
    | inl y =>
      exact (hcross y p (by simpa only [WorkingCollar.cover,Sum.elim_inl,Sum.elim_inr,
        WorkingCollar.extendedMap_original,WorkingCollar.extendedMap_outer] using he.symm)).symm
    | inr q =>
      have he' : NormalTube.normalMap (Subtype.val : {z : Ambient d | f z=a} → Ambient d)
          (fun x => SmoothLevel.normal f x.val) (p.1,-p.2.val) =
          NormalTube.normalMap (Subtype.val : {z : Ambient d | f z=a} → Ambient d)
          (fun x => SmoothLevel.normal f x.val) (q.1,-q.2.val) := by
        change WorkingCollar.extendedMap F n b (WorkingCollar.outer F.boundary b p) =
          WorkingCollar.extendedMap F n b (WorkingCollar.outer F.boundary b q) at he
        rw [WorkingCollar.extendedMap_outer F n b p,
          WorkingCollar.extendedMap_outer F n b q] at he
        change p.1.val-p.2.val • SmoothLevel.normal f p.1.val =
          q.1.val-q.2.val • SmoothLevel.normal f q.1.val at he
        simpa only [NormalTube.normalMap,neg_smul,sub_eq_add_neg] using he
      have hpq := hinj ⟨mem_univ _,outer_height_mem hb hbr p.2⟩
        ⟨mem_univ _,outer_height_mem hb hbr q.2⟩ he'
      apply congrArg (WorkingCollar.outer F.boundary b)
      apply Prod.ext
      · exact congrArg (fun z : {z : Ambient d | f z=a} × ℝ => z.1) hpq
      · apply Subtype.ext
        exact neg_injective (congrArg Prod.snd hpq)

include hinj hb hbr in
/-- For a compact literal sublevel the whole completed physical map is a
closed embedding, not merely an immersion or a local embedding. -/
theorem extendedMap_isClosedEmbedding (hK : IsCompact {z : Ambient d | f z≤a}) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    IsClosedEmbedding (WorkingCollar.extendedMap (immersedRegion hf hreg)
      (unitNormal hf hreg) b) := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  let := sublevel_isManifold hf hreg
  let : CompactSpace {z : Ambient d | f z≤a} := isCompact_iff_compactSpace.mp hK
  exact (WorkingCollar.continuous_extendedMap (immersedRegion hf hreg)
    (unitNormal hf hreg) b).isClosedEmbedding (extendedMap_injective hf hreg hinj hb hbr)

include hinj hb hbr in
/-- The completed physical source is exactly the closed metric buffer of the
original literal sublevel. The proof finds an actual frontier minimizer. -/
theorem range_extendedMap (hK : IsCompact {z : Ambient d | f z≤a})
    (hne : {z : Ambient d | f z≤a}.Nonempty) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    range (WorkingCollar.extendedMap (immersedRegion hf hreg) (unitNormal hf hreg) b) =
      cthickening b {z : Ambient d | f z≤a} := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  let F := immersedRegion hf hreg
  let n := unitNormal hf hreg
  change range (WorkingCollar.extendedMap F n b) = cthickening b {z : Ambient d | f z≤a}
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨z,rfl⟩ := WorkingCollar.cover_surjective F.boundary b z
    cases z with
    | inl y =>
      change WorkingCollar.extendedMap F n b (WorkingCollar.original F.boundary b y) ∈ _
      rw [WorkingCollar.extendedMap_original F n b y]
      exact mem_cthickening_of_dist_le y.val y.val b _ y.property (by simpa using hb)
    | inr q =>
      change WorkingCollar.extendedMap F n b (WorkingCollar.outer F.boundary b q) ∈ _
      rw [WorkingCollar.extendedMap_outer F n b q]
      change q.1.val-q.2.val • SmoothLevel.normal f q.1.val ∈ _
      apply mem_cthickening_of_dist_le _ q.1.val b _ q.1.property.le
      have hn := SmoothLevel.norm_normal f (hreg q.1)
      have he : (q.1.val-q.2.val • SmoothLevel.normal f q.1.val)-q.1.val =
          -(q.2.val • SmoothLevel.normal f q.1.val) := by abel
      rw [dist_eq_norm,he,norm_neg,norm_smul,hn,mul_one,Real.norm_eq_abs,
        abs_of_nonpos q.2.property.2]
      linarith [q.2.property.1]
  · intro hx
    by_cases hxK : f x≤a
    · exact ⟨WorkingCollar.original F.boundary b ⟨x,hxK⟩,
        WorkingCollar.extendedMap_original F n b ⟨x,hxK⟩⟩
    have hd : infDist x {z : Ambient d | f z≤a} ≤ b := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_cthickening_iff.mp hx)
      simpa only [infDist,ENNReal.toReal_ofReal hb] using he
    obtain ⟨p,hp,hpdist⟩ := exists_frontier_nearest hK hne
      (show x ∉ interior {z : Ambient d | f z≤a} from fun hi => hxK (interior_subset (s := {z : Ambient d | f z≤a}) hi))
    have hpEq : f p=a := frontier_le_subset_eq hf.continuous continuous_const hp
    obtain ⟨t,ht,htdist⟩ := SmoothLevel.normal_direction_of_level_minimizer hf
      (hreg ⟨p,hpEq⟩) hpEq (z := x) (fun y hy => by
        rw [← hpdist]
        exact infDist_le_dist_of_mem hy.le)
    have htb : |t|≤b := by rw [htdist,← hpdist]; exact hd
    have htpos : 0<t := by
      by_contra hnot
      apply hxK
      rw [ht]
      exact (SmoothLevel.normal_offset_le_iff hf hreg (hb.trans_lt hbr) hinj
        ⟨p,hpEq⟩ t (htb.trans_lt hbr)).mpr (le_of_not_gt hnot)
    let q : {z : Ambient d | f z=a} × Icc (-b) 0 :=
      (⟨p,hpEq⟩,⟨-t,by rw [abs_of_pos htpos] at htb; constructor <;> linarith⟩)
    refine ⟨WorkingCollar.outer F.boundary b q,?_⟩
    rw [WorkingCollar.extendedMap_outer F n b q]
    change p-(-t) • SmoothLevel.normal f p = x
    simpa only [neg_smul,sub_neg_eq_add] using ht.symm

/-- A homeomorphism of the entire actual completion onto the actual closed
metric buffer, with its physical map as the forward function. -/
def completionHomeomorph (hK : IsCompact {z : Ambient d | f z≤a})
    (hne : {z : Ambient d | f z≤a}.Nonempty) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    WorkingCollar.Completion (immersedRegion hf hreg).boundary b ≃ₜ
      cthickening b {z : Ambient d | f z≤a} := by
  let := sublevelChartedSpace hf hreg
  let := SmoothLevel.levelChartedSpace hf hreg
  exact (extendedMap_isClosedEmbedding hf hreg hinj hb hbr hK).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_extendedMap hf hreg hinj hb hbr hK hne))

@[simp] theorem completionHomeomorph_apply (hK : IsCompact {z : Ambient d | f z≤a})
    (hne : {z : Ambient d | f z≤a}.Nonempty) :
    letI := sublevelChartedSpace hf hreg
    letI := SmoothLevel.levelChartedSpace hf hreg
    ∀ z, (completionHomeomorph hf hreg hinj hb hbr hK hne z).val =
      WorkingCollar.extendedMap (immersedRegion hf hreg) (unitNormal hf hreg) b z := by
  intros
  rfl

open Lean Elab Command in
run_cmd do
  for decl in #[``extendedMap_injective, ``extendedMap_isClosedEmbedding,
      ``range_extendedMap, ``completionHomeomorph, ``completionHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"

end ExtendibilityPaper.Geometry.SmoothSublevel
