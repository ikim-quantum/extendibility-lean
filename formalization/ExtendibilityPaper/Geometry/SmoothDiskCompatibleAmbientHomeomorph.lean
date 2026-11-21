import ExtendibilityPaper.Geometry.SmoothDiskCompatibleNormalCrossing
import ExtendibilityPaper.Geometry.NormalGraphAmbientHomeomorph
import ExtendibilityPaper.Geometry.UniqueLevelOrder

/-! # Actual ambient equivalence of compatible holes and patch neighborhoods

Unique positive crossings determine the sublevel order on every ray in the
whole reach tube. Their actual heights then define a supported ambient
homeomorphism carrying the complete metric neighborhood to the corrected
hole, including all boundary points.
-/
noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable {R w : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
  (hw : 0<w) (hwR : w≤R/8)

/-- The actual corrected sublevel order holds on the ENTIRE positive tube,
not only inside the interval used to construct the crossing. -/
theorem regularCompatibleUpper_compare_normalHeight
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w})
    (t : ℝ) (ht : t∈Ioo (-w) (R-w)) :
    let u := (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val
    (F.regularCompatibleUpperFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)≤w ↔ t≤u) ∧
    (F.regularCompatibleUpperFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)<w ↔ t<u) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  let u := F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x
  have hu := abs_le.mp (F.abs_regularCompatibleUpperNormalHeight_le i htame hΓ hw hwR x)
  have hd := (NearestPoint.level_offset_spec (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) x.property ht).1
  have he := F.compatibleUpperFunctionAtRadius_distance_bounds i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)
  rw [hd] at he
  change w+t-11*ρ≤F.regularCompatibleUpperFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val) ∧
    F.regularCompatibleUpperFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)≤w+t+11*ρ at he
  by_cases hlo : t < -(16*ρ)
  · constructor <;> constructor <;> intro <;> linarith [he.1,he.2,hu.1,hu.2]
  by_cases hhi : 16*ρ<t
  · constructor <;> constructor <;> intro <;> linarith [he.1,he.2,hu.1,hu.2]
  have hti : t∈Icc (-(16*ρ)) (16*ρ) := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
  have hc : Continuous (fun s : ℝ => F.regularCompatibleUpperFunction i w hw
      (x.val+s • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val)) :=
    (F.contDiff_regularCompatibleUpperFunction i w hw).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨hn,hp⟩ := F.regularCompatibleUpper_normal_endpoint_signs i htame hΓ hw hwR x.property
  exact compare_of_unique_level hc.continuousOn hn hp u.property
    (F.regularCompatibleUpperNormalHeight_spec i htame hΓ hw hwR x)
    (fun s hs he => (F.regularCompatibleUpperNormalHeight_unique i htame hΓ hw hwR x hs he).symm) hti

/-- The ambient graph motion uses the actual unique corrected crossing. -/
def regularCompatibleUpperAmbientHomeomorph : Ambient d ≃ₜ Ambient d :=
  NormalGraph.ambientHomeomorph (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith)
    (show 0<11*CompatibleSmoothingScale.radius w by positivity [CompatibleSmoothingScale.radius_pos hw])
    (show 11*CompatibleSmoothingScale.radius w≤w/64 by
      linarith [CompatibleSmoothingScale.radius_le hw.le])
    (fun x => (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val)
    (continuous_subtype_val.comp (F.continuous_regularCompatibleUpperNormalHeight i htame hΓ hw hwR))
    (F.abs_regularCompatibleUpperNormalHeight_le i htame hΓ hw hwR)

/-- Exact action along every normal line in the whole reach tube. -/
theorem regularCompatibleUpperAmbientHomeomorph_apply_offset
    (x : {x : Ambient d | infDist x (F.upperPatch i)=w})
    (t : ℝ) (ht : t∈Ioo (-w) (R-w)) :
    F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR
      (x.val+t • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val) =
    x.val+NormalGraphReparametrization.reparametrize (w/2)
      (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val t •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w x.val :=
  NormalGraph.ambientHomeomorph_apply_offset (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ x t ht

/-- The graph motion fixes the complement of a buffered distance band. -/
theorem regularCompatibleUpperAmbientHomeomorph_eq_self {z : Ambient d}
    (hz : w/2≤|infDist z (F.upperPatch i)-w|) :
    F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR z=z :=
  NormalGraph.ambientHomeomorph_eq_self (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ hz

theorem regularCompatibleUpperAmbientHomeomorph_dist_le (z : Ambient d) :
    dist (F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR z) z≤
      11*CompatibleSmoothingScale.radius w :=
  NormalGraph.ambientHomeomorph_dist_le (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ z

/-- Both complete sides of the actual level match the original distance
sides under the constructed ambient map. -/
theorem regularCompatibleUpperAmbientHomeomorph_sublevel_iff (z : Ambient d) :
    (F.regularCompatibleUpperFunction i w hw
      (F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR z)≤w ↔
        infDist z (F.upperPatch i)≤w) ∧
    (F.regularCompatibleUpperFunction i w hw
      (F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR z)<w ↔
        infDist z (F.upperPatch i)<w) := by
  by_cases hband : w/2≤|infDist z (F.upperPatch i)-w|
  · rw [F.regularCompatibleUpperAmbientHomeomorph_eq_self i htame hΓ hw hwR hband]
    have he := F.compatibleUpperFunctionAtRadius_distance_bounds i
      (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw) z
    change infDist z (F.upperPatch i)-11*CompatibleSmoothingScale.radius w≤
        F.regularCompatibleUpperFunction i w hw z ∧
      F.regularCompatibleUpperFunction i w hw z≤
        infDist z (F.upperPatch i)+11*CompatibleSmoothingScale.radius w at he
    have hr := CompatibleSmoothingScale.radius_le hw.le
    by_cases hlo : infDist z (F.upperPatch i)≤w
    · rw [abs_of_nonpos (sub_nonpos.mpr hlo)] at hband
      constructor <;> constructor <;> intro <;> linarith [he.1,he.2]
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hlo))] at hband
      constructor <;> constructor <;> intro <;> linarith [he.1,he.2]
  have hz : z∈NormalGraph.positiveTube (F.upperPatch i) R :=
    NormalGraph.closedGraphBand_subset_positiveTube hw (by linarith)
      (show z∈NormalGraph.closedGraphBand (F.upperPatch i) w from (lt_of_not_ge hband).le)
  let e := NearestPoint.levelTubeHomeomorph (F.isCompact_upperPatch i) R
    (F.upperPatch_hasReach i htame hΓ) hw (by linarith : w<R)
  let p := e.symm ⟨z,hz⟩
  let h : {x : Ambient d | infDist x (F.upperPatch i)=w} → ℝ := fun x =>
    (F.regularCompatibleUpperNormalHeight i htame hΓ hw hwR x).val
  have hh : Continuous h := continuous_subtype_val.comp
    (F.continuous_regularCompatibleUpperNormalHeight i htame hΓ hw hwR)
  have hbound : ∀x, |h x|<w/2 := by
    intro x
    have hb := F.abs_regularCompatibleUpperNormalHeight_le i htame hΓ hw hwR x
    change |h x|≤11*CompatibleSmoothingScale.radius w at hb
    linarith [CompatibleSmoothingScale.radius_le hw.le]
  let q := NormalGraph.fiberHomeomorph (by linarith : 0<w/2)
    (by linarith : -w≤-(w/2)) (by linarith : w/2≤R-w) h hh hbound p
  have hcompare := F.regularCompatibleUpper_compare_normalHeight i htame hΓ hw hwR
    p.1 q.2.val q.2.property
  change
    (F.regularCompatibleUpperFunction i w hw (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w p.1.val)≤w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val≤h p.1) ∧
    (F.regularCompatibleUpperFunction i w hw (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal (F.isCompact_upperPatch i) R w p.1.val)<w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val<h p.1) at hcompare
  have he : p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_upperPatch i) R w p.1.val=z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  rw [←he,F.regularCompatibleUpperAmbientHomeomorph_apply_offset i htame hΓ hw hwR
    p.1 p.2.val p.2.property,
    (NearestPoint.level_offset_spec (F.isCompact_upperPatch i) R
      (F.upperPatch_hasReach i htame hΓ) hw (by linarith) p.1.property p.2.property).1]
  constructor
  · exact hcompare.1.trans ((NormalGraphReparametrization.reparametrize_le_height_iff
      (by linarith : 0<w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))
  · exact hcompare.2.trans ((NormalGraphReparametrization.reparametrize_lt_height_iff
      (by linarith : 0<w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))

/-- Exact image of the WHOLE closed neighborhood, including its boundary. -/
theorem regularCompatibleUpperAmbientHomeomorph_image_cthickening :
    F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR '' cthickening w (F.upperPatch i)=
      F.regularCompatibleUpperHole i w hw := by
  let H := F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR
  have hmem (x : Ambient d) : x∈cthickening w (F.upperPatch i) ↔ infDist x (F.upperPatch i)≤w := by
    rw [mem_cthickening_iff]
    exact ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.upperPatch_nonempty i)) hw.le
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.regularCompatibleUpperAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).1.mpr
      ((hmem x).mp hx)
  · intro hz
    refine ⟨H.symm z,(hmem _).mpr ?_,H.apply_symm_apply z⟩
    apply (F.regularCompatibleUpperAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR (H.symm z)).1.mp
    change F.regularCompatibleUpperFunction i w hw (H (H.symm z))≤w
    rw [H.apply_symm_apply]
    exact hz

/-- Exact image of the open neighborhood as the strict corrected sublevel. -/
theorem regularCompatibleUpperAmbientHomeomorph_image_thickening :
    F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR '' thickening w (F.upperPatch i)=
      {z | F.regularCompatibleUpperFunction i w hw z<w} := by
  let H := F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.regularCompatibleUpperAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).2.mpr
      ((mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mp hx)
  · intro hz
    refine ⟨H.symm z,(mem_thickening_iff_infDist_lt (F.upperPatch_nonempty i)).mpr ?_,H.apply_symm_apply z⟩
    apply (F.regularCompatibleUpperAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR (H.symm z)).2.mp
    change F.regularCompatibleUpperFunction i w hw (H (H.symm z))<w
    rw [H.apply_symm_apply]
    exact hz

theorem regularCompatibleUpperAmbientHomeomorph_image_thickening_interior :
    F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR '' thickening w (F.upperPatch i)=
      interior (F.regularCompatibleUpperHole i w hw) := by
  rw [F.interior_regularCompatibleUpperHole i htame hΓ hw hwR]
  exact F.regularCompatibleUpperAmbientHomeomorph_image_thickening i htame hΓ hw hwR

/-- The actual ambient map restricts to a homeomorphism of closed regions. -/
def regularCompatibleUpperClosedRegionHomeomorph :
    cthickening w (F.upperPatch i) ≃ₜ F.regularCompatibleUpperHole i w hw :=
  (F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR).subtype (fun x => by
    rw [mem_cthickening_iff]
    change infEDist x (F.upperPatch i)≤ENNReal.ofReal w ↔
      F.regularCompatibleUpperFunction i w hw
        (F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR x)≤w
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.upperPatch_nonempty i)) hw.le).trans
      (F.regularCompatibleUpperAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).1.symm)

@[simp] theorem regularCompatibleUpperClosedRegionHomeomorph_apply
    (x : cthickening w (F.upperPatch i)) :
    (F.regularCompatibleUpperClosedRegionHomeomorph i htame hΓ hw hwR x).val=
      F.regularCompatibleUpperAmbientHomeomorph i htame hΓ hw hwR x.val := rfl

/-- The actual corrected sublevel order holds on the ENTIRE positive tube,
not only inside the interval used to construct the crossing. -/
theorem regularCompatibleLower_compare_normalHeight
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w})
    (t : ℝ) (ht : t∈Ioo (-w) (R-w)) :
    let u := (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val
    (F.regularCompatibleLowerFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)≤w ↔ t≤u) ∧
    (F.regularCompatibleLowerFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)<w ↔ t<u) := by
  let ρ := CompatibleSmoothingScale.radius w
  have hρ : 0<ρ := CompatibleSmoothingScale.radius_pos hw
  let u := F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x
  have hu := abs_le.mp (F.abs_regularCompatibleLowerNormalHeight_le i htame hΓ hw hwR x)
  have hd := (NearestPoint.level_offset_spec (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) x.property ht).1
  have he := F.compatibleLowerFunctionAtRadius_distance_bounds i ρ hρ
    (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)
  rw [hd] at he
  change w+t-11*ρ≤F.regularCompatibleLowerFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val) ∧
    F.regularCompatibleLowerFunction i w hw
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)≤w+t+11*ρ at he
  by_cases hlo : t < -(16*ρ)
  · constructor <;> constructor <;> intro <;> linarith [he.1,he.2,hu.1,hu.2]
  by_cases hhi : 16*ρ<t
  · constructor <;> constructor <;> intro <;> linarith [he.1,he.2,hu.1,hu.2]
  have hti : t∈Icc (-(16*ρ)) (16*ρ) := ⟨le_of_not_gt hlo,le_of_not_gt hhi⟩
  have hc : Continuous (fun s : ℝ => F.regularCompatibleLowerFunction i w hw
      (x.val+s • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val)) :=
    (F.contDiff_regularCompatibleLowerFunction i w hw).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨hn,hp⟩ := F.regularCompatibleLower_normal_endpoint_signs i htame hΓ hw hwR x.property
  exact compare_of_unique_level hc.continuousOn hn hp u.property
    (F.regularCompatibleLowerNormalHeight_spec i htame hΓ hw hwR x)
    (fun s hs he => (F.regularCompatibleLowerNormalHeight_unique i htame hΓ hw hwR x hs he).symm) hti

/-- The ambient graph motion uses the actual unique corrected crossing. -/
def regularCompatibleLowerAmbientHomeomorph : Ambient d ≃ₜ Ambient d :=
  NormalGraph.ambientHomeomorph (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith)
    (show 0<11*CompatibleSmoothingScale.radius w by positivity [CompatibleSmoothingScale.radius_pos hw])
    (show 11*CompatibleSmoothingScale.radius w≤w/64 by
      linarith [CompatibleSmoothingScale.radius_le hw.le])
    (fun x => (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val)
    (continuous_subtype_val.comp (F.continuous_regularCompatibleLowerNormalHeight i htame hΓ hw hwR))
    (F.abs_regularCompatibleLowerNormalHeight_le i htame hΓ hw hwR)

/-- Exact action along every normal line in the whole reach tube. -/
theorem regularCompatibleLowerAmbientHomeomorph_apply_offset
    (x : {x : Ambient d | infDist x (F.lowerPatch i)=w})
    (t : ℝ) (ht : t∈Ioo (-w) (R-w)) :
    F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR
      (x.val+t • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val) =
    x.val+NormalGraphReparametrization.reparametrize (w/2)
      (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val t •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w x.val :=
  NormalGraph.ambientHomeomorph_apply_offset (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ x t ht

/-- The graph motion fixes the complement of a buffered distance band. -/
theorem regularCompatibleLowerAmbientHomeomorph_eq_self {z : Ambient d}
    (hz : w/2≤|infDist z (F.lowerPatch i)-w|) :
    F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR z=z :=
  NormalGraph.ambientHomeomorph_eq_self (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ hz

theorem regularCompatibleLowerAmbientHomeomorph_dist_le (z : Ambient d) :
    dist (F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR z) z≤
      11*CompatibleSmoothingScale.radius w :=
  NormalGraph.ambientHomeomorph_dist_le (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) _ _ _ _ _ z

/-- Both complete sides of the actual level match the original distance
sides under the constructed ambient map. -/
theorem regularCompatibleLowerAmbientHomeomorph_sublevel_iff (z : Ambient d) :
    (F.regularCompatibleLowerFunction i w hw
      (F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR z)≤w ↔
        infDist z (F.lowerPatch i)≤w) ∧
    (F.regularCompatibleLowerFunction i w hw
      (F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR z)<w ↔
        infDist z (F.lowerPatch i)<w) := by
  by_cases hband : w/2≤|infDist z (F.lowerPatch i)-w|
  · rw [F.regularCompatibleLowerAmbientHomeomorph_eq_self i htame hΓ hw hwR hband]
    have he := F.compatibleLowerFunctionAtRadius_distance_bounds i
      (CompatibleSmoothingScale.radius w) (CompatibleSmoothingScale.radius_pos hw) z
    change infDist z (F.lowerPatch i)-11*CompatibleSmoothingScale.radius w≤
        F.regularCompatibleLowerFunction i w hw z ∧
      F.regularCompatibleLowerFunction i w hw z≤
        infDist z (F.lowerPatch i)+11*CompatibleSmoothingScale.radius w at he
    have hr := CompatibleSmoothingScale.radius_le hw.le
    by_cases hlo : infDist z (F.lowerPatch i)≤w
    · rw [abs_of_nonpos (sub_nonpos.mpr hlo)] at hband
      constructor <;> constructor <;> intro <;> linarith [he.1,he.2]
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hlo))] at hband
      constructor <;> constructor <;> intro <;> linarith [he.1,he.2]
  have hz : z∈NormalGraph.positiveTube (F.lowerPatch i) R :=
    NormalGraph.closedGraphBand_subset_positiveTube hw (by linarith)
      (show z∈NormalGraph.closedGraphBand (F.lowerPatch i) w from (lt_of_not_ge hband).le)
  let e := NearestPoint.levelTubeHomeomorph (F.isCompact_lowerPatch i) R
    (F.lowerPatch_hasReach i htame hΓ) hw (by linarith : w<R)
  let p := e.symm ⟨z,hz⟩
  let h : {x : Ambient d | infDist x (F.lowerPatch i)=w} → ℝ := fun x =>
    (F.regularCompatibleLowerNormalHeight i htame hΓ hw hwR x).val
  have hh : Continuous h := continuous_subtype_val.comp
    (F.continuous_regularCompatibleLowerNormalHeight i htame hΓ hw hwR)
  have hbound : ∀x, |h x|<w/2 := by
    intro x
    have hb := F.abs_regularCompatibleLowerNormalHeight_le i htame hΓ hw hwR x
    change |h x|≤11*CompatibleSmoothingScale.radius w at hb
    linarith [CompatibleSmoothingScale.radius_le hw.le]
  let q := NormalGraph.fiberHomeomorph (by linarith : 0<w/2)
    (by linarith : -w≤-(w/2)) (by linarith : w/2≤R-w) h hh hbound p
  have hcompare := F.regularCompatibleLower_compare_normalHeight i htame hΓ hw hwR
    p.1 q.2.val q.2.property
  change
    (F.regularCompatibleLowerFunction i w hw (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w p.1.val)≤w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val≤h p.1) ∧
    (F.regularCompatibleLowerFunction i w hw (p.1.val+
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val •
        NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w p.1.val)<w ↔
      NormalGraphReparametrization.reparametrize (w/2) (h p.1) p.2.val<h p.1) at hcompare
  have he : p.1.val+p.2.val • NearestPoint.levelNormal (F.isCompact_lowerPatch i) R w p.1.val=z :=
    congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
  rw [←he,F.regularCompatibleLowerAmbientHomeomorph_apply_offset i htame hΓ hw hwR
    p.1 p.2.val p.2.property,
    (NearestPoint.level_offset_spec (F.isCompact_lowerPatch i) R
      (F.lowerPatch_hasReach i htame hΓ) hw (by linarith) p.1.property p.2.property).1]
  constructor
  · exact hcompare.1.trans ((NormalGraphReparametrization.reparametrize_le_height_iff
      (by linarith : 0<w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))
  · exact hcompare.2.trans ((NormalGraphReparametrization.reparametrize_lt_height_iff
      (by linarith : 0<w/2) (hbound p.1) p.2.val).trans (by constructor <;> intro <;> linarith))

/-- Exact image of the WHOLE closed neighborhood, including its boundary. -/
theorem regularCompatibleLowerAmbientHomeomorph_image_cthickening :
    F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR '' cthickening w (F.lowerPatch i)=
      F.regularCompatibleLowerHole i w hw := by
  let H := F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR
  have hmem (x : Ambient d) : x∈cthickening w (F.lowerPatch i) ↔ infDist x (F.lowerPatch i)≤w := by
    rw [mem_cthickening_iff]
    exact ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.lowerPatch_nonempty i)) hw.le
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.regularCompatibleLowerAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).1.mpr
      ((hmem x).mp hx)
  · intro hz
    refine ⟨H.symm z,(hmem _).mpr ?_,H.apply_symm_apply z⟩
    apply (F.regularCompatibleLowerAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR (H.symm z)).1.mp
    change F.regularCompatibleLowerFunction i w hw (H (H.symm z))≤w
    rw [H.apply_symm_apply]
    exact hz

/-- Exact image of the open neighborhood as the strict corrected sublevel. -/
theorem regularCompatibleLowerAmbientHomeomorph_image_thickening :
    F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR '' thickening w (F.lowerPatch i)=
      {z | F.regularCompatibleLowerFunction i w hw z<w} := by
  let H := F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (F.regularCompatibleLowerAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).2.mpr
      ((mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mp hx)
  · intro hz
    refine ⟨H.symm z,(mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty i)).mpr ?_,H.apply_symm_apply z⟩
    apply (F.regularCompatibleLowerAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR (H.symm z)).2.mp
    change F.regularCompatibleLowerFunction i w hw (H (H.symm z))<w
    rw [H.apply_symm_apply]
    exact hz

theorem regularCompatibleLowerAmbientHomeomorph_image_thickening_interior :
    F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR '' thickening w (F.lowerPatch i)=
      interior (F.regularCompatibleLowerHole i w hw) := by
  rw [F.interior_regularCompatibleLowerHole i htame hΓ hw hwR]
  exact F.regularCompatibleLowerAmbientHomeomorph_image_thickening i htame hΓ hw hwR

/-- The actual ambient map restricts to a homeomorphism of closed regions. -/
def regularCompatibleLowerClosedRegionHomeomorph :
    cthickening w (F.lowerPatch i) ≃ₜ F.regularCompatibleLowerHole i w hw :=
  (F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR).subtype (fun x => by
    rw [mem_cthickening_iff]
    change infEDist x (F.lowerPatch i)≤ENNReal.ofReal w ↔
      F.regularCompatibleLowerFunction i w hw
        (F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR x)≤w
    exact (ENNReal.le_ofReal_iff_toReal_le (infEDist_ne_top (F.lowerPatch_nonempty i)) hw.le).trans
      (F.regularCompatibleLowerAmbientHomeomorph_sublevel_iff i htame hΓ hw hwR x).1.symm)

@[simp] theorem regularCompatibleLowerClosedRegionHomeomorph_apply
    (x : cthickening w (F.lowerPatch i)) :
    (F.regularCompatibleLowerClosedRegionHomeomorph i htame hΓ hw hwR x).val=
      F.regularCompatibleLowerAmbientHomeomorph i htame hΓ hw hwR x.val := rfl

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpper_compare_normalHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_apply_offset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_eq_self,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_dist_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_image_cthickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_image_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperAmbientHomeomorph_image_thickening_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperClosedRegionHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleUpperClosedRegionHomeomorph_apply,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLower_compare_normalHeight,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_apply_offset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_eq_self,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_dist_le,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_sublevel_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_image_cthickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_image_thickening,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerAmbientHomeomorph_image_thickening_interior,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerClosedRegionHomeomorph,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.regularCompatibleLowerClosedRegionHomeomorph_apply] do
    unless (← getEnv).contains decl do
      throwError "Missing declaration: {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
