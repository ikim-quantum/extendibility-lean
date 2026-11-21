import ExtendibilityPaper.SectionNine.BridgeCapMatchedAttachment

/-! Place a prescribed open face chart, so that a subsequently prescribed
collar has the same zero section on both sides of the attaching rim. -/
noncomputable section
open Set Metric Function Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "S" => RoundBall.Boundary (m+1)

/-- Preserves the supplied chart as a germ on the full closed unit disk.
The width past the rim is chosen after the chart has been specified. -/
theorem match_prescribed_face_neighborhood (h : OpenPartialHomeomorph E S)
    (cover : closedBall (0:E) 1 ⊆ h.source)
    (sh : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h h.source)
    (sih : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h.symm h.target) (wanted : S) :
    ∃ (r : ℝ) (A : V ≃ₘ[ℝ] V), 1<r ∧ closedBall 0 r ⊆ h.source ∧
      (∀ z, ‖A z‖=‖z‖) ∧ ∀ x ∈ closedBall (0:E) r, ∀ b : ℝ, 3/4≤b →
        A (b • (h x).val)=b • ((chartAt E wanted).symm ((2:ℝ) • x)).val := by
  let f (x : RoundBall.Source m) := h x.val
  have cf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (h.continuousOn.mono cover)
  have inj : Injective f := fun x y eq => Subtype.ext (h.injOn (cover x.property) (cover y.property) eq)
  obtain ⟨p,missing⟩ := attaching_disk_omits_point f cf inj
  let e := chartAt E (-p)
  let : Fact (Module.finrank ℝ V = m+1) := ⟨by simp [Ambient]⟩
  have src : e.source={p}ᶜ := by
    change (stereographic' m (- -p)).source=_
    rw [neg_neg,stereographic'_source]
  have tgt : e.target=univ := stereographic'_target _
  have se : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e e.source := contMDiffOn_chart
  have si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target := contMDiffOn_chart_symm
  let u := h.trans e
  have inside : closedBall (0:E) 1 ⊆ u.source := by
    intro x hx
    refine ⟨cover hx,?_⟩
    rw [mem_preimage,src]
    exact fun eq => missing ⟨⟨x,hx⟩,eq⟩
  have su : ContDiffOn ℝ ∞ u u.source := by
    exact (se.comp (sh.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)).contDiffOn
  have sv : ContDiffOn ℝ ∞ u.symm u.target := by
    exact (sih.comp (si.mono (fun _ hx => hx.1)) (fun _ hx => hx.2)).contDiffOn
  obtain ⟨δ,pos,big⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open u.open_source inside
  rw [cthickening_closedBall pos.le zero_le_one] at big
  obtain ⟨O,A,φ,normA,_,collar,place⟩ := place_charted_cap_face e tgt se si u su sv
    (add_pos pos zero_lt_one) (by norm_num : (0:ℝ)<2) big
  obtain ⟨R,frame⟩ := match_cap_frames (-p) wanted O.symm
  refine ⟨δ+1,A.trans R.toContinuousLinearEquiv.toDiffeomorph,by linarith,
    fun x hx => (big hx).1,fun x => (R.norm_map _).trans (normA x),?_⟩
  intro x hx b hb
  have agree : e.symm (u x)=h x := e.left_inv (big hx).2
  have placed := place x hx
  rw [agree] at placed
  change R (A (b • (h x).val))=_
  rw [collar (h x) hb,placed,map_smul,frame,map_smul,O.symm_apply_apply]

end ExtendibilityPaper.SectionNine.BridgeSpine
