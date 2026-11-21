import ExtendibilityPaper.SectionNine.BridgeCapRimExtension
import ExtendibilityPaper.SectionNine.BridgeCapRigidCoordinates

/-! Match the given material coordinates, including the rim, to any chosen
round hemisphere. Each side of a handle can use its own filled-end map. -/
noncomputable section
open Set Metric Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry
variable {m : ℕ} [NeZero m]
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)

/-- Match a neighborhood beyond the rim in both the transverse and radial
directions. The auxiliary face extends the given material labels pointwise. -/
theorem match_attaching_neighborhood (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (wanted : S) :
    ∃ (r : ℝ) (h : E → S) (A : V ≃ₘ[ℝ] V), 1 < r ∧
      ContMDiffOn (𝓡 m) (𝓡 m) ∞ h (closedBall 0 r) ∧ (∀ x : RoundBall.Source m, h x.val = f x) ∧
      (∀ z, ‖A z‖ = ‖z‖) ∧ ∀ z ∈ closedBall 0 r, ∀ b : ℝ, 3/4 ≤ b →
        A (b • (h z).val) = b • ((chartAt E wanted).symm ((2:ℝ) • z)).val := by
  obtain ⟨e,D,⟨pole,hpole⟩,all,inside,se,si,coord⟩ := attaching_disk_chart f smooth inj regular
  obtain ⟨u,Bu,su,sv,agrees⟩ := chart_of_disk_embedding D
  obtain ⟨δ,hδ,larger⟩ := (isCompact_closedBall (0:E) 1).exists_cthickening_subset_open u.open_source Bu
  rw [cthickening_closedBall hδ.le zero_le_one] at larger
  obtain ⟨O,A,φ,normA,_,collar,place⟩ := place_charted_cap_face e all se si u su sv
    (add_pos hδ zero_lt_one) (by norm_num : (0:ℝ)<2) larger
  obtain ⟨R,frame⟩ := match_cap_frames pole wanted O.symm
  let h : E → S := e.symm ∘ u
  have sh : ContMDiffOn (𝓡 m) (𝓡 m) ∞ h (closedBall 0 (δ+1)) :=
    si.comp (su.mono larger).contMDiffOn (fun _ _ => all ▸ mem_univ _)
  have ext (x : RoundBall.Source m) : h x.val = f x := by
    change e.symm (u x.val) = _
    rw [agrees x.property,D.ambientMap_coe,coord,e.left_inv (inside ⟨x,rfl⟩)]
  refine ⟨δ+1,h,A.trans R.toContinuousLinearEquiv.toDiffeomorph,by linarith,sh,ext,
    fun z => (R.norm_map _).trans (normA z),?_⟩
  intro z hz b hb
  have placed : φ (h z) = (chartAt E pole).symm ((2:ℝ) • O z) := by
    simpa only [←hpole,h,comp_apply] using place z hz
  change R (A (b • (h z).val)) = _
  rw [collar (h z) hb,placed,map_smul,frame,map_smul,O.symm_apply_apply]

/-- A single diffeomorphism of the filled end sends the entire parametrized
attachment to the specified hemisphere. On its collar this equality holds
at every radial level. Both orientations of the original face are allowed. -/
theorem match_attaching_face (f : RoundBall.Source m → S)
    (smooth : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (regular : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x))
    (wanted : S) :
    ∃ A : V ≃ₘ[ℝ] V, (∀ z, ‖A z‖ = ‖z‖) ∧
      ∀ (x : RoundBall.Source m) {b : ℝ}, 3/4 ≤ b →
        A (b • (f x).val) = b • ((chartAt E wanted).symm ((2:ℝ) • x.val)).val := by
  obtain ⟨r,h,A,hr,_,ext,normA,place⟩ := match_attaching_neighborhood f smooth inj regular wanted
  exact ⟨A,normA,fun x b hb => by
    simpa only [ext x] using place x.val (closedBall_subset_closedBall hr.le x.property) b hb⟩

end ExtendibilityPaper.SectionNine.BridgeSpine
