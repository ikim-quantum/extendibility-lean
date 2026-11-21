import ExtendibilityPaper.SectionNine.BridgeCapTubeFaces

/-! A signed radial coordinate on the entire inner sphere of an annular end.
Its zero level is the rim of the attaching disk. All nearby inset faces are
disks in a single chart. Every point of the open band admits a smooth local
section of the height through that very point. -/
noncomputable section
open Set Function Metric Filter Topology
open scoped Manifold ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "S" => RoundBall.Boundary (m+1)
local notation "E" => Ambient m

private theorem capRadius_smooth {r : ℝ} (lo : -1 < r) (hi : r < 1) :
    ContDiffAt ℝ ∞ capRadius r := by
  have pos : 0 < (1-r)/(1+r) := div_pos (by linarith) (by linarith)
  unfold capRadius
  exact contDiffAt_const.mul (((contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.add contDiffAt_id) (by change 1+r ≠ 0; linarith)).sqrt pos.ne')

private theorem height_capRadius {r : ℝ} (lo : -1 < r) (hi : r < 1) :
    (4 - capRadius r ^ 2) / (capRadius r ^ 2 + 4) = r := by
  have a := height_le lo hi (capRadius_pos lo hi).le
  have b := height_lt lo hi (capRadius_pos lo hi).le
  exact le_antisymm (le_of_not_gt fun lt => (lt_irrefl _) (b.mpr lt)) (a.mp le_rfl)

/-- A local section of height through every point of every nonpolar latitude. -/
theorem sphere_height_section (q n : S) (lo : -1 < ⟪q.val,n.val⟫_ℝ)
    (hi : ⟪q.val,n.val⟫_ℝ < 1) :
    ∃ γ : ℝ → S, γ ⟪q.val,n.val⟫_ℝ = n ∧ ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 m) ∞ γ ⟪q.val,n.val⟫_ℝ ∧
      ∀ t ∈ Ioo (-1:ℝ) 1, ⟪q.val,(γ t).val⟫_ℝ = t := by
  let e := chartAt E q
  let h := ⟪q.val,n.val⟫_ℝ
  let v := e n
  have src : n ∈ e.source := mem_chart_source q lo
  have height : h = (4 - ‖v‖ ^ 2) / (‖v‖ ^ 2 + 4) := height_eq q src
  have rad : ‖v‖ = capRadius h := by
    refine le_antisymm ((height_le lo hi (norm_nonneg v)).mpr height.le) ?_
    exact le_of_not_gt fun lt => (lt_irrefl h) (((height_lt lo hi (norm_nonneg v)).mp lt).trans_le height.ge)
  have nv : 0 < ‖v‖ := rad ▸ capRadius_pos lo hi
  let u : ℝ → E := fun t => (capRadius t / ‖v‖) • v
  have here : u h = v := by simp [u, ←rad, nv.ne']
  have smooth : ContDiffAt ℝ ∞ u h := ((capRadius_smooth lo hi).div_const _).smul contDiffAt_const
  have si : ContMDiffOn (𝓡 m) (𝓡 m) ∞ e.symm e.target := contMDiffOn_chart_symm
  have all : e.target = univ := chart_target q
  refine ⟨e.symm ∘ u, ?_, ?_, ?_⟩
  · change e.symm (u h) = n
    rw [here, e.left_inv src]
  · exact (si.contMDiffAt (e.open_target.mem_nhds (all ▸ mem_univ _))).comp h smooth.contMDiffAt
  · intro t ht
    change ⟪q.val,(e.symm (u t)).val⟫_ℝ = t
    rw [chart_height]
    have norm : ‖u t‖ = capRadius t := by
      change ‖(capRadius t / ‖v‖) • v‖ = capRadius t
      rw [norm_smul, Real.norm_eq_abs,abs_of_pos (div_pos (capRadius_pos ht.1 ht.2) nv)]
      field_simp
    rw [norm, height_capRadius ht.1 ht.2]

/-- The closed physical face is the zero superlevel; all nonpolar
superlevels are concentric chart disks. The local sections certify
regularity at every point of the intermediate levels. -/
theorem exists_attaching_face_height [NeZero m] (f : RoundBall.Source m → S)
    (sm : ContMDiff (𝓡∂ m) (𝓡 m) ∞ f) (inj : Injective f)
    (reg : ∀ x, Injective (mfderiv (𝓡∂ m) (𝓡 m) f x)) :
    ∃ (ρ : S → ℝ) (e : OpenPartialHomeomorph S E),
      ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ ρ ∧ e.target = univ ∧
      (∃ (A : Ambient (m+1) ≃ₘ[ℝ] Ambient (m+1)) (q : S),
        ∀ n, ρ n = ⟪q.val,A n.val⟫_ℝ) ∧ range f = ρ ⁻¹' Ici 0 ∧
      (∀ r ∈ Ioo (-1:ℝ) 1, e.symm '' closedBall 0 (capRadius r) = ρ ⁻¹' Ici r) ∧
      ∀ n, ρ n ∈ Ioo (-1:ℝ) 1 → ∃ γ : ℝ → S, γ (ρ n) = n ∧
        ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 m) ∞ γ (ρ n) ∧ ∀ t ∈ Ioo (-1:ℝ) 1, ρ (γ t) = t := by
  obtain ⟨q,A,φ,_,_,collar,face⟩ := straighten_attaching_disk f sm inj reg
  let ρ (n : S) := ⟪q.val,(φ n).val⟫_ℝ
  let e := φ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E q)
  have de : ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ ρ :=
    (innerSL ℝ q.val).contDiff.contMDiff.comp ((RoundBall.contMDiff_boundary_coe _).comp φ.contMDiff)
  refine ⟨ρ,e,de,?_,⟨A,q,?_⟩,?_,?_,?_⟩
  · change (φ.toHomeomorph.toOpenPartialHomeomorph.trans (chartAt E q)).target = univ
    simp [chart_target]
  · intro n
    have eq : A n.val = (φ n).val := by simpa using collar n (r:=1) (by norm_num)
    change ⟪q.val,(φ n).val⟫_ℝ = _
    rw [eq]
  · ext n
    change n ∈ range f ↔ 0 ≤ ⟪q.val,(φ n).val⟫_ℝ
    change n ∈ range f ↔ φ n ∈ {y : S | 0 ≤ ⟪q.val,y.val⟫_ℝ}
    rw [←face]
    exact (show Injective (fun x => φ x) from φ.injective).mem_set_image.symm
  · intro r hr
    change (φ.symm ∘ (chartAt E q).symm) '' _ = _
    rw [image_comp, chart_cap q hr.1 hr.2]
    ext n
    constructor
    · rintro ⟨y,hy,rfl⟩
      change r ≤ ⟪q.val,(φ (φ.symm y)).val⟫_ℝ
      rwa [φ.apply_symm_apply]
    · intro hn
      exact ⟨φ n,hn,φ.symm_apply_apply n⟩
  · intro n hn
    obtain ⟨γ,base,smooth,section_eq⟩ := sphere_height_section q (φ n) hn.1 hn.2
    exact ⟨φ.symm ∘ γ, (congrArg φ.symm base).trans (φ.symm_apply_apply n),
      φ.symm.contMDiff.contMDiffAt.comp _ smooth, fun t ht => by
        change ⟪q.val,(φ (φ.symm (γ t))).val⟫_ℝ = t
        rw [φ.apply_symm_apply, section_eq t ht]⟩

/-- Regularity at a specified material point follows by differentiating its
local section. The signed height also distinguishes the interior of the
disk from its attaching rim. -/
theorem face_height_levels {ρ : S → ℝ} (sm : ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ ρ)
    (sections : ∀ n, ρ n ∈ Ioo (-1:ℝ) 1 → ∃ γ : ℝ → S, γ (ρ n) = n ∧
      ContMDiffAt 𝓘(ℝ,ℝ) (𝓡 m) ∞ γ (ρ n) ∧ ∀ t ∈ Ioo (-1:ℝ) 1, ρ (γ t) = t)
    {r : ℝ} (hr : r ∈ Ioo (-1:ℝ) 1) :
    (∀ n, ρ n = r → Surjective (mfderiv (𝓡 m) 𝓘(ℝ,ℝ) ρ n)) ∧
    interior (ρ ⁻¹' Ici r) = ρ ⁻¹' Ioi r ∧ frontier (ρ ⁻¹' Ici r) = ρ ⁻¹' {r} := by
  have closed : IsClosed (ρ ⁻¹' Ici r) := isClosed_Ici.preimage sm.continuous
  have openpart : interior (ρ ⁻¹' Ici r) = ρ ⁻¹' Ioi r := by
    apply Subset.antisymm _ (interior_maximal (preimage_mono Ioi_subset_Ici_self)
      (isOpen_Ioi.preimage sm.continuous))
    intro n hn
    have ge : r ≤ ρ n := interior_subset (s := ρ ⁻¹' Ici r) hn
    by_contra no
    have eq : ρ n = r := le_antisymm (le_of_not_gt no) ge
    obtain ⟨γ,base,sg,section_eq⟩ := sections n (eq ▸ hr)
    rw [eq] at base sg
    have eventually_mem : ∀ᶠ t in 𝓝 r, γ t ∈ interior (ρ ⁻¹' Ici r) :=
      sg.continuousAt (isOpen_interior.mem_nhds (base.symm ▸ hn))
    have impossible : ∀ᶠ t in 𝓝[<] r, False := by
      filter_upwards [eventually_mem.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hr),
        self_mem_nhdsWithin] with t hmem ht hlt
      have ht' : r ≤ ρ (γ t) := interior_subset (s := ρ ⁻¹' Ici r) hmem
      exact (not_lt_of_ge (section_eq t ht ▸ ht')) hlt
    exact impossible.exists.elim fun _ h => h
  refine ⟨?_,openpart,?_⟩
  · intro n eq
    obtain ⟨γ,base,sg,section_eq⟩ := sections n (eq ▸ hr)
    rw [eq] at base sg
    have germ : ρ ∘ γ =ᶠ[𝓝 r] id := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht using section_eq t ht
    have dif := germ.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=𝓘(ℝ,ℝ))
    rw [mfderiv_comp r (sm.mdifferentiableAt (by simp)) (sg.mdifferentiableAt (by simp)),
      mfderiv_id,base] at dif
    intro y
    exact ⟨mfderiv 𝓘(ℝ,ℝ) (𝓡 m) γ r y, DFunLike.congr_fun dif y⟩
  · rw [frontier,closed.closure_eq,openpart]
    ext n
    change (r ≤ ρ n ∧ ¬r < ρ n) ↔ ρ n = r
    exact ⟨fun h => le_antisymm (not_lt.mp h.2) h.1, fun h => by simp [h]⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces
open Lean Elab Command in
run_cmd do
  for ax in ← Lean.collectAxioms
      ``ExtendibilityPaper.SectionNine.BridgeSpine.TubeFaces.exists_attaching_face_height do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {ax}"
