import ExtendibilityPaper.SectionNine.BridgeFrameShiftedGerm
import ExtendibilityPaper.SectionNine.BridgeFrameRelativeOrientation

/-! Simultaneously match both true nonlinear attachment germs once the
occupied annuli and their marked centers agree. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]

def transverseCoordinates (R : V ≃ₗᵢ[ℝ] V) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr R.toContinuousLinearEquiv

/-- An unrestricted pair of material tube maps can have *both* attaching
germs aligned via one supported ambient isotopy and one transverse
isometry of the whole material parametrization. Each cap and outer filling
is invariant during this step. -/
theorem align_both_curved_ports {g h : ℝ × V → E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgi : ∀ s∈Icc (0:ℝ) 1, (materialFrame g s).IsInvertible)
    (hhi : ∀ s∈Icc (0:ℝ) 1, (materialFrame h s).IsInvertible)
    (hp : g 0=h 0) (hq : g (1,0)=h (1,0))
    (L F R D : Set E) (hl : L⊆F) (hr : R⊆D) (hdis : Disjoint F D)
    (hpF : h 0∈interior F) (hqD : h (1,0)∈interior D)
    (hgl : ∀ᶠ z in 𝓝 (0:ℝ × V), g z∈L ↔ z.1≤0)
    (hhl : ∀ᶠ z in 𝓝 (0:ℝ × V), h z∈L ↔ z.1≤0)
    (hgr : ∀ᶠ z in 𝓝 ((1,0):ℝ × V), g z∈R ↔ 1≤z.1)
    (hhr : ∀ᶠ z in 𝓝 ((1,0):ℝ × V), h z∈R ↔ 1≤z.1) :
    ∃ (B : V ≃ₗᵢ[ℝ] V) (A : ℝ → E ≃ₘ[ℝ] E), ContDiff ℝ ∞ (fun z : ℝ × E => A z.1 z.2) ∧
      (∀ x, A 0 x=x) ∧ (∀ t∈Icc (0:ℝ) 1, A t '' L=L ∧ A t '' F=F ∧ A t '' R=R ∧ A t '' D=D) ∧
      (∀ᶠ z in 𝓝 (0:ℝ × V), A 1 (g (transverseCoordinates B z))=h z) ∧
      ∀ᶠ z in 𝓝 ((1,0):ℝ × V), A 1 (g (transverseCoordinates B z))=h z := by
  let c : ℝ × V := (1,0)
  have c0 : (0:ℝ)∈Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have c1 : (1:ℝ)∈Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨A₀,ha₀⟩ := hgi 0 c0
  obtain ⟨A₁,ha₁⟩ := hgi 1 c1
  obtain ⟨B₀,hb₀⟩ := hhi 0 c0
  obtain ⟨B₁,hb₁⟩ := hhi 1 c1
  obtain ⟨B,hori₀,hori₁⟩ := orient_raw_tube_pair hg hh hgi hhi A₀ A₁ B₀ B₁ ha₀.symm ha₁.symm hb₀.symm hb₁.symm
  let T := transverseCoordinates B
  have hTc : T c=c := by simp [T,transverseCoordinates,c]
  have hIT : Tendsto T (𝓝 c) (𝓝 c) := by simpa only [hTc] using T.continuous.tendsto c
  have hT₀ : Tendsto T (𝓝 0) (𝓝 0) := by simpa only [map_zero] using T.continuous.tendsto 0
  have dg₀ : HasFDerivAt g A₀.toContinuousLinearMap 0 := ha₀ ▸ (hg.differentiable (by simp) _).hasFDerivAt
  have dg₁ : HasFDerivAt g A₁.toContinuousLinearMap c := ha₁ ▸ (hg.differentiable (by simp) _).hasFDerivAt
  have dh₀ : HasFDerivAt h B₀.toContinuousLinearMap 0 := hb₀ ▸ (hh.differentiable (by simp) _).hasFDerivAt
  have dh₁ : HasFDerivAt h B₁.toContinuousLinearMap c := hb₁ ▸ (hh.differentiable (by simp) _).hasFDerivAt
  let k := g ∘ T
  have hk : ContDiff ℝ ∞ k := hg.comp T.contDiff
  have dk₀ : HasFDerivAt k (T.trans A₀).toContinuousLinearMap 0 :=
    (show HasFDerivAt g A₀.toContinuousLinearMap (T 0) from by simpa only [map_zero] using dg₀).comp _ T.toContinuousLinearMap.hasFDerivAt
  have dk₁ : HasFDerivAt k (T.trans A₁).toContinuousLinearMap c :=
    (show HasFDerivAt g A₁.toContinuousLinearMap (T c) from by simpa only [hTc] using dg₁).comp _ T.toContinuousLinearMap.hasFDerivAt
  let I := ContinuousLinearEquiv.refl ℝ (ℝ × V)
  let J : (ℝ × V) ≃L[ℝ] (ℝ × V) := ContinuousLinearEquiv.neg ℝ
  have hnear : ∀ᶠ z in 𝓝 (0:ℝ × V), k z∈L ↔ (I.symm (z-0)).1≤0 := by
    filter_upwards [hT₀.eventually hgl] with z hz
    rw [sub_zero]; exact hz
  have hneg (z : ℝ × V) : (J.symm (z-c)).1≤0 ↔ 1≤z.1 := by
    change -(z.1-1)≤0 ↔ 1≤z.1
    constructor <;> intro h <;> linarith
  have hfar : ∀ᶠ z in 𝓝 c, k z∈R ↔ (J.symm (z-c)).1≤0 := by
    filter_upwards [hIT.eventually hgr] with z hz using hz.trans (hneg _).symm
  obtain ⟨U,hU,hU₀,hUL,hUfix,hU₁⟩ := match_curved_port_at hk hh 0 (h 0)
    (by simpa [k] using hp) rfl I (T.trans A₀) B₀ dk₀ dh₀ isOpen_interior hpF hnear
    (by filter_upwards [hhl] with z hz; rw [sub_zero]; exact hz) hori₀
  obtain ⟨W,hW,hW₀,hWR,hWfix,hW₁⟩ := match_curved_port_at hk hh c (h c)
    (by simpa [k,hTc] using hq) rfl J (T.trans A₁) B₁ dk₁ dh₁ isOpen_interior hqD hfar
    (by filter_upwards [hhr] with z hz using hz.trans (hneg _).symm) hori₁
  let A (t : ℝ) := (U t).trans (W t)
  have hF (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : U t '' F=F := image_eq_of_fixed_exterior interior_subset _ (hUfix _ ht)
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : W t '' D=D := image_eq_of_fixed_exterior interior_subset _ (hWfix _ ht)
  have uf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (U t) id D :=
    fun x hx => hUfix _ ht _ (fun hi => disjoint_left.mp hdis (interior_subset hi) hx)
  have wf (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : EqOn (W t) id F :=
    fun x hx => hWfix _ ht _ (fun hi => disjoint_left.mp hdis hx (interior_subset hi))
  refine ⟨B,A,hW.comp (contDiff_fst.prodMk hU),fun x => (congrArg (W 0) (hU₀ x)).trans (hW₀ x),?_,?_,?_⟩
  · intro t ht
    change (W t ∘ U t) '' L=L ∧ (W t ∘ U t) '' F=F ∧ (W t ∘ U t) '' R=R ∧ (W t ∘ U t) '' D=D
    simp only [image_comp,hUL _ ht,hF _ ht,(wf _ ht).image_eq,((wf _ ht).mono hl).image_eq,
      (uf _ ht).image_eq,((uf _ ht).mono hr).image_eq,image_id,hD _ ht,hWR _ ht,and_self]
  · filter_upwards [hU₁,hh.continuous.continuousAt (isOpen_interior.mem_nhds hpF)] with z hz hm
    exact (congrArg (W 1) hz).trans (wf 1 c1 (interior_subset hm))
  · have hkc : k c=h c := by simpa [k,hTc] using hq
    have hm := hk.continuous.continuousAt (x:=c) (show interior D∈𝓝 (k c) from hkc ▸ isOpen_interior.mem_nhds hqD)
    filter_upwards [hW₁,hm] with z hz hzin
    exact (congrArg (W 1) (uf 1 c1 (interior_subset hzin))).trans hz

end ExtendibilityPaper.SectionNine.BridgeFrame
