import ExtendibilityPaper.SectionNine.BridgeShellCollarSlide

/-! # Straightening the two sides of a material rim

On the signed collar of the actual source, a smooth isotopy straightens the
inner sphere of the annulus near the entire contact locus. It can be
supported within any prescribed open neighborhood of that locus and at
arbitrarily small depths. The construction is insensitive to intersections
with other sheets in physical space. -/
noncomputable section
set_option quotPrecheck false
open Set Metric Filter Function Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.BridgeSpine
open ExtendibilityPaper.Geometry TameParameterSpace SmoothNormalReparametrization
section Motion
variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient m) N]
local notation "Cyl" => (𝓡 m).prod 𝓘(ℝ,ℝ)
omit [TopologicalSpace N] in
private theorem clock_bound {n : N} {k : N → ℝ} {β : ℝ} (bnd : ∀ v, |k v|≤β/2) (u : ℝ) :
    |Real.smoothTransition u*k n|≤β/2 := by
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (bnd n)

def timedRimSlide {β : ℝ} (hb : 0<β) (k : N→ℝ) (sk : ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ k)
    (bound : ∀ v, |k v|≤β/2) (u : ℝ) : Diffeomorph Cyl Cyl (N×ℝ) (N×ℝ) ∞ :=
  rimSlide hb (fun n => Real.smoothTransition u*k n) (contMDiff_const.mul sk) (fun _ => clock_bound bound u)

theorem timedRimSlide_smooth {β : ℝ} (hb : 0<β) (k : N→ℝ) (sk : ContMDiff (𝓡 m) 𝓘(ℝ,ℝ) ∞ k)
    (bound : ∀ v, |k v|≤β/2) :
    ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => timedRimSlide hb k sk bound z.1 z.2) ∧
    ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => (timedRimSlide hb k sk bound z.1).symm z.2) := by
  have foot : ContMDiff (𝓘(ℝ,ℝ).prod Cyl) (𝓡 m) ∞ (fun z : ℝ × (N×ℝ) => z.2.1) :=
    contMDiff_fst.comp contMDiff_snd
  have depth : ContMDiff (𝓘(ℝ,ℝ).prod Cyl) 𝓘(ℝ,ℝ) ∞ (fun z : ℝ × (N×ℝ) => z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have height := ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul (sk.comp foot))
  refine ⟨foot.prodMk ((contDiff_reparametrize hb).contMDiff.comp (height.prodMk_space depth)),foot.prodMk ?_⟩
  intro z
  exact (contDiffAt_inverse hb (clock_bound (n:=z.2.1) bound z.1)).contMDiffAt.comp z
    ((height.prodMk_space depth) z)
end Motion

variable {d : ℕ} [NeZero d] {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace M] [T2Space M]
  {b : SmoothBoundary d M N} {R : ℝ} (p : Point b R)
local notation "Cyl" => (𝓡 (d-1)).prod 𝓘(ℝ,ℝ)

/-- All material boundary contacts of the closed annulus with its inner
sphere. The set includes the portion of the sphere away from the handle. -/
def shellContacts (A : Set M) (G : SmoothDiskEmbedding d) : Set N :=
  b.inclusion ⁻¹' A ∩ (p.f.map ∘ b.inclusion) ⁻¹' frontier G.image

/-- The signed cylinder is unchanged over excluded material faces and at
depths beyond the requested scale. Inside a single uniform band over all
contacts, the terminal isotopy puts the actual sphere at zero and the
actual filling on the positive side. -/
theorem standard_shell_rim_isotopy {A : Set M} (hA : IsCompact A) (inj : InjOn p.f.map A)
    {F : Set (Ambient d)} (G : SmoothDiskEmbedding d) (nested : G.image⊆interior F)
    (shell : p.f.map '' A = F \ interior G.image) {s : ℝ} (tame : G.IsTameBoundary s)
    {O : Set N} (openO : IsOpen O) (allow : shellContacts p A G⊆O) {η : ℝ} (hη : 0<η) :
    ∃ (e : ℝ → Diffeomorph Cyl Cyl (N×ℝ) (N×ℝ) ∞) (V : Set N) (ρ : ℝ),
      IsOpen V ∧ shellContacts p A G⊆V ∧ V⊆O ∧ 0<ρ ∧ ρ<R ∧ ρ<η ∧
      ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => e z.1 z.2) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod Cyl) Cyl ∞ (fun z : ℝ × (N×ℝ) => (e z.1).symm z.2) ∧
      (∀ t≤0, ∀ z, e t z=z) ∧ (∀ t z, (e t z).1=z.1 ∧ (e t z).2≤z.2) ∧
      (∀ t z, z.1∉O ∨ η≤|z.2| → e t z=z) ∧
      ∀ n∈V, ∀ t : ℝ, |t|<ρ →
        (rimOffset p n (e 1 (n,t)).2∈G.image ↔ 0≤t) ∧
        (rimOffset p n (e 1 (n,t)).2∈interior G.image ↔ 0<t) ∧
        (rimOffset p n (e 1 (n,t)).2∈frontier G.image ↔ t=0) := by
  let : CompactSpace N := b.compactSpace
  let : T2Space N := b.embedding.t2Space
  let D := shellContacts p A G
  have compactD : IsCompact D := ((hA.isClosed.preimage b.inclusion.contMDiff.continuous).inter
    (isClosed_frontier.preimage (p.f.map.contMDiff.continuous.comp b.inclusion.contMDiff.continuous))).isCompact
  obtain ⟨atD,U,op,inc,smooth,ε,hε,hR,form⟩ := compact_annulus_rim_normal_form p hA inj G shell tame
    compactD (fun _ hn => hn.1) (fun _ hn => nested (G.isClosed_image.frontier_subset hn.2)) (fun _ hn => hn.2)
  let β := min ε η/4
  have hb : 0<β := by dsimp [β]; positivity
  have bandε : 5*β/4<ε := by dsimp [β]; linarith [min_le_left ε η]
  have bandη : 5*β/4<η := by dsimp [β]; linarith [min_le_right ε η]
  obtain ⟨k,sk,both,off,eq⟩ := localize_rim_height compactD op inc openO allow smooth (fun n hn => (atD n hn).1)
    (fun _ => neg_nonpos.mpr infDist_nonneg) (half_pos hb)
  let bound (n : N) := (both n).1
  let e := timedRimSlide hb k sk bound
  obtain ⟨V,hV,DV,Veq⟩ := eventually_nhdsSet_iff_exists.mp eq
  have hs := timedRimSlide_smooth hb k sk bound
  refine ⟨e,V∩(U∩O),5*β/4,hV.inter (op.inter openO),subset_inter DV (subset_inter inc allow),
    fun _ hn => hn.2.2,by positivity,bandε.trans hR,bandη,hs.1,hs.2,?_,?_,?_,?_⟩
  · intro t ht z
    apply Prod.ext
    · rfl
    · change reparametrize hb (Real.smoothTransition t*k z.1) z.2=z.2
      rw [Real.smoothTransition.zero_of_nonpos ht,zero_mul,reparametrize_zero_height]
  · intro t z
    refine ⟨rfl,?_⟩
    change z.2 + Real.smoothTransition t*k z.1*cutoff hb z.2≤z.2
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (both _).2) (cutoff_nonneg hb _))
  · intro t z hfix
    apply Prod.ext
    · rfl
    · change reparametrize hb (Real.smoothTransition t*k z.1) z.2=z.2
      rcases hfix with outside|deep
      · rw [off _ outside,mul_zero,reparametrize_zero_height]
      · exact reparametrize_eq_self hb _ (bandη.le.trans deep)
  · intro n hn t ht
    have eqH := Veq n hn.1
    change k n=rimHeight p G n at eqH
    have final : (e 1 (n,t)).2=reparametrize hb (k n) t := by
      change reparametrize hb (Real.smoothTransition 1*k n) t=_
      rw [Real.smoothTransition.one_of_one_le le_rfl,one_mul]
    have inside := ((abs_reparametrize_lt_iff hb (k n) (bound n) t).mpr ht).trans bandε
    obtain ⟨closed,opened,face⟩ := (form n hn.2.1).2.2.1 _ inside
    rw [final,closed,opened,face,←eqH]
    have mono := strictMono_reparametrize hb (k n) (bound n)
    simpa only [reparametrize_zero] using And.intro
      (mono.le_iff_le (a:=0) (b:=t)) (And.intro (mono.lt_iff_lt (a:=0) (b:=t))
        ((show reparametrize hb (k n) 0 = reparametrize hb (k n) t ↔ 0=t from mono.injective.eq_iff).trans eq_comm))

end ExtendibilityPaper.SectionNine.BridgeSpine
#print axioms ExtendibilityPaper.SectionNine.BridgeSpine.standard_shell_rim_isotopy
