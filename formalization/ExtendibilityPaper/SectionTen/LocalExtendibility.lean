import ExtendibilityPaper.SectionTen.ConfigurationRecovery
import ExtendibilityPaper.SectionTen.PureGround
import ExtendibilityPaper.SectionTen.RegionalUpgrade
import ExtendibilityPaper.SectionTen.SiteRecovery
import ExtendibilityPaper.Quantum.GlobalState

/-! Recovery from the two LTQO windows of a commuting spherical completion,
using finite-site configurations and the actual complete quantum channel. -/

noncomputable section
set_option maxHeartbeats 1500000
universe u
open Matrix
open scoped Kronecker
namespace ExtendibilityPaper.SectionTen
open FiniteSystem FiniteLocalAxioms LocalPurifiabilityEntropy

variable {Ω : Type u} {ι : Type*} [DecidableEq Ω] {H : Ω → Type u}
variable [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

private theorem embed_injective {T W : Finset Ω} (h : T ⊆ W) (ρ : QState (Basis H W)) :
    Function.Injective (embedObservable (H := H) h) := by
  have base : Nonempty (Basis H W) := by
    by_contra! hh
    have ht := ρ.trace_one
    simp [Matrix.trace] at ht
  let d := ((split h) (Classical.choice base)).2
  intro P Q he
  ext a b
  have hh := congrArg (fun X : Operator (Basis H W) =>
    X ((split h).symm (a,d)) ((split h).symm (b,d))) he
  change (P ⊗ₖ (1 : Operator (Basis H (W \ T)))) ((split h) ((split h).symm (a,d)))
    ((split h) ((split h).symm (b,d))) = (Q ⊗ₖ (1 : Operator (Basis H (W \ T))))
    ((split h) ((split h).symm (a,d))) ((split h) ((split h).symm (b,d))) at hh
  simpa using hh

theorem LocalHamiltonian.CommutingOn.restrict (K : LocalHamiltonian H ι) {U W : Finset Ω}
    (h : K.CommutingOn W) (hUW : U ⊆ W) (ρ : QState (Basis H W)) : K.CommutingOn U := by
  intro i hi j hj
  apply embed_injective hUW ρ
  rw [map_mul, map_mul, embedObservable_trans, embedObservable_trans]
  exact (h i (hi.trans hUW) j (hj.trans hUW)).eq

local macro "sites" : tactic => `(tactic|
  ((try apply Finset.ext) <;> simp only [FiniteLocalAxioms.Configuration.support,
    FiniteLocalAxioms.Configuration.input, FiniteLocalAxioms.Configuration.output,
    Finset.disjoint_left, Finset.subset_iff, Finset.mem_union, Finset.mem_inter,
    Finset.mem_sdiff] at * <;> grind))

/-- The exterior LTQO test upgrades a zero-energy Petz output to equality
on the actual purifier together with the requested `BC` output. The target
configuration `q` may be weaker than the thin configuration `p`. -/
theorem extendible_of_exterior_ltqo [Fintype ι] (K : LocalHamiltonian H ι) {W collar : Finset Ω}
    (p q : Configuration Ω) (hstrong : p.Stronger q) (hqW : q.support ⊆ W)
    (hsmall : p.D ∪ p.E ⊆ collar) (hlarge : collar ⊆ q.D ∪ q.E)
    (hc : K.CommutingOn W)
    (hLT : K.LTQO (Finset.sdiff_subset_sdiff_right W hsmall))
    (cover : ∀ i, K.Q i ≠ 1 → K.support i ⊆ W \ p.D →
      K.support i ⊆ (W \ p.support) ∪ p.input ∨ K.support i ⊆ p.input ∪ p.C)
    (ψ : QState (Basis H W)) (hp : IsPure ψ) (hz : K.ZeroEnergy ψ) :
    q.Extendible H (restrictState hqW ψ) := by
  let left := (W \ p.support) ∪ p.input
  let I := left ∩ q.input
  let F := left \ I
  let L := I ∪ p.C
  let Y := W \ q.support
  obtain ⟨hsIn, hsDE, hsC, hsSupp⟩ := hstrong
  have pd := p.disjoint_BD
  have pe := p.disjoint_BE
  have pc := p.disjoint_BC
  have pcd := p.disjoint_CD
  have pce := p.disjoint_CE
  have pde := p.disjoint_DE
  have qbd := q.disjoint_BD
  have qbe := q.disjoint_BE
  have qcd := q.disjoint_CD
  have qce := q.disjoint_CE
  have hI : I ⊆ q.input := Finset.inter_subset_right
  have hF : Disjoint F L := by dsimp [F,L,I,left]; sites
  have hIC : Disjoint I p.C := by dsimp [I,left]; sites
  have hELW : F ∪ L ⊆ W := by dsimp [F,L,I,left]; sites
  have hEI : F ∪ I ⊆ W := by dsimp [F,I,left]; sites
  have hLW : L ⊆ W := Finset.subset_union_right.trans hELW
  have hWin : W \ (p.D ∪ p.E) ⊆ F ∪ L := by dsimp [F,L,I,left]; sites
  have hY : Y ⊆ F := by dsimp [Y,F,I,left]; sites
  have hOut : q.output ⊆ L := by dsimp [L,I,left]; sites
  have hTarget : Y ∪ q.output ⊆ W \ collar := by dsimp [Y]; sites
  have hcov (i : ι) (hne : K.Q i ≠ 1) (hi : K.support i ⊆ F ∪ L) :
      K.support i ⊆ F ∪ I ∨ K.support i ⊆ L := by
    apply (cover i hne (hi.trans (by dsimp [F,L,I,left]; sites))).imp
    · exact fun h => h.trans (by dsimp [F,I,left]; sites)
    · exact fun h => h.trans (by dsimp [L,I,left]; sites)
  obtain ⟨g⟩ := K.groundReference_exists (restrictState hLW ψ) (hz.restrict K hLW)
  let R := K.sitePetz hIC g
  let η := restrictState hEI ψ
  have hs := LocalHamiltonian.supported_map (restriction (H := H)
    (Finset.subset_union_left : I ⊆ L))
      ((g.supported_iff K _).mpr (hz.restrict K hLW))
  change (restrictState Finset.subset_union_left (restrictState hLW ψ)).SupportedBy
    (restrictState Finset.subset_union_left g.state) at hs
  rw [restrictState_trans] at hs
  have hτ := K.sitePetz_zeroEnergy_nontrivial hF hIC g (hc.restrict K hELW ψ) hcov η (hz.restrict K hEI)
    (by change (restrictState Finset.subset_union_right (restrictState hEI ψ)).SupportedBy _; rwa [restrictState_trans])
  let τ := (extendOnUnion (hF.mono_right Finset.subset_union_left) hF R).mapState η
  have hzτ : K.ZeroEnergy τ := hτ
  have he := hLT (restrictState hWin τ) (restrictState (hWin.trans hELW) ψ)
    (hzτ.restrict K hWin) (hz.restrict K _)
  have he' := congrArg (restrictState (H := H) hTarget) he
  apply configuration_recovery_of_joint_marginal q hqW (Y := Y)
    (by dsimp [Y]; sites) (by dsimp [Y]; sites) (hF.mono_right Finset.subset_union_left)
    hF hY hI hOut hEI ψ hp R
  simpa only [restrictState_trans] using he'

/-- Theorem `thm:LTQO_local_extendibility` on finite physical sites. The
first LTQO window identifies the ground-state marginal with the completion
reference. The second LTQO window, the collar inclusions, and the local
term cover give a CPTP recovery channel for each requested configuration. -/
theorem ltqo_local_extendibility (K : LocalHamiltonian H ι)
    {X B V G Z collar : Finset Ω} [Finite {i // K.support i ⊆ X}] (p q : Configuration Ω) (hstrong : p.Stronger q)
    (c : K.SphericalCompletion X B V) (hc : c.IsCommuting K)
    (hGX : G ⊆ X) (hX : X ⊆ Z) (hqG : q.support ⊆ G) (hinner : K.LTQO hGX)
    (hsmall : p.D ∪ p.E ⊆ collar) (hlarge : collar ⊆ q.D ∪ q.E)
    (hout : (K.addCap X (B ∪ V) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ X) hsmall))
    (hcover : ∀ i, (K.addCap X (B ∪ V) c.cap c.cap_projection).Q i ≠ 1 →
      (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ (B ∪ X) \ p.D →
      (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ ((B ∪ X) \ p.support) ∪ p.input ∨
        (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ p.input ∪ p.C)
    (σ : QState (Basis H Z)) (hσ : K.ZeroEnergy σ) :
    q.Extendible H (q.reference H ((hqG.trans hGX).trans hX) σ) := by
  letI : Fintype {i // K.support i ⊆ X} := Fintype.ofFinite _
  let K' := K.addCap X (B ∪ V) c.cap c.cap_projection
  obtain ⟨τ, hzτ, _⟩ := c.unique_ground
  obtain ⟨ψ, hp, hz⟩ := K'.exists_pure_zeroEnergy hzτ
  have hXW : X ⊆ B ∪ X := Finset.subset_union_right
  have hcap : B ∪ V ⊆ B ∪ X := Finset.union_subset_union (Finset.Subset.refl B) c.collar_subset
  have hphys := ((K.addCap_zeroEnergy_iff hXW hcap c.cap c.cap_projection ψ).mp hz).1
  have he := hinner (restrictState hXW ψ) (restrictState hX σ) hphys (hσ.restrict K hX)
  have href := congrArg (restrictState (H := H) hqG) he
  simp only [restrictState_trans] at href
  unfold FiniteLocalAxioms.Configuration.reference
  rw [← href]
  exact extendible_of_exterior_ltqo K' p q hstrong _ hsmall hlarge hc hout hcover ψ hp hz

/-- Global-state form of Theorem `thm:LTQO_local_extendibility`. The
whole lattice and term family may be infinite. Only terms contained in the
finite patch `X` need form a finite family. -/
theorem ltqo_global_extendibility (K : LocalHamiltonian H ι)
    {X B V G collar : Finset Ω} [Finite {i // K.support i ⊆ X}] (p q : Configuration Ω) (hstrong : p.Stronger q)
    (c : K.SphericalCompletion X B V) (hc : c.IsCommuting K)
    (hGX : G ⊆ X) (hqG : q.support ⊆ G) (hinner : K.LTQO hGX)
    (hsmall : p.D ∪ p.E ⊆ collar) (hlarge : collar ⊆ q.D ∪ q.E)
    (hout : (K.addCap X (B ∪ V) c.cap c.cap_projection).LTQO
      (Finset.sdiff_subset_sdiff_right (B ∪ X) hsmall))
    (hcover : ∀ i, (K.addCap X (B ∪ V) c.cap c.cap_projection).Q i ≠ 1 →
      (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ (B ∪ X) \ p.D →
      (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ ((B ∪ X) \ p.support) ∪ p.input ∨
        (K.addCap X (B ∪ V) c.cap c.cap_projection).support i ⊆ p.input ∪ p.C)
    (σ : GlobalState H) (hσ : K.ZeroEnergy (σ.state X)) :
    q.Extendible H (σ.state q.support) := by
  have h := ltqo_local_extendibility K p q hstrong c hc hGX (Finset.Subset.refl X)
    hqG hinner hsmall hlarge hout hcover (σ.state X) hσ
  change q.Extendible H (restrictState _ (σ.state X)) at h
  rwa [σ.consistent] at h

end ExtendibilityPaper.SectionTen
