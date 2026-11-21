import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ExtendFrom
import Mathlib.Tactic

/-! A lift confined to a compact source set extends to the closed endpoint.
An actual local inverse at a cluster point fixes the entire connected tail;
no global physical injectivity or closed-endpoint collar is assumed. -/
noncomputable section
open Set Filter Topology
namespace ExtendibilityPaper.Geometry.CompactLiftEndpoint
variable {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z]

omit [TopologicalSpace Z] [T2Space Z] in
private theorem lifts_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (F : Y→Z) (hF : IsLocallyInjective F) (g h : A→Y)
    (hg : Continuous g) (hh : Continuous h) (he : ∀x,F (g x)=F (h x))
    (x : A) (hx : g x=h x) : g=h := by
  have hopen := hF.isOpen_eqLocus hg hh (funext he)
  have hc : IsClopen {x | g x=h x} := ⟨isClosed_eq hg hh,hopen⟩
  have hall := hc.eq_univ ⟨x,hx⟩
  funext x
  exact (show x∈{x | g x=h x} from hall.symm ▸ mem_univ x)

/-- Endpoint convergence of a compactly confined source lift. Physical
curves here are continuous on ℝ, as are the actual normal rays. -/
theorem exists_endpoint_limit (F : Y→Z) (hF : Continuous F) (hi : IsLocallyInjective F)
    (K : Set Y) (hK : IsCompact K)
    (hchart : ∀x∈K, ∃e : OpenPartialHomeomorph Y Z, x∈e.source ∧ F=e)
    {R : ℝ} (hR : 0<R) (γ : ℝ→Y) (hγ : ContinuousOn γ (Ico 0 R))
    (hγK : ∀t∈Ico 0 R, γ t∈K) (g : ℝ→Z) (hg : Continuous g)
    (hphys : ∀t∈Ico 0 R,F (γ t)=g t) :
    ∃x∈K, Tendsto γ (𝓝[<] R) (𝓝 x) ∧ F x=g R := by
  have hdom : ∀ᶠt in 𝓝[<] R,t∈Ico 0 R :=
    mem_of_superset (Ioo_mem_nhdsLT hR) (fun _ ht => ⟨ht.1.le,ht.2⟩)
  have hk : ∀ᶠt in 𝓝[<] R,γ t∈K := hdom.mono (fun _ ht => hγK _ ht)
  obtain ⟨x,hx,hcluster⟩ := hK.exists_mapClusterPt_of_frequently hk.frequently
  have hfg : Tendsto (F ∘ γ) (𝓝[<] R) (𝓝 (g R)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (hdom.mono (fun t ht => (hphys t ht).symm))
  have hFx : F x=g R := eq_of_nhds_neBot
    (hcluster.map hF.continuousAt (by change Filter.map F (Filter.map γ (𝓝[<] R)) ≤ 𝓝 (g R); rw [Filter.map_map]; exact hfg)).neBot
  obtain ⟨e,hxe,he⟩ := hchart x hx
  have hgR : g R∈e.target := hFx ▸ (he ▸ e.map_source hxe)
  have htarget : ∀ᶠt in 𝓝[<] R,g t∈e.target :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (e.open_target.mem_nhds hgR)
  obtain ⟨l,hl,hltarget⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hR).mp htarget
  have hhit : ∃ᶠt in 𝓝[<] R,γ t∈e.source :=
    mapClusterPt_iff_frequently.mp hcluster e.source (e.open_source.mem_nhds hxe)
  obtain ⟨t,ht,hsource⟩ := (hhit.and_eventually (Ioo_mem_nhdsLT hl.2)).exists
  have hinterval : Ioo l R ⊆ Ico 0 R := fun _ hz => ⟨hl.1.trans hz.1.le,hz.2⟩
  let α : Ioo l R → Y := fun z => γ z.val
  let β : Ioo l R → Y := fun z => e.symm (g z.val)
  have hα : Continuous α := (hγ.mono hinterval).domRestrict
  have hβ : Continuous β := e.continuousOn_symm.comp_continuous
    (hg.comp continuous_subtype_val) (fun z => hltarget z.property)
  have : PreconnectedSpace (Ioo l R) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hab : α=β := lifts_eq F hi α β hα hβ (fun z => by
    change F (γ z.val) = F (e.symm (g z.val))
    rw [hphys _ (hinterval z.property),he,e.right_inv (hltarget z.property)])
    ⟨t,hsource⟩ (by
      change γ t=e.symm (g t)
      rw [← hphys t (hinterval hsource),he,e.left_inv ht])
  have hevent : γ =ᶠ[𝓝[<] R] (fun t => e.symm (g t)) :=
    (show ∀ᶠ t in 𝓝[<] R, t ∈ Ioo l R from Ioo_mem_nhdsLT hl.2).mono
      (fun t ht => congrFun hab ⟨t,ht⟩)
  have hlim : Tendsto (fun t => e.symm (g t)) (𝓝[<] R) (𝓝 x) := by
    have h : Tendsto (fun t => e.symm (g t)) (𝓝[<] R) (𝓝 (e.symm (g R))) :=
      (e.symm.continuousAt hgR).tendsto.comp
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have heq : e.symm (g R)=x := by rw [← hFx,he,e.left_inv hxe]
    rwa [heq] at h
  exact ⟨x,hx,hlim.congr' hevent.symm,hFx⟩

/-- The closed lift still lies in the original compact set. No endpoint
value or injectivity of the entire physical map is supplied as an input. -/
theorem exists_closed_extension [RegularSpace Y]
    (F : Y → Z) (hF : Continuous F) (hi : IsLocallyInjective F)
    (K : Set Y) (hK : IsCompact K)
    (hchart : ∀ x ∈ K, ∃ e : OpenPartialHomeomorph Y Z, x ∈ e.source ∧ F = e)
    {R : ℝ} (hR : 0 < R) (γ : ℝ → Y) (hγ : ContinuousOn γ (Ico 0 R))
    (hγK : ∀ t ∈ Ico 0 R, γ t ∈ K) (g : ℝ → Z) (hg : Continuous g)
    (hphys : ∀ t ∈ Ico 0 R, F (γ t) = g t) :
    ∃ γbar : ℝ → Y, ContinuousOn γbar (Icc 0 R) ∧
      (∀ t ∈ Ico 0 R, γbar t = γ t) ∧
      (∀ t ∈ Icc 0 R, γbar t ∈ K) ∧
      (∀ t ∈ Icc 0 R, F (γbar t) = g t) := by
  obtain ⟨x, hx, hlim, hFx⟩ := exists_endpoint_limit F hF hi K hK hchart hR γ hγ hγK g hg hphys
  have hcl : closure (Ico 0 R) = Icc 0 R := closure_Ico hR.ne
  have hlim' : Tendsto γ (𝓝[Ico 0 R] R) (𝓝 x) :=
    hlim.mono_left (nhdsWithin_mono _ (fun _ ht => ht.2))
  have hRcl : R ∈ closure (Ico 0 R) := hcl.symm ▸ (show R ∈ Icc 0 R from ⟨hR.le, le_rfl⟩)
  have hend : extendFrom (Ico 0 R) γ R = x := extendFrom_eq hRcl hlim'
  refine ⟨extendFrom (Ico 0 R) γ, ?_, extendFrom_extends hγ, ?_, ?_⟩
  · apply continuousOn_extendFrom (by rw [hcl])
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · exact ⟨γ t, hγ t ⟨ht.1, hlt⟩⟩
    · exact ⟨x, hlim'⟩
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [extendFrom_extends hγ t ⟨ht.1, hlt⟩]
      exact hγK t ⟨ht.1, hlt⟩
    · rwa [hend]
  · intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · rw [extendFrom_extends hγ t ⟨ht.1, hlt⟩]
      exact hphys t ⟨ht.1, hlt⟩
    · rwa [hend]

end ExtendibilityPaper.Geometry.CompactLiftEndpoint

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[
      ``ExtendibilityPaper.Geometry.CompactLiftEndpoint.exists_endpoint_limit,
      ``ExtendibilityPaper.Geometry.CompactLiftEndpoint.exists_closed_extension] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
