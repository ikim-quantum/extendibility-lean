import ExtendibilityPaper.SectionNine.BridgeFrameTameReadout

/-! Glue both endpoint shortenings and the weak host deformation into a
single continuous path of physically and materially matched tame readouts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeFrame
open ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
  [IsManifold (𝓡∂ d) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
  [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] {f : ImmersedRegion d M N}

theorem join_tame_readout_phases {v : f.UnitNormal} {R δ : ℝ} (c : f.InnerNormalCollar v R) (hR : 0<R)
    (g : unitInterval → ImmersedRegion d M N) (hb : ∀ t, f.boundary=(g t).boundary)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ d)) (𝓡 d) ∞ (fun z : unitInterval × M => (g z.1).map z.2))
    (A : ReadoutPhase g δ) (B : ∀ e, ReadoutPhase (fun _ => g (readoutEndpoint e)) δ)
    (join : ∀ e i z, (B e).mark i (1,z)=A.mark i (readoutEndpoint e,z)) :
    ∃ ρ : ℝ, 0<ρ ∧ ∃ γ : C(unitInterval,TameReadout f.boundary ρ δ),
      (∀ e, (γ (readoutEndpoint e)).val.1.f=g (readoutEndpoint e)) ∧
      (∀ e i z, (γ (readoutEndpoint e)).val.2.2 i z=(B e).mark i (0,z)) ∧
      ∀ t, ∃ s, (γ t).val.1.f=g s := by
  obtain ⟨h,hh,mid⟩ := A.tame c hR hb hs
  choose w hw wing using fun e => (B e).tame c hR (fun _ => hb (readoutEndpoint e))
    ((g (readoutEndpoint e)).map.contMDiff.comp contMDiff_snd)
  let ρ := min h (min (w false) (w true))
  have hr : 0<ρ := lt_min hh (lt_min (hw false) (hw true))
  have le (e : Bool) : ρ≤w e := (min_le_right h _).trans (by cases e; exact min_le_left ..; exact min_le_right ..)
  obtain ⟨p,ph,pm⟩ := mid ρ hr (min_le_left ..)
  choose q qh qm using fun e => wing e ρ hr (le e)
  have matchAt (e : Bool) : q e 1 = p (readoutEndpoint e) := TameReadout.ext _ _
    (fun x => by rw [qh,ph]) (fun i z => (qm _ _ _ _).trans ((join _ _ _).trans (pm _ _ _).symm))
  let left : Path (q false 0) (p 0) := ⟨q false,rfl,matchAt false⟩
  let midPath : Path (p 0) (p 1) := ⟨p,rfl,rfl⟩
  let right : Path (q true 0) (p 1) := ⟨q true,rfl,matchAt true⟩
  let Γ := (left.trans midPath).trans right.symm
  refine ⟨ρ,hr,Γ.toContinuousMap,fun e => ?_,fun e i z => ?_,fun t => ?_⟩
  · cases e
    · exact (congrArg (fun u : TameReadout f.boundary ρ δ => u.val.1.f) Γ.source).trans (qh false 0)
    · exact (congrArg (fun u : TameReadout f.boundary ρ δ => u.val.1.f) Γ.target).trans (qh true 0)
  · cases e
    · exact (congrArg (fun u : TameReadout f.boundary ρ δ => u.val.2.2 i z) Γ.source).trans (qm false 0 i z)
    · exact (congrArg (fun u : TameReadout f.boundary ρ δ => u.val.2.2 i z) Γ.target).trans (qm true 0 i z)
  · have mem : Γ t∈range Γ := mem_range_self _
    rw [show range Γ=_ from Path.trans_range _ _,Path.trans_range,Path.symm_range] at mem
    rcases mem with ((⟨s,eq⟩ | ⟨s,eq⟩) | ⟨s,eq⟩)
    · exact ⟨0,(congrArg (fun u : TameReadout f.boundary ρ δ => u.val.1.f) eq.symm).trans (qh false s)⟩
    · exact ⟨s,(congrArg (fun u : TameReadout f.boundary ρ δ => u.val.1.f) eq.symm).trans (ph s)⟩
    · exact ⟨1,(congrArg (fun u : TameReadout f.boundary ρ δ => u.val.1.f) eq.symm).trans (qh true s)⟩

end ExtendibilityPaper.SectionNine.BridgeFrame
#print axioms ExtendibilityPaper.SectionNine.BridgeFrame.join_tame_readout_phases
