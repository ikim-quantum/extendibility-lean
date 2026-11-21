import ExtendibilityPaper.SectionNine.ReversePhysicalProposition
import ExtendibilityPaper.SectionNine.ReversePhysicalGlobalSector

/-! Proposition 9.12 from the vacuum on buried cut shells.

The two cut readouts test the bridge witness only on the material cut shells: the original
inward collar over each marked boundary component at depths within `r` of the common cut
depth `δ∈(3R/16,5R/16)`. The vacuum regions supplied here therefore need to contain the
collar only at depths in `(3R/16-r,5R/16+r)`. They may omit the original boundary and all
shallow depths, as a buried shell of depths between `R/16` and `7R/16` does.

Integration interface.
* `ContainsCollarDepths u S lo hi V`: the region `V⊆M` contains `u.chart (n,inwardHalf t)`
  for `n∈S`, `t∈(lo,hi)`.
* `CommonVacuumWitness u hc H hR hr hs hU σ V` (in `ReversePhysicalCollarPair`): one
  consistent state on the witness region whose marginal on the occurrence of each `V i` is
  the pullback of `σ`.
* `reverse_extendible_of_cut_shell_vacuum`: the finite-window proposition from these two.
* `reverse_extendible_of_global_cut_shell_vacuum`: its global-state form. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 1024
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.ReversePhysical
open ExtendibilityPaper.Geometry WorkingCollar SmoothHoledBall TameParameterSpace TameStateFamily SectionEight
open ImmersedConstraints TameRelative MicroRecipe FiniteSystem FiniteLocalAxioms LocalPurifiabilityEntropy Matrix ImmersedStateRecovery
variable {d : ℕ} [NeZero d] {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace d) M]
 [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N] [IsManifold (𝓡∂ d) ∞ M]
 [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] [T2Space M]
 {f : ImmersedRegion d M N} {ν : f.UnitNormal} {R r : ℝ}
 (u : f.InnerNormalCollar ν R) (hc : f.CurvatureBound ν R) (H : AmbientSpinSystem (Ambient d))
 (hR : 0<R) (hr : 0<r) (hs : r≤(MainScales.constants d).macroscopic*(R/8))
local notation "Q" => (R/8)
local notation "a" => (8*r)
local notation "ha" => (show 0<a by positivity)
local notation "haQ" => (MainScales.constants_working_width_lt hr hs)
local notation "o" => workingSource H (pointOfCollar u hc hR) a (ha).le (show a<R by linarith only [haQ,hR])
local notation "ι" => WorkingCollar.original f.boundary a
local notation "W" => witnessRegion f.boundary a (2*r)
private abbrev Ann (d : ℕ) [NeZero d] := ImmersedRegion d (RoundAnnulus.Source d) (RoundAnnulus.Boundary d)



section Depths
variable {S S' : Set N} {lo lo' hi hi' : ℝ} {V V' : Set M}

/-- The material region `V` contains the original inward collar over the boundary set `S`
at every depth in the open window `(lo,hi)`. -/
def ContainsCollarDepths (u : f.InnerNormalCollar ν R) (S : Set N) (lo hi : ℝ) (V : Set M) : Prop :=
  ∀ n ∈ S, ∀ t ∈ Ioo lo hi, u.chart (n,inwardHalf t) ∈ V

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M]
  [T2Space M] in
theorem ContainsCollarDepths.mono {u : f.InnerNormalCollar ν R} (h : ContainsCollarDepths u S lo hi V)
    (hS : S' ⊆ S) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) (hV : V ⊆ V') :
    ContainsCollarDepths u S' lo' hi' V' :=
  fun n hn t ht => hV (h n (hS hn) t ⟨hlo.trans_lt ht.1,ht.2.trans_le hhi⟩)

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] in
/-- The depths may be read in the collar stored in the working point. -/
theorem containsCollarDepths_of_point (hlo : 0 ≤ lo) (hhi : hi ≤ R)
    (h : ∀ n ∈ S, ∀ t ∈ Ioo lo hi, (pointOfCollar u hc hR).collar.chart (n,inwardHalf t) ∈ V) :
    ContainsCollarDepths u S lo hi V := by
  intro n hn t ht
  rw [←pointOfCollar_chart_agrees u hc hR n (hlo.trans ht.1.le) (ht.2.trans_le hhi)]
  exact h n hn t ht

omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M] in
/-- The labeled geometric half-collar contains all depths below `R/2`. -/
theorem containsCollarDepths_halfCollar (S : Set N) :
    ContainsCollarDepths u S 0 (R/2) (GeometricCollar.halfCollar (pointOfCollar u hc hR) S) :=
  containsCollarDepths_of_point u hc hR le_rfl (by linarith only [hR])
    (fun _ hn _ ht => GeometricCollar.mem_materialBand hn ht.1.le ht.2)

include hR hr hs in
omit [IsManifold (𝓡∂ d) ∞ M] [IsManifold (𝓡 (d-1)) ∞ N] [CompactSpace N] [T2Space N] [CompactSpace M]
  [T2Space M] in
/-- A shell of depths between `R/16` and `7R/16` contains the window of every cut. -/
theorem ContainsCollarDepths.cut_window {u : f.InnerNormalCollar ν R}
    (h : ContainsCollarDepths u S (R/16) (7*R/16) V) :
    ContainsCollarDepths u S (3*R/16-r) (5*R/16+r) V :=
  h.mono Subset.rfl (by linarith only [haQ,hR]) (by linarith only [haQ,hR]) Subset.rfl

end Depths

/-- **Proposition 9.12 on a finite window, from the vacuum on the cut shells.** The guard
`b` depends on the geometry only. For every window `U` beyond it, any pair of material
regions containing the original collar over the two marked outer rims at depths in
`(3R/16-r,5R/16+r)` and any common vacuum witness on them give the reverse channel. -/
theorem reverse_extendible_of_cut_shell_vacuum
    (K : SmoothDiskEmbedding d) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (face : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))⊆range f.boundary.inclusion)
    (whole : ∀i z,f.boundary.inclusion z∈range (fun w : RoundBall.Boundary d => m i (w,1)) →
      ∀x∈connectedComponent z,f.boundary.inclusion x∈range (fun w : RoundBall.Boundary d => m i (w,1)))
    (rim : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))=
      range (fun z : RoundBall.Boundary d => n i (z,1)))
    (b c e : Set M) (core : f.map '' (b∪c∪e)⊆K.image)
    (left : range (n false)=range (m false)∪(b∪c)) (right : range (n true)=range (m true)∪(c∪e))
    (separate : b∩e⊆c)
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (sep : Disjoint (range (m false)) (range (m true)))
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r) :
    ∃ b>0, ∀ {U : Set (Ambient d)} (hU : Bornology.IsBounded U) (σ : H.RegionState U hU),
      closedBall 0 b⊆U → FiniteSource.IsExtendible hU σ (standardScheduledConfigurations d micro r) →
      ∀ vacuumRegion : Bool → Set M,
      (∀ i, ContainsCollarDepths u
        (f.boundary.inclusion ⁻¹' range (fun z : RoundBall.Boundary d => m i (z,1)))
        (3*R/16-r) (5*R/16+r) (vacuumRegion i)) →
      CommonVacuumWitness u hc H hR hr hs hU σ vacuumRegion →
      ∃ hsup : p.support⊆H.regionSites U hU,
        ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (p.reference H.siteBasis hsup σ)) := by
  let v (i : Bool) : C(RoundBall.Boundary d,M) :=
    ⟨fun z => m i (z,1),(m i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have vi (i) : Injective (v i) := by
    intro x y he
    have e := congrArg f.map he
    change f.map (m i (x,1))=f.map (m i (y,1)) at e
    rw [pa,pa] at e
    exact congrArg Prod.fst (injA e)
  choose j hj ra using fun i => exists_mark_of_boundary_components f.boundary (v i) (vi i) (face i) (whole i)
  let w (i : Bool) : C(RoundBall.Boundary d,M) :=
    ⟨fun z => n i (z,1),(n i).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have wi (i) : Injective (w i) := by
    intro x y he
    have h := congrArg f.map he
    change f.map (n i (x,1))=f.map (n i (y,1)) at h
    rw [pb,pb] at h
    exact congrArg Prod.fst (bi i h)
  have wf (i) : range (w i)⊆range f.boundary.inclusion := (rim i) ▸ face i
  have wc (i z) (hz : f.boundary.inclusion z∈range (w i)) (x) (hx : x∈connectedComponent z) :
      f.boundary.inclusion x∈range (w i) := (rim i) ▸ whole i z ((rim i).symm ▸ hz) x hx
  choose k hk rb using fun i => exists_mark_of_boundary_components f.boundary (w i) (wi i) (wf i) (wc i)
  have marks (i) : range (k i)=range (j i) := by
    apply Set.image_injective.mpr f.boundary.embedding.injective
    rw [←range_comp,←range_comp,show f.boundary.inclusion ∘ k i=w i from funext (rb i),
      show f.boundary.inclusion ∘ j i=v i from funext (ra i)]
    exact (rim i).symm
  obtain ⟨inter,inc,attach,leftCore,rightCore⟩ := material_arm_incidence b c e
    (fun i => range (m i)) (fun i => range (fun z : RoundBall.Boundary d => m i (z,0)))
    (fun i => range (n i)) left right sep separate glueL glueR
  have im (i) : f.map '' range (n i)=range (B i).map := by
    rw [←range_comp]
    exact congrArg range (funext (pb i))
  have aim (i) : f.map '' range (m i)=range A.map := by
    rw [←range_comp]
    exact congrArg range (funext (pa i))
  have inside (i) : range (B i).map⊆K.image∪range A.map := by
    rw [←im]
    cases i
    · rw [left,image_union,aim]
      exact union_subset subset_union_right ((image_mono (subset_union_left : b∪c⊆b∪c∪e)).trans (core.trans subset_union_left))
    · rw [right,image_union,aim]
      apply union_subset subset_union_right
      exact (image_mono (show c∪e⊆b∪c∪e by intro x hx; rcases hx with h|h; exact Or.inl (Or.inr h); exact Or.inr h)).trans
        (core.trans subset_union_left)
  have outer (i) : range (fun z : RoundBall.Boundary d => A.map (z,1))=range (fun z => (B i).map (z,1)) := by
    have same := congrArg (fun t : Set M => f.map '' t) (rim i)
    simpa only [←range_comp,Function.comp_def,pa,pb] using same
  have central (i) : i∈p.C ↔ H.position i∈f.map '' (range (n false)∩range (n true)) := by
    rw [inter]
    exact csite i
  have bcsites (i) (hi : i∈p.B∪p.C) : H.position i∈range (B false).map := by
    rw [←im]
    apply image_mono leftCore
    rw [image_union]
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl (bsite i h)) (fun h => Or.inr ((csite i).mp h))
  have cdsites (i) (hi : i∈p.C∪p.D) : H.position i∈range (B true).map := by
    rw [←im]
    apply image_mono rightCore
    rw [image_union]
    exact (Finset.mem_union.mp hi).elim (fun h => Or.inl ((csite i).mp h)) (fun h => Or.inr (dsite i h))
  obtain ⟨F,S,hQ,L,g,body,front,far,cover,phys,cap⟩ :=
    exists_enclosed_pair K A B injA insideFace adjacent hb bi tb inside outer embedded ⟨f.map,f.map.contMDiff.continuous⟩
  obtain ⟨oldGuard,hOld,buffer⟩ := Point.exists_uniform_dataGuard (fun _ : Unit => pointOfCollar u hc hR)
    continuous_const (show 0≤a by positivity)
  let b := max oldGuard g
  refine ⟨b,hOld.trans_le (le_max_left ..),?_⟩
  intro U hU σ enough extendible vacuumRegion reaches witness
  have raw := (closedBall_subset_closedBall (show oldGuard≤b from le_max_left ..)).trans enough
  have guard := (closedBall_subset_closedBall (show g≤b from le_max_right ..)).trans enough
  have old := (buffer ()).mono raw
  apply reverse_from_cut_shells u hc H hR hr hs F K.image A haB injA tameA body front B hb bi tb
    (fun i => front.trans (outer i)) j k hj hk marks m n pa pb ra rb inc attach S 0 L g far cover phys p disksites
    central bcsites cdsites hU σ guard (cap.trans guard) old hμ hmicro extendible vacuumRegion
  · intro i δ hd z s within
    exact reaches i (j i z) ⟨z,(ra i z).symm⟩ (δ+s)
      ⟨by linarith only [hd.1,within.1],by linarith only [hd.2,within.2]⟩
  · exact witness

/-- **Proposition 9.12 for a global state, from the vacuum on the cut shells.** The witness
is asked on the restriction of the global state to every large centered ball. -/
theorem reverse_extendible_of_global_cut_shell_vacuum
    (K : SmoothDiskEmbedding d) (A : Ann d)
    (haB : A.boundary=RoundAnnulus.boundary d) (injA : Injective A.map) (tameA : A.IsTame R)
    (insideFace : range K.boundaryMap=range (fun n : RoundBall.Boundary d => A.map (n,0)))
    (adjacent : Disjoint (interior K.image) (range A.map))
    (B : Bool→Ann d) (hb : ∀i,(B i).boundary=RoundAnnulus.boundary d)
    (bi : ∀i,Injective (B i).map) (tb : ∀i,(B i).IsTame R)
    (embedded : ∀i,MovingOuterCollar (B i) R (2*r))
    (m n : Bool→C(RoundAnnulus.Source d,M)) (pa : ∀i x,f.map (m i x)=A.map x)
    (pb : ∀i x,f.map (n i x)=(B i).map x)
    (face : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))⊆range f.boundary.inclusion)
    (whole : ∀i z,f.boundary.inclusion z∈range (fun w : RoundBall.Boundary d => m i (w,1)) →
      ∀x∈connectedComponent z,f.boundary.inclusion x∈range (fun w : RoundBall.Boundary d => m i (w,1)))
    (rim : ∀i,range (fun z : RoundBall.Boundary d => m i (z,1))=
      range (fun z : RoundBall.Boundary d => n i (z,1)))
    (b c e : Set M) (core : f.map '' (b∪c∪e)⊆K.image)
    (left : range (n false)=range (m false)∪(b∪c)) (right : range (n true)=range (m true)∪(c∪e))
    (separate : b∩e⊆c)
    (glueL : range (m false)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m false (z,0))∩b)
    (glueR : range (m true)∩(b∪c∪e)⊆range (fun z : RoundBall.Boundary d => m true (z,0))∩e)
    (p : FiniteLocalAxioms.Configuration H.Site) (disksites : ∀i,i∈p.support ↔ H.position i∈K.image)
    (bsite : ∀i∈p.B,H.position i∈f.map '' b) (csite : ∀i,i∈p.C ↔ H.position i∈f.map '' c)
    (dsite : ∀i∈p.D,H.position i∈f.map '' e)
    (sep : Disjoint (range (m false)) (range (m true)))
    {micro : ℝ} (hμ : 0 < micro) (hmicro : micro≤(MainScales.constants d).microscopic*r)
    (σ : GlobalState H.siteBasis)
    (localA : ∀ q∈standardScheduledConfigurations d micro r,∀ hq : Bornology.IsBounded q.support,
      (q.ambientConfiguration H hq).GlobalReferenceExtendible H.siteBasis σ)
    (vacuumRegion : Bool → Set M)
    (reaches : ∀ i, ContainsCollarDepths u
      (f.boundary.inclusion ⁻¹' range (fun z : RoundBall.Boundary d => m i (z,1)))
      (3*R/16-r) (5*R/16+r) (vacuumRegion i))
    (vacuum : ∃ b₀ : ℝ, ∀ ρ : ℝ, b₀ ≤ ρ →
      CommonVacuumWitness u hc H hR hr hs (isBounded_closedBall (x:=(0 : Ambient d)) (r:=ρ))
        (σ.state (H.regionSites (closedBall 0 ρ) isBounded_closedBall)) vacuumRegion) :
    ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState (σ.state p.support)) := by
  obtain ⟨g,_,read⟩ := reverse_extendible_of_cut_shell_vacuum u hc H hR hr hs
    K A haB injA tameA insideFace adjacent B hb bi tb embedded m n pa pb face whole rim b c e core
    left right separate glueL glueR p disksites bsite csite dsite sep hμ hmicro
  obtain ⟨b₀,witness⟩ := vacuum
  let U := closedBall (0 : Ambient d) (max g b₀)
  have hU : Bornology.IsBounded U := isBounded_closedBall
  obtain ⟨sub,rev⟩ := read hU (σ.state (H.regionSites U hU))
    (closedBall_subset_closedBall (le_max_left g b₀)) (finiteLocal_of_global σ hU _ localA)
    vacuumRegion reaches (witness (max g b₀) (le_max_right g b₀))
  have eq : p.reference H.siteBasis sub (σ.state (H.regionSites U hU))=σ.state p.support := σ.consistent sub
  exact (congrArg (fun st => ReverseExtendible ((QChannel.reindex (p.supportCoordinates H.siteBasis)).mapState st)) eq).mp rev

end ExtendibilityPaper.SectionNine.ReversePhysical
open Lean Elab Command in
run_cmd do
 for decl in #[``ExtendibilityPaper.SectionNine.ReversePhysical.containsCollarDepths_halfCollar,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.ContainsCollarDepths.cut_window,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_cut_shell_vacuum,
     ``ExtendibilityPaper.SectionNine.ReversePhysical.reverse_extendible_of_global_cut_shell_vacuum] do
  for ax in ← Lean.collectAxioms decl do
   unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
    throwError "Unexpected axiom {ax} in {decl}"
