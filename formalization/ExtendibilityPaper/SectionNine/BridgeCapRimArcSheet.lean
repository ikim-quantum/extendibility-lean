import ExtendibilityPaper.SectionNine.BridgeCapRimArcPush
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Isotopy extension for sheets with a transversal field, by short steps.

A sheet is a smooth map `σ τ` from a parameter space `Y` to a space `X` of
one more dimension, depending smoothly on a time `τ`, with a smooth field
`ν τ` transversal to it. On a compact parameter set `B` every sheet with
time in the unit interval is injective and transversal, and the sheets do
not move on `B` off a compact subset `B₀`.

At a fixed time the map `(y,n) ↦ σ y+n • ν y` is injective and regular on
a neighborhood of `B × {0}`, by compactness. In these tubular coordinates
the displacement to a nearby time is cut off in the normal variable and in
the parameter, and `push_along_chart` turns it into a diffeomorphism of `X`
once the cut-off displacement keeps the chart regular. This holds for all
times in a neighborhood of the fixed one, again by compactness. The
relation of being joined by such a diffeomorphism is an equivalence
relation with open classes on the unit interval, hence has one class.

The result is a diffeomorphism of `X` carrying the sheet at time zero to the
sheet at time one on all of `B`, supported in a compact subset of any given
neighborhood of the moving part, and commuting with any linear map which is
constant in time along the sheets. No ambient map, vector field or flow is
supplied. -/
noncomputable section
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
variable {Y X Λ : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The sheet at time `a` is carried to the sheet at time `b` on `B` by a
diffeomorphism of the ambient space which is the identity off a compact
subset of `N` and commutes with `π`. -/
def Linked (σ : ℝ × Y → X) (B : Set Y) (N : Set X) (π : X →L[ℝ] Λ) (a b : ℝ) : Prop :=
  ∃ (D : X ≃ₘ[ℝ] X) (K : Set X), IsCompact K ∧ K⊆N ∧ (∀ x, x∉K → D x=x) ∧
    (∀ x, π (D x)=π x) ∧ ∀ y∈B, D (σ (a,y))=σ (b,y)

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem Linked.symm {σ : ℝ × Y → X} {B : Set Y} {N : Set X} {π : X →L[ℝ] Λ} {a b : ℝ}
    (h : Linked σ B N π a b) : Linked σ B N π b a := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  refine ⟨D.symm,K,compact,sub,fun x hx => ?_,fun x => ?_,fun y hy => ?_⟩
  · have fixed := off x hx
    rw [←fixed,D.symm_apply_apply,fixed]
  · have step := fiber (D.symm x)
    rw [D.apply_symm_apply] at step
    exact step.symm
  · rw [←carry y hy,D.symm_apply_apply]

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem Linked.trans {σ : ℝ × Y → X} {B : Set Y} {N : Set X} {π : X →L[ℝ] Λ} {a b c : ℝ}
    (h : Linked σ B N π a b) (k : Linked σ B N π b c) : Linked σ B N π a c := by
  obtain ⟨D,K,compact,sub,off,fiber,carry⟩ := h
  obtain ⟨D',K',compact',sub',off',fiber',carry'⟩ := k
  refine ⟨D.trans D',K ∪ K',compact.union compact',union_subset sub sub',fun x hx => ?_,
    fun x => ?_,fun y hy => ?_⟩
  · change D' (D x)=x
    rw [off x fun h => hx (Or.inl h),off' x fun h => hx (Or.inr h)]
  · change π (D' (D x))=π x
    rw [fiber',fiber]
  · change D' (D (σ (a,y)))=σ (c,y)
    rw [carry y hy,carry' y hy]

/-- A smooth function equal to one on a closed set and to zero off a set
containing it in its interior. -/
theorem exists_cutoff {B₀ L : Set Y} (closed : IsClosed B₀) (sub : B₀⊆interior L) :
    ∃ κ : Y → ℝ, ContDiff ℝ ∞ κ ∧ (∀ y∈B₀, κ y=1) ∧ ∀ y, y∉L → κ y=0 := by
  obtain ⟨f,one,zero,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ,Y) closed sub
    (n:=⊤)
  exact ⟨f,contMDiff_iff_contDiff.mp f.contMDiff,fun y hy => one.self_of_nhdsSet y hy,zero⟩

/-- The short step. Every time of the unit interval has a neighborhood of
times whose sheets are carried from it by supported diffeomorphisms. -/
theorem local_step (rank : Module.finrank ℝ (Y × ℝ)=Module.finrank ℝ X)
    {σ ν : ℝ × Y → X} (sσ : ContDiff ℝ ∞ σ) (sν : ContDiff ℝ ∞ ν) {B₀ B : Set Y}
    (compact₀ : IsCompact B₀) (compact : IsCompact B) (sub : B₀⊆B)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, InjOn (fun y => σ (τ,y)) B)
    (transversal : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B, ∀ (u : Y) (r : ℝ),
      fderiv ℝ (fun y => σ (τ,y)) y u+r • ν (τ,y)=0 → u=0 ∧ r=0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B, y∉B₀ → σ (τ,y)=σ (0,y))
    {N : Set X} (openN : IsOpen N) (track : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B₀, σ (τ,y)∈N)
    (π : X →L[ℝ] Λ) (fiber : ∀ τ y, π (σ (τ,y))=π (σ (0,y)))
    {τ₀ : ℝ} (h₀ : τ₀∈Icc (0:ℝ) 1) :
    ∃ η : ℝ, 0<η ∧ ∀ τ∈Icc (0:ℝ) 1, |τ-τ₀|<η → Linked σ B N π τ₀ τ := by
  classical
  let T : Y × ℝ → X := fun z => σ (τ₀,z.1)+z.2 • ν (τ₀,z.1)
  have sσ₀ : ContDiff ℝ ∞ (fun y : Y => σ (τ₀,y)) := sσ.comp (contDiff_const.prodMk contDiff_id)
  have sν₀ : ContDiff ℝ ∞ (fun y : Y => ν (τ₀,y)) := sν.comp (contDiff_const.prodMk contDiff_id)
  have sT : ContDiff ℝ ∞ T :=
    (sσ₀.comp contDiff_fst).add (contDiff_snd.smul (sν₀.comp contDiff_fst))
  have base (y : Y) : T (y,0)=σ (τ₀,y) := by
    change σ (τ₀,y)+(0:ℝ) • ν (τ₀,y)=σ (τ₀,y)
    rw [zero_smul,add_zero]
  have dT (y u : Y) (r : ℝ) :
      fderiv ℝ T (y,0) (u,r)=fderiv ℝ (fun y => σ (τ₀,y)) y u+r • ν (τ₀,y) := by
    have d₁ := (sσ₀.differentiable (by simp) y).hasFDerivAt.comp ((y,(0:ℝ)) : Y × ℝ)
      (hasFDerivAt_fst (𝕜:=ℝ))
    have d₂ := (sν₀.differentiable (by simp) y).hasFDerivAt.comp ((y,(0:ℝ)) : Y × ℝ)
      (hasFDerivAt_fst (𝕜:=ℝ))
    have d₃ := (hasFDerivAt_snd (𝕜:=ℝ) (p:=((y,(0:ℝ)) : Y × ℝ))).smul d₂
    have total : HasFDerivAt T _ ((y,(0:ℝ)) : Y × ℝ) := d₁.add d₃
    rw [total.fderiv]
    simp
  have compactA₀ : IsCompact (B ×ˢ ({0} : Set ℝ)) := compact.prod isCompact_singleton
  have injA₀ : InjOn T (B ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨y,n⟩ ⟨hy,hn⟩ ⟨y',n'⟩ ⟨hy',hn'⟩ eq
    obtain rfl : n=0 := hn
    obtain rfl : n'=0 := hn'
    rw [base,base] at eq
    have same : y=y' := embedded τ₀ h₀ hy hy' eq
    rw [same]
  have regA₀ : ∀ z∈B ×ˢ ({0} : Set ℝ), Injective (fderiv ℝ T z) := by
    rintro ⟨y,n⟩ ⟨hy,hn⟩
    obtain rfl : n=0 := hn
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,r⟩ zero
    rw [dT] at zero
    obtain ⟨rfl,rfl⟩ := transversal τ₀ h₀ y hy u r zero
    rfl
  obtain ⟨W,openW,A₀W,injW,regW⟩ := exists_open_injOn_regular rank sT compactA₀ injA₀ regA₀
  have openW' : IsOpen (W ∩ T ⁻¹' N) := openW.inter (openN.preimage sT.continuous)
  have small : B₀ ×ˢ ({0} : Set ℝ)⊆W ∩ T ⁻¹' N := by
    rintro ⟨y,n⟩ ⟨hy,hn⟩
    obtain rfl : n=0 := hn
    refine ⟨A₀W ⟨sub hy,rfl⟩,?_⟩
    change T (y,0)∈N
    rw [base]
    exact track τ₀ h₀ y hy
  obtain ⟨O₁,O₂,open₁,open₂,B₀O₁,zeroO₂,prodSub⟩ := generalized_tube_lemma compact₀
    isCompact_singleton openW' small
  obtain ⟨L,compactL,B₀L,LO₁⟩ := exists_compact_between compact₀ open₁ B₀O₁
  obtain ⟨κ,sκ,κone,κzero⟩ := exists_cutoff compact₀.isClosed B₀L
  obtain ⟨w,hw,ballO₂⟩ := Metric.isOpen_iff.mp open₂ 0 (zeroO₂ rfl)
  let χ : ContDiffBump (0:ℝ) := ⟨w/4,w/2,by positivity,by linarith⟩
  let A : Set (Y × ℝ) := L ×ˢ closedBall (0:ℝ) (w/2)
  have compactA : IsCompact A := compactL.prod (isCompact_closedBall _ _)
  have AW' : A⊆W ∩ T ⁻¹' N := fun z hz =>
    prodSub ⟨LO₁ hz.1,ballO₂ (closedBall_subset_ball (by linarith) hz.2)⟩
  let Δ (q : ℝ × (Y × ℝ)) : X := (χ q.2.2*κ q.2.1) • (σ (q.1,q.2.1)-σ (τ₀,q.2.1))
  have sΔ : ContDiff ℝ ∞ Δ :=
    ((χ.contDiff.comp contDiff_snd.snd).mul (sκ.comp contDiff_snd.fst)).smul
      ((sσ.comp (contDiff_fst.prodMk contDiff_snd.fst)).sub (sσ₀.comp contDiff_snd.fst))
  have Δoff (τ : ℝ) (z : Y × ℝ) (hz : z∉A) : Δ (τ,z)=0 := by
    change (χ z.2*κ z.1) • (σ (τ,z.1)-σ (τ₀,z.1))=0
    by_cases hL : z.1∈L
    · have out : z.2∉closedBall (0:ℝ) (w/2) := fun h => hz ⟨hL,h⟩
      rw [mem_closedBall,not_le] at out
      have far : χ z.2=0 := χ.zero_of_le_dist out.le
      rw [far,zero_mul,zero_smul]
    · rw [κzero _ hL,mul_zero,zero_smul]
  have Δzero (z : Y × ℝ) : Δ (τ₀,z)=0 := by
    change (χ z.2*κ z.1) • (σ (τ₀,z.1)-σ (τ₀,z.1))=0
    rw [sub_self,smul_zero]
  let F (q : ℝ × (Y × ℝ)) : X := T q.2+Δ q
  have sF : ContDiff ℝ ∞ F := (sT.comp contDiff_snd).add sΔ
  have cont : Continuous (fun q : ℝ × (Y × ℝ) => fderiv ℝ (fun z => F (q.1,z)) q.2) :=
    (ContDiff.fderiv (f:=fun (q : ℝ × (Y × ℝ)) (z : Y × ℝ) => F (q.1,z)) (g:=fun q => q.2)
      (m:=∞) (n:=0) (sF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd))
      contDiff_snd (by simp)).continuous
  have openReg : IsOpen {q : ℝ × (Y × ℝ) | Injective (fderiv ℝ (fun z => F (q.1,z)) q.2)} :=
    ContinuousLinearMap.isOpen_injective.preimage cont
  have atτ₀ : ({τ₀} : Set ℝ) ×ˢ A⊆
      {q : ℝ × (Y × ℝ) | Injective (fderiv ℝ (fun z => F (q.1,z)) q.2)} := by
    rintro ⟨τ,z⟩ ⟨hτ,hz⟩
    have eq : τ=τ₀ := hτ
    have same : (fun z => F (τ,z))=T := funext fun z => by
      change T z+Δ (τ,z)=T z
      rw [eq,Δzero,add_zero]
    change Injective (fderiv ℝ (fun z => F (τ,z)) z)
    rw [same]
    exact regW z (AW' hz).1
  obtain ⟨Oτ,OA,openτ,-,τ₀O,AO,prodReg⟩ := generalized_tube_lemma isCompact_singleton compactA
    openReg atτ₀
  obtain ⟨η,hη,ballτ⟩ := Metric.isOpen_iff.mp openτ τ₀ (τ₀O rfl)
  refine ⟨η,hη,fun τ hτ near => ?_⟩
  have regular : ∀ z∈A, Injective (fderiv ℝ (fun z => T z+Δ (τ,z)) z) := fun z hz =>
    prodReg (show ((τ,z) : ℝ × (Y × ℝ))∈Oτ ×ˢ OA from
      ⟨ballτ (by rw [mem_ball,Real.dist_eq]; exact near),AO hz⟩)
  obtain ⟨D,onW,offK,-⟩ := push_along_chart rank sT openW injW regW compactA
    (fun z hz => (AW' hz).1) (sΔ.comp (contDiff_const.prodMk contDiff_id)) (Δoff τ) regular
  refine ⟨D,T '' A,compactA.image sT.continuous,?_,offK,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (AW' hz).2
  · intro x
    by_cases hx : x∈T '' W
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [onW z hz]
      change π (T z+(χ z.2*κ z.1) • (σ (τ,z.1)-σ (τ₀,z.1)))=π (T z)
      rw [map_add,map_smul,map_sub,fiber τ,fiber τ₀,sub_self,smul_zero,add_zero]
    · rw [offK x fun h => hx (image_mono (fun z hz => (AW' hz).1) h)]
  · intro y hy
    have h := onW (y,0) (A₀W ⟨hy,rfl⟩)
    rw [base] at h
    rw [h]
    change σ (τ₀,y)+(χ 0*κ y) • (σ (τ,y)-σ (τ₀,y))=σ (τ,y)
    by_cases hy₀ : y∈B₀
    · have one : χ (0:ℝ)=1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
      rw [one,κone y hy₀,one_mul,one_smul,add_sub_cancel]
    · rw [ends τ hτ y hy hy₀,ends τ₀ h₀ y hy hy₀,sub_self,smul_zero,add_zero]

/-- Isotopy extension for sheets. The sheet at time zero is carried to the
sheet at time one on all of `B` by a diffeomorphism of the ambient space
which is the identity off a compact subset of the given neighborhood `N` of
the moving part, and which commutes with `π`. -/
theorem sheet_isotopy_extension (rank : Module.finrank ℝ (Y × ℝ)=Module.finrank ℝ X)
    {σ ν : ℝ × Y → X} (sσ : ContDiff ℝ ∞ σ) (sν : ContDiff ℝ ∞ ν) {B₀ B : Set Y}
    (compact₀ : IsCompact B₀) (compact : IsCompact B) (sub : B₀⊆B)
    (embedded : ∀ τ∈Icc (0:ℝ) 1, InjOn (fun y => σ (τ,y)) B)
    (transversal : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B, ∀ (u : Y) (r : ℝ),
      fderiv ℝ (fun y => σ (τ,y)) y u+r • ν (τ,y)=0 → u=0 ∧ r=0)
    (ends : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B, y∉B₀ → σ (τ,y)=σ (0,y))
    {N : Set X} (openN : IsOpen N) (track : ∀ τ∈Icc (0:ℝ) 1, ∀ y∈B₀, σ (τ,y)∈N)
    (π : X →L[ℝ] Λ) (fiber : ∀ τ y, π (σ (τ,y))=π (σ (0,y))) :
    ∃ (D : X ≃ₘ[ℝ] X) (K : Set X), IsCompact K ∧ K⊆N ∧ (∀ x, x∉K → D x=x) ∧
      (∀ x, π (D x)=π x) ∧ ∀ y∈B, D (σ (0,y))=σ (1,y) := by
  have key : Linked σ B N π 0 1 := by
    apply isPreconnected_Icc.induction₂' (Linked σ B N π) _ _ (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
    · intro τ₀ h₀
      obtain ⟨η,hη,step⟩ := local_step rank sσ sν compact₀ compact sub embedded transversal ends
        openN track π fiber h₀
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds τ₀ hη)] with τ hτ near
      have link := step τ hτ (by rwa [mem_ball,Real.dist_eq] at near)
      exact ⟨link,link.symm⟩
    · intro a b c _ _ _ h k
      exact h.trans k
  exact key

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle.RimArc
