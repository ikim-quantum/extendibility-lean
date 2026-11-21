import ExtendibilityPaper.SectionNine.MergingPhysicalReadoutSheets

/-!
# The purifying system of the merging theorem is `P` together with the exterior

In Theorem 9.16 the purification lives on a host `Y ⊇ BCDE` with an abstract
spectator `P`, so the purifying system of `BCDE` is `A = P × Ā` with
`Ā = Y \ BCDE`. `merges_of_physical_readouts` takes an abstract `A` and
states the annulus fiber on `A × Z`. Here the two are identified.

For a state `ρ` on `P × Y`:

* `hostPurification` regroups `ρ` as a state on `(P × Ā) × (B × C × D × E)`
  and `hostReference` is its `BCDE` marginal;
* the reference marginal on the relative annulus `Z ∪ Ā` with `P` attached is
  the plain restriction of `ρ`;
* the glued readouts are the readouts of the attachment performed on the
  whole host, retaining `L₀ ∪ Ā`. The exterior sites pass through the
  attachment untouched: regrouping them with `P` commutes with the attachment
  channel, whatever that channel is.

`merges_of_host_readouts` then has all four fiber memberships stated on `ρ`
and on the host attachment. Its conclusion is `Merges`, which by
`merges_iff_on_purification` gives both merging equations for every
purification of the `BCDE` marginal with the same channel.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace ExtendibilityPaper.SectionNine.StandardMerging
open MarkovTensor FiniteSystem Matrix LocalPurifiabilityEntropy

/-! ### Regrouping a spectator past a channel on another factor -/

section Regroup
variable {P Q Q' X₁ XA X₀ : Type*} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
variable [Fintype Q'] [DecidableEq Q'] [Fintype X₁] [DecidableEq X₁]
variable [Fintype XA] [DecidableEq XA] [Fintype X₀] [DecidableEq X₀]

/-- Move the `XA` part of the last factor next to the first one. -/
def regroup (P Q : Type*) (m : X₁ ≃ XA × X₀) : P × (Q × X₁) ≃ (P × XA) × (Q × X₀) where
  toFun x := ((x.1,(m x.2.2).1),(x.2.1,(m x.2.2).2))
  invFun y := (y.1.1,(y.2.1,m.symm (y.1.2,y.2.2)))
  left_inv x := by simp
  right_inv y := by simp

/-- A channel on the middle factor commutes with the regrouping of its two
spectators. Nothing is assumed about the channel. -/
theorem regroup_interchange (m : X₁ ≃ XA × X₀) (T : QChannel Q Q')
    (η : QState (P × (Q × X₁))) :
    (QChannel.reindex (regroup P Q' m)).mapState
        (((amplifyLeft (C := X₁) T).ancilla P).mapState η) =
      ((amplifyLeft (C := X₀) T).ancilla (P × XA)).mapState
        ((QChannel.reindex (regroup P Q m)).mapState η) := by
  apply QState.ext
  ext ⟨⟨a,xa⟩,⟨q,x₀⟩⟩ ⟨⟨a',xa'⟩,⟨q',x₀'⟩⟩
  rfl

/-- Reindexing the second factor is the spectator form of the reindexing. -/
theorem reindex_prodCongr_right {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (c : X ≃ Y) :
    QChannel.reindex (Equiv.prodCongr (Equiv.refl P) c) = (QChannel.reindex c).ancilla P := by
  apply QChannel.ext
  apply LinearMap.ext
  intro M
  ext ⟨a,y⟩ ⟨a',y'⟩
  rfl

end Regroup

variable {Ω : Type*} [DecidableEq Ω] (H : Ω → Type*) [∀i,Fintype (H i)] [∀i,DecidableEq (H i)]
variable {Ω' : Type*} [DecidableEq Ω'] (p : Ω' → Ω)
variable {B C D E K L₀ S Y : Finset Ω} {W : Finset Ω'}
variable (P : Type*) [Fintype P] [DecidableEq P]

/-! ### The host purification -/

/-- Separate the exterior of a subregion and group it with the spectator. -/
def exteriorSplit {U : Finset Ω} (hUY : U ⊆ Y) :
    P × Basis H Y ≃ (P × Basis H (Y \ U)) × Basis H U :=
  (Equiv.prodCongr (Equiv.refl P) ((split hUY).trans (Equiv.prodComm _ _))).trans
    (Equiv.prodAssoc P _ _).symm

/-- The host state regrouped as a purification of `BCDE` by `P × Ā`. -/
def hostPurification (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y)) :
    QState ((P × Basis H (Y \ (B ∪ (C ∪ (D ∪ E))))) ×
      (Basis H B × (Basis H C × (Basis H D × Basis H E)))) :=
  ((QChannel.reindex (bcdeCoordinates H hB hC hDE)).ancilla _).mapState
    (relabel (exteriorSplit H P hUY) ρ)

/-- The `BCDE` marginal of the host state in the four registers. -/
def hostReference (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y)) :
    QState (Basis H B × (Basis H C × (Basis H D × Basis H E))) :=
  (QChannel.reindex (bcdeCoordinates H hB hC hDE)).mapState
    ((restriction (H := H) hUY).mapState ((QChannel.traceLeft P _).mapState ρ))

theorem hostPurification_pure (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y))
    (pure : IsPure ρ) : IsPure (hostPurification H P hB hC hDE hUY ρ) := by
  have h := (pure.relabel (exteriorSplit H P hUY)).relabel
    (Equiv.prodCongr (Equiv.refl _) (bcdeCoordinates H hB hC hDE))
  have e : relabel (Equiv.prodCongr (Equiv.refl _) (bcdeCoordinates H hB hC hDE))
      (relabel (exteriorSplit H P hUY) ρ) = hostPurification H P hB hC hDE hUY ρ := by
    change (QChannel.reindex (Equiv.prodCongr (Equiv.refl _)
      (bcdeCoordinates H hB hC hDE))).mapState _ = _
    rw [reindex_prodCongr_right]
    rfl
  rwa [e] at h

/-- Tracing `P` and the exterior of a subregion is restriction to it. -/
theorem traceLeft_exteriorSplit {U : Finset Ω} (hUY : U ⊆ Y) :
    (QChannel.traceLeft (P × Basis H (Y \ U)) (Basis H U)).comp
        (QChannel.reindex (exteriorSplit H P hUY)) =
      (restriction (H := H) hUY).comp (QChannel.traceLeft P (Basis H Y)) := by
  apply QChannel.ext
  apply (isMarginal_comp isMarginal_traceLeft (isMarginal_reindex (exteriorSplit H P hUY))).eq_of
    (isMarginal_comp (isMarginal_restriction hUY) isMarginal_traceLeft)
  · intro x
    rfl
  · intro x x'
    constructor
    · rintro ⟨-,h⟩
      exact ⟨congrArg (fun q => q.1) h,
        fun i hi => congrFun (congrArg (fun q => q.2) h) ⟨i.1,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩⟩
    · rintro ⟨h1,h2⟩
      exact ⟨trivial,Prod.ext h1 (funext fun i =>
        h2 ⟨i.1,(Finset.mem_sdiff.mp i.2).1⟩ (Finset.mem_sdiff.mp i.2).2)⟩

/-- The regrouped host state has the host reference as its marginal. -/
theorem hostPurification_marginal (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y)) :
    partialTraceLeft (hostPurification H P hB hC hDE hUY ρ).val =
      (hostReference H P hB hC hDE hUY ρ).val := by
  have split := congrArg (fun T : QChannel _ _ => T.toLinearMap ρ.val)
    (traceLeft_exteriorSplit H P hUY)
  change partialTraceLeft (relabel (exteriorSplit H P hUY) ρ).val =
    (restriction (H := H) hUY).toLinearMap ((QChannel.traceLeft P _).toLinearMap ρ.val) at split
  change partialTraceLeft (((QChannel.reindex (bcdeCoordinates H hB hC hDE)).ancilla _).toLinearMap
    (relabel (exteriorSplit H P hUY) ρ).val) =
    (QChannel.reindex (bcdeCoordinates H hB hC hDE)).toLinearMap
      ((restriction (H := H) hUY).toLinearMap ((QChannel.traceLeft P _).toLinearMap ρ.val))
  rw [FiniteSystem.ancilla_traceLeft,split]

/-! ### The attachment in the window `BCDE` -/

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] in
theorem unionSplit_symm_restrict {s t : Finset Ω} (h : Disjoint s t) (hst : s ∪ t ⊆ Y)
    (y : Basis H Y) :
    (unionSplit h).symm ((fun i : s => y ⟨i.1,hst (Finset.mem_union_left _ i.2)⟩,
      fun i : t => y ⟨i.1,hst (Finset.mem_union_right _ i.2)⟩) : Basis H s × Basis H t) =
      (fun i : (s ∪ t : Finset Ω) => y ⟨i.1,hst i.2⟩) :=
  (Equiv.symm_apply_eq _).mpr rfl

theorem isMarginal_readBE :
    IsMarginal (readBE : QChannel (Basis H B × (Basis H C × (Basis H D × Basis H E))) _).toLinearMap
      (fun q => (q.1,q.2.2.2)) (fun q q' => q.2.1 = q'.2.1 ∧ q.2.2.1 = q'.2.2.1) :=
  (isMarginal_ancilla (D := Basis H B)
    (isMarginal_comp (isMarginal_traceLeft (X := Basis H D) (Z := Basis H E))
      (isMarginal_traceLeft (X := Basis H C) (Z := Basis H D × Basis H E)))).congr
    (fun _ => rfl) (fun _ _ => Iff.rfl)

/-- The `BE` marginal of a state on `BCDE` is its restriction to `B ∪ E`. -/
theorem readBE_bcde (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hBE : Disjoint B E) (hBEU : B ∪ E ⊆ B ∪ (C ∪ (D ∪ E))) :
    ((QChannel.reindex (unionSplit (H := H) hBE).symm).comp readBE).comp
        (QChannel.reindex (bcdeCoordinates H hB hC hDE)) = restriction (H := H) hBEU := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_comp (isMarginal_reindex (unionSplit (H := H) hBE).symm)
    (isMarginal_readBE H)) (isMarginal_reindex (bcdeCoordinates H hB hC hDE))).eq_of
    (isMarginal_restriction hBEU)
  · intro y
    exact unionSplit_symm_restrict H hBE hBEU y
  · intro y y'
    constructor
    · rintro ⟨-,⟨hc,hd⟩,-⟩ ⟨i,hi⟩ out
      have cases : i ∈ C ∨ i ∈ D := by
        simp only [Finset.mem_union] at hi out
        tauto
      rcases cases with c | d
      · exact congrFun hc ⟨i,c⟩
      · exact congrFun hd ⟨i,d⟩
    · intro h
      refine ⟨trivial,⟨funext fun i => h ⟨i.1,_⟩ ?_,funext fun i => h ⟨i.1,_⟩ ?_⟩,trivial⟩
      · intro k
        rcases Finset.mem_union.mp k with b | e
        · exact Finset.disjoint_left.mp hB b (Finset.mem_union_left _ i.2)
        · exact Finset.disjoint_left.mp hC i.2 (Finset.mem_union_right _ e)
      · intro k
        rcases Finset.mem_union.mp k with b | e
        · exact Finset.disjoint_left.mp hB b
            (Finset.mem_union_right _ (Finset.mem_union_left _ i.2))
        · exact Finset.disjoint_left.mp hDE i.2 e

/-- The attachment in the window `BE`, applied to the `BE` marginal, is the
attachment in the window `BCDE`. -/
theorem attachWindow_comp_readBE (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hBE : Disjoint B E) (hBEU : B ∪ E ⊆ B ∪ (C ∪ (D ∪ E)))
    (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W)) :
    ((attachWindow H p hBE hSL hbig attach).comp readBE).comp
        (QChannel.reindex (bcdeCoordinates H hB hC hDE)) =
      attachOn H hSL (hbig.trans hBEU) attach := by
  apply QChannel.ext
  apply LinearMap.ext
  intro X
  have h := congrArg (fun T : QChannel _ _ => T.toLinearMap X) (readBE_bcde H hB hC hDE hBE hBEU)
  change (QChannel.reindex (unionSplit (H := H) hBE).symm).toLinearMap
    (readBE.toLinearMap ((QChannel.reindex (bcdeCoordinates H hB hC hDE)).toLinearMap X)) =
    (restriction (H := H) hBEU).toLinearMap X at h
  change (amplifyLeft attach).toLinearMap ((QChannel.reindex (unionSplit hSL)).toLinearMap
    ((restriction (H := H) hbig).toLinearMap
      ((QChannel.reindex (unionSplit (H := H) hBE).symm).toLinearMap
        (readBE.toLinearMap ((QChannel.reindex (bcdeCoordinates H hB hC hDE)).toLinearMap X))))) =
    (amplifyLeft attach).toLinearMap ((QChannel.reindex (unionSplit hSL)).toLinearMap
      ((restriction (H := H) (hbig.trans hBEU)).toLinearMap X))
  rw [h,restriction_comp]

/-! ### The ball readouts on the host -/

/-- The reference marginal on a subregion of `BCDE` is the restriction of the
host marginal. -/
theorem host_referenceBall (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y))
    {T : Finset Ω} (hT : T ⊆ B ∪ (C ∪ (D ∪ E))) :
    (referenceReadout H hB hC hDE hT).mapState (hostReference H P hB hC hDE hUY ρ) =
      (restriction (H := H) (hT.trans hUY)).mapState ((QChannel.traceLeft P _).mapState ρ) := by
  unfold referenceReadout hostReference
  rw [QChannel.mapState_comp,QChannel.reindex_symm_mapState]
  apply QState.ext
  exact restriction_comp hUY hT _

/-- The ball readout of the window attachment is the ball readout of the
attachment on the whole host with the exterior retained. -/
theorem host_gluedBall (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hBE : Disjoint B E) (hBEU : B ∪ E ⊆ B ∪ (C ∪ (D ∪ E)))
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y))
    (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (hSL₁ : Disjoint S (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hbigY : S ∪ (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} {L T : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (img : V.image p = T) (hd : Disjoint T L) :
    (occReadout H p hV hL inj img hd).mapState
        ((attachWindow H p hBE hSL hbig attach).mapState
          (readBE.mapState (hostReference H P hB hC hDE hUY ρ))) =
      (occReadout H p hV (hL.trans Finset.subset_union_left) inj img hd).mapState
        ((attachOn H hSL₁ hbigY attach).mapState ((QChannel.traceLeft P _).mapState ρ)) := by
  have window : (attachWindow H p hBE hSL hbig attach).mapState
      (readBE.mapState (hostReference H P hB hC hDE hUY ρ)) =
      (attachOn H hSL (hbig.trans hBEU) attach).mapState
        ((restriction (H := H) hUY).mapState ((QChannel.traceLeft P _).mapState ρ)) := by
    rw [← attachWindow_comp_readBE H p hB hC hDE hBE hBEU hSL hbig attach]
    rfl
  rw [window]
  have loc := attachOn_local H hSL₁ Finset.subset_union_left hbigY (hbig.trans hBEU) hUY attach
    ((QChannel.traceLeft P _).mapState ρ).val
  have comp := congrArg (fun T : QChannel _ _ => T.toLinearMap
      ((attachOn H hSL₁ hbigY attach).toLinearMap ((QChannel.traceLeft P _).mapState ρ).val))
    (occReadout_comp_restriction H p (Finset.subset_union_left
      (s₁ := L₀) (s₂ := Y \ (B ∪ (C ∪ (D ∪ E))))) hV hL inj img hd)
  apply QState.ext
  exact (congrArg (occReadout H p hV hL inj img hd).toLinearMap loc).trans comp

/-! ### The relative annulus on the host -/

/-- Join the exterior to a region inside, with the spectator kept first. -/
def annulusCoordinates {T L Ext : Finset Ω} (hd : Disjoint (T ∪ L) Ext) :
    (P × Basis H Ext) × Basis H (T ∪ L) ≃ P × Basis H (T ∪ (L ∪ Ext)) :=
  (Equiv.prodAssoc P _ _).trans (Equiv.prodCongr (Equiv.refl P)
    ((Equiv.prodComm _ _).trans ((unionSplit hd).symm.trans
      (ImmersedConstraints.basisCast (Finset.union_assoc T L Ext)))))

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] [Fintype P] [DecidableEq P] in
theorem annulusCoordinates_inner {T L Ext : Finset Ω} (hd : Disjoint (T ∪ L) Ext)
    (x : (P × Basis H Ext) × Basis H (T ∪ L)) {i : Ω} (hi : i ∈ T ∪ L)
    (hu : i ∈ T ∪ (L ∪ Ext)) : (annulusCoordinates H P hd x).2 ⟨i,hu⟩ = x.2 ⟨i,hi⟩ :=
  unionSplit_symm_left hd _ _ hi _

omit [∀i,Fintype (H i)] [∀i,DecidableEq (H i)] [Fintype P] [DecidableEq P] in
theorem annulusCoordinates_exterior {T L Ext : Finset Ω} (hd : Disjoint (T ∪ L) Ext)
    (x : (P × Basis H Ext) × Basis H (T ∪ L)) {i : Ω} (hi : i ∈ Ext)
    (hu : i ∈ T ∪ (L ∪ Ext)) : (annulusCoordinates H P hd x).2 ⟨i,hu⟩ = x.1.2 ⟨i,hi⟩ :=
  unionSplit_symm_right' hd _ _ hi _

/-- The reference on the relative annulus: restricting the regrouped host
state to a region inside `U` and rejoining the exterior is the restriction of
the host state to the region together with the exterior. -/
theorem restriction_exteriorSplit {U T L : Finset Ω} (hUY : U ⊆ Y) (hZU : T ∪ L ⊆ U)
    (hd : Disjoint (T ∪ L) (Y \ U)) (hZY : T ∪ (L ∪ (Y \ U)) ⊆ Y) :
    ((QChannel.reindex (annulusCoordinates H P hd)).comp
        ((restriction (H := H) hZU).ancilla (P × Basis H (Y \ U)))).comp
      (QChannel.reindex (exteriorSplit H P hUY)) = (restriction (H := H) hZY).ancilla P := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_comp (isMarginal_reindex (annulusCoordinates H P hd))
      (isMarginal_ancilla (D := P × Basis H (Y \ U)) (isMarginal_restriction (H := H) hZU)))
    (isMarginal_reindex (exteriorSplit H P hUY))).eq_of
    (isMarginal_ancilla (D := P) (isMarginal_restriction (H := H) hZY))
  · rintro ⟨a,y⟩
    refine Prod.ext rfl (funext ?_)
    rintro ⟨i,hi⟩
    have cases : i ∈ T ∪ L ∨ i ∈ Y \ U := by
      simp only [Finset.mem_union] at hi ⊢
      tauto
    rcases cases with inner | ext
    · exact annulusCoordinates_inner H P hd _ inner _
    · exact annulusCoordinates_exterior H P hd _ ext _
  · rintro ⟨a,y⟩ ⟨a',y'⟩
    constructor
    · rintro ⟨-,h,-⟩ ⟨i,hi⟩ out
      have inU : i ∈ U := by
        by_contra k
        exact out (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨hi,k⟩)))
      have notZ : i ∉ T ∪ L := by
        intro k
        apply out
        simp only [Finset.mem_union] at k ⊢
        tauto
      exact h ⟨i,inU⟩ notZ
    · intro h
      refine ⟨trivial,?_,trivial⟩
      rintro ⟨i,hi⟩ out
      refine h ⟨i,hUY hi⟩ ?_
      intro k
      have cases : i ∈ T ∪ L ∨ i ∈ Y \ U := by
        simp only [Finset.mem_union] at k ⊢
        tauto
      rcases cases with inner | ext
      · exact out inner
      · exact (Finset.mem_sdiff.mp ext).2 hi

/-- The exterior passes into the attachment on the host: restricting the
regrouped host state to the window is a regrouping of the host restriction. -/
theorem windowRestrict_exteriorSplit {U : Finset Ω} (hUY : U ⊆ Y) (hSL : Disjoint S L₀)
    (hSLU : S ∪ L₀ ⊆ U) (hext : Disjoint L₀ (Y \ U)) (hSL₁ : Disjoint S (L₀ ∪ (Y \ U)))
    (hbigY : S ∪ (L₀ ∪ (Y \ U)) ⊆ Y) :
    (((QChannel.reindex (unionSplit hSL)).comp (restriction (H := H) hSLU)).ancilla
        (P × Basis H (Y \ U))).comp (QChannel.reindex (exteriorSplit H P hUY)) =
      (QChannel.reindex (regroup P (Basis H S)
          ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _)))).comp
        (((QChannel.reindex (unionSplit hSL₁)).comp (restriction (H := H) hbigY)).ancilla P) := by
  apply QChannel.ext
  apply (isMarginal_comp (isMarginal_ancilla (D := P × Basis H (Y \ U))
      (isMarginal_comp (isMarginal_reindex (unionSplit (H := H) hSL))
        (isMarginal_restriction (H := H) hSLU)))
    (isMarginal_reindex (exteriorSplit H P hUY))).eq_of
    (isMarginal_comp (isMarginal_reindex (regroup P (Basis H S)
        ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _))))
      (isMarginal_ancilla (D := P) (isMarginal_comp (isMarginal_reindex (unionSplit (H := H) hSL₁))
        (isMarginal_restriction (H := H) hbigY))))
  · rintro ⟨a,y⟩
    rfl
  · rintro ⟨a,y⟩ ⟨a',y'⟩
    constructor
    · rintro ⟨-,h,-⟩
      refine ⟨⟨fun i out => ?_,trivial⟩,trivial⟩
      have inU : i.1 ∈ U := by
        by_contra k
        exact out (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_sdiff.mpr ⟨i.2,k⟩)))
      refine h ⟨i.1,inU⟩ fun k => out ?_
      simp only [Finset.mem_union] at k ⊢
      tauto
    · rintro ⟨⟨h,-⟩,-⟩
      refine ⟨trivial,fun i out => h ⟨i.1,hUY i.2⟩ fun k => ?_,trivial⟩
      have cases : i.1 ∈ S ∪ L₀ ∨ i.1 ∈ Y \ U := by
        simp only [Finset.mem_union] at k ⊢
        tauto
      rcases cases with inner | ext
      · exact out inner
      · exact (Finset.mem_sdiff.mp ext).2 i.2

/-- The annulus readout on the host, with the exterior retained, is the
window readout after regrouping the exterior with the spectator. -/
theorem occReadout_exterior {U : Finset Ω} (hL₀U : L₀ ⊆ U) (hext : Disjoint L₀ (Y \ U))
    {V : Finset Ω'} {L : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (hd : Disjoint (V.image p) L)
    (hdExt : Disjoint (V.image p ∪ L) (Y \ U))
    (hdFull : Disjoint (V.image p) (L ∪ (Y \ U))) :
    (occReadout H p hV (Finset.union_subset_union hL (Finset.Subset.refl (Y \ U)))
        inj rfl hdFull).ancilla P =
      ((QChannel.reindex (annulusCoordinates H P hdExt)).comp
          ((occReadout H p hV hL inj rfl hd).ancilla (P × Basis H (Y \ U)))).comp
        (QChannel.reindex (regroup P (Basis (fun j => H (p j)) W)
          ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _)))) := by
  have hLfull : L ∪ (Y \ U) ⊆ L₀ ∪ (Y \ U) :=
    Finset.union_subset_union hL (Finset.Subset.refl (Y \ U))
  apply QChannel.ext
  apply (isMarginal_ancilla (D := P) (isMarginal_occReadout H p hV
      (Finset.union_subset_union hL (Finset.Subset.refl (Y \ U))) inj rfl hdFull)).eq_of
    (isMarginal_comp (isMarginal_comp (isMarginal_reindex (annulusCoordinates H P hdExt))
        (isMarginal_ancilla (D := P × Basis H (Y \ U))
          (isMarginal_occReadout H p hV hL inj rfl hd)))
      (isMarginal_reindex (regroup P (Basis (fun j => H (p j)) W)
        ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _)))))
  · rintro ⟨a,w,l⟩
    refine Prod.ext rfl (funext ?_)
    rintro ⟨i,hi⟩
    have cases : i ∈ V.image p ∨ i ∈ L ∨ i ∈ Y \ U := by
      simp only [Finset.mem_union] at hi ⊢
      tauto
    rcases cases with sheet | old | ext
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp sheet
      change occMap H p hV hLfull inj rfl hdFull (w,l) ⟨p j,hi⟩ = _
      rw [occMap_sheet H p hV hLfull inj rfl hdFull (w,l) hj,
        annulusCoordinates_inner H P hdExt _ (Finset.mem_union_left _ sheet)]
      exact (occMap_sheet H p hV hL inj rfl hd
        ((regroup P (Basis (fun j => H (p j)) W)
        ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _))) (a,w,l)).2 hj _).symm
    · change occMap H p hV hLfull inj rfl hdFull (w,l) ⟨i,hi⟩ = _
      rw [occMap_old H p hV hLfull inj rfl hdFull (w,l) (Finset.mem_union_left _ old),
        annulusCoordinates_inner H P hdExt _ (Finset.mem_union_right _ old)]
      exact (occMap_old H p hV hL inj rfl hd
        ((regroup P (Basis (fun j => H (p j)) W)
        ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _))) (a,w,l)).2 old _).symm
    · change occMap H p hV hLfull inj rfl hdFull (w,l) ⟨i,hi⟩ = _
      rw [occMap_old H p hV hLfull inj rfl hdFull (w,l) (Finset.mem_union_right _ ext),
        annulusCoordinates_exterior H P hdExt _ ext]
      rfl
  · rintro ⟨a,w,l⟩ ⟨a',w',l'⟩
    constructor
    · rintro ⟨old,occ⟩
      refine ⟨trivial,⟨fun i out => ?_,occ⟩,trivial⟩
      refine old ⟨i.1,Finset.mem_union_left _ i.2⟩ fun k => ?_
      rcases Finset.mem_union.mp k with inner | ext
      · exact out inner
      · exact (Finset.mem_sdiff.mp ext).2 (hL₀U i.2)
    · rintro ⟨-,⟨old,occ⟩,-⟩
      refine ⟨fun i out => ?_,occ⟩
      have inner : i.1 ∈ L₀ := by
        rcases Finset.mem_union.mp i.2 with h | h
        · exact h
        · exact absurd (Finset.mem_union_right _ h) out
      exact old ⟨i.1,inner⟩ fun k => out (Finset.mem_union_left _ k)

/-- The reference marginal on the relative annulus is the restriction of the
host state. -/
theorem host_referenceAnnulus (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y))
    {T L : Finset Ω} (hZU : T ∪ L ⊆ B ∪ (C ∪ (D ∪ E)))
    (hd : Disjoint (T ∪ L) (Y \ (B ∪ (C ∪ (D ∪ E)))))
    (hZY : T ∪ (L ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y) :
    relabel (annulusCoordinates H P hd)
        (((referenceReadout H hB hC hDE hZU).ancilla _).mapState
          (hostPurification H P hB hC hDE hUY ρ)) =
      ((restriction (H := H) hZY).ancilla P).mapState ρ := by
  have step : ((referenceReadout H hB hC hDE hZU).ancilla _).mapState
      (hostPurification H P hB hC hDE hUY ρ) =
      ((restriction (H := H) hZU).ancilla _).mapState (relabel (exteriorSplit H P hUY) ρ) := by
    unfold referenceReadout hostPurification
    rw [QChannel.mapState_ancilla_comp,QChannel.reindex_ancilla_symm_mapState]
  rw [step]
  exact congrArg (fun T : QChannel _ _ => T.mapState ρ)
    (restriction_exteriorSplit H P hUY hZU hd hZY)

/-- The annulus readout of the window attachment, jointly with `P × Ā`, is
the annulus readout of the attachment on the whole host jointly with `P`,
with the exterior retained among the old sites. -/
theorem host_gluedAnnulus (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E))
    (hDE : Disjoint D E) (hBE : Disjoint B E) (hBEU : B ∪ E ⊆ B ∪ (C ∪ (D ∪ E)))
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y))
    (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (hext : Disjoint L₀ (Y \ (B ∪ (C ∪ (D ∪ E)))))
    (hSL₁ : Disjoint S (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hbigY : S ∪ (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} {L : Finset Ω} (hV : V ⊆ W) (hL : L ⊆ L₀)
    (inj : Set.InjOn p (V : Set Ω')) (hd : Disjoint (V.image p) L)
    (hdExt : Disjoint (V.image p ∪ L) (Y \ (B ∪ (C ∪ (D ∪ E)))))
    (hdFull : Disjoint (V.image p) (L ∪ (Y \ (B ∪ (C ∪ (D ∪ E)))))) :
    relabel (annulusCoordinates H P hdExt)
        (((occReadout H p hV hL inj rfl hd).ancilla _).mapState
          (((attachWindow H p hBE hSL hbig attach).ancilla _).mapState
            ((readBE.ancilla _).mapState (hostPurification H P hB hC hDE hUY ρ)))) =
      ((occReadout H p hV (Finset.union_subset_union hL (Finset.Subset.refl _)) inj rfl
          hdFull).ancilla P).mapState
        (((attachOn H hSL₁ hbigY attach).ancilla P).mapState ρ) := by
  have hL₀U : L₀ ⊆ B ∪ (C ∪ (D ∪ E)) := (Finset.subset_union_right.trans hbig).trans hBEU
  have window : ((attachWindow H p hBE hSL hbig attach).ancilla _).mapState
      ((readBE.ancilla _).mapState (hostPurification H P hB hC hDE hUY ρ)) =
      ((attachOn H hSL (hbig.trans hBEU) attach).ancilla _).mapState
        (relabel (exteriorSplit H P hUY) ρ) := by
    have h := congrArg (fun T : QChannel _ _ =>
        (T.ancilla (P × Basis H (Y \ (B ∪ (C ∪ (D ∪ E)))))).mapState
          (relabel (exteriorSplit H P hUY) ρ))
      (attachWindow_comp_readBE H p hB hC hDE hBE hBEU hSL hbig attach)
    simp only [QChannel.mapState_ancilla_comp] at h
    exact h
  rw [window]
  have splitU : ((attachOn H hSL (hbig.trans hBEU) attach).ancilla _).mapState
      (relabel (exteriorSplit H P hUY) ρ) =
      ((amplifyLeft attach).ancilla (P × Basis H (Y \ (B ∪ (C ∪ (D ∪ E)))))).mapState
        ((((QChannel.reindex (unionSplit hSL)).comp
          (restriction (H := H) (hbig.trans hBEU))).ancilla _).mapState
            (relabel (exteriorSplit H P hUY) ρ)) :=
    QChannel.mapState_ancilla_comp _ _ _
  have splitY : ((attachOn H hSL₁ hbigY attach).ancilla P).mapState ρ =
      ((amplifyLeft attach).ancilla P).mapState
        ((((QChannel.reindex (unionSplit hSL₁)).comp
          (restriction (H := H) hbigY)).ancilla P).mapState ρ) :=
    QChannel.mapState_ancilla_comp _ _ _
  have pre : (((QChannel.reindex (unionSplit hSL)).comp
      (restriction (H := H) (hbig.trans hBEU))).ancilla _).mapState
        (relabel (exteriorSplit H P hUY) ρ) =
      (QChannel.reindex (regroup P (Basis H S)
        ((unionSplit (H := H) hext).trans (Equiv.prodComm _ _)))).mapState
        ((((QChannel.reindex (unionSplit hSL₁)).comp
          (restriction (H := H) hbigY)).ancilla P).mapState ρ) :=
    congrArg (fun T : QChannel _ _ => T.mapState ρ)
      (windowRestrict_exteriorSplit H P hUY hSL (hbig.trans hBEU) hext hSL₁ hbigY)
  rw [splitU,splitY,pre,← regroup_interchange]
  exact (congrArg (fun T : QChannel _ _ => T.mapState
      (((amplifyLeft attach).ancilla P).mapState
        ((((QChannel.reindex (unionSplit hSL₁)).comp
          (restriction (H := H) hbigY)).ancilla P).mapState ρ)))
    (occReadout_exterior H p P hL₀U hext hV hL inj hd hdExt hdFull)).symm

/-! ### Merging from the readouts of the host attachment -/

/-- Both merging equations hold for every purification once they hold in the
purification-independent form. -/
theorem Merges.on_purification {A B' C' D' E' : Type*} [Fintype A] [DecidableEq A]
    [Fintype B'] [DecidableEq B'] [Fintype C'] [DecidableEq C'] [Fintype D'] [DecidableEq D']
    [Fintype E'] [DecidableEq E'] {σ : QState (B' × C' × D' × E')}
    {T : QChannel (B' × E') (B' × C')} (h : Merges σ T)
    (ψ : QState (A × B' × C' × D' × E')) (pure : IsPure ψ)
    (marginal : partialTraceLeft ψ.val = σ.val) :
    ((QChannel.traceRight B' C').ancilla A).mapState
        ((T.ancilla A).mapState ((readBE.ancilla A).mapState ψ)) =
      ((QChannel.traceRight B' C').ancilla A).mapState ((readBC.ancilla A).mapState ψ) ∧
      T.mapState (readBE.mapState σ) = readBC.mapState σ :=
  (merges_iff_on_purification σ ψ pure marginal T).mp h

/-- Theorem 9.16 with the purification on a physical host. The state `ρ` is
pure on `P × Y`, the reference is its `BCDE` marginal, and the purifying
system `P × Ā` never appears in the hypotheses: the ball fiber is on
`X = p(VX) ∪ LX`, the annulus fiber is on `P` times `Z ∪ Ā` with
`Z = p(VZ) ∪ LZ`, the reference memberships are restrictions of `ρ`, and the
glued memberships are readouts of the attachment performed on the host. -/
theorem merges_of_host_readouts
    (hB : Disjoint B (C ∪ (D ∪ E))) (hC : Disjoint C (D ∪ E)) (hDE : Disjoint D E)
    (hUY : B ∪ (C ∪ (D ∪ E)) ⊆ Y) (ρ : QState (P × Basis H Y)) (pure : IsPure ρ)
    (hK : K ⊆ B) (hKL : K ⊆ L₀) (hSL : Disjoint S L₀) (hbig : S ∪ L₀ ⊆ B ∪ E)
    (hSL₁ : Disjoint S (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hbigY : S ∪ (L₀ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    (attach : QChannel (Basis H S) (Basis (fun j => H (p j)) W))
    {V : Finset Ω'} (hV : V ⊆ W) (injV : Set.InjOn p (V : Set Ω'))
    (imgV : V.image p = (B \ K) ∪ C)
    {VX : Finset Ω'} {LX : Finset Ω} (hVX : V ⊆ VX) (hXW : VX ⊆ W)
    (injX : Set.InjOn p (VX : Set Ω')) (hKX : K ⊆ LX) (hLX : LX ⊆ L₀)
    (hdX : Disjoint (VX.image p) LX) (hXU : VX.image p ∪ LX ⊆ B ∪ (C ∪ (D ∪ E)))
    {VZ : Finset Ω'} {LZ : Finset Ω} (hVZ : ∀ j ∈ V, p j ∈ B → j ∈ VZ) (hZW : VZ ⊆ W)
    (injZ : Set.InjOn p (VZ : Set Ω')) (hKZ : K ⊆ LZ) (hLZ : LZ ⊆ L₀)
    (hdZ : Disjoint (VZ.image p) LZ) (hZU : VZ.image p ∪ LZ ⊆ B ∪ (C ∪ (D ∪ E)))
    (hdFull : Disjoint (VZ.image p) (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))))
    (hZY : VZ.image p ∪ (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E))))) ⊆ Y)
    (SX : Set (QState (Basis H (VX.image p ∪ LX))))
    (SZ : Set (QState (P × Basis H (VZ.image p ∪ (LZ ∪ (Y \ (B ∪ (C ∪ (D ∪ E)))))))))
    (ballUnique : SX.Subsingleton) (annulusUnique : SZ.Subsingleton)
    (gluedBall : (occReadout H p hXW (hLX.trans Finset.subset_union_left) injX rfl hdX).mapState
      ((attachOn H hSL₁ hbigY attach).mapState ((QChannel.traceLeft P _).mapState ρ)) ∈ SX)
    (referenceBall : (restriction (H := H) (hXU.trans hUY)).mapState
      ((QChannel.traceLeft P _).mapState ρ) ∈ SX)
    (gluedAnnulus : ((occReadout H p hZW (Finset.union_subset_union hLZ (Finset.Subset.refl _))
      injZ rfl hdFull).ancilla P).mapState
        (((attachOn H hSL₁ hbigY attach).ancilla P).mapState ρ) ∈ SZ)
    (referenceAnnulus : ((restriction (H := H) hZY).ancilla P).mapState ρ ∈ SZ) :
    Merges (hostReference H P hB hC hDE hUY ρ)
      (mergingChannel H (fun j => H (p j)) hK (hB.mono_right Finset.subset_union_left)
        (hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right))
        (hSL.mono_right hKL) ((Finset.union_subset_union (Finset.Subset.refl S) hKL).trans hbig)
        attach hV (sheetLabels H p injV imgV)) := by
  have hBE : Disjoint B E :=
    hB.mono_right (Finset.subset_union_right.trans Finset.subset_union_right)
  have hBEU : B ∪ E ⊆ B ∪ (C ∪ (D ∪ E)) :=
    Finset.union_subset_union (Finset.Subset.refl B)
      (Finset.subset_union_right.trans Finset.subset_union_right)
  have hext : Disjoint L₀ (Y \ (B ∪ (C ∪ (D ∪ E)))) :=
    Finset.disjoint_sdiff.mono_left ((Finset.subset_union_right.trans hbig).trans hBEU)
  have hdExt : Disjoint (VZ.image p ∪ LZ) (Y \ (B ∪ (C ∪ (D ∪ E)))) :=
    Finset.disjoint_sdiff.mono_left hZU
  refine merges_of_physical_readouts H p hB hC hDE (hostReference H P hB hC hDE hUY ρ)
    (hostPurification H P hB hC hDE hUY ρ) (hostPurification_pure H P hB hC hDE hUY ρ pure)
    (hostPurification_marginal H P hB hC hDE hUY ρ) hK hKL hSL hbig attach hV injV imgV
    hVX hXW injX hKX hLX hdX hXU hVZ hZW injZ hKZ hLZ hdZ hZU SX
    (relabel (annulusCoordinates H P hdExt) ⁻¹' SZ) ballUnique
    (fun a ha b hb => ImmersedConstraints.relabel_injective _ (annulusUnique ha hb)) ?_ ?_ ?_ ?_
  · rw [host_gluedBall H p P hB hC hDE hBE hBEU hUY ρ hSL hbig hSL₁ hbigY attach hXW hLX injX
      rfl hdX]
    exact gluedBall
  · rw [host_referenceBall H P hB hC hDE hUY ρ hXU]
    exact referenceBall
  · change relabel (annulusCoordinates H P hdExt) _ ∈ SZ
    rw [host_gluedAnnulus H p P hB hC hDE hBE hBEU hUY ρ hSL hbig hext hSL₁ hbigY attach
      hZW hLZ injZ hdZ hdExt hdFull]
    exact gluedAnnulus
  · change relabel (annulusCoordinates H P hdExt) _ ∈ SZ
    rw [host_referenceAnnulus H P hB hC hDE hUY ρ hZU hdExt hZY]
    exact referenceAnnulus

end ExtendibilityPaper.SectionNine.StandardMerging

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.regroup_interchange,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hostPurification_pure,
      ``ExtendibilityPaper.SectionNine.StandardMerging.hostPurification_marginal,
      ``ExtendibilityPaper.SectionNine.StandardMerging.attachWindow_comp_readBE,
      ``ExtendibilityPaper.SectionNine.StandardMerging.host_gluedBall,
      ``ExtendibilityPaper.SectionNine.StandardMerging.host_referenceBall,
      ``ExtendibilityPaper.SectionNine.StandardMerging.host_gluedAnnulus,
      ``ExtendibilityPaper.SectionNine.StandardMerging.host_referenceAnnulus,
      ``ExtendibilityPaper.SectionNine.StandardMerging.Merges.on_purification,
      ``ExtendibilityPaper.SectionNine.StandardMerging.merges_of_host_readouts] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
