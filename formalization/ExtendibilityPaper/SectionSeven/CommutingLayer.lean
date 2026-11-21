import ExtendibilityPaper.Quantum.CircuitInvarianceGlobal

/-! Finite restrictions of locally finite layers of commuting global gates.
The supports of two gates in one layer may overlap. -/
noncomputable section
namespace ExtendibilityPaper.SectionSeven.CommutingCircuit
open FiniteSystem FiniteLocalAxioms FiniteLocalAxioms.CircuitInvariance CircuitGlobal
variable {Ω : Type*} [DecidableEq Ω]
variable {H : Ω → Type*} [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]

/-- A spatial layer has finite restrictions. Commutation is tested on
finite host registers on which both gates act. -/
structure SpatialLayer (H : Ω → Type*) [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)] where
  gates : Set (GlobalGate H)
  finite_inside : ∀ V : Finset Ω, {g | g ∈ gates ∧ g.supp ⊆ V}.Finite
  comm : ∀ g ∈ gates, ∀ h ∈ gates, ∀ V : Finset Ω, ∀ hg : g.supp ⊆ V, ∀ hh : h.supp ⊆ V,
    ∀ ρ, (h.toGate hh).apply ((g.toGate hg).apply ρ) = (g.toGate hg).apply ((h.toGate hh).apply ρ)

namespace SpatialLayer
/-- A layer with one gate per occupied support is automatically finite on
every finite window. This includes unitary gates indexed by their support. -/
def ofSupports (gates : Set (GlobalGate H)) (hs : Set.InjOn GlobalGate.supp gates)
    (hc : ∀ g ∈ gates, ∀ h ∈ gates, ∀ V : Finset Ω, ∀ hg : g.supp ⊆ V, ∀ hh : h.supp ⊆ V,
      ∀ ρ, (h.toGate hh).apply ((g.toGate hg).apply ρ) = (g.toGate hg).apply ((h.toGate hh).apply ρ)) :
    SpatialLayer H where
  gates := gates
  finite_inside V := Set.Finite.of_injOn (f := GlobalGate.supp) (t := (V.powerset : Set (Finset Ω)))
    (fun _ h => Finset.mem_powerset.mpr h.2)
    (fun _ h _ h' he => hs h.1 h'.1 he) V.powerset.finite_toSet
  comm := hc

/-- The previous disjoint-support presentation is a special case,
with unchanged depth and the same physical gates. -/
def ofDisjoint (L : GlobalLayer H) : SpatialLayer H where
  gates := L.gates
  finite_inside := L.finite_inside
  comm g hg h hh V hgV hhV ρ := by
    by_cases he : g = h
    · subst h; rfl
    · exact Gate.apply_comm_of_disjoint _ _ (L.disjoint hg hh he) ρ

variable (L : SpatialLayer H)

def inside (V : Finset Ω) : List (GlobalGate H) := (L.finite_inside V).toFinset.toList

private theorem mem_inside {V : Finset Ω} {g : GlobalGate H} :
    g ∈ L.inside V ↔ g ∈ L.gates ∧ g.supp ⊆ V := by simp [inside]

private theorem inside_nodup (V : Finset Ω) : (L.inside V).Nodup := Finset.nodup_toList _

def restrict (V : Finset Ω) : Layer H V where
  gates := (L.inside V).filterMap fun g => if h : g.supp ⊆ V then some (g.toGate h) else none
  comm := by
    intro a ha b hb σ
    obtain ⟨g, hg, he⟩ := List.mem_filterMap.mp ha
    obtain ⟨h, hh, hf⟩ := List.mem_filterMap.mp hb
    have hg' := L.mem_inside.mp hg
    have hh' := L.mem_inside.mp hh
    simp [hg'.2] at he
    simp [hh'.2] at hf
    subst a; subst b
    exact L.comm _ hg'.1 _ hh'.1 _ _ _ σ

theorem restrict_local {lc : LightCone Ω} (hL : ∀ g ∈ L.gates, g.Local lc) (V : Finset Ω) :
    (L.restrict V).Local lc := by
  intro g hg
  obtain ⟨w, hw, he⟩ := List.mem_filterMap.mp hg
  have h := L.mem_inside.mp hw
  simp [h.2] at he
  subst g
  exact hL w h.1

private theorem restrict_apply (V : Finset Ω) (ρ : QState (Basis H V)) :
    (L.restrict V).apply ρ = applyList V (L.inside V) ρ := by
  change List.foldl _ ρ (List.filterMap _ _) = _
  rw [List.foldl_filterMap]
  unfold applyList
  congr 1
  funext x w
  by_cases h : w.supp ⊆ V <;> simp [h]

private theorem perm_apply (V : Finset Ω) {ws ws' : List (GlobalGate H)} (hp : ws.Perm ws')
    (hws : ∀ w ∈ ws, w ∈ L.gates) (ρ : QState (Basis H V)) :
    applyList V ws ρ = applyList V ws' ρ := by
  refine hp.foldl_eq' ?_ ρ
  intro x hx y hy z
  by_cases hxV : x.supp ⊆ V <;> by_cases hyV : y.supp ⊆ V
  · simpa only [hxV, hyV, dite_true] using L.comm x (hws x hx) y (hws y hy) V hxV hyV z
  all_goals simp [hxV, hyV]

private theorem commute_past {V : Finset Ω} (g : GlobalGate H) (hg : g ∈ L.gates)
    (hV : g.supp ⊆ V) (ws : List (GlobalGate H)) (hws : ∀ w ∈ ws, w ∈ L.gates)
    (ρ : QState (Basis H V)) : applyList V ws ((g.toGate hV).apply ρ) =
      (g.toGate hV).apply (applyList V ws ρ) := by
  induction ws generalizing ρ with
  | nil => rfl
  | cons w ws ih =>
    have hrest : ∀ w' ∈ ws, w' ∈ L.gates := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    by_cases hw : w.supp ⊆ V
    · simp only [applyList, List.foldl_cons, hw, dite_true]
      rw [L.comm g hg w (hws _ List.mem_cons_self) V hV hw ρ]
      exact ih hrest _
    · simpa only [applyList, List.foldl_cons, hw, dite_false] using ih hrest ρ

private theorem applyList_marginal {T U V : Finset Ω} (hTU : T ⊆ U) (hUV : U ⊆ V)
    (ws : List (GlobalGate H)) (hws : ∀ w ∈ ws, w ∈ L.gates)
    (hloc : ∀ w ∈ ws, w.supp ⊆ V → w.supp ⊆ U ∨ Disjoint w.supp T)
    (τ : QState (Basis H V)) :
    restrictState (hTU.trans hUV) (applyList V ws τ) =
      restrictState hTU (applyList U ws (restrictState hUV τ)) := by
  induction ws generalizing τ with
  | nil =>
    simp only [applyList, List.foldl_nil, restrictState_trans]
  | cons w ws ih =>
    have hrest : ∀ w' ∈ ws, w' ∈ L.gates := fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')
    have hloc' : ∀ w' ∈ ws, w'.supp ⊆ V → w'.supp ⊆ U ∨ Disjoint w'.supp T :=
      fun w' hw' => hloc w' (List.mem_cons_of_mem _ hw')
    by_cases hV : w.supp ⊆ V
    · by_cases hU : w.supp ⊆ U
      · simp only [applyList, List.foldl_cons, hV, dite_true, hU, dite_true]
        have := ih hrest hloc' ((w.toGate hV).apply τ)
        unfold applyList at this
        rw [this]
        have href : restrictState hUV ((w.toGate hV).apply τ) =
            (w.toGate hU).apply (restrictState hUV τ) := by
          apply QState.ext
          exact gateChannel_restrict_contains (w.toGate hV).supp_subset w.fwd hUV hU τ.val
        rw [href]
      · have hdisj : Disjoint w.supp T := (hloc w List.mem_cons_self hV).resolve_left hU
        simp only [applyList, List.foldl_cons, hV, dite_true, hU, dite_false]
        have hcomm := L.commute_past w (hws _ List.mem_cons_self) hV ws hrest τ
        have := ih hrest hloc' τ
        unfold applyList at hcomm this
        rw [hcomm]
        rw [← this]
        apply QState.ext
        exact gateChannel_restrict_disjoint (w.toGate hV).supp_subset w.fwd
          (hTU.trans hUV) hdisj _
    · have hU : ¬ w.supp ⊆ U := fun h => hV (h.trans hUV)
      simp only [applyList, List.foldl_cons, hV, dite_false, hU, dite_false]
      exact ih hrest hloc' τ

/-- One layer: the marginal on `T` after a local layer is computed on any region `Q`
containing the light-cone neighbourhood `T^{+s}`. -/
theorem layer_marginal {lc : LightCone Ω} (hL : ∀ g ∈ L.gates, g.Local lc)
    {T Q V : Finset Ω} (hTQ : T ⊆ Q) (hQV : Q ⊆ V) (hnb : lc.nb T ⊆ Q)
    (τ : QState (Basis H V)) :
    restrictState (hTQ.trans hQV) ((L.restrict V).apply τ) =
      restrictState hTQ ((L.restrict Q).apply (restrictState hQV τ)) := by
  rw [L.restrict_apply, L.restrict_apply]
  have e : applyList Q (L.inside Q) (restrictState hQV τ) =
      applyList Q (L.inside V) (restrictState hQV τ) := by
    rw [applyList_filter Q (L.inside V)]
    refine L.perm_apply Q ?_ (fun w h => (L.mem_inside.mp h).1) _
    classical
    refine List.perm_of_nodup_nodup_toFinset_eq (L.inside_nodup Q)
      ((L.inside_nodup V).filter _) ?_
    ext g
    simp only [List.mem_toFinset, List.mem_filter, L.mem_inside, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hQV⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  rw [e]
  refine L.applyList_marginal hTQ hQV _ (fun w h => (L.mem_inside.mp h).1) ?_ τ
  intro w hw _
  have hwg := (L.mem_inside.mp hw).1
  by_cases hne : (w.supp ∩ T).Nonempty
  · exact Or.inl ((hL w hwg T hne).trans hnb)
  · right
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact Finset.disjoint_iff_inter_eq_empty.mpr hne

end SpatialLayer
end ExtendibilityPaper.SectionSeven.CommutingCircuit
