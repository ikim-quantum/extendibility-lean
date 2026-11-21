import ExtendibilityPaper.Transport.AtlasSubdivision

/-! Continuous-square coherence and path laws for germ-compatible atlases. -/
noncomputable section
namespace ExtendibilityPaper.Transport
open scoped unitInterval
universe u v w
variable {X : Type u} [TopologicalSpace X] {F : X → Type v} {ι : Type w}
namespace AtlasTransport
variable (L : AtlasTransport X F ι)

def pathAction {a b : X} (p : Path a b) : F a ≃ F b :=
  (Equiv.cast (congrArg F p.source.symm)).trans
    ((L.along p.toContinuousMap).trans (Equiv.cast (congrArg F p.target)))

theorem cast_subdivision_action {γ : C(unitInterval,X)} (D : AtlasSubdivision L.domain γ)
    {a b : X} (ha : γ 0 = a) (hb : γ 1 = b) :
    (Equiv.cast (congrArg F ha.symm)).trans
      ((AtlasSubdivision.action (L := L) D).trans (Equiv.cast (congrArg F hb))) =
    L.intervalSequence γ D.time D.monotone_time D.covered D.length
      ((congrArg γ D.time_zero).trans ha) ((congrArg γ D.time_last).trans hb) := by
  subst a b
  rfl

theorem pathAction_eq {a b : X} (p : Path a b) (D : AtlasSubdivision L.domain p) :
    L.pathAction p = L.intervalSequence p.toContinuousMap D.time D.monotone_time D.covered D.length
      (by rw [D.time_zero]; exact p.source) (by rw [D.time_last]; exact p.target) := by
  unfold pathAction
  rw [L.along_eq p.toContinuousMap D]
  exact L.cast_subdivision_action D p.source p.target

theorem intervalSequence_local (γ : C(unitInterval,X)) (t : ℕ → unitInterval)
    (hm : Monotone t) (hc : ∀ n, L.Covered γ (t n) (t (n+1))) (n : ℕ)
    {a b : X} (ha : γ (t 0) = a) (hb : γ (t n) = b)
    (c : ι) (hp : ∀ s, γ s ∈ L.domain c) :
    L.intervalSequence γ t hm hc n ha hb = L.identify c (ha ▸ hp (t 0)) (hb ▸ hp (t n)) := by
  subst a b
  change sequenceEquiv (fun i => L.segment γ (t i) (t (i+1)) (hm i.le_succ) (hc i)) n = _
  induction n with
  | zero => exact (L.identify_self c (γ (t 0)) _).symm
  | succ n ih =>
    rw [sequenceEquiv_succ,ih,L.segment_eq γ (t n) (t (n+1)) (hm n.le_succ) (hc n) c
      (fun s _ => hp s),L.identify_triangle]

theorem pathAction_local {a b : X} (p : Path a b) (c : ι)
    (hp : ∀ t, p t ∈ L.domain c) :
    L.pathAction p = L.identify c (by simpa using hp 0) (by simpa using hp 1) := by
  rw [L.pathAction_eq p (L.subdivision p.toContinuousMap)]
  exact L.intervalSequence_local _ _ _ _ _ _ _ c hp

@[simp] theorem pathAction_refl (a : X) : L.pathAction (Path.refl a) = Equiv.refl (F a) := by
  obtain ⟨c,hc⟩ := L.covers a
  rw [L.pathAction_local (Path.refl a) c (fun _ => hc),L.identify_self]

/-- Boundary transport around every continuous square commutes. Each
edge may have a different chosen chart; common edge paths justify its
replacement by the square's chart using only overlap germs. -/
theorem square {a b c d : X} (p : Path a b) (q : Path c d)
    (l : Path a c) (r : Path b d) (H : C(unitInterval × unitInterval,X))
    (hp : ∀ t, H (0,t) = p t) (hq : ∀ t, H (1,t) = q t)
    (hl : ∀ s, H (s,0) = l s) (hr : ∀ s, H (s,1) = r s) :
    (L.pathAction p).trans (L.pathAction r) = (L.pathAction l).trans (L.pathAction q) := by
  obtain ⟨t,ht0,htm,⟨N,hN⟩,hc⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
    (fun c => (L.isOpen_domain c).preimage H.continuous)
    (fun z _ => Set.mem_iUnion.mpr (L.covers (H z)))
  have hcover : ∀ i j, ∃ c, ∀ s ∈ Set.Icc (t i) (t (i+1)),
      ∀ u ∈ Set.Icc (t j) (t (j+1)), H (s,u) ∈ L.domain c := by
    intro i j
    obtain ⟨c,hc⟩ := hc i j
    exact ⟨c,fun s hs u hu => hc ⟨hs,hu⟩⟩
  have htN := hN N le_rfl
  let row (i : ℕ) : C(unitInterval,X) := ⟨fun u => H (t i,u),by fun_prop⟩
  let col (j : ℕ) : C(unitInterval,X) := ⟨fun s => H (s,t j),by fun_prop⟩
  let x (i j : ℕ) := H (t i,t j)
  have hh (i j : ℕ) : L.Covered (row i) (t j) (t (j+1)) := by
    obtain ⟨c,hc⟩ := hcover i j
    exact ⟨c,fun u hu => hc _ ⟨le_rfl,htm i.le_succ⟩ u hu⟩
  have hv (i j : ℕ) : L.Covered (col j) (t i) (t (i+1)) := by
    obtain ⟨c,hc⟩ := hcover i j
    exact ⟨c,fun s hs => hc s hs _ ⟨le_rfl,htm j.le_succ⟩⟩
  let horizontal (i j : ℕ) := L.segment (row i) (t j) (t (j+1)) (htm j.le_succ) (hh i j)
  let vertical (i j : ℕ) := L.segment (col j) (t i) (t (i+1)) (htm i.le_succ) (hv i j)
  have hsquare : ∀ i j, (horizontal i j).trans (vertical i (j+1)) =
      (vertical i j).trans (horizontal (i+1) j) := by
    intro i j
    obtain ⟨z,hz⟩ := hcover i j
    change (L.segment (row i) _ _ _ _).trans (L.segment (col (j+1)) _ _ _ _) =
      (L.segment (col j) _ _ _ _).trans (L.segment (row (i+1)) _ _ _ _)
    rw [L.segment_eq (row i) _ _ _ _ z (fun u hu => hz _ ⟨le_rfl,htm i.le_succ⟩ u hu),
      L.segment_eq (col (j+1)) _ _ _ _ z (fun s hs => hz s hs _ ⟨htm j.le_succ,le_rfl⟩),
      L.segment_eq (col j) _ _ _ _ z (fun s hs => hz s hs _ ⟨le_rfl,htm j.le_succ⟩),
      L.segment_eq (row (i+1)) _ _ _ _ z (fun u hu => hz _ ⟨htm i.le_succ,le_rfl⟩ u hu)]
    rw [L.identify_triangle,L.identify_triangle]
  let Dp : AtlasSubdivision L.domain p := ⟨t,ht0,htm,N,htN,by
    intro j
    obtain ⟨z,hz⟩ := hcover 0 j
    exact ⟨z,fun s hs => by rw [← hp s]; exact hz _ ⟨ht0.le,bot_le⟩ s hs⟩⟩
  let Dq : AtlasSubdivision L.domain q := ⟨t,ht0,htm,N,htN,by
    intro j
    obtain ⟨z,hz⟩ := hcover N j
    exact ⟨z,fun s hs => by
      rw [← hq s]
      exact hz _ ⟨htN.le,by rw [hN (N+1) N.le_succ]⟩ s hs⟩⟩
  let Dl : AtlasSubdivision L.domain l := ⟨t,ht0,htm,N,htN,by
    intro i
    obtain ⟨z,hz⟩ := hcover i 0
    exact ⟨z,fun s hs => by rw [← hl s]; exact hz s hs _ ⟨ht0.le,bot_le⟩⟩⟩
  let Dr : AtlasSubdivision L.domain r := ⟨t,ht0,htm,N,htN,by
    intro i
    obtain ⟨z,hz⟩ := hcover i N
    exact ⟨z,fun s hs => by
      rw [← hr s]
      exact hz s hs _ ⟨htN.le,by rw [hN (N+1) N.le_succ]⟩⟩⟩
  have ha : x 0 0 = a := by simp [x,ht0,hp]
  have hb : x 0 N = b := by simp [x,ht0,htN,hp]
  have hc' : x N 0 = c := by simp [x,ht0,htN,hq]
  have hd : x N N = d := by simp [x,htN,hq]
  have hg := normalizedRectangle x horizontal vertical hsquare N N ha hb hc' hd
  have htop : normalizedSequence (x 0) (horizontal 0) N ha hb = L.pathAction p := by
    rw [L.pathAction_eq p Dp]
    exact L.intervalSequence_congr_curve (row 0) p.toContinuousMap t htm _ _ N ha hb _ _
      (fun s => by simp [row,ht0,hp])
  have hbottom : normalizedSequence (x N) (horizontal N) N hc' hd = L.pathAction q := by
    rw [L.pathAction_eq q Dq]
    exact L.intervalSequence_congr_curve (row N) q.toContinuousMap t htm _ _ N hc' hd _ _
      (fun s => by simp [row,htN,hq])
  have hleft : normalizedSequence (fun i => x i 0) (fun i => vertical i 0) N ha hc' =
      L.pathAction l := by
    rw [L.pathAction_eq l Dl]
    exact L.intervalSequence_congr_curve (col 0) l.toContinuousMap t htm _ _ N ha hc' _ _
      (fun s => by simp [col,ht0,hl])
  have hright : normalizedSequence (fun i => x i N) (fun i => vertical i N) N hb hd =
      L.pathAction r := by
    rw [L.pathAction_eq r Dr]
    exact L.intervalSequence_congr_curve (col N) r.toContinuousMap t htm _ _ N hb hd _ _
      (fun s => by simp [col,htN,hr])
  simpa only [htop,hbottom,hleft,hright] using hg

theorem pathAction_homotopic {a b : X} {p q : Path a b} (h : p.Homotopic q) :
    L.pathAction p = L.pathAction q := by
  obtain ⟨H⟩ := h
  have hs := L.square p q (Path.refl a) (Path.refl b) H.toHomotopy.toContinuousMap
    H.apply_zero H.apply_one (fun s => H.source s) (fun s => H.target s)
  simpa only [L.pathAction_refl,Equiv.trans_refl,Equiv.refl_trans] using hs

theorem pathAction_trans {a b c : X} (p : Path a b) (q : Path b c) :
    L.pathAction (p.trans q) = (L.pathAction p).trans (L.pathAction q) := by
  let H : C(unitInterval × unitInterval,X) :=
    ⟨fun z => (p.trans q).extend ((z.1 : ℝ)*(1+(z.2 : ℝ))/2),by fun_prop⟩
  have hp : ∀ t, H (0,t) = (Path.refl a) t := by
    intro t
    change (p.trans q).extend ((0 : ℝ)*(1+(t : ℝ))/2) = a
    simp
  have hq : ∀ t, H (1,t) = q t := by
    intro t
    change (p.trans q).extend ((1 : ℝ)*(1+(t : ℝ))/2) = q t
    rw [one_mul,Path.extend_trans_of_half_le p q (by linarith [unitInterval.nonneg t])]
    convert q.extend_extends' t using 1
    congr 1
    ring
  have hl : ∀ s, H (s,0) = p s := by
    intro s
    change (p.trans q).extend ((s : ℝ)*(1+(0 : ℝ))/2) = p s
    rw [add_zero,mul_one,Path.extend_trans_of_le_half p q (by linarith [unitInterval.le_one s])]
    convert p.extend_extends' s using 1
    congr 1
    ring
  have hr : ∀ s, H (s,1) = (p.trans q) s := by
    intro s
    change (p.trans q).extend ((s : ℝ)*(1+(1 : ℝ))/2) = (p.trans q) s
    convert (p.trans q).extend_extends' s using 1
    congr 1
    ring
  have hs := L.square (Path.refl a) q p (p.trans q) H hp hq hl hr
  simpa only [L.pathAction_refl,Equiv.refl_trans] using hs

@[simp] theorem pathAction_symm {a b : X} (p : Path a b) :
    L.pathAction p.symm = (L.pathAction p).symm := by
  apply Equiv.trans_eq_refl_iff_eq_symm.mp
  rw [← L.pathAction_trans,L.pathAction_homotopic (Path.Homotopic.symm_trans p),L.pathAction_refl]

def homotopyTransport : HomotopyTransport X F where
  action := L.pathAction
  action_refl := L.pathAction_refl
  action_trans := L.pathAction_trans
  action_symm := L.pathAction_symm
  action_homotopic := L.pathAction_homotopic

end AtlasTransport
end ExtendibilityPaper.Transport
