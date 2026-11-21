import ExtendibilityPaper.Quantum.MarkovTensor
import ExtendibilityPaper.Quantum.Marginals

/-! Limits of dominated positive families over a directed system of finite
quantum systems. The index `i` labels a finite part `G i` of an unbounded
exterior and `res` discards sites. A family of operators on `K × G i` is
compatible when the restrictions map its members to one another. A bounded
positive family need not be compatible. Compactness of the bounded positive
operators on each finite level gives a compatible family all of whose closed
restriction-stable properties are inherited. -/

noncomputable section
universe u v
namespace ExtendibilityPaper.SectionTen
open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

/-- An entry of a positive semidefinite matrix is bounded by the trace. -/
theorem norm_entry_le_trace {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (a b : n) : ‖A a b‖ ≤ A.trace.re := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  have hd (c : n) : ((star B * B) c c).re = ∑ k, ‖B k c‖ ^ 2 := by
    simp only [Matrix.mul_apply, Matrix.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [RCLike.star_def, Complex.conj_mul']
    norm_cast
  have htr : ∀ c, ((star B * B) c c).re ≤ (star B * B).trace.re := by
    intro c
    rw [Matrix.trace, Complex.re_sum]
    exact Finset.single_le_sum (f := fun c => ((star B * B).diag c).re)
      (fun c _ => by simp only [Matrix.diag_apply, hd]; positivity) (Finset.mem_univ c)
  calc ‖(star B * B) a b‖ ≤ ∑ k, ‖B k a‖ * ‖B k b‖ := by
        simp only [Matrix.mul_apply, Matrix.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        simp
    _ ≤ ∑ k, (‖B k a‖ ^ 2 + ‖B k b‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (‖B k a‖ - ‖B k b‖)]
    _ = (((star B * B) a a).re + ((star B * B) b b).re) / 2 := by
        rw [hd, hd, ← Finset.sum_add_distrib, Finset.sum_div]
    _ ≤ (star B * B).trace.re := by linarith [htr a, htr b]

/-- A directed system of finite quantum systems with trace-preserving
restrictions. -/
structure Tower (I : Type v) [Preorder I] (G : I → Type u)
    [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)] where
  res : ∀ {i j : I}, i ≤ j → QChannel (G j) (G i)
  res_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (X : Operator (G k)),
    (res hij).toLinearMap ((res hjk).toLinearMap X) = (res (hij.trans hjk)).toLinearMap X

variable {I : Type v} [Preorder I] {G : I → Type u}
variable [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]

/-- A family of operators on a fixed finite system together with every
level of the tower, related by the restrictions. -/
def Tower.Compatible (T : Tower I G) {K : Type*} [Fintype K] [DecidableEq K]
    (X : ∀ i, Operator (K × G i)) : Prop :=
  ∀ ⦃i j : I⦄ (h : i ≤ j), idTensorMap (T.res h).toLinearMap (X j) = X i

/-- A linear map acting only on the fixed finite system: each block of the
result is a finite combination of blocks of the argument. -/
def blockMap {K K' J S : Type*} [Fintype J] (coef : K' → K' → J → ℂ)
    (p q : K' → K' → J → K) (X : Matrix (K × S) (K × S) ℂ) :
    Matrix (K' × S) (K' × S) ℂ :=
  fun x y => ∑ j, coef x.1 y.1 j * X (p x.1 y.1 j, x.2) (q x.1 y.1 j, y.2)

theorem blockMap_apply {K K' J S : Type*} [Fintype J] (coef : K' → K' → J → ℂ)
    (p q : K' → K' → J → K) (X : Matrix (K × S) (K × S) ℂ) (a b : K') (s t : S) :
    blockMap coef p q X (a, s) (b, t) =
      ∑ j, coef a b j * X (p a b j, s) (q a b j, t) := rfl

theorem bipartiteBlock_blockMap {K K' J S : Type*} [Fintype J] (coef : K' → K' → J → ℂ)
    (p q : K' → K' → J → K) (X : Matrix (K × S) (K × S) ℂ) (a b : K') :
    bipartiteBlock (blockMap coef p q X) a b =
      ∑ j, coef a b j • bipartiteBlock X (p a b j) (q a b j) := by
  ext s t
  simp [blockMap, Matrix.sum_apply]

/-- Maps on the fixed system commute with maps on the other factor. -/
theorem idTensorMap_blockMap {K K' J S S' : Type*} [Fintype J]
    (coef : K' → K' → J → ℂ) (p q : K' → K' → J → K)
    (F : Matrix S S ℂ →ₗ[ℂ] Matrix S' S' ℂ) (X : Matrix (K × S) (K × S) ℂ) :
    idTensorMap F (blockMap coef p q X) = blockMap coef p q (idTensorMap F X) := by
  ext ⟨a, s⟩ ⟨b, t⟩
  rw [idTensorMap_apply, bipartiteBlock_blockMap, blockMap_apply]
  simp [map_sum, Matrix.sum_apply]

theorem continuous_blockMap {K K' J S : Type*} [Fintype J] (coef : K' → K' → J → ℂ)
    (p q : K' → K' → J → K) : Continuous (blockMap (S := S) coef p q) := by
  refine continuous_matrix fun x y => ?_
  exact continuous_finsetSum _ fun j _ =>
    continuous_const.mul (continuous_id.matrix_elem _ _)

theorem Tower.Compatible.blockMap {T : Tower I G} {K K' J : Type*} [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] [Fintype J] {X : ∀ i, Operator (K × G i)}
    (hX : T.Compatible X) (coef : K' → K' → J → ℂ) (p q : K' → K' → J → K) :
    T.Compatible fun i => blockMap coef p q (X i) := by
  intro i j h
  rw [idTensorMap_blockMap, hX h]

theorem Tower.Compatible.smul {T : Tower I G} {K : Type*} [Fintype K] [DecidableEq K]
    {X : ∀ i, Operator (K × G i)} (hX : T.Compatible X) (c : ℂ) :
    T.Compatible fun i => c • X i := by
  intro i j h
  change idTensorMapLM (δ := K) (T.res h).toLinearMap (c • X j) = c • X i
  rw [map_smul]
  exact congrArg (c • ·) (hX h)

variable [IsDirected I (· ≤ ·)] [Nonempty I]

/-- A bounded positive family has a compatible limit that inherits every
closed property of the restrictions of its members. -/
theorem Tower.exists_limit (T : Tower I G) {K : Type*} [Fintype K] [DecidableEq K]
    (Ξ : ∀ j, Operator (K × G j)) (hpsd : ∀ j, (Ξ j).PosSemidef) (N : ℝ)
    (htr : ∀ j, (Ξ j).trace.re ≤ N) :
    ∃ L : ∀ i, Operator (K × G i), T.Compatible L ∧
      ∀ (i : I) (C : Set (Operator (K × G i))), IsClosed C →
        (∀ (j : I) (h : i ≤ j), idTensorMap (T.res h).toLinearMap (Ξ j) ∈ C) → L i ∈ C := by
  classical
  let U : Ultrafilter I := Ultrafilter.of atTop
  have hU : (U : Filter I) ≤ atTop := Ultrafilter.of_le atTop
  let f : ∀ i, I → Operator (K × G i) := fun i j =>
    if h : i ≤ j then idTensorMap (T.res h).toLinearMap (Ξ j) else 0
  have hN : 0 ≤ N := by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact (Complex.nonneg_iff.mp (hpsd j).trace_nonneg).1.trans (htr j)
  let box : ∀ i, Set (Operator (K × G i)) := fun i => {X | ∀ a b, ‖X a b‖ ≤ N}
  have hbox : ∀ i, IsCompact (box i) := by
    intro i
    have h : box i = Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) N := by
      ext X
      constructor
      · intro hX a _ b _
        exact mem_closedBall_zero_iff.mpr (hX a b)
      · intro hX a b
        exact mem_closedBall_zero_iff.mp (hX a (Set.mem_univ a) b (Set.mem_univ b))
    rw [h]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hmem : ∀ i j, f i j ∈ box i := by
    intro i j a b
    by_cases h : i ≤ j
    · simp only [f, h, ↓reduceDIte]
      have hp : (idTensorMap (T.res h).toLinearMap (Ξ j)).PosSemidef :=
        ((T.res h).ancilla K).cptp.map_posSemidef (hpsd j)
      have ht : (idTensorMap (T.res h).toLinearMap (Ξ j)).trace = (Ξ j).trace :=
        ((T.res h).ancilla K).cptp.trace_map (Ξ j)
      exact (norm_entry_le_trace hp a b).trans (by rw [ht]; exact htr j)
    · simp [f, h, hN]
  have hex : ∀ i, ∃ x ∈ box i, (↑(U.map (f i)) : Filter _) ≤ 𝓝 x := fun i =>
    (hbox i).ultrafilter_le_nhds (U.map (f i)) (by
      rw [Filter.le_principal_iff]
      exact Filter.mem_map.mpr (Filter.univ_mem' (hmem i)))
  choose L hLbox hL using hex
  have htend : ∀ i, Tendsto (f i) U (𝓝 (L i)) := hL
  have hev : ∀ i, ∀ᶠ j in (U : Filter I), i ≤ j := fun i => hU (Filter.eventually_ge_atTop i)
  refine ⟨L, ?_, ?_⟩
  · intro i i' h
    have hc : Continuous (idTensorMapLM (δ := K) (T.res h).toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    have h1 : Tendsto (fun j => idTensorMapLM (δ := K) (T.res h).toLinearMap (f i' j)) U
        (𝓝 (idTensorMapLM (δ := K) (T.res h).toLinearMap (L i'))) :=
      (hc.tendsto _).comp (htend i')
    have h2 : Tendsto (fun j => idTensorMapLM (δ := K) (T.res h).toLinearMap (f i' j)) U
        (𝓝 (L i)) := by
      refine (htend i).congr' ?_
      filter_upwards [hev i'] with j hj
      simp only [f, hj, h.trans hj, ↓reduceDIte]
      have hcomp := idTensorMapLM_comp (δ := K) (T.res hj).toLinearMap (T.res h).toLinearMap
      have hr : (T.res h).toLinearMap ∘ₗ (T.res hj).toLinearMap = (T.res (h.trans hj)).toLinearMap :=
        LinearMap.ext fun X => T.res_comp h hj X
      rw [hr] at hcomp
      exact congrArg (fun F : Operator (K × G j) →ₗ[ℂ] Operator (K × G i) => F (Ξ j)) hcomp
    exact tendsto_nhds_unique h1 h2
  · intro i C hC hmemC
    refine hC.mem_of_tendsto (htend i) ?_
    filter_upwards [hev i] with j hj
    simp only [f, hj, ↓reduceDIte]
    exact hmemC j hj


omit [IsDirected I (· ≤ ·)] [Nonempty I] in
/-- Equalities between blocks pass to the limit. -/
theorem Tower.limit_blockMap_eq {T : Tower I G} {K K' J : Type*} [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] [Fintype J] {Ξ L : ∀ i, Operator (K × G i)}
    (hL : ∀ (i : I) (C : Set (Operator (K × G i))), IsClosed C →
      (∀ (j : I) (h : i ≤ j), idTensorMap (T.res h).toLinearMap (Ξ j) ∈ C) → L i ∈ C)
    (coef : K' → K' → J → ℂ) (p q : K' → K' → J → K)
    {Y : ∀ i, Operator (K' × G i)} (hY : T.Compatible Y)
    (h : ∀ j, blockMap coef p q (Ξ j) = Y j) (i : I) : blockMap coef p q (L i) = Y i := by
  refine hL i {X | blockMap coef p q X = Y i}
    (isClosed_eq (continuous_blockMap coef p q) continuous_const) ?_
  intro j hj
  change blockMap coef p q (idTensorMap (T.res hj).toLinearMap (Ξ j)) = Y i
  rw [← idTensorMap_blockMap, h j, hY hj]

omit [IsDirected I (· ≤ ·)] [Nonempty I] in
/-- Domination of blocks passes to the limit. -/
theorem Tower.limit_blockMap_le {T : Tower I G} {K K' J : Type*} [Fintype K] [DecidableEq K]
    [Fintype K'] [DecidableEq K'] [Fintype J] {Ξ L : ∀ i, Operator (K × G i)}
    (hL : ∀ (i : I) (C : Set (Operator (K × G i))), IsClosed C →
      (∀ (j : I) (h : i ≤ j), idTensorMap (T.res h).toLinearMap (Ξ j) ∈ C) → L i ∈ C)
    (coef : K' → K' → J → ℂ) (p q : K' → K' → J → K)
    {Y : ∀ i, Operator (K' × G i)} (hY : T.Compatible Y)
    (h : ∀ j, (Y j - blockMap coef p q (Ξ j)).PosSemidef) (i : I) :
    (Y i - blockMap coef p q (L i)).PosSemidef := by
  refine hL i {X | (Y i - blockMap coef p q X).PosSemidef}
    (Matrix.posSemidef_is_closed.preimage
      (continuous_const.sub (continuous_blockMap coef p q))) ?_
  intro j hj
  change (Y i - blockMap coef p q (idTensorMap (T.res hj).toLinearMap (Ξ j))).PosSemidef
  rw [← idTensorMap_blockMap, ← hY hj]
  have hm := ((T.res hj).ancilla K').cptp.map_posSemidef (h j)
  rwa [map_sub] at hm

omit [IsDirected I (· ≤ ·)] [Nonempty I] in
/-- Positivity passes to the limit. -/
theorem Tower.limit_posSemidef {T : Tower I G} {K : Type*} [Fintype K] [DecidableEq K]
    {Ξ L : ∀ i, Operator (K × G i)}
    (hL : ∀ (i : I) (C : Set (Operator (K × G i))), IsClosed C →
      (∀ (j : I) (h : i ≤ j), idTensorMap (T.res h).toLinearMap (Ξ j) ∈ C) → L i ∈ C)
    (h : ∀ j, (Ξ j).PosSemidef) (i : I) : (L i).PosSemidef :=
  hL i {X | X.PosSemidef} Matrix.posSemidef_is_closed fun j hj =>
    ((T.res hj).ancilla K).cptp.map_posSemidef (h j)

/-- Compressing the first factor of a positive operator with a vector. -/
theorem posSemidef_compress {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
    {Y : Matrix (J × S) (J × S) ℂ} (hY : Y.PosSemidef) (v : J → ℂ) :
    (Matrix.of fun s t : S => ∑ j, ∑ j', star (v j) * v j' * Y (j, s) (j', t)).PosSemidef := by
  let V : Matrix (J × S) S ℂ := Matrix.of fun x s => if x.2 = s then v x.1 else 0
  have h := hY.conjTranspose_mul_mul_same V
  have he : Vᴴ * Y * V =
      Matrix.of fun s t : S => ∑ j, ∑ j', star (v j) * v j' * Y (j, s) (j', t) := by
    ext s t
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, V,
      Fintype.sum_prod_type, apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  rwa [he] at h

variable {W : Type u} [Fintype W] [DecidableEq W]

/-- A family of states on `W` together with every level is pure when every
positive compatible family that it dominates is one of its multiples. -/
def Tower.Pure (T : Tower I G) (ψ : ∀ i, QState (W × G i)) : Prop :=
  ∀ (θ : ∀ i, Operator (W × G i)) (N : ℝ), (∀ i, (θ i).PosSemidef) → T.Compatible θ →
    (∀ i, ((N : ℂ) • (ψ i).val - θ i).PosSemidef) → ∃ c : ℂ, ∀ i, θ i = c • (ψ i).val

/-- The block of an operator between two basis vectors of an ancilla. -/
def ancillaBlock {A S : Type*} (a a' : A) (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    Matrix (W × S) (W × S) ℂ :=
  blockMap (J := Unit) (fun _ _ _ => 1) (fun w _ _ => (a, w)) (fun _ w' _ => (a', w')) X

omit [Fintype W] [DecidableEq W] in
@[simp] theorem ancillaBlock_apply {A S : Type*} (a a' : A)
    (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) (x y : W × S) :
    ancillaBlock a a' X x y = X ((a, x.1), x.2) ((a', y.1), y.2) := by
  simp [ancillaBlock, blockMap]

/-- The compression of the two-dimensional ancilla subspace spanned by `a`
and `b` with the vector `(1, z)`. -/
def polarBlock {A S : Type*} (a b : A) (z : ℂ) (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    Matrix (W × S) (W × S) ℂ :=
  blockMap (J := Bool × Bool)
    (fun _ _ j => star (cond j.1 z 1) * cond j.2 z 1)
    (fun w _ j => (cond j.1 b a, w)) (fun _ w' j => (cond j.2 b a, w')) X

theorem polarBlock_eq {A S : Type*} (a b : A) (z : ℂ)
    (X : Matrix ((A × W) × S) ((A × W) × S) ℂ) :
    polarBlock a b z X = ancillaBlock a a X + (star z * z) • ancillaBlock b b X +
      z • ancillaBlock a b X + star z • ancillaBlock b a X := by
  ext x y
  simp only [polarBlock, blockMap, Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true,
    Bool.cond_false, star_one, one_mul, mul_one, Matrix.add_apply, Matrix.smul_apply,
    ancillaBlock_apply, smul_eq_mul]
  ring

theorem posSemidef_polarBlock {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    [DecidableEq S] (a b : A) (z : ℂ) {X : Matrix ((A × W) × S) ((A × W) × S) ℂ}
    (hX : X.PosSemidef) : (polarBlock a b z X).PosSemidef := by
  let e : Bool × (W × S) → (A × W) × S := fun x => ((cond x.1 b a, x.2.1), x.2.2)
  have h := posSemidef_compress (hX.submatrix e) (fun j : Bool => cond j z 1)
  have he : (Matrix.of fun s t : W × S => ∑ j, ∑ j',
      star (cond j z 1) * cond j' z 1 * X.submatrix e e (j, s) (j', t)) =
      polarBlock a b z X := by
    ext x y
    simp [polarBlock, blockMap, Fintype.sum_prod_type, e]
  rwa [he] at h

theorem posSemidef_ancillaBlock {A S : Type*} [Fintype A] [DecidableEq A] [Fintype S]
    [DecidableEq S] (a : A) {X : Matrix ((A × W) × S) ((A × W) × S) ℂ}
    (hX : X.PosSemidef) : (ancillaBlock a a X).PosSemidef := by
  have h := hX.submatrix (fun x : W × S => ((a, x.1), x.2))
  have he : X.submatrix (fun x : W × S => ((a, x.1), x.2))
      (fun x : W × S => ((a, x.1), x.2)) = ancillaBlock a a X := by
    ext x y
    simp
  rwa [he] at h

omit [IsDirected I (· ≤ ·)] [Nonempty I] in
/-- A positive compatible operator on an ancilla together with a pure
family is a product, provided its partial trace over the ancilla is
dominated by the family. -/
theorem Tower.Pure.eq_product {T : Tower I G} {ψ : ∀ i, QState (W × G i)}
    (hpure : T.Pure ψ) {A : Type*} [Fintype A] [DecidableEq A]
    (L : ∀ i, Operator ((A × W) × G i)) (hL : T.Compatible L)
    (hpsd : ∀ i, (L i).PosSemidef) (N : ℝ)
    (hdom : ∀ i, ((N : ℂ) • (ψ i).val - ∑ a, ancillaBlock a a (L i)).PosSemidef) :
    ∃ τ : Matrix A A ℂ, ∀ (i : I) (a a' : A) (x y : W × G i),
      L i ((a, x.1), x.2) ((a', y.1), y.2) = τ a a' * (ψ i).val x y := by
  classical
  have hdiag : ∀ a : A, ∃ c : ℂ, ∀ i, ancillaBlock a a (L i) = c • (ψ i).val := by
    intro a
    refine hpure (fun i => ancillaBlock a a (L i)) N (fun i => posSemidef_ancillaBlock a (hpsd i))
      (hL.blockMap _ _ _) fun i => ?_
    have hs : ∑ x, ancillaBlock x x (L i) = ancillaBlock a a (L i) +
        ∑ x ∈ Finset.univ.erase a, ancillaBlock x x (L i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    have he : (N : ℂ) • (ψ i).val - ancillaBlock a a (L i) =
        ((N : ℂ) • (ψ i).val - ∑ x, ancillaBlock x x (L i)) +
          ∑ x ∈ Finset.univ.erase a, ancillaBlock x x (L i) := by
      rw [hs]; abel
    rw [he]
    exact (hdom i).add (Matrix.posSemidef_sum _ fun x _ => posSemidef_ancillaBlock x (hpsd i))
  have hpol : ∀ (a b : A), a ≠ b → ∀ z : ℂ, star z * z = 1 →
      ∃ c : ℂ, ∀ i, polarBlock a b z (L i) = c • (ψ i).val := by
    intro a b hab z hz
    refine hpure (fun i => polarBlock a b z (L i)) (2 * N)
      (fun i => posSemidef_polarBlock a b z (hpsd i)) (hL.blockMap _ _ _) fun i => ?_
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hs : ∑ x, ancillaBlock x x (L i) = ancillaBlock a a (L i) + (ancillaBlock b b (L i) +
        ∑ x ∈ (Finset.univ.erase a).erase b, ancillaBlock x x (L i)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb]
    have hz' : star (-z) * (-z) = 1 := by simpa using hz
    have he : ((2 * N : ℝ) : ℂ) • (ψ i).val - polarBlock a b z (L i) =
        (2 : ℂ) • ((N : ℂ) • (ψ i).val - ∑ x, ancillaBlock x x (L i)) +
          (2 : ℂ) • ∑ x ∈ (Finset.univ.erase a).erase b, ancillaBlock x x (L i) +
          polarBlock a b (-z) (L i) := by
      rw [hs, polarBlock_eq, polarBlock_eq, hz, hz']
      ext x y
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, star_neg]
      ring
    rw [he]
    have h2 : (0 : ℂ) ≤ 2 := by norm_num
    exact (((hdom i).smul h2).add ((Matrix.posSemidef_sum _ fun x _ =>
      posSemidef_ancillaBlock x (hpsd i)).smul h2)).add (posSemidef_polarBlock a b (-z) (hpsd i))
  have hall : ∀ a b : A, ∃ c : ℂ, ∀ i, ancillaBlock a b (L i) = c • (ψ i).val := by
    intro a b
    by_cases hab : a = b
    · subst hab
      exact hdiag a
    obtain ⟨da, hda⟩ := hdiag a
    obtain ⟨db, hdb⟩ := hdiag b
    obtain ⟨m1, h1⟩ := hpol a b hab 1 (by simp)
    obtain ⟨m2, h2⟩ := hpol a b hab Complex.I (by simp)
    refine ⟨m1 / 2 - Complex.I * m2 / 2 - (1 - Complex.I) / 2 * (da + db), fun i => ?_⟩
    ext x y
    have e1 := congrFun (congrFun (h1 i) x) y
    have e2 := congrFun (congrFun (h2 i) x) y
    have ea := congrFun (congrFun (hda i) x) y
    have eb := congrFun (congrFun (hdb i) x) y
    rw [polarBlock_eq] at e1 e2
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_one, one_mul,
      Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg] at e1 e2 ea eb
    simp only [Matrix.smul_apply, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * e1 - (Complex.I / 2) * e2 -
      ((1 - Complex.I) / 2) * ea - ((1 - Complex.I) / 2) * eb +
      ((ancillaBlock a b (L i) x y - ancillaBlock b a (L i) x y) / 2) * Complex.I_sq
  choose τ hτ using hall
  refine ⟨Matrix.of τ, fun i a a' x y => ?_⟩
  have h := congrFun (congrFun (hτ a a' i) x) y
  simpa using h

end ExtendibilityPaper.SectionTen
