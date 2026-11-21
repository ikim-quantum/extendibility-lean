import ExtendibilityPaper.SectionNine.MergingReadoutOffsetWideFat

/-! The second-order deficit estimate on the sphere. Let `q` be a sphere
point off a cap, `k` its nearest cap point at distance `δ < ξ`, and `y` a
sphere point at distance at least `ξ` from the cap. Then

  `δ(ξ - 7‖y-q‖²/s) ≤ δ² + ⟪q-k,y-q⟫`,

for `ξ ≤ s/1024` and `16‖y-q‖² ≤ ξs`. In words: the distance to the cap,
restricted to the sphere, lies above its tangent at `q` minus a quadratic
term of size `1/s`, where the general bound for distance functions has
`1/ξ`. The proof splits `y-q` along the direction `n` from `k` to `q`, the
sphere normal at `k` and their orthogonal complement `u₀`, places a sphere
point near `k+u₀-λn` with `λ = 4‖u₀‖²/s`, and shows by the fat-cap
inequality that it lies in the cap. The normal at `k` is compared with the
normal at `q` by `normal_tilt`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped InnerProductSpace
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout

private theorem final_arith {ξ X e A Bq : ℝ} (hξ : 0 < ξ) (X0 : 0 ≤ X) (hX : X ≤ ξ/16)
    (e0 : 0 ≤ e) (he : e ≤ 6/5*X) (hB : Bq ≤ X*ξ/2) (hA : -ξ/4 ≤ A)
    (main : (ξ-e)^2 ≤ A^2+Bq) : ξ-11/5*X ≤ A := by
  by_contra lt
  rw [not_le] at lt
  have p1 : 0 < ξ-11/5*X-A := by linarith
  have p2 : 0 < ξ-11/5*X+A := by linarith
  have sqA : A^2 < (ξ-11/5*X)^2 := by nlinarith [mul_pos p1 p2]
  have sqe : (ξ-6/5*X)^2 ≤ (ξ-e)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [mul_nonneg X0 (by linarith : 0 ≤ ξ/16-X),mul_nonneg X0 X0,mul_nonneg X0 hξ.le]

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

theorem range_subset_cap_union (j : Bool) :
    range F.boundaryMap ⊆ capImage F i j ∪ capComplement F i j := by
  rintro _ ⟨x,rfl⟩
  by_cases h : (1:ℝ)/2 ≤ ⟪capAxis i j,x.val⟫_ℝ
  · exact Or.inl ⟨x,by rw [cap_by_axis]; exact h,rfl⟩
  · exact Or.inr ⟨x,(not_le.mp h).le,rfl⟩

variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))

/-- **Normals at nearby sphere points.** -/
theorem normal_tilt (p p' : Boundary d) {δ : ℝ} (hδ : 0 < δ)
    (close : dist (F.boundaryMap p) (F.boundaryMap p') ≤ δ) (hδs : 40*δ ≤ s) (w : Ambient d) :
    |⟪w,(F.outwardNormal ν hs tube).map p'⟫_ℝ| ≤
      |⟪w,(F.outwardNormal ν hs tube).map p⟫_ℝ|+7*δ/s*‖w‖ := by
  have tubeN := F.outwardNormal_normalTube_injOn ν hs tube
  have ua : ‖(F.outwardNormal ν hs tube).map p‖=1 := (F.outwardNormal ν hs tube).norm_one p
  have ub : ‖(F.outwardNormal ν hs tube).map p'‖=1 := (F.outwardNormal ν hs tube).norm_one p'
  obtain ⟨a,ha⟩ : ∃ a : Ambient d, (F.outwardNormal ν hs tube).map p=a := ⟨_,rfl⟩
  obtain ⟨b,hb⟩ : ∃ b : Ambient d, (F.outwardNormal ν hs tube).map p'=b := ⟨_,rfl⟩
  rw [ha] at ua
  rw [hb] at ub
  rw [ha,hb]
  obtain ⟨κ,hκ⟩ : ∃ κ : ℝ, ⟪b,a⟫_ℝ=κ := ⟨_,rfl⟩
  have κ1 : |κ| ≤ 1 := by
    have := abs_real_inner_le_norm b a
    rwa [ua,ub,mul_one,hκ] at this
  obtain ⟨τ,hτ⟩ : ∃ τ : Ambient d, b=τ+κ • a := ⟨b-κ • a,by abel⟩
  have aa : ⟪a,a⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,ua]; norm_num
  have τa : ⟪τ,a⟫_ℝ=0 := by
    have := hκ
    rw [hτ,inner_add_left,real_inner_smul_left,aa] at this
    linarith
  have τb : ⟪τ,b⟫_ℝ=‖τ‖^2 := by
    rw [hτ,inner_add_right,real_inner_smul_right,τa,mul_zero,add_zero,real_inner_self_eq_norm_sq]
  have τle : ‖τ‖ ≤ 7*δ/s := by
    by_cases zero : τ=0
    · rw [zero,norm_zero]
      positivity
    have Tpos : 0 < ‖τ‖ := norm_pos_iff.mpr zero
    obtain ⟨e,ee,he⟩ : ∃ e : Ambient d, ‖e‖=1 ∧ ‖τ‖ • e=τ := by
      refine ⟨‖τ‖⁻¹ • τ,?_,?_⟩
      · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ Tpos.ne']
      · rw [smul_smul,mul_inv_cancel₀ Tpos.ne',one_smul]
    have ea : ⟪e,a⟫_ℝ=0 := by
      have := τa
      rw [←he,real_inner_smul_left] at this
      rcases mul_eq_zero.mp this with h|h
      · exact absurd h Tpos.ne'
      · exact h
    have eb : ⟪e,b⟫_ℝ=‖τ‖ := by
      have := τb
      rw [←he,real_inner_smul_left,norm_smul,norm_norm,ee,mul_one] at this
      have cancel : ‖τ‖*⟪e,b⟫_ℝ=‖τ‖*‖τ‖ := by rw [this]; ring
      exact mul_left_cancel₀ Tpos.ne' cancel
    have hS : IsCompact (range F.boundaryMap) :=
      isCompact_range F.boundaryMap.contMDiff.continuous
    obtain ⟨x,hx,ex⟩ := hS.exists_infDist_eq_dist ⟨_,p,rfl⟩ (F.boundaryMap p+δ • e)
    have tangent := infDist_range_add_le F ν hs tube p (δ • e) (r:=s/2) (by positivity)
      (by linarith)
    have normδe : ‖δ • e‖=δ := by rw [norm_smul,ee,mul_one,Real.norm_of_nonneg hδ.le]
    rw [ex,ha,real_inner_smul_left,ea,mul_zero,abs_zero,zero_add,normδe] at tangent
    have dx : dist (F.boundaryMap p+δ • e) x ≤ δ^2/s := by
      have : δ^2/(2*(s/2))=δ^2/s := by ring
      linarith
    have chx := chord_normal_le F (F.outwardNormal ν hs tube) tubeN p' hx (t:=s/2)
      (by positivity) (by linarith)
    have chq := chord_normal_le F (F.outwardNormal ν hs tube) tubeN p' ⟨p,rfl⟩ (t:=s/2)
      (by positivity) (by linarith)
    rw [hb] at chx chq
    have small : δ^2/s ≤ δ/40 := by
      rw [div_le_iff₀ hs]
      nlinarith
    have dk : ‖F.boundaryMap p'-F.boundaryMap p‖ ≤ δ := by
      rw [←dist_eq_norm,dist_comm]
      exact close
    have kx : ‖F.boundaryMap p'-x‖ ≤ 81/40*δ := by
      have t1 := dist_triangle (F.boundaryMap p') (F.boundaryMap p) x
      have t2 := dist_triangle (F.boundaryMap p) (F.boundaryMap p+δ • e) x
      rw [dist_self_add_right,normδe] at t2
      rw [←dist_eq_norm]
      rw [dist_comm] at close
      linarith
    have kx2 : ‖F.boundaryMap p'-x‖^2 ≤ 5*δ^2 := by
      nlinarith [norm_nonneg (F.boundaryMap p'-x)]
    have dk2 : ‖F.boundaryMap p'-F.boundaryMap p‖^2 ≤ δ^2 :=
      pow_le_pow_left₀ (norm_nonneg _) dk 2
    have I1 : |⟪F.boundaryMap p'-x,b⟫_ℝ| ≤ 5*δ^2/s := by
      rw [le_div_iff₀ hs]
      have : 2*(s/2)*|⟪F.boundaryMap p'-x,b⟫_ℝ| = |⟪F.boundaryMap p'-x,b⟫_ℝ| * s := by ring
      linarith
    have I2 : |⟪F.boundaryMap p'-F.boundaryMap p,b⟫_ℝ| ≤ δ^2/s := by
      rw [le_div_iff₀ hs]
      have : 2*(s/2)*|⟪F.boundaryMap p'-F.boundaryMap p,b⟫_ℝ| =
          |⟪F.boundaryMap p'-F.boundaryMap p,b⟫_ℝ| * s := by ring
      linarith
    have ident : ⟪F.boundaryMap p'-F.boundaryMap p,b⟫_ℝ-⟪F.boundaryMap p'-x,b⟫_ℝ=
        ⟪x-(F.boundaryMap p+δ • e),b⟫_ℝ+δ*‖τ‖ := by
      rw [←eb,←real_inner_smul_left,←inner_sub_left,←inner_add_left]
      congr 1
      abel
    have low : -(δ^2/s) ≤ ⟪x-(F.boundaryMap p+δ • e),b⟫_ℝ := by
      have := abs_real_inner_le_norm (x-(F.boundaryMap p+δ • e)) b
      rw [ub,mul_one,←dist_eq_norm,dist_comm] at this
      linarith [neg_abs_le ⟪x-(F.boundaryMap p+δ • e),b⟫_ℝ]
    have prod : δ*‖τ‖ ≤ δ*(7*δ/s) := by
      have : δ*(7*δ/s)=δ^2/s+5*δ^2/s+δ^2/s := by ring
      rw [this]
      linarith [le_abs_self ⟪F.boundaryMap p'-F.boundaryMap p,b⟫_ℝ,
        neg_abs_le ⟪F.boundaryMap p'-x,b⟫_ℝ]
    exact le_of_mul_le_mul_left prod hδ
  have split : ⟪w,b⟫_ℝ=κ*⟪w,a⟫_ℝ+⟪w,τ⟫_ℝ := by
    rw [hτ,inner_add_right,real_inner_smul_right]
    ring
  rw [split]
  have h1 : |κ*⟪w,a⟫_ℝ| ≤ |⟪w,a⟫_ℝ| := by
    rw [abs_mul]
    nlinarith [abs_nonneg ⟪w,a⟫_ℝ,abs_nonneg κ]
  have h2 : |⟪w,τ⟫_ℝ| ≤ ‖w‖*‖τ‖ := abs_real_inner_le_norm w τ
  have h3 : ‖w‖*‖τ‖ ≤ ‖w‖*(7*δ/s) := mul_le_mul_of_nonneg_left τle (norm_nonneg _)
  linarith [abs_add_le (κ*⟪w,a⟫_ℝ) ⟪w,τ⟫_ℝ]

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lam_bounds {s U lam : ℝ} (hs : 0 < s) (U0 : 0 ≤ U) (hlam : lam*s=4*U^2)
    (Us : U ≤ s/128) : 0 ≤ lam ∧ lam ≤ U/32 ∧ lam ≤ s/4096 := by
  refine ⟨?_,?_,?_⟩
  · by_contra neg
    rw [not_le] at neg
    nlinarith [sq_nonneg U]
  · by_contra big
    rw [not_le] at big
    nlinarith [mul_nonneg U0 (by linarith : 0 ≤ s/128-U),mul_pos (sub_pos.mpr big) hs]
  · by_contra big
    rw [not_le] at big
    nlinarith [mul_nonneg U0 (by linarith : 0 ≤ s/128-U),
      mul_nonneg hs.le (by linarith : 0 ≤ s/128-U),mul_pos (sub_pos.mpr big) hs]

private theorem tangent_arith {s U lam g e : ℝ} (hs : 0 < s) (hlam : lam*s=4*U^2)
    (lam0 : 0 ≤ lam) (lams : lam ≤ s/4096) (hg : g ≤ 1/1024)
    (he : e ≤ lam*g+(U^2+lam^2)/s) : e ≤ 3/10*lam := by
  have t1 : lam*g ≤ lam*(1/1024) := mul_le_mul_of_nonneg_left hg lam0
  have t2 : (U^2+lam^2)/s ≤ lam/4+lam/4096 := by
    rw [div_le_iff₀ hs]
    nlinarith [mul_nonneg lam0 (by linarith : 0 ≤ s/4096-lam)]
  linarith

private theorem cap_arith {δ s U lam Ck I : ℝ} (δpos : 0 < δ) (hs : 0 < s) (hlam : lam*s=4*U^2)
    (Ck0 : 0 ≤ Ck) (nc : I ≤ -(7/10*lam)) (ck : Ck ≤ 21/20*U)
    (f : -(δ*I) ≤ δ*Ck^2/(2*s)) : lam ≤ 0 := by
  have ck2 : Ck^2/(2*s) ≤ 9/64*lam := by
    rw [div_le_iff₀ (by positivity)]
    have : Ck^2 ≤ (21/20*U)^2 := pow_le_pow_left₀ Ck0 ck 2
    nlinarith
  have h1 := mul_le_mul_of_nonneg_left nc δpos.le
  have h2 := mul_le_mul_of_nonneg_left ck2 δpos.le
  have h3 : δ*Ck^2/(2*s)=δ*(Ck^2/(2*s)) := by ring
  by_contra pos
  rw [not_le] at pos
  nlinarith [mul_pos δpos pos]

private theorem B_arith {Wd X ξ δ s γ wn wν β : ℝ} (hs : 0 < s) (δpos : 0 < δ) (δξ : δ < ξ)
    (hξs : 1024*ξ ≤ s) (Wd0 : 0 ≤ Wd) (hXs : X*s=Wd^2) (hW : 16*Wd^2 ≤ ξ*s)
    (hν : |wν| ≤ X+7*(δ/s)*Wd) (hγ : |γ| ≤ δ/s) (hn : |wn| ≤ Wd) (γsq : γ^2 ≤ 1/1024)
    (hβ : β*(1-γ^2)=wν-γ*wn) : β^2*(1-γ^2) ≤ X*ξ/2 := by
  have hξ : 0 < ξ := δpos.trans δξ
  have Bb : |wν-γ*wn| ≤ X+8*(δ/s)*Wd := by
    have prod : |γ*wn| ≤ δ/s*Wd := by
      rw [abs_mul]
      exact mul_le_mul hγ hn (abs_nonneg _) (by positivity)
    linarith [abs_sub wν (γ*wn)]
  have Bs : |wν-γ*wn| * s ≤ Wd*(Wd+8*ξ) := by
    have e8 : 8*(δ/s)*Wd*s=8*δ*Wd := by field_simp
    calc |wν-γ*wn| * s ≤ (X+8*(δ/s)*Wd)*s := mul_le_mul_of_nonneg_right Bb hs.le
      _ = Wd^2+8*δ*Wd := by rw [add_mul,hXs,e8]
      _ ≤ Wd*(Wd+8*ξ) := by nlinarith [mul_nonneg Wd0 (by linarith : 0 ≤ ξ-δ)]
  have sq8 : (Wd+8*ξ)^2 ≤ ξ*s/4 := by
    nlinarith [sq_nonneg (Wd-8*ξ),mul_nonneg hξ.le (by linarith : 0 ≤ s-1024*ξ)]
  have Bsq : (β*(1-γ^2))^2 ≤ X*ξ/4 := by
    rw [hβ]
    have h1 : (|wν-γ*wn| * s)^2 ≤ (Wd*(Wd+8*ξ))^2 :=
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hs.le) Bs 2
    have h2 : (Wd*(Wd+8*ξ))^2 ≤ Wd^2*(ξ*s/4) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left sq8 (sq_nonneg Wd)
    have h3 : (|wν-γ*wn| * s)^2=(wν-γ*wn)^2*s^2 := by rw [mul_pow,sq_abs]
    have h5 : Wd^2*(ξ*s/4)=X*ξ/4*s^2 := by
      rw [←hXs]
      ring
    have h4 : (wν-γ*wn)^2*s^2 ≤ X*ξ/4*s^2 := by linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  have nonneg : 0 ≤ β^2*(1-γ^2) := mul_nonneg (sq_nonneg β) (by linarith)
  have t := mul_le_mul_of_nonneg_left (by linarith : 1/2 ≤ 1-γ^2) nonneg
  have e : (β*(1-γ^2))^2=β^2*(1-γ^2)*(1-γ^2) := by ring
  linarith

private theorem low_arith {δ ξ s Wd wn lam Nn : ℝ} (hs : 0 < s) (δpos : 0 < δ) (δξ : δ < ξ)
    (hξs : 1024*ξ ≤ s) (Wd0 : 0 ≤ Wd) (hW : 16*Wd^2 ≤ ξ*s) (lam0 : 0 ≤ lam) (Nn0 : 0 ≤ Nn)
    (nb : Nn ≤ δ+Wd) (f2 : -(δ*(δ*1+wn))*(2*s) ≤ δ*Nn^2) : -ξ/4 ≤ δ+lam+wn := by
  have hξ : 0 < ξ := δpos.trans δξ
  have nb2 : Nn^2 ≤ (ξ+Wd)^2 := pow_le_pow_left₀ Nn0 (by linarith) 2
  have g : -(δ+wn)*(2*s) ≤ (ξ+Wd)^2 := by
    have : δ*(-(δ+wn)*(2*s)) ≤ δ*(ξ+Wd)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left nb2 δpos.le]
    exact le_of_mul_le_mul_left this δpos
  have g2 : -(δ+wn)*(2*s) ≤ ξ*s/4 := by
    nlinarith [sq_nonneg (ξ-Wd),mul_nonneg hξ.le (by linarith : 0 ≤ s-1024*ξ)]
  by_contra low
  rw [not_le] at low
  have := mul_lt_mul_of_pos_right (by linarith : ξ/4 < -(δ+wn)) (by positivity : (0:ℝ) < 2*s)
  nlinarith [mul_pos hs hξ]

/-- Splitting along two unit directions and their orthogonal complement. -/
theorem frame_split {n νk : E} (w : E) (un : ‖n‖=1) (uν : ‖νk‖=1)
    (γsq : (⟪n,νk⟫_ℝ)^2 ≤ 1/1024) :
    ∃ (α β : ℝ) (u₀ : E), w=u₀+(α • n+β • νk) ∧ ⟪u₀,n⟫_ℝ=0 ∧ ⟪u₀,νk⟫_ℝ=0 ∧
      β*(1-(⟪n,νk⟫_ℝ)^2)=⟪w,νk⟫_ℝ-⟪n,νk⟫_ℝ * ⟪w,n⟫_ℝ ∧ α+⟪n,νk⟫_ℝ * β=⟪w,n⟫_ℝ ∧
      ‖u₀‖^2 ≤ ‖w‖^2 := by
  obtain ⟨γ,hγd⟩ : ∃ γ : ℝ, ⟪n,νk⟫_ℝ=γ := ⟨_,rfl⟩
  obtain ⟨wn,hwn⟩ : ∃ wn : ℝ, ⟪w,n⟫_ℝ=wn := ⟨_,rfl⟩
  obtain ⟨wν,hwν⟩ : ∃ wν : ℝ, ⟪w,νk⟫_ℝ=wν := ⟨_,rfl⟩
  rw [hγd] at γsq ⊢
  rw [hwn,hwν]
  have nn : ⟪n,n⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,un]; norm_num
  have νν : ⟪νk,νk⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,uν]; norm_num
  have νn : ⟪νk,n⟫_ℝ=γ := by rw [real_inner_comm]; exact hγd
  obtain ⟨β,hβ⟩ : ∃ β : ℝ, β*(1-γ^2)=wν-γ*wn :=
    ⟨(wν-γ*wn)/(1-γ^2),div_mul_cancel₀ _ (by linarith : (1:ℝ)-γ^2 ≠ 0)⟩
  obtain ⟨α,hα⟩ : ∃ α : ℝ, α=wn-γ*β := ⟨_,rfl⟩
  obtain ⟨u₀,hu₀⟩ : ∃ u₀ : E, w=u₀+(α • n+β • νk) := ⟨w-(α • n+β • νk),by abel⟩
  have orth1 : ⟪u₀,n⟫_ℝ=0 := by
    have := hwn
    rw [hu₀,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,nn,νn]
      at this
    linarith
  have orth2 : ⟪u₀,νk⟫_ℝ=0 := by
    have := hwν
    rw [hu₀,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,hγd,νν]
      at this
    linear_combination this-hβ-γ*hα
  refine ⟨α,β,u₀,hu₀,orth1,orth2,hβ,by rw [hα]; ring,?_⟩
  have e : ‖w‖^2=‖u₀‖^2+‖α • n+β • νk‖^2 := by
    rw [hu₀,norm_add_sq_real,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      orth1,orth2]
    ring
  linarith [sq_nonneg ‖α • n+β • νk‖]

/-- A cap point near `k+u₀`, pushed back by `4‖u₀‖²/s`. -/
theorem exists_cap_point {S Cap Pc : Set E} {k n νk u₀ : E} {δ s : ℝ} (hs : 0 < s)
    (δpos : 0 < δ) (un : ‖n‖=1) (hγ : |⟪n,νk⟫_ℝ| ≤ 1/1024) (orth1 : ⟪u₀,n⟫_ℝ=0)
    (orth2 : ⟪u₀,νk⟫_ℝ=0) (Us : ‖u₀‖ ≤ s/128)
    (tangentAll : ∀ v : E, ∃ c∈S, dist (k+v) c ≤ |⟪v,νk⟫_ℝ|+‖v‖^2/s) (cover : S ⊆ Cap ∪ Pc)
    (hk : k∈Cap) (fat : ∀ g∈Pc, -(δ*⟪n,g-k⟫_ℝ) ≤ δ*‖g-k‖^2/(2*s)) :
    ∃ (lam : ℝ) (c : E), 0 ≤ lam ∧ lam*s=4*‖u₀‖^2 ∧ c∈Cap ∧
      dist (k+(u₀-lam • n)) c ≤ 3/10*lam := by
  obtain ⟨γ,hγd⟩ : ∃ γ : ℝ, ⟪n,νk⟫_ℝ=γ := ⟨_,rfl⟩
  rw [hγd] at hγ
  have nn : ⟪n,n⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,un]; norm_num
  obtain ⟨U,hU⟩ : ∃ U : ℝ, ‖u₀‖=U := ⟨_,rfl⟩
  have U0 : 0 ≤ U := hU ▸ norm_nonneg u₀
  rw [hU] at Us ⊢
  obtain ⟨lam,hlam⟩ : ∃ lam : ℝ, lam*s=4*U^2 := ⟨4*U^2/s,div_mul_cancel₀ _ hs.ne'⟩
  obtain ⟨lam0,lamU,lams⟩ := lam_bounds hs U0 hlam Us
  obtain ⟨v,hv⟩ : ∃ v : E, v=u₀-lam • n := ⟨_,rfl⟩
  have vn : ⟪v,n⟫_ℝ=-lam := by
    rw [hv,inner_sub_left,orth1,real_inner_smul_left,nn]
    ring
  have vν : ⟪v,νk⟫_ℝ=-(lam*γ) := by
    rw [hv,inner_sub_left,orth2,real_inner_smul_left,hγd]
    ring
  have normv : ‖v‖^2=U^2+lam^2 := by
    rw [←hU,hv,norm_sub_sq_real,real_inner_smul_right,orth1,norm_smul,un,mul_one,
      Real.norm_eq_abs,sq_abs]
    ring
  obtain ⟨Vn,hVn⟩ : ∃ Vn : ℝ, ‖v‖=Vn := ⟨_,rfl⟩
  have Vn0 : 0 ≤ Vn := hVn ▸ norm_nonneg v
  rw [hVn] at normv
  have vle : Vn ≤ U+lam := by
    apply (sq_le_sq₀ Vn0 (add_nonneg U0 lam0)).mp
    rw [normv]
    nlinarith [mul_nonneg U0 lam0]
  obtain ⟨c,hc,tangent⟩ := tangentAll v
  rw [vν,abs_neg,abs_mul,abs_of_nonneg lam0,hVn,normv] at tangent
  have e_le := tangent_arith hs hlam lam0 lams hγ tangent
  refine ⟨lam,c,lam0,hlam,?_,by rw [←hv]; exact e_le⟩
  rcases cover hc with h|h
  · exact h
  have f := fat c h
  have split : c-k=v+(c-(k+v)) := by abel
  have d2 : ‖c-(k+v)‖=dist (k+v) c := by rw [dist_comm,dist_eq_norm]
  have nc : ⟪n,c-k⟫_ℝ ≤ -(7/10*lam) := by
    rw [split,inner_add_right,real_inner_comm v n,vn]
    have := real_inner_le_norm n (c-(k+v))
    rw [un,one_mul,d2] at this
    linarith
  have ck : ‖c-k‖ ≤ 21/20*U := by
    rw [split]
    have := norm_add_le v (c-(k+v))
    rw [hVn,d2] at this
    linarith
  have lamz := cap_arith δpos hs hlam (norm_nonneg (c-k)) nc ck f
  have lamE : lam=0 := le_antisymm lamz lam0
  have u0 : ‖u₀‖=0 := by
    rw [lamE,zero_mul] at hlam
    have : U^2=0 := by linarith
    rw [hU]
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have vz : v=0 := by
    rw [hv,lamE,zero_smul,sub_zero]
    exact norm_eq_zero.mp u0
  have dz : dist (k+v) c ≤ 0 := by
    rw [lamE] at e_le
    linarith
  have ce : c=k := by
    have := dist_le_zero.mp dz
    rw [vz,add_zero] at this
    exact this.symm
  rw [ce]
  exact hk

/-- **The deficit estimate in a frame.** -/
theorem deficit_frame {S Cap Pc : Set E} {q k y n νk : E} {δ ξ s : ℝ} (hs : 0 < s)
    (δpos : 0 < δ) (δξ : δ < ξ) (hξs : 1024*ξ ≤ s) (un : ‖n‖=1) (δn : δ • n=q-k)
    (uν : ‖νk‖=1) (hγ : |⟪n,νk⟫_ℝ| ≤ δ/s)
    (tangentAll : ∀ v : E, ∃ c∈S, dist (k+v) c ≤ |⟪v,νk⟫_ℝ|+‖v‖^2/s) (cover : S ⊆ Cap ∪ Pc)
    (hk : k∈Cap) (fat : ∀ g∈Pc, -(δ*⟪n,g-k⟫_ℝ) ≤ δ*‖g-k‖^2/(2*s)) (hy : y∈S)
    (far : ∀ c∈Cap, ξ ≤ dist y c)
    (tilt : |⟪y-q,νk⟫_ℝ| ≤ ‖y-q‖^2/s+7*(δ/s)*‖y-q‖) (hW : 16*‖y-q‖^2 ≤ ξ*s) :
    ξ-7*‖y-q‖^2/s ≤ δ+⟪y-q,n⟫_ℝ := by
  have hξ : 0 < ξ := δpos.trans δξ
  obtain ⟨w,hw⟩ : ∃ w : E, y-q=w := ⟨_,rfl⟩
  have hyw : y=q+w := by rw [←hw]; abel
  rw [hw] at tilt hW ⊢
  have γs : |⟪n,νk⟫_ℝ| ≤ 1/1024 := hγ.trans (by rw [div_le_iff₀ hs]; linarith)
  have γsq : (⟪n,νk⟫_ℝ)^2 ≤ 1/1024 := by
    have := abs_le.mp γs
    nlinarith
  obtain ⟨α,β,u₀,hu₀,orth1,orth2,hβ,hα,U2⟩ := frame_split w un uν γsq
  have wnle : |⟪w,n⟫_ℝ| ≤ ‖w‖ := by
    have := abs_real_inner_le_norm w n
    rwa [un,mul_one] at this
  obtain ⟨γ,hγd⟩ : ∃ γ : ℝ, ⟪n,νk⟫_ℝ=γ := ⟨_,rfl⟩
  obtain ⟨wn,hwn⟩ : ∃ wn : ℝ, ⟪w,n⟫_ℝ=wn := ⟨_,rfl⟩
  obtain ⟨wν,hwν⟩ : ∃ wν : ℝ, ⟪w,νk⟫_ℝ=wν := ⟨_,rfl⟩
  obtain ⟨Wd,hWd⟩ : ∃ Wd : ℝ, ‖w‖=Wd := ⟨_,rfl⟩
  have Wd0 : 0 ≤ Wd := hWd ▸ norm_nonneg w
  rw [hγd] at hγ γs γsq hβ hα
  rw [hwn] at hβ hα wnle ⊢
  rw [hwν] at hβ tilt
  rw [hWd] at tilt hW U2 wnle ⊢
  obtain ⟨X,hXs⟩ : ∃ X : ℝ, X*s=Wd^2 := ⟨Wd^2/s,div_mul_cancel₀ _ hs.ne'⟩
  have X0 : 0 ≤ X := by
    by_contra neg
    rw [not_le] at neg
    nlinarith [sq_nonneg Wd]
  have hX16 : X ≤ ξ/16 := by
    by_contra big
    rw [not_le] at big
    nlinarith
  have e7 : 7*Wd^2/s=7*X := by
    rw [←hXs]
    field_simp
  have eX : Wd^2/s=X := by
    rw [←hXs]
    field_simp
  rw [e7]
  rw [eX] at tilt
  have Us : ‖u₀‖ ≤ s/128 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have : Wd^2 ≤ (s/128)^2 := by nlinarith [mul_nonneg hs.le (by linarith : 0 ≤ s-1024*ξ)]
    linarith
  obtain ⟨lam,c,lam0,hlam,ecap,e_le⟩ := exists_cap_point hs δpos un (hγd ▸ γs) orth1 orth2 Us
    tangentAll cover hk fat
  have lam4X : lam ≤ 4*X := by
    have : lam*s ≤ 4*X*s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have yz : y-(k+(u₀-lam • n))=(δ+α+lam) • n+β • νk := by
    rw [hyw,hu₀,add_smul,add_smul,δn]
    abel
  have normyz : ‖y-(k+(u₀-lam • n))‖^2=(δ+lam+wn)^2+β^2*(1-γ^2) := by
    rw [yz,norm_add_sq_real]
    simp only [norm_smul,un,uν,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
      real_inner_smul_right,hγd]
    rw [←hα]
    ring
  have main : (ξ-3/10*lam)^2 ≤ (δ+lam+wn)^2+β^2*(1-γ^2) := by
    rw [←normyz]
    apply pow_le_pow_left₀ (by linarith)
    have tri := dist_triangle y (k+(u₀-lam • n)) c
    rw [dist_eq_norm y (k+(u₀-lam • n))] at tri
    linarith [far c ecap]
  have hBq := B_arith hs δpos δξ hξs Wd0 hXs hW tilt hγ wnle γsq hβ
  have lowA : -ξ/4 ≤ δ+lam+wn := by
    have yPc : y∈Pc := by
      rcases cover hy with h|h
      · have := far y h
        rw [dist_self] at this
        linarith
      · exact h
    have f := fat y yPc
    have yk : y-k=δ • n+w := by
      rw [hyw,δn]
      abel
    have nn : ⟪n,n⟫_ℝ=1 := by rw [real_inner_self_eq_norm_sq,un]; norm_num
    rw [yk,inner_add_right,real_inner_smul_right,nn,real_inner_comm w n,hwn] at f
    obtain ⟨Nn,hNn⟩ : ∃ Nn : ℝ, ‖δ • n+w‖=Nn := ⟨_,rfl⟩
    have Nn0 : 0 ≤ Nn := hNn ▸ norm_nonneg (δ • n+w)
    rw [hNn] at f
    have f2 := (le_div_iff₀ (by positivity : (0:ℝ) < 2*s)).mp f
    have nb : Nn ≤ δ+Wd := by
      have := norm_add_le (δ • n) w
      rwa [hNn,norm_smul,un,mul_one,Real.norm_of_nonneg δpos.le,hWd] at this
    exact low_arith hs δpos δξ hξs Wd0 hW lam0 Nn0 nb f2
  have key := final_arith hξ X0 hX16 (by linarith : 0 ≤ 3/10*lam)
    (by linarith : 3/10*lam ≤ 6/5*X) hBq lowA main
  linarith

end Abstract

include hs tube in
/-- **The deficit estimate on the sphere.** -/
theorem deficit_point (curv : F.toImmersedRegion.CurvatureBound ν s) (j : Bool)
    (rimReach : HasReach (F.boundaryMap '' rim i j) s) {ξ δ : ℝ} {pq pk : Boundary d}
    {y : Ambient d} (hq : F.boundaryMap pq∉capImage F i j) (hk : F.boundaryMap pk∈capImage F i j)
    (near : dist (F.boundaryMap pq) (F.boundaryMap pk)=infDist (F.boundaryMap pq) (capImage F i j))
    (hδ : dist (F.boundaryMap pq) (F.boundaryMap pk)=δ) (δξ : δ < ξ) (hξs : 1024*ξ ≤ s)
    (hy : y∈range F.boundaryMap) (far : ∀ c∈capImage F i j, ξ ≤ dist y c)
    (hW : 16*‖y-F.boundaryMap pq‖^2 ≤ ξ*s) :
    δ*(ξ-7*‖y-F.boundaryMap pq‖^2/s) ≤
      δ^2+⟪F.boundaryMap pq-F.boundaryMap pk,y-F.boundaryMap pq⟫_ℝ := by
  have ht : F.IsTameBoundary s := ⟨hs,ν,curv,tube⟩
  have δpos : 0 < δ := by
    rw [←hδ]
    exact dist_pos.mpr fun eq => hq (eq ▸ hk)
  obtain ⟨-,fat⟩ := cap_fat F i ht j rimReach ⟨pq,rfl⟩ hq hk near (by rw [hδ]; linarith)
  rw [hδ] at fat
  have tubeN := F.outwardNormal_normalTube_injOn ν hs tube
  have hS : IsCompact (range F.boundaryMap) := isCompact_range F.boundaryMap.contMDiff.continuous
  have uν : ‖(F.outwardNormal ν hs tube).map pk‖=1 := (F.outwardNormal ν hs tube).norm_one pk
  have chq := chord_normal_le F (F.outwardNormal ν hs tube) tubeN pk ⟨pq,rfl⟩ (t:=s/2)
    (by positivity) (by linarith)
  have chy := chord_normal_le F (F.outwardNormal ν hs tube) tubeN pq hy (t:=s/2)
    (by positivity) (by linarith)
  have tilt := normal_tilt F ν hs tube pq pk δpos hδ.le (by linarith) (y-F.boundaryMap pq)
  have tangentAll : ∀ v : Ambient d, ∃ c∈range F.boundaryMap,
      dist (F.boundaryMap pk+v) c ≤ |⟪v,(F.outwardNormal ν hs tube).map pk⟫_ℝ|+‖v‖^2/s := by
    intro v
    obtain ⟨c,hc,ec⟩ := hS.exists_infDist_eq_dist ⟨_,pk,rfl⟩ (F.boundaryMap pk+v)
    have := infDist_range_add_le F ν hs tube pk v (r:=s/2) (by positivity) (by linarith)
    have e : ‖v‖^2/(2*(s/2))=‖v‖^2/s := by ring
    exact ⟨c,hc,by rw [←ec]; linarith⟩
  obtain ⟨νk,hνk⟩ : ∃ νk : Ambient d, (F.outwardNormal ν hs tube).map pk=νk := ⟨_,rfl⟩
  obtain ⟨νq,hνq⟩ : ∃ νq : Ambient d, (F.outwardNormal ν hs tube).map pq=νq := ⟨_,rfl⟩
  obtain ⟨q,hqe⟩ : ∃ q : Ambient d, F.boundaryMap pq=q := ⟨_,rfl⟩
  obtain ⟨k,hke⟩ : ∃ k : Ambient d, F.boundaryMap pk=k := ⟨_,rfl⟩
  simp only [hνk,hνq,hqe,hke] at uν chq chy tilt tangentAll fat hδ hk hW ⊢
  obtain ⟨n,un,δn⟩ : ∃ n : Ambient d, ‖n‖=1 ∧ δ • n=q-k :=
    ⟨δ⁻¹ • (q-k),by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg δpos.le,←dist_eq_norm,hδ,
        inv_mul_cancel₀ δpos.ne'],by
      rw [smul_smul,mul_inv_cancel₀ δpos.ne',one_smul]⟩
  have kq : k-q=-(δ • n) := by rw [δn]; abel
  have hγ : |⟪n,νk⟫_ℝ| ≤ δ/s := by
    rw [kq,inner_neg_left,real_inner_smul_left,abs_neg,abs_mul,abs_of_pos δpos,norm_neg,
      norm_smul,un,mul_one,Real.norm_of_nonneg δpos.le] at chq
    rw [le_div_iff₀ hs]
    have e1 : 2*(s/2)*(δ*|⟪n,νk⟫_ℝ|) = δ*(|⟪n,νk⟫_ℝ| * s) := by ring
    have e2 : δ^2=δ*δ := by ring
    have : δ*(|⟪n,νk⟫_ℝ| * s) ≤ δ*δ := by linarith
    exact le_of_mul_le_mul_left this δpos
  have fat' : ∀ g∈capComplement F i j, -(δ*⟪n,g-k⟫_ℝ) ≤ δ*‖g-k‖^2/(2*s) := by
    intro g hg
    have := fat g hg
    rwa [kq,inner_neg_left,real_inner_smul_left] at this
  have tilt' : |⟪y-q,νk⟫_ℝ| ≤ ‖y-q‖^2/s+7*(δ/s)*‖y-q‖ := by
    have qy : q-y=-(y-q) := by abel
    rw [qy,inner_neg_left,abs_neg,norm_neg] at chy
    have wq : |⟪y-q,νq⟫_ℝ| ≤ ‖y-q‖^2/s := by
      rw [le_div_iff₀ hs]
      have e : 2*(s/2)*|⟪y-q,νq⟫_ℝ| = |⟪y-q,νq⟫_ℝ| * s := by ring
      linarith
    have e : 7*δ/s*‖y-q‖=7*(δ/s)*‖y-q‖ := by ring
    linarith
  have key := deficit_frame hs δpos δξ hξs un δn uν hγ tangentAll (range_subset_cap_union F i j)
    hk fat' hy far tilt' hW
  rw [←δn,real_inner_smul_left,real_inner_comm (y-q) n]
  nlinarith [mul_le_mul_of_nonneg_left key δpos.le]

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.normal_tilt
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.deficit_point
