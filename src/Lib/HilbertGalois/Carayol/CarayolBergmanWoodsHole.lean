module

public import Lib.HilbertGalois.Carayol.CarayolWoodsHoleTrace
import Lib.HilbertGalois.Carayol.CarayolEigenJumpNull
import Lib.HilbertGalois.Carayol.CarayolGeomLocalTerm
import Lib.HilbertGalois.Carayol.CarayolIwahoriNilpotent
import Lib.HilbertGalois.Carayol.CarayolRightCoincidence

/-!
# Woods Hole vs. trace nilpotency: non-vanishing of Hodge–Tate jumps

1. `carayol_woodsHole_exists_null_words`: if `h` is NOT a Hodge–Tate jump of `(eig.r, A)`, there is ONE
   nullifying Hecke word combination `(S_words, c_w)` with `∑ c_w L * θ(L) = 1` such that EVERY
   elliptic orbit datum `E_dat` realized (`CarayolWoodsHoleRealization`) for `(S_words, c_w)` has vanishing
   geometric local-term sum (the orbit datum is allowed to depend on `(S_words, c_w)`).
2. `CarayolEllipticOrbitDatum.ellipticSumTop` / `ellipticSumZero` and
   `carayol_woodsHole_exists_null_words_top` / `_zero`: the Morita-separated Cauchy sums.
3. `carayol_jump_top_ne_zero_of_trace_match` / `carayol_jump_zero_ne_zero_of_trace_match`: if the
   Cauchy elliptic sums of the realized orbit data compute (up to a nonzero constant) the traces of
   `m`-th powers of endomorphisms `Aop S_words c_w b` of finite-dimensional spaces `X b`, with
   `Aop S_words c_w 0` NOT nilpotent, then the jump is nonzero.
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial Finset CategoryTheory AlgebraicGeometry ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section BergmanWoodsHole

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Index set of Cauchy summands `b` (`2 * b τ ≤ w.k τ - 2` at every `τ ≠ τ₀`). -/
abbrev carayolCauchyIdx (w : QuatWeight F) (τ₀ : InfinitePlace F) :
    Finset ({τ : InfinitePlace F // τ ≠ τ₀} → ℕ) :=
  Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1))

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
lemma zero_mem_carayolCauchyIdx (w : QuatWeight F) (τ₀ : InfinitePlace F) :
    (0 : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) ∈ carayolCauchyIdx w τ₀ :=
  Fintype.mem_piFinset.mpr fun _ ↦ mem_range.mpr (Nat.zero_lt_succ _)

/-- Top-weight (`h = w.k τ₀ - 1`) Cauchy elliptic sum of an orbit datum at Cauchy index `b`. -/
def CarayolEllipticOrbitDatum.ellipticSumTop {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatum F d w)
    (b : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} → ℕ) : ℂ :=
  ∑ j ∈ E_dat.J₀, E_dat.c_pt j *
    (E_dat.μ₁ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₁ j E_dat.τ₀ - E_dat.μ₂ j E_dat.τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
      (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j))

/-- Bottom-weight (`h = 0`) Cauchy elliptic sum of an orbit datum at Cauchy index `b`. -/
def CarayolEllipticOrbitDatum.ellipticSumZero {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (E_dat : CarayolEllipticOrbitDatum F d w)
    (b : {τ : InfinitePlace F // τ ≠ E_dat.τ₀} → ℕ) : ℂ :=
  ∑ j ∈ E_dat.J₀, E_dat.c_pt j *
    (E_dat.μ₂ j E_dat.τ₀ ^ (w.k E_dat.τ₀ - 1) / (E_dat.μ₂ j E_dat.τ₀ - E_dat.μ₁ j E_dat.τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b))
      (E_dat.D_q.indefWeightRep E_dat.τ₀ (carayolCauchyWeight w E_dat.τ₀ b) (E_dat.γ_pt j))

private lemma geom_null_of_isNullFamily {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} [Algebra (cmCompositum F d) ℂ]
    (E_dat : CarayolEllipticOrbitDatum F d w) {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
    {Y : Over (Spec (CommRingCat.of R))} {h : ℕ}
    (pkg : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d), CarayolFiberCoincidencePkg E_dat R Y α)
    (h_null : ∀ α, New.Variety.IsNullFamily (pkg α).u (pkg α).β (kugaSatoExp w * carayolAbelianDim F + 1) h) :
    ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      ∑ j ∈ E_dat.J₀,
        (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
          (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
          carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * α)).coeff h = 0 := by
  intro α
  let P_pt (j : E_dat.J) : Polynomial ℂ :=
    carayolRightCoincidencePoly d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
      (ellipticMultiplier (E_dat.gℝ_pt j) (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)))
      (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
      ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
      (E_dat.hq₀_pt j) α
  let S := {y : Σ _ : (pkg α).β.support, New.Variety.PointsIn (pkg α).W' (CommAlgCat.of ℂ ℂ) |
    y.snd.down ≫ (pkg α).c_leg = y.snd.down ≫ (pkg α).u y.fst}
  have h_tan : ∀ y ∈ S,
      New.Variety.IsTangentPoly (kugaSatoExp w * carayolAbelianDim F + 1)
        ((New.Variety.algPoints ℂ (CommRingCat.of R)).map (pkg α).c_leg)
        ((New.Variety.algPoints ℂ (CommRingCat.of R)).map ((pkg α).u y.fst))
        y.snd (P_pt ((pkg α).cls y)) ∧ (P_pt ((pkg α).cls y)).eval 1 ≠ 0 := by
    intro y hy
    obtain ⟨φ, hφ0, hhol, himm, hK⟩ := (pkg α).h_chart y hy
    have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt ((pkg α).cls y))
      (E_dat.hg_pt ((pkg α).cls y)) (E_dat.hell_pt ((pkg α).cls y)) (E_dat.hq₀_pt ((pkg α).cls y))
      (E_dat.g₀_pt ((pkg α).cls y)) α (E_dat.hγ_stab ((pkg α).cls y))
      (E_dat.μ₁ ((pkg α).cls y)) (E_dat.μ₂ ((pkg α).cls y)) (E_dat.hμ₁₀ ((pkg α).cls y))
      (E_dat.hμ₂₀ ((pkg α).cls y)) (E_dat.hμ_ram ((pkg α).cls y)) h
    exact ⟨carayol_right_coincidence_isTangentPoly d E_dat.e₀ _ _ _ _ _ _ _ α (pkg α).c_leg ((pkg α).u y.fst)
      y.snd.down φ hφ0 hhol himm hK, hcan.1⟩
  obtain ⟨hS_fin, hS_sum⟩ := h_null α (pkg α).c_leg (fun y ↦ P_pt ((pkg α).cls y)) h_tan
  let idx (j : E_dat.J) : ℕ :=
    ∏ i : Fin (kugaSatoExp w),
      (carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
        (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.relIndex
        ((carayolPeriodLattice E_dat.𝒪 d E_dat.e₀ (fun _ ↦ -1)
          (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (E_dat.g₀_pt j)).toAddSubgroup.comap
          ((1 : Module.End ℂ (carayolTangentSpace F)) -
            (carayolCMActionLin E_dat.τ₀ d (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j)) (2 * α i)).comp
              (carayolRightMulLin d E_dat.e₀ (UpperHalfPlane.fixedPt (E_dat.gℝ_pt j) (E_dat.hell_pt j))
                (quatMap (algebraMap F (cmCompositum F d)) (E_dat.γ_pt j).val) (E_dat.gℝ_pt j) (E_dat.hg_pt j)
                ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (E_dat.hg_pt j) (E_dat.hell_pt j)).mpr rfl)
                (E_dat.hq₀_pt j))).toAddMonoidHom)
  let f_base (j : E_dat.J) : ℂ :=
    (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
      (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
      ((P_pt j).coeff h / (P_pt j).eval 1)
  have hfib := carayol_finsum_image_eq_zero_of_fibers hS_fin (pkg α).cls
    (fun y ↦ (pkg α).β y.fst * (P_pt ((pkg α).cls y)).coeff h / (P_pt ((pkg α).cls y)).eval 1)
    f_base idx (pkg α).D_deg (pkg α).hD
    (fun y hy ↦ by dsimp only [f_base]; rw [mul_div_assoc, (pkg α).h_pt y hy])
    (fun j hj ↦ (pkg α).h_card j (by rwa [(pkg α).h_img] at hj)) hS_sum
  rw [(pkg α).h_img, finsum_mem_coe_finset] at hfib
  rw [← hfib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcan := carayol_right_coincidence_cancel E_dat.hindef E_dat.𝒪 d E_dat.e₀ (E_dat.γ_pt j)
    (E_dat.hg_pt j) (E_dat.hell_pt j) (E_dat.hq₀_pt j) (E_dat.g₀_pt j) α (E_dat.hγ_stab j)
    (E_dat.μ₁ j) (E_dat.μ₂ j) (E_dat.hμ₁₀ j) (E_dat.hμ₂₀ j) (E_dat.hμ_ram j) h
  dsimp only [f_base, idx]
  rw [coeff_C_mul, Nat.cast_prod, mul_left_comm, hcan.2.2.2]

variable {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
  [IsNoetherianRing R] [Algebra (cmCompositum F d) ℂ]
  {G : CarayolGoodReductionDatum F (cmCompositum F d) R} {w : QuatWeight F} {σ : Type}
  {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]

/-- **Woods Hole with a single nullifying word combination**: if `h_idx` is NOT a Hodge–Tate jump,
ONE `(S_words, c_w)` with `∑ c_w L * θ(L) = 1` nullifies the geometric local-term sum of EVERY
orbit datum realized for it. -/
theorem carayol_woodsHole_exists_null_words (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_idx : ℕ) (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (h_idx : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatum F d w,
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) →
        ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          ∑ j ∈ E_dat.J₀,
            (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
              (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
              carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j) (2 * α)).coeff h_idx = 0 := by
  obtain ⟨S_words, c_w, hc_one, h_ks⟩ := carayol_kugaSato_isNullFamily_of_jump_eq_zero G (kugaSatoExp w)
    eig.T eig.hT_gal eig.hTT eig.hR eig.h_eig eig.ha eig.h_emb h_jump
  refine ⟨S_words, c_w, hc_one, fun E_dat h_realize ↦ ?_⟩
  let rel := fun α ↦ Classical.choice (h_realize α)
  have hnull : ∀ α, New.Variety.IsNullFamily (rel α).base.u (rel α).base.β
      (kugaSatoExp w * carayolAbelianDim F + 1) h_idx := fun α ↦ by
    let _ := (rel α).hprop; let _ := (rel α).hred
    exact h_ks (rel α).hproj (rel α).hG (rel α).base.u (rel α).base.β (rel α).u_b (rel α).β_b
      (rel α).β_L (rel α).hβ (rel α).hpull
  exact geom_null_of_isNullFamily E_dat (fun α ↦ (rel α).base) hnull

private def sumOn (J : Type) (J₀ : Finset J) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∑ j ∈ J₀, g j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- Top-weight (`h = w.k τ₀ - 1`) Cauchy form of `carayol_woodsHole_exists_null_words`. -/
theorem carayol_woodsHole_exists_null_words_top (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp ((w.k τ₀ - 1 : ℕ) : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatum F d w, E_dat.τ₀ = τ₀ →
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) →
        ∑ b ∈ carayolCauchyIdx w E_dat.τ₀,
          ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b * E_dat.ellipticSumTop b = 0 := by
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words eig (w.k τ₀ - 1) h_jump
  refine ⟨S_words, c_w, hc_one, fun E_dat hτ h_realize ↦ ?_⟩
  subst hτ
  exact carayol_geom_morita_separation_trace_of_null hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.hγ_tr E_dat.hγ_det (sumOn E_dat.J E_dat.J₀) (hnull E_dat h_realize)

/-- Bottom-weight (`h = 0`) Cauchy form of `carayol_woodsHole_exists_null_words`. -/
theorem carayol_woodsHole_exists_null_words_zero (hw : ∀ τ, 2 ≤ w.k τ)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (0 : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatum F d w,
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) →
        ∑ b ∈ carayolCauchyIdx w E_dat.τ₀,
          ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b * E_dat.ellipticSumZero b = 0 := by
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words eig 0
    (by simpa using h_jump)
  refine ⟨S_words, c_w, hc_one, fun E_dat h_realize ↦ ?_⟩
  exact carayol_geom_morita_separation_trace_of_null_zero hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.hγ_tr E_dat.hγ_det (sumOn E_dat.J E_dat.J₀) (hnull E_dat h_realize)

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
/-- Cauchy trace nilpotency on a `carayolCauchyIdx`-indexed family of finite-dimensional spaces. -/
theorem carayol_cauchyIdx_nilpotent_contradiction (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (X : carayolCauchyIdx w τ₀ → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, Module.Finite ℂ (X b)] (Aop : ∀ b, Module.End ℂ (X b))
    (h_not_nil : ¬ IsNilpotent (Aop ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩))
    (htr : ∀ m : ℕ, 1 ≤ m → ∑ b : carayolCauchyIdx w τ₀,
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b.1 * LinearMap.trace ℂ (X b) ((Aop b) ^ m) = 0) :
    False := by
  let m_nat (b : carayolCauchyIdx w τ₀) : ℕ :=
    (w.k τ₀ - 1) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (w.k τ.1 - 1 - 2 * b.1 τ)
  refine h_not_nil (isNilpotent_of_sum_nat_mul_trace_pow_eq_zero Finset.univ (m := m_nat) (Finset.mem_univ _)
    (fun b _ ↦ Nat.mul_pos (Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 2) (hw τ₀)))
      (Finset.prod_pos fun τ _ ↦ by
        have h2b : 2 * b.1 τ ≤ w.k τ.1 - 2 :=
          le_trans (Nat.mul_le_mul_left 2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp
            ((Fintype.mem_piFinset.mp b.2) τ)))) (Nat.mul_div_le (w.k τ.1 - 2) 2)
        exact Nat.sub_pos_of_lt (by have := hw τ.1; omega))) X Aop fun k hk ↦ ?_)
  convert htr k hk using 2 with b _; simp [m_nat, carayolCauchyMult, mul_assoc]

/-- Recast a Cauchy index along `E_dat.τ₀ = τ₀`. -/
def carayolCauchyRecast {τ₀ τ₀' : InfinitePlace F} (hτ : τ₀' = τ₀)
    (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) : {τ : InfinitePlace F // τ ≠ τ₀'} → ℕ :=
  fun τ ↦ b ⟨τ.1, fun h ↦ τ.2 (h.trans hτ.symm)⟩

/-- **Top Hodge–Tate jump is nonzero** if realized orbit data compute traces of powers of a
non-nilpotent operator family. -/
theorem carayol_jump_top_ne_zero_of_trace_match (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (X : carayolCauchyIdx w τ₀ → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, Module.Finite ℂ (X b)]
    (Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b))
    (h_not_nil : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩))
    (h_real : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 → ∀ m : ℕ, 1 ≤ m →
      ∃ (E_dat : CarayolEllipticOrbitDatum F d w) (hτ : E_dat.τ₀ = τ₀) (c : ℂ), c ≠ 0 ∧
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) ∧
        ∀ b : carayolCauchyIdx w τ₀, E_dat.ellipticSumTop (carayolCauchyRecast hτ b.1) =
          c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) :
    New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp ((w.k τ₀ - 1 : ℕ) : ℤ) ≠ 0 := by
  intro h_jump
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_top hw τ₀ eig h_jump
  refine carayol_cauchyIdx_nilpotent_contradiction hw τ₀ X (Aop S_words c_w)
    (h_not_nil S_words c_w hc_one) fun m hm ↦ ?_
  obtain ⟨E_dat, hτ, c, hc, h_realize, hmatch⟩ := h_real S_words c_w hc_one m hm
  have hsum := hnull E_dat hτ h_realize
  subst hτ
  rw [← Finset.sum_coe_sort] at hsum
  have hc_mul : c * ∑ b : carayolCauchyIdx w E_dat.τ₀, ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) *
      carayolCauchyMult w E_dat.τ₀ b.1 * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) = 0 := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show E_dat.ellipticSumTop b.1 = c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) from hmatch b]
    ring
  exact (mul_eq_zero.mp hc_mul).resolve_left hc

/-- **Bottom Hodge–Tate jump is nonzero** if realized orbit data compute traces of powers of a
non-nilpotent operator family via the `h = 0` (conjugate) Cauchy elliptic sums. -/
theorem carayol_jump_zero_ne_zero_of_trace_match (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (X : carayolCauchyIdx w τ₀ → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, Module.Finite ℂ (X b)]
    (Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b))
    (h_not_nil : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩))
    (h_real : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 → ∀ m : ℕ, 1 ≤ m →
      ∃ (E_dat : CarayolEllipticOrbitDatum F d w) (hτ : E_dat.τ₀ = τ₀) (c : ℂ), c ≠ 0 ∧
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealization G E_dat eig S_words c_w α)) ∧
        ∀ b : carayolCauchyIdx w τ₀, E_dat.ellipticSumZero (carayolCauchyRecast hτ b.1) =
          c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) :
    New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (0 : ℤ) ≠ 0 := by
  intro h_jump
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_zero hw eig h_jump
  refine carayol_cauchyIdx_nilpotent_contradiction hw τ₀ X (Aop S_words c_w)
    (h_not_nil S_words c_w hc_one) fun m hm ↦ ?_
  obtain ⟨E_dat, hτ, c, hc, h_realize, hmatch⟩ := h_real S_words c_w hc_one m hm
  have hsum := hnull E_dat h_realize
  subst hτ
  rw [← Finset.sum_coe_sort] at hsum
  have hc_mul : c * ∑ b : carayolCauchyIdx w E_dat.τ₀, ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) *
      carayolCauchyMult w E_dat.τ₀ b.1 * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) = 0 := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show E_dat.ellipticSumZero b.1 = c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) from hmatch b]
    ring
  exact (mul_eq_zero.mp hc_mul).resolve_left hc

end BergmanWoodsHole

end Lib.HilbertGalois.Carayol
