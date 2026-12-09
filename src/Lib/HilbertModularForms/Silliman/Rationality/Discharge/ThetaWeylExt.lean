module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylReciprocity
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCoordBridge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Extended Weyl `E₂₁(c)` `q`-Series and Full `Gal(K_glob/ℚ)` Reciprocity (`ThetaWeylExt`)

1. `extE21Lattice` & `extE21QSeries`: combined `q`-lattice and convergent `q`-series expansion
   of `(∏ w, (c_w τ_w + 1) ^ (2 * 2^g))⁻¹ * rmExtNullCoords ep (E₂₁(c) • τ) k`.
2. `extE21QSeries_gal`: `mapFormalQSeries σ_ℂ (extE21QSeries ... (c_σ * c) k) =
   ιO_ext ep (galPhaseUnit ep σ_ext k) • extE21QSeries ... c (galIndexPerm ep σ_ext k)` across
   all 4 branches of `ExtIndex ep`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ExtE21DefAndConv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Combined `q`-lattice containing `rmExtQLattice ep` and all `quadE21 ep.e n M_W m x₀`. -/
def extE21Lattice (ep : ExtParams P 𝔫 cl) (M_W : ℕ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 ((rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ⊔
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * (M_W : F) ^ 2)⁻¹ * ep.e))
    (ne_bot_of_le_ne_bot (rmExtQLattice ep).ne_zero le_sup_left)

lemma rmExtQLattice_le_extE21Lattice (ep : ExtParams P 𝔫 cl) (M_W : ℕ) :
    (rmExtQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ≤ extE21Lattice ep M_W := le_sup_left

lemma quadE21_mem_extE21Lattice (ep : ExtParams P 𝔫 cl) {M_W : ℕ} (hMW : 0 < M_W) (n : ℕ)
    (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) (m : 𝓞 F) :
    quadE21 ep.e n M_W m x₀ ∈ (extE21Lattice ep M_W : FractionalIdeal (𝓞 F)⁰ F) := by
  have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  exact IsConcreteLE.le_iff.mp le_sup_right (by
    rw [show quadE21 ep.e n M_W m x₀ =
        ((n : 𝓞 F) * ((M_W : 𝓞 F) * m + Quotient.out x₀) ^ 2) • ((2 * (M_W : F) ^ 2)⁻¹ * ep.e) by
      dsimp [quadE21]; rw [Algebra.smul_def]; push_cast; field_simp [hMWF]]
    exact Submodule.smul_mem _ _ (FractionalIdeal.mem_spanSingleton_self _ _))

def augMu (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : ℂ :=
  let N := ep.r' * ep.r' * 1
  let M := Nat.card (RMLevelIndex (P.t cl) ep.e N)
  Complex.exp (-Real.pi * Complex.I * ((M : ℂ) + 1) * (N : ℂ) *
    ∑ w : InfinitePlace F, (realEmb w (ep.e * rmLevelU0 (P.t cl) ep.e N s * rmLevelU1 (P.t cl) ep.e N s) : ℂ))

/-- Convergent `q`-series of `(∏ w, (c_w τ_w + 1) ^ (2 * 2^g))⁻¹ * rmExtNullCoords ep (E₂₁(c) • τ) k`. -/
def extE21QSeries (ep : ExtParams P 𝔫 cl) (M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (M_W : ℕ)
    (c : F) (k : ExtIndex ep)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : FormalQSeries F M_L ℂ :=
  match k with
  | Sum.inl (Sum.inl s) =>
      (FormalQSeries.constHom (augMu ep s) *
        e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
          (ep.r' * rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) s)
          (ep.r' * rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) s) c M_L) ^
        (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inl (Sum.inr ()) =>
      letI := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex (P.t cl))
      (∏ δ : RMTwoTorsionIndex (P.t cl),
        (Polynomial.X - Polynomial.C (e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
          (ep.r' * rmTwoTorsionLift0 (P.t cl) δ)
          (ep.r' * rmTwoTorsionLift1 (P.t cl) δ) c M_L ^ 4))).coeff
        (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)
  | Sum.inr (Sum.inl s) =>
      (e21ThetaQSeries ep.e ep.he.2.1 4 M_W (by norm_num)
        (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) c M_L) ^
        (4 * 2 ^ Module.finrank ℚ F)
  | Sum.inr (Sum.inr p) =>
      e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
        (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.1)
        (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.1) c M_L *
      (e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
        (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i p.2)
        (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i p.2) c M_L) ^
        (4 * 2 ^ Module.finrank ℚ F - 1)

private lemma coeff_insert_X_sub_C_zero {R ι : Type*} [CommRing R] (i : ι) (s : Finset ι)
    (his : i ∉ s) (a : ι → R) :
    (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j))).coeff 0 =
      0 - a i * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff 0 := by
  rw [Finset.prod_insert his, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul_zero]

private lemma coeff_insert_X_sub_C_succ {R ι : Type*} [CommRing R] (i : ι) (s : Finset ι)
    (his : i ∉ s) (a : ι → R) (k : ℕ) :
    (∏ j ∈ insert i s, (Polynomial.X - Polynomial.C (a j))).coeff (k + 1) =
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff k -
        a i * (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j))).coeff (k + 1) := by
  rw [Finset.prod_insert his, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul]

private lemma isConvergentQSeries_congr_series {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f g : FormalQSeries F M ℂ} {Ffn : HilbertHalfSpace F → ℂ}
    (h : f = g) (hf : IsConvergentQSeries f Ffn) : IsConvergentQSeries g Ffn := h ▸ hf

private lemma isConvergentQSeries_congr_fn {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {f : FormalQSeries F M ℂ} {Ffn Gfn : HilbertHalfSpace F → ℂ}
    (h : ∀ τ, Ffn τ = Gfn τ) (hf : IsConvergentQSeries f Ffn) : IsConvergentQSeries f Gfn :=
  fun τ ↦ ⟨(hf τ).1, h τ ▸ (hf τ).2⟩

private lemma isConvergentQSeries_prod_X_sub_C_coeff_fast {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {ι : Type*}
    (s : Finset ι) (f : ι → FormalQSeries F M ℂ) (Ffn : ι → HilbertHalfSpace F → ℂ)
    (hf : ∀ i, IsConvergentQSeries (f i) (Ffn i)) (k : ℕ) :
    IsConvergentQSeries ((∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k)
      (fun τ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ffn i τ))).coeff k) := by
  induction s using Finset.induction generalizing k with
  | empty =>
      rw [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs with hk
      · refine isConvergentQSeries_congr_fn (fun τ ↦ ?_)
          (isConvergentQSeries_congr_series (map_one FormalQSeries.constHom)
            (isConvergentQSeries_constHom 1))
        rw [Finset.prod_empty, Polynomial.coeff_one]; simp [hk]
      · refine isConvergentQSeries_congr_fn (fun τ ↦ ?_)
          (isConvergentQSeries_congr_series (map_zero FormalQSeries.constHom)
            (isConvergentQSeries_constHom 0))
        rw [Finset.prod_empty, Polynomial.coeff_one]; simp [hk]
  | @insert i s his ih =>
      cases k with
      | zero =>
          have h0 := isConvergentQSeries_sub (isConvergentQSeries_constHom (M := M) 0)
            (hasSum_formalQSeries_mul (hf i) (ih 0))
          have h0' := isConvergentQSeries_congr_series
            (congrArg (· - _) (map_zero (FormalQSeries.constHom (M := M) (R := ℂ)))) h0
          exact isConvergentQSeries_congr_fn (fun τ ↦ (coeff_insert_X_sub_C_zero i s his (fun j ↦ Ffn j τ)).symm)
            (isConvergentQSeries_congr_series (coeff_insert_X_sub_C_zero i s his f).symm h0')
      | succ k' =>
          have h1 := isConvergentQSeries_sub (ih k') (hasSum_formalQSeries_mul (hf i) (ih (k' + 1)))
          exact isConvergentQSeries_congr_fn (fun τ ↦ (coeff_insert_X_sub_C_succ i s his (fun j ↦ Ffn j τ) k').symm)
            (isConvergentQSeries_congr_series (coeff_insert_X_sub_C_succ i s his f k').symm h1)

private lemma cpow_half_pow_four (z : ℂ) (hz : z ≠ 0) :
    (z ^ (1 / 2 : ℂ)) ^ 4 = z ^ 2 := by
  have h2 : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
    rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]

theorem isConvergentQSeries_extE21QSeries (ep : ExtParams P 𝔫 cl) {M₀ M_W : ℕ}
    (hM0 : 0 < M₀) (hMW : 0 < M_W) (c : F) (k : ExtIndex ep)
    (hb : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ),
      (M₀ : F) * ((n : F) * ep.e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha : ∀ a ∈ extAllAFam ep, (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : ∀ n ∈ ({1, 4} : Finset ℕ),
      (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hcross : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})]
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (extE21QSeries ep (extE21Lattice ep M_W) M_W c k)
      (fun τ ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^
        (2 * 2 ^ Module.finrank ℚ F))⁻¹ * rmExtNullCoords ep (E21 c • τ) k) := by
  let M_L := extE21Lattice ep M_W
  have hden_ne (τ : HilbertHalfSpace F) (w : InfinitePlace F) :
      (realEmb w c : ℂ) * (τ w : ℂ) + 1 ≠ 0 := by
    have hd := UpperHalfPlane.denom_ne_zero (toGLReal w (E21 c)) (τ w)
    simpa [toGLReal, UpperHalfPlane.denom, E21_coe] using hd
  have hconv_one {n : ℕ} (hn : n ∈ ({1, 4} : Finset ℕ)) {a b : F}
      (ha_mem : a ∈ extAllAFam ep) (hb_mem : b ∈ extAllBFam ep) :
      IsConvergentQSeries (e21ThetaQSeries ep.e ep.he.2.1 n M_W
          ((Finset.mem_insert.mp hn).elim (fun h ↦ h ▸ one_ne_zero)
            fun h ↦ (Finset.mem_singleton.mp h) ▸ by norm_num) a b c M_L)
        (fun τ ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹ *
          rmThetaAb ep.e n a b (E21 c • τ)) :=
    isConvergentQSeries_e21ThetaQSeries ep.he.2.1 _ hM0 hMW
      (fun x₀ m ↦ quadE21_mem_extE21Lattice ep hMW n x₀ m) (hb b hb_mem n hn) (hc1 n hn)
      (hcross b hb_mem n hn) (ha a ha_mem)
  have hpow4g (τ : HilbertHalfSpace F) :
      ((∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹) ^
        (4 * 2 ^ Module.finrank ℚ F) =
      (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (2 * 2 ^ Module.finrank ℚ F))⁻¹ := by
    rw [inv_pow, ← Finset.prod_pow]; congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [pow_mul, cpow_half_pow_four _ (hden_ne τ w), ← pow_mul, mul_comm 2]
  rcases k with (s | ⟨⟩) | s | p
  · refine isConvergentQSeries_congr_fn (fun τ ↦ ?_) ((hasSum_formalQSeries_mul
        (isConvergentQSeries_constHom (augMu ep s))
        (hconv_one (Finset.mem_insert_self 1 _) (mem_extAllAFam_aug ep s)
          (mem_extAllBFam_aug ep s))).pow (4 * 2 ^ Module.finrank ℚ F))
    dsimp only [rmExtNullCoords, rmAugNullCoords]
    rw [rmLevelThetaCoord_eq_mu_mul_rmThetaAb ep s (E21 c • τ), mul_left_comm, mul_pow, hpow4g τ]; rfl
  · let _inst := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex (P.t cl))
    have hδ (δ : RMTwoTorsionIndex (P.t cl)) :=
      (hconv_one (Finset.mem_insert_self 1 _) (mem_extAllAFam_tw ep δ) (mem_extAllBFam_tw ep δ)).pow 4
    refine isConvergentQSeries_congr_fn (fun τ ↦ ?_) (isConvergentQSeries_prod_X_sub_C_coeff_fast
      Finset.univ _ _ hδ (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F))
    let lam := (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ 2)⁻¹
    have hlam (δ : RMTwoTorsionIndex (P.t cl)) :
        (((∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹ *
          rmThetaAb ep.e 1 (ep.r' * rmTwoTorsionLift0 (P.t cl) δ)
            (ep.r' * rmTwoTorsionLift1 (P.t cl) δ) (E21 c • τ)) ^ 4) =
          lam * rmTwoTorsionTheta4 (P.t cl) ep.e 1 ep.r' (E21 c • τ) δ := by
      have hfou := rmTwoTorsionTheta4_eq_fourier (P.t cl) ep.he odd_one ep.hr' (E21 c • τ) δ
      have hth : rmTwoTorsionTheta4 (P.t cl) ep.e 1 ep.r' (E21 c • τ) δ =
          (rmThetaAb ep.e 1 (ep.r' * rmTwoTorsionLift0 (P.t cl) δ)
            (ep.r' * rmTwoTorsionLift1 (P.t cl) δ) (E21 c • τ)) ^ 4 := by
        rw [hfou]; congr 1; refine tsum_congr fun m ↦ ?_; simp [rmThetaTerm]
      rw [hth, mul_pow, inv_pow, ← Finset.prod_pow]; congr 2
      refine Finset.prod_congr rfl fun w _ ↦ cpow_half_pow_four _ (hden_ne τ w)
    simp_rw [hlam]
    have hcard : (Finset.univ : Finset (RMTwoTorsionIndex (P.t cl))).card = 2 ^ (2 * Module.finrank ℚ F) := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex]
    have hk_le : 2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F ≤
        (Finset.univ : Finset (RMTwoTorsionIndex (P.t cl))).card := by rw [hcard]; exact Nat.sub_le _ _
    rw [coeff_prod_X_sub_C_scale Finset.univ lam _ _ hk_le, hcard,
      Nat.sub_sub_self (Nat.pow_le_pow_right two_pos (by omega)), ← rmAugE0_eq_coeff_prod]
    dsimp only [lam, rmExtNullCoords, rmAugNullCoords]
    rw [inv_pow, ← Finset.prod_pow]; congr 2
    refine Finset.prod_congr rfl fun w _ ↦ by rw [← pow_mul, mul_comm 2]
  · refine isConvergentQSeries_congr_fn (fun τ ↦ ?_) ((hconv_one (by simp : (4 : ℕ) ∈ ({1, 4} : Finset ℕ))
        (mem_extAllAFam_ev ep s) (mem_extAllBFam_ev ep s)).pow (4 * 2 ^ Module.finrank ℚ F))
    dsimp only [rmExtNullCoords]; rw [mul_pow, hpow4g τ]
  · refine isConvergentQSeries_congr_fn (fun τ ↦ ?_) (hasSum_formalQSeries_mul
        (hconv_one (Finset.mem_insert_self 1 _) (mem_extAllAFam_sep ep p.1) (mem_extAllBFam_sep ep p.1))
        ((hconv_one (Finset.mem_insert_self 1 _) (mem_extAllAFam_sep ep p.2)
          (mem_extAllBFam_sep ep p.2)).pow (4 * 2 ^ Module.finrank ℚ F - 1)))
    have hge1 : 1 ≤ 4 * 2 ^ Module.finrank ℚ F :=
      le_trans (by norm_num) (Nat.le_mul_of_pos_right 4 (pow_pos two_pos _))
    change ((∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹ *
        rmThetaAb ep.e 1 _ _ (E21 c • τ)) *
      ((∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹ *
        rmThetaAb ep.e 1 _ _ (E21 c • τ)) ^ (4 * 2 ^ Module.finrank ℚ F - 1) = _
    rw [mul_pow, mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel hge1, hpow4g τ]; rfl

end ExtE21DefAndConv

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
