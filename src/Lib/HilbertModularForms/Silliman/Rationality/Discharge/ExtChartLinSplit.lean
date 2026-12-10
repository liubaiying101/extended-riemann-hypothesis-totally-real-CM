module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartExtend
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartSetup
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Linear-Independence & Convergent-`q`-Series Helpers (`ExtChartLinSplit`)

Support lemmas for `hevChart_loc_ext`:
1. `ext_qhom_isConvergent'`: convergence of homogenized `MvPolynomial` `q`-expansions.
2. `exists_fin_tmul_K_indep`: clearing denominators and expanding `Γ(C_ext_ℂ, V_ℂ j)` over
   a `K_ext`-linearly independent `ℂ`-tuple of coefficients.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section LinSplit

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma ext_qhom_isConvergent' (ep : ExtParams P 𝔫 cl)
    (Q : MvPolynomial (ExtIndex ep) (O_ext ep)) :
    let num := fun j ↦ rmExtCoordQSeries ep j (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
    let denom := rmExtDenomQSeries ep (ζ_aug_ext ep) (ζ_ev_ext ep) (ζ_sep_ext ep)
    let Q_hom : FormalQSeries F (rmExtQLattice ep) (O_ext ep) := ∑ s ∈ Q.support,
      FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, num j ^ s j
    IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) Q_hom)
      (fun τ ↦ ∑ s ∈ Q.support, ιO_ext ep (Q.coeff s) *
        rmExtNullCoords ep τ (Sum.inl (Sum.inl 0)) ^ (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, rmExtNullCoords ep τ j ^ s j) := by
  intro num denom Q_hom
  have hζ_a : Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep) =
      zetaLevelComplex (P.t cl) ep.e 1 ep.r' :=
    Units.ext (hζ_aug_ext ep)
  have hζ_e : Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep) = zetaEvenComplex ep :=
    Units.ext (hζ_ev_ext ep)
  have hζ_s : Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep) = zetaSepComplex ep :=
    Units.ext (hζ_sep_ext ep)
  have hnum_c (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries (ιO_ext ep) (num j))
      (fun τ ↦ rmExtNullCoords ep τ j) := by
    dsimp only [num]; rw [rmExtCoordQSeries_map, hζ_a, hζ_e, hζ_s]
    exact isConvergentQSeries_rmExtCoordQSeries ep j
  have hconst (a : O_ext ep) :
      TateCuspData.mapFormalQSeries (M := rmExtQLattice ep) (ιO_ext ep)
        (FormalQSeries.constHom a) = FormalQSeries.constHom (ιO_ext ep a) := by
    ext ν
    change ιO_ext ep (if ν = PosSupport.zero _ then a else 0) =
      if ν = PosSupport.zero _ then ιO_ext ep a else 0
    split_ifs <;> simp
  have hmap : TateCuspData.mapFormalQSeries (ιO_ext ep) Q_hom = ∑ s ∈ Q.support,
      FormalQSeries.constHom (ιO_ext ep (Q.coeff s)) *
        (TateCuspData.mapFormalQSeries (ιO_ext ep) (num (Sum.inl (Sum.inl 0)))) ^
          (Q.totalDegree - s.sum fun _ k ↦ k) *
        ∏ j ∈ s.support, (TateCuspData.mapFormalQSeries (ιO_ext ep) (num j)) ^ s j := by
    dsimp only [Q_hom, denom]; simp [map_sum, map_mul, map_pow, map_prod, hconst]; rfl
  rw [hmap]
  exact isConvergentQSeries_sum Q.support fun s _ ↦
    hasSum_formalQSeries_mul
      (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (ιO_ext ep (Q.coeff s)))
        ((hnum_c (Sum.inl (Sum.inl 0))).pow _))
      (isConvergentQSeries_prod s.support fun j _ ↦ (hnum_c j).pow _)

private lemma exists_fin_tmul_of_tensor {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module R ℂ] (t : M ⊗[R] ℂ) :
    ∃ (k : ℕ) (a : Fin k → M) (c : Fin k → ℂ), t = ∑ i, a i ⊗ₜ[R] c i := by
  induction t using TensorProduct.inductionOn with
  | tmul m c => exact ⟨1, fun _ ↦ m, fun _ ↦ c, by simp⟩
  | add x y hx hy =>
    obtain ⟨k₁, a₁, c₁, rfl⟩ := hx; obtain ⟨k₂, a₂, c₂, rfl⟩ := hy
    refine ⟨k₁ + k₂, Fin.append a₁ a₂, Fin.append c₁ c₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp

private lemma exists_common_denom_O_ext {ι : Type*} [Finite ι] (ep : ExtParams P 𝔫 cl)
    (q : ι → K_ext ep) :
    ∃ (D : O_ext ep), D ≠ 0 ∧ ∀ i, ∃ num : O_ext ep,
      algebraMap (O_ext ep) (K_ext ep) num = algebraMap (O_ext ep) (K_ext ep) D * q i := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ (D : O_ext ep), D ≠ 0 ∧ ∀ i ∈ s, ∃ num : O_ext ep,
      algebraMap (O_ext ep) (K_ext ep) num = algebraMap (O_ext ep) (K_ext ep) D * q i by
    obtain ⟨D, hD0, hD⟩ := h Finset.univ; exact ⟨D, hD0, fun i ↦ hD i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert i₀ s _ ih =>
    obtain ⟨D, hD0, hD⟩ := ih
    obtain ⟨n, d, hd0, hnd⟩ := IsFractionRing.div_surjective (A := O_ext ep) (q i₀)
    have hd_ne : (d : O_ext ep) ≠ 0 := nonZeroDivisors.ne_zero hd0
    refine ⟨(d : O_ext ep) * D, mul_ne_zero hd_ne hD0, fun i hi ↦ ?_⟩
    rw [Finset.mem_insert] at hi; rcases hi with rfl | his
    · refine ⟨D * n, ?_⟩
      have hd_K : algebraMap (O_ext ep) (K_ext ep) d ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (O_ext ep) (K_ext ep))).mpr hd_ne
      rw [map_mul, map_mul, ← hnd, div_eq_mul_inv]; field_simp [hd_K]
    · obtain ⟨num, hnum⟩ := hD i his; refine ⟨(d : O_ext ep) * num, ?_⟩; rw [map_mul, map_mul, hnum]; ring

lemma exists_fin_tmul_K_indep (ep : ExtParams P 𝔫 cl) (j : ExtIndex ep)
    (p : Γ(C_ext_ℂ ep, V_ℂ ep j)) :
    let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j)
    let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j)
    let _ := (ιK_ext ep).toAlgebra
    let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
      (isAffineOpen_V_O ep j)
    ∃ (n : ℕ) (a : Fin n → Γ((C_ext_O ep).scheme.left, V_O ep j)) (b : Fin n → ℂ)
      (D : O_ext ep),
      D ≠ 0 ∧ LinearIndependent (K_ext ep) b ∧
      let _ := cExtCAlgebra ep (V_ℂ ep j)
      algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j) (ιO_ext ep D) * p =
        eA (∑ r : Fin n, a r ⊗ₜ[O_ext ep] b r) := by
  let _ := openAlgebraO (C_ext_O ep).scheme.hom (V_O ep j)
  let _ := bcOpenAlgebraO (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j)
  let _ := (ιK_ext ep).toAlgebra
  have : IsScalarTower (O_ext ep) (K_ext ep) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let eA := pullbackTensorEquivOfIsAffineOpen (s := (C_ext_O ep).scheme.hom) (R' := ℂ)
    (isAffineOpen_V_O ep j)
  obtain ⟨k, a₀, c₀, ht⟩ :=
    exists_fin_tmul_of_tensor (R := O_ext ep) (M := Γ((C_ext_O ep).scheme.left, V_O ep j))
      (eA.symm p)
  let V_sp : Submodule (K_ext ep) ℂ := Submodule.span (K_ext ep) (Set.range c₀)
  have : FiniteDimensional (K_ext ep) V_sp :=
    FiniteDimensional.span_of_finite (K_ext ep) (Set.finite_range c₀)
  let bas := Module.finBasis (K_ext ep) V_sp; let n := Module.finrank (K_ext ep) V_sp
  let b : Fin n → ℂ := fun r ↦ ((bas r : V_sp) : ℂ)
  have hb_li : LinearIndependent (K_ext ep) b :=
    bas.linearIndependent.map' V_sp.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  let coeff : Fin k × Fin n → K_ext ep := fun ⟨i, r⟩ ↦
    bas.repr ⟨c₀ i, Submodule.subset_span ⟨i, rfl⟩⟩ r
  have hc_eq (i : Fin k) : c₀ i = ∑ r : Fin n, ιK_ext ep (coeff (i, r)) * b r := by
    have hs := congrArg Subtype.val
      (bas.sum_repr ⟨c₀ i, Submodule.subset_span ⟨i, rfl⟩⟩).symm
    simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def] at hs
    exact hs
  obtain ⟨D, hD0, hD⟩ := exists_common_denom_O_ext ep coeff
  choose num hnum using hD
  let a : Fin n → Γ((C_ext_O ep).scheme.left, V_O ep j) := fun r ↦ ∑ i : Fin k, num (i, r) • a₀ i
  refine ⟨n, a, b, D, hD0, hb_li, ?_⟩
  have hD_ten : D • (eA.symm p) = ∑ r : Fin n, a r ⊗ₜ[O_ext ep] b r := by
    rw [ht, Finset.smul_sum]
    calc ∑ i : Fin k, D • (a₀ i ⊗ₜ[O_ext ep] c₀ i)
        = ∑ i : Fin k, a₀ i ⊗ₜ[O_ext ep] (ιO_ext ep D * c₀ i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]; rfl
      _ = ∑ i : Fin k, ∑ r : Fin n, (num (i, r) • a₀ i) ⊗ₜ[O_ext ep] b r :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [hc_eq i, Finset.mul_sum, TensorProduct.tmul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            have hK : ιO_ext ep (num (i, r)) = ιO_ext ep D * ιK_ext ep (coeff (i, r)) := by
              have hK₀ := congrArg (ιK_ext ep) (hnum (i, r))
              rw [map_mul] at hK₀
              exact hK₀
            rw [← mul_assoc, ← hK, TensorProduct.smul_tmul]; rfl
      _ = ∑ r : Fin n, a r ⊗ₜ[O_ext ep] b r := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by simp only [a, TensorProduct.sum_tmul]
  have hp_smul : (let _ := cExtCAlgebra ep (V_ℂ ep j)
      algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j) (ιO_ext ep D) * p) = eA (D • eA.symm p) := by
    dsimp only
    have h1 : (let _ := cExtCAlgebra ep (V_ℂ ep j)
        algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j) (ιO_ext ep D)) = eA (1 ⊗ₜ[O_ext ep] ιO_ext ep D) := by
      change toOpenR' (C_ext_O ep).scheme.hom ℂ (V_ℂ ep j) (ιO_ext ep D) =
        pullbackTensorHom _ ℂ (V_O ep j) (1 ⊗ₜ ιO_ext ep D)
      rw [pullbackTensorHom_tmul, map_one, one_mul]
    conv_lhs => rw [show (let _ := cExtCAlgebra ep (V_ℂ ep j);
        algebraMap ℂ Γ(C_ext_ℂ ep, V_ℂ ep j) (ιO_ext ep D)) =
        eA (1 ⊗ₜ[O_ext ep] ιO_ext ep D) from h1, ← eA.apply_symm_apply p, ← map_mul]
    congr 1
    generalize eA.symm p = t₀
    induction t₀ using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul]; rfl
    | add x y hx hy => rw [mul_add, smul_add, hx, hy]
  exact hp_smul.trans (congrArg eA hD_ten)

lemma pow_split_sum_supp {R : Type*} [CommMonoid R] {ι : Type*} (m : ι →₀ ℕ)
    {d : ℕ} (hd : m.sum (fun _ c ↦ c) ≤ d) (x : R) :
    x ^ d = x ^ (d - m.sum fun _ c ↦ c) * ∏ k ∈ m.support, x ^ m k := by
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  change x ^ d = x ^ ((d - m.sum fun _ c ↦ c) + m.sum fun _ c ↦ c)
  rw [Nat.sub_add_cancel hd]

lemma constHom_mul_coeff {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (r : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom r * f).coeff ν = r * f.coeff ν := by
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2 =
    r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)
    (fun ⟨a, b⟩ hab hne ↦ by
      by_cases ha : a = PosSupport.zero M
      · exact absurd (Prod.ext ha (Subtype.ext (by
          simpa [ha, PosSupport.zero] using FormalQSeries.mem_posPairs.mp hab))) hne
      · simp [ha])
    fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (zero_add ν.1)) h]
  simp

lemma eval₂_clear_denom_mul {R S σ : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : σ → S) {u₀ u₀_inv : S} (hu : u₀ * u₀_inv = 1) (P : MvPolynomial σ R) :
    u₀ ^ P.totalDegree * MvPolynomial.eval₂ φ (fun k ↦ u k * u₀_inv) P =
      ∑ m ∈ P.support, φ (P.coeff m) * u₀ ^ (P.totalDegree - m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, u k ^ m k := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hpow := pow_split_sum_supp m (MvPolynomial.le_totalDegree hm) u₀
  have hp : (∏ k ∈ m.support, u₀ ^ m k) * ∏ k ∈ m.support, (u k * u₀_inv) ^ m k =
      ∏ k ∈ m.support, u k ^ m k := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← mul_pow, mul_left_comm, hu, mul_one]
  rw [hpow]; linear_combination φ (P.coeff m) * u₀ ^ (P.totalDegree - m.sum fun _ c ↦ c) * hp

lemma q'_eval_homog_aux {O ι : Type*} [CommRing O] (ιO : O →+* ℂ) (u : ι → ℂ)
    {i₀ j : ι} (hu0 : u i₀ ≠ 0) (huj : u j ≠ 0) (Q : MvPolynomial ι O) {deg deg' : ℕ}
    (hQdeg : Q.totalDegree ≤ deg) (hle : deg ≤ deg')
    (Q' : MvPolynomial ι O)
    (hQ'def : Q' = ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
      MvPolynomial.X j ^ (deg - m.sum fun _ c ↦ c) * ∏ k ∈ m.support, MvPolynomial.X k ^ m k)
    (hQ'deg : Q'.totalDegree ≤ deg') (v : ℂ)
    (hv : v = MvPolynomial.eval₂ ιO (fun k ↦ u k * (u j)⁻¹) Q) :
    u i₀ ^ (deg' - Q'.totalDegree) *
      ∑ m ∈ Q'.support, ιO (Q'.coeff m) * u i₀ ^ (Q'.totalDegree - m.sum fun _ c ↦ c) *
        ∏ k ∈ m.support, u k ^ m k =
      u i₀ ^ (deg' - deg) * u j ^ deg * v := by
  have h_ratio : MvPolynomial.eval₂ ιO (fun k ↦ u k * (u i₀)⁻¹) Q' =
      (u j * (u i₀)⁻¹) ^ deg * MvPolynomial.eval₂ ιO (fun k ↦ u k * (u j)⁻¹) Q := by
    conv_lhs =>
      rw [hQ'def, ← MvPolynomial.coe_eval₂Hom, map_sum]
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_prod]
    conv_rhs => rw [MvPolynomial.eval₂_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_deg : m.sum (fun _ c ↦ c) ≤ deg := (MvPolynomial.le_totalDegree hm).trans hQdeg
    have hpow_j := pow_split_sum_supp m hm_deg (u j * (u i₀)⁻¹)
    have hprod : (∏ k ∈ m.support, (u j * (u i₀)⁻¹) ^ m k) *
        (∏ k ∈ m.support, (u k * (u j)⁻¹) ^ m k) =
        ∏ k ∈ m.support, (u k * (u i₀)⁻¹) ^ m k := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← mul_pow]; congr 1
      calc (u j * (u i₀)⁻¹) * (u k * (u j)⁻¹)
          = (u j * (u j)⁻¹) * (u k * (u i₀)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ huj, one_mul]
    rw [hpow_j]; linear_combination -ιO (Q.coeff m) *
      (u j * (u i₀)⁻¹) ^ (deg - m.sum fun _ c ↦ c) * hprod
  have hclr := eval₂_clear_denom_mul ιO u (mul_inv_cancel₀ hu0) Q'
  have hp1 : u i₀ ^ (deg' - Q'.totalDegree) * u i₀ ^ Q'.totalDegree = u i₀ ^ deg' := by
    rw [← pow_add, Nat.sub_add_cancel hQ'deg]
  have hp2 : u i₀ ^ deg' * (u i₀ ^ deg)⁻¹ = u i₀ ^ (deg' - deg) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero deg hu0), mul_one]
  rw [← hclr, h_ratio, ← hv, mul_pow, inv_pow, ← mul_assoc, hp1]
  calc u i₀ ^ deg' * (u j ^ deg * (u i₀ ^ deg)⁻¹ * v)
      = (u i₀ ^ deg' * (u i₀ ^ deg)⁻¹) * u j ^ deg * v := by ring
    _ = _ := by rw [hp2]

end LinSplit

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
