module

public import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.HilbertModularForms.Hecke.ComplexAut
import Mathlib.Tactic.TypeStar

/-!
# Rational descent for cusp forms and Nakayama surjectivity lemmas

Provides the algebraic tools needed to lift analytic ordinary cuspidality (`CuspHeckeAction`)
to the three formulations of `OrdinaryCuspidalityProp`:
* `cuspFormsOver_of_specializations`: if `d ∈ formsOver P k (K₁(𝔫)) R` (`R` separated by
  `R →+* ℂ`) specializes into `qExpImage P k (CuspForms k (K₁(𝔫)))` under every `φ : R →+* ℂ`,
  then `d ∈ cuspFormsOver P k (K₁(𝔫)) R`.
* `sub_smul_surjective_of_mem_jacobson`: if `U` is a bijection on a finitely generated `R`-module
  `M` and `a ∈ Ring.jacobson R`, then `U ^ r - a • 1` is surjective on `M`.
* `prime_mem_jacobson_of_finite_padic_dvr`: `p ∈ Ring.jacobson O` for any finite `ℤ_[p]`-DVR `O`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped nonZeroDivisors NumberField Polynomial

namespace Lib.HilbertModularForms

/-! ### Descent from `ℂ`-specializations to `cuspFormsOver` -/

section TotallyReal

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem integralCuspQExp_saturated (P : PolarizationData F) (k : ℤ)
    (K : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) {n : ℤ} (hn : n ≠ 0) {c : QExpansion F ℤ}
    (hnc : n • c ∈ integralCuspQExp P k K) : c ∈ integralCuspQExp P k K := by
  change QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (CuspForms k K)
  have hnc' : (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c ∈ qExpImage P k (CuspForms k K) :=
    (show (n : ℂ) • QExpansion.map (Int.castRingHom ℂ) c = n • QExpansion.map (Int.castRingHom ℂ) c by
      ext <;> simp [zsmul_eq_mul]) ▸ (by rw [← map_zsmul]; exact hnc)
  simpa [smul_smul, Int.cast_ne_zero.mpr hn] using
    (qExpImage P k (CuspForms k K)).smul_mem (n : ℂ)⁻¹ hnc'

private def qExpCoord {J : Finset (QExpIndex F)} (w : J → ℤ)
    {A : Type*} [CommRing A] : QExpansion F A →ₗ[A] A where
  toFun c := ∑ j : J, (w j : A) * qExpToFun c j.1
  map_add' _ _ := by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [NumberField.IsTotallyReal F] in
private theorem qExpCoord_map {J : Finset (QExpIndex F)} (w : J → ℤ)
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : QExpansion F A) :
    qExpCoord w (QExpansion.map φ c) = φ (qExpCoord w c) := by
  simp only [qExpCoord, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_intCast]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases j.1 <;> rfl

/-- If `d ∈ formsOver P k (K₁(𝔫)) R` (`R` separated by `R →+* ℂ`) has every complex specialization
in `qExpImage P k (CuspForms k (K₁(𝔫)))`, then `d ∈ cuspFormsOver P k (K₁(𝔫)) R`. -/
theorem cuspFormsOver_of_specializations (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {R : Type*} [CommRing R] (hsep : ∀ r : R, (∀ φ : R →+* ℂ, φ r = 0) → r = 0)
    {d : QExpansion F R} (hd : d ∈ formsOver P k (K1 𝔫) R)
    (hspec : ∀ φ : R →+* ℂ, QExpansion.map φ d ∈ qExpImage P k (CuspForms k (K1 𝔫))) :
    d ∈ cuspFormsOver P k (K1 𝔫) R := by
  classical
  let L := (integralQExp P k (K1 𝔫)).toIntSubmodule
  let L₀ : Submodule ℤ L := (integralCuspQExp P k (K1 𝔫)).toIntSubmodule.comap L.subtype
  have hL_fin : Module.Finite ℤ L := instModuleFinite_integralQExp P k 𝔫
  have hL_tf : Module.IsTorsionFree ℤ L := inferInstance
  obtain ⟨m, bL⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := L)
  have hQ_tf : Module.IsTorsionFree ℤ (L ⧸ L₀) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n q hnq; rw [or_iff_not_imp_left]; intro hn
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L₀ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hnq
    rw [Submodule.Quotient.mk_eq_zero]
    exact integralCuspQExp_saturated P k (K1 𝔫) hn hnq
  have hQ_fin : Module.Finite ℤ (L ⧸ L₀) := Module.Finite.of_surjective L₀.mkQ (Submodule.mkQ_surjective L₀)
  obtain ⟨r, bQ⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := L ⧸ L₀)
  obtain ⟨J, p, hp⟩ := exists_finset_qExp_retraction P k 𝔫
  let w (i : Fin m) : J → ℤ := fun j ↦ bL.repr (p (Pi.single j (1 : ℤ))) i
  have hcoord_int : ∀ (x : L) (i : Fin m), qExpCoord (w i) x.1 = bL.repr x i := fun x i ↦ by
    have hdecomp : qExpRestrict (F := F) (A := ℤ) J x.1 =
        ∑ j : J, qExpToFun x.1 j.1 • Pi.single j (1 : ℤ) := by
      ext t; simp [qExpRestrict, Finset.sum_apply, Pi.single_apply]
    have hpx : (Finsupp.lapply (R := ℤ) i) (bL.repr (p (qExpRestrict (F := F) (A := ℤ) J x.1))) =
        bL.repr x i := congrArg (fun y ↦ bL.repr y i) (hp x)
    rw [hdecomp, map_sum, map_sum, map_sum] at hpx
    rw [← hpx]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
  have hdecomp_forms : ∀ (c : QExpansion F R),
      c ∈ formsOver P k (K1 𝔫) R →
        c = ∑ i : Fin m, qExpCoord (w i) c • QExpansion.map (Int.castRingHom R) (bL i).1 := fun c hc ↦ by
    induction hc using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨x, hx, rfl⟩
      let xL : L := ⟨x, hx⟩
      have hx_eq : x = ∑ i : Fin m, bL.repr xL i • (bL i).1 := by
        have h := congrArg Subtype.val (bL.sum_repr xL)
        rw [Submodule.coe_sum] at h
        exact h.symm
      conv_lhs => rw [hx_eq]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [qExpCoord_map (A := ℤ) (B := R) (w i) (Int.castRingHom R) x, hcoord_int xL i,
        map_zsmul, ← Int.cast_smul_eq_zsmul R]; rfl
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simp_rw [map_add, add_smul]; rw [Finset.sum_add_distrib, ← h1, ← h2]
    | smul a _ _ h =>
      simp_rw [map_smul, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum, ← h]
  let a : Fin m → R := fun i ↦ qExpCoord (w i) d
  have hd_eq : d = ∑ i : Fin m, a i • QExpansion.map (Int.castRingHom R) (bL i).1 :=
    hdecomp_forms d hd
  let W : Submodule ℂ (Fin m → ℂ) :=
    Submodule.span ℂ (Set.range fun φ : R →+* ℂ ↦ fun i : Fin m ↦ φ (a i))
  have hW_inv : ∀ (σ : ℂ →+* ℂ) (v : Fin m → ℂ), v ∈ W → σ ∘ v ∈ W := fun σ v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨φ, rfl⟩
      exact Submodule.subset_span ⟨σ.comp φ, funext fun _ ↦ rfl⟩
    | zero =>
      have : σ ∘ (0 : Fin m → ℂ) = 0 := funext fun _ ↦ map_zero σ
      rw [this]; exact W.zero_mem
    | add x y _ _ hx hy =>
      have : σ ∘ (x + y) = σ ∘ x + σ ∘ y := funext fun i ↦ map_add σ (x i) (y i)
      rw [this]; exact W.add_mem hx hy
    | smul c x _ hx =>
      have : σ ∘ (c • x) = σ c • (σ ∘ x) := funext fun i ↦ map_mul σ c (x i)
      rw [this]; exact W.smul_mem (σ c) hx
  have hW_cusp : ∀ v ∈ W,
      (∑ i : Fin m, v i • QExpansion.map (Int.castRingHom ℂ) (bL i).1) ∈
        qExpImage P k (CuspForms k (K1 𝔫)) := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨φ, rfl⟩
      have hmap : QExpansion.map φ d =
          ∑ i : Fin m, φ (a i) • QExpansion.map (Int.castRingHom ℂ) (bL i).1 := by
        rw [hd_eq, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← QExpansion.mapSemilinear_apply φ, (QExpansion.mapSemilinear φ).map_smulₛₗ,
          QExpansion.mapSemilinear_apply, ← QExpansion.map_comp,
          show φ.comp (Int.castRingHom R) = Int.castRingHom ℂ from RingHom.ext_int _ _]
      rw [← hmap]; exact hspec φ
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simp_rw [Pi.add_apply, add_smul]; rw [Finset.sum_add_distrib]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h =>
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum]; exact Submodule.smul_mem _ c h
  obtain ⟨S, v, hvW, hWspan⟩ := exists_rat_basis_of_ringHom_invariant W hW_inv
  let M : Fin r → Fin m → ℤ := fun j i ↦ bQ.repr (L₀.mkQ (bL i)) j
  have hv_kill : ∀ (s : S) (j : Fin r), ∑ i : Fin m, (M j i : ℂ) * (v s i : ℂ) = 0 := fun s j ↦ by
    let D : ℕ := ∏ i : Fin m, (v s i).den
    have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (v s i).pos
    let u : Fin m → ℤ := fun i ↦ (v s i).num * ((D / (v s i).den : ℕ) : ℤ)
    have hu_eq : ∀ i : Fin m, (u i : ℂ) = (D : ℂ) * (v s i : ℂ) := fun i ↦ by
      have hdvd : (v s i).den ∣ D := Finset.dvd_prod_of_mem (fun t ↦ (v s t).den) (Finset.mem_univ i)
      have hq : (u i : ℚ) = (D : ℚ) * v s i := by
        have hD_eq : ((v s i).den : ℚ) * ((D / (v s i).den : ℕ) : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        dsimp only [u]; rw [Int.cast_mul, Int.cast_natCast, ← Rat.mul_den_eq_num (v s i),
          mul_assoc, hD_eq, mul_comm]
      exact_mod_cast hq
    let z : L := ∑ i : Fin m, u i • bL i
    have hzL₀ : z ∈ L₀ := by
      change QExpansion.map (Int.castRingHom ℂ) z.1 ∈ qExpImage P k (CuspForms k (K1 𝔫))
      have hzmap : QExpansion.map (Int.castRingHom ℂ) z.1 =
          (D : ℂ) • ∑ i : Fin m, (v s i : ℂ) • QExpansion.map (Int.castRingHom ℂ) (bL i).1 := by
        rw [Submodule.coe_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ, hu_eq i, mul_smul]
      rw [hzmap]; exact Submodule.smul_mem _ _ (hW_cusp _ (hvW s))
    have hq0 : bQ.repr (L₀.mkQ z) j = 0 := by
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L₀).mpr hzL₀, map_zero, Finsupp.zero_apply]
    have hsum_int : ∑ i : Fin m, M j i * u i = 0 := by
      have hq0' : (Finsupp.lapply (R := ℤ) j) (bQ.repr (L₀.mkQ z)) = 0 := hq0
      rw [← hq0']; dsimp only [z]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, map_smul, map_smul, smul_eq_mul, mul_comm]; rfl
    have hmul : (D : ℂ) * ∑ i : Fin m, (M j i : ℂ) * (v s i : ℂ) = 0 := by
      rw [Finset.mul_sum]
      have hcast : (∑ i : Fin m, (M j i : ℂ) * (u i : ℂ)) = 0 := by exact_mod_cast hsum_int
      rw [← hcast]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hu_eq i]; ring
    exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  have hM_kill_W : ∀ v ∈ W, ∀ j : Fin r, ∑ i : Fin m, (M j i : ℂ) * v i = 0 := fun v hv j ↦ by
    have hmem := hWspan hv
    clear hv
    induction hmem using Submodule.span_induction with
    | mem _ hy => rcases hy with ⟨s, rfl⟩; exact hv_kill s j
    | zero => simp
    | add _ _ _ _ h1 h2 =>
      simp_rw [Pi.add_apply, mul_add]; rw [Finset.sum_add_distrib, h1, h2, add_zero]
    | smul c _ _ h =>
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]; rw [← Finset.mul_sum, h, mul_zero]
  have hMa_zero : ∀ j : Fin r, ∑ i : Fin m, (M j i : R) * a i = 0 := fun j ↦
    hsep _ fun φ ↦ by
      rw [map_sum]; simp_rw [map_mul, map_intCast]
      exact hM_kill_W _ (Submodule.subset_span ⟨φ, rfl⟩) j
  let lift : Fin r → L := fun j ↦ (Submodule.mkQ_surjective L₀ (bQ j)).choose
  have hlift : ∀ j : Fin r, L₀.mkQ (lift j) = bQ j := fun j ↦
    (Submodule.mkQ_surjective L₀ (bQ j)).choose_spec
  let s : (L ⧸ L₀) →ₗ[ℤ] L := bQ.constr ℤ lift
  have hsec : ∀ x : L, x - s (L₀.mkQ x) ∈ L₀ := fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change L₀.mkQ (x - s (L₀.mkQ x)) = 0
    rw [map_sub, sub_eq_zero]
    have hcomp : L₀.mkQ.comp s = LinearMap.id := bQ.ext fun j ↦ by simp [s, hlift]
    exact (LinearMap.congr_fun hcomp (L₀.mkQ x)).symm
  have hd_split : d = ∑ i : Fin m, a i • QExpansion.map (Int.castRingHom R) (bL i - s (L₀.mkQ (bL i))).1 := by
    have hzero : ∑ i : Fin m, a i • QExpansion.map (Int.castRingHom R) (s (L₀.mkQ (bL i))).1 = 0 := by
      have hterm : ∀ i : Fin m, s (L₀.mkQ (bL i)) = ∑ j : Fin r, M j i • lift j := fun i ↦ by
        conv_lhs => rw [← bQ.sum_repr (L₀.mkQ (bL i))]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]; simp [s, M]
      have hexp : ∑ i : Fin m, a i • QExpansion.map (Int.castRingHom R) (s (L₀.mkQ (bL i))).1 =
          ∑ i : Fin m, ∑ j : Fin r, ((M j i : R) * a i) • QExpansion.map (Int.castRingHom R) (lift j).1 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hterm i, Submodule.coe_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, map_zsmul, ← Int.cast_smul_eq_zsmul R, smul_smul, mul_comm]
      rw [hexp, Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_smul, hMa_zero j, zero_smul]
    rw [hd_eq, ← sub_zero (∑ i : Fin m, _), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, ← map_sub]; rfl
  rw [hd_split]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hsec (bL i), rfl⟩)

end TotallyReal

/-! ### Nakayama surjectivity and `p ∈ Ring.jacobson O` for finite `ℤ_[p]`-DVRs -/

/-- If `U` is a bijection on a finitely generated `R`-module `M` and `a ∈ Ring.jacobson R`,
then `U ^ r - a • 1` is surjective on `M`. -/
theorem sub_smul_surjective_of_mem_jacobson {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] {U : Module.End R M} (hU : Function.Bijective U)
    {a : R} (ha : a ∈ Ring.jacobson R) (r : ℕ) :
    Function.Surjective (U ^ r - a • (1 : Module.End R M)) := by
  let eU : M ≃ₗ[R] M := LinearEquiv.ofBijective U hU
  let V : Module.End R M := eU.symm.toLinearMap
  have hUV : U * V = 1 := LinearMap.ext fun m ↦ eU.apply_symm_apply m
  have hUV_pow : ∀ n : ℕ, U ^ n * V ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ, mul_assoc, ← mul_assoc (U ^ n), ih, one_mul, hUV]
  have hU_pow_surj : ∀ n : ℕ, Function.Surjective (U ^ n) := fun n ↦ by
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih =>
      have : ⇑(U ^ (n + 1)) = ⇑U ∘ ⇑(U ^ n) := funext fun x ↦ by
        rw [pow_succ', mul_apply_eq_comp]; rfl
      rw [this]; exact hU.2.comp ih
  let Φ : Module.End R M := 1 - a • (V ^ r)
  have hle : (⊤ : Submodule R M) ≤ LinearMap.range Φ ⊔ Ideal.span {a} • (⊤ : Submodule R M) := by
    intro m _
    have hm : m = Φ m + a • ((V ^ r) m) := by simp [Φ]
    rw [hm]
    exact Submodule.add_mem_sup ⟨m, rfl⟩
      (Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton a)) trivial)
  have htop : (⊤ : Submodule R M) ≤ LinearMap.range Φ :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      ((Ideal.span_singleton_le_iff_mem _).mpr ha) hle
  have hΦ_surj : Function.Surjective Φ := LinearMap.range_eq_top.mp (top_le_iff.mp htop)
  have hfac : U ^ r - a • (1 : Module.End R M) = U ^ r * Φ := by
    simp [Φ, mul_sub, hUV_pow r]
  rw [hfac]
  exact (hU_pow_surj r).comp hΦ_surj

/-- For any finite `ℤ_[p]`-DVR `O`, `((p : ℕ) : O) ∈ Ring.jacobson O`. -/
theorem prime_mem_jacobson_of_finite_padic_dvr {p : ℕ} [Fact p.Prime]
    (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    ((p : ℕ) : O) ∈ Ring.jacobson O := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  obtain ⟨u, hu⟩ := hunit.exists_right_inv
  obtain ⟨f, hf_mon, hfu⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) u
  have hfu' : Polynomial.aeval u f = 0 := hfu
  let n := f.natDegree
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf_mon (Nat.eq_zero_of_le_zero h0)
    rw [hf1, map_one] at hfu'
    exact one_ne_zero hfu'
  let w : ℤ_[p] := ∑ i ∈ Finset.range n, f.coeff i * (p : ℤ_[p]) ^ (n - 1 - i)
  have hmap_zero : algebraMap ℤ_[p] O (1 + (p : ℤ_[p]) * w) = 0 := by
    have hmul : ((p : ℕ) : O) ^ n * Polynomial.aeval u f = 0 := by rw [hfu', mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hf_mon.coeff_natDegree, one_smul,
      mul_add, ← mul_pow, hu, one_pow, Finset.mul_sum] at hmul
    rw [map_add, map_one, map_mul, map_natCast, add_comm, ← hmul]; congr 1
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hsplit : n = (n - 1 - i) + 1 + i := by omega
    rw [map_mul, map_pow, map_natCast, Algebra.smul_def]
    calc ((p : ℕ) : O) * (algebraMap ℤ_[p] O (f.coeff i) * ((p : ℕ) : O) ^ (n - 1 - i))
        = algebraMap ℤ_[p] O (f.coeff i) * ((p : ℕ) : O) ^ ((n - 1 - i) + 1) * (((p : ℕ) : O) * u) ^ i := by
          rw [hu, one_pow, mul_one, pow_succ]; ring
      _ = ((p : ℕ) : O) ^ n * (algebraMap ℤ_[p] O (f.coeff i) * u ^ i) := by
          conv_rhs => rw [hsplit, pow_add, pow_add]
          rw [mul_pow, pow_one, pow_succ]; ring
  have hp_nonunit : ¬ IsUnit (p : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_p]
    have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    exact (inv_lt_one_of_one_lt₀ hp1).ne
  have hp_max : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.mem_maximalIdeal _).mpr hp_nonunit
  have h1pw_unit : IsUnit (1 + (p : ℤ_[p]) * w) := by
    by_contra hnu
    have hmem : 1 + (p : ℤ_[p]) * w ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hpw : (p : ℤ_[p]) * w ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      Ideal.mul_mem_right w _ hp_max
    have h1 : (1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      simpa using (IsLocalRing.maximalIdeal ℤ_[p]).sub_mem hmem hpw
    exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  exact not_isUnit_zero (hmap_zero ▸ h1pw_unit.map (algebraMap ℤ_[p] O))

end Lib.HilbertModularForms
