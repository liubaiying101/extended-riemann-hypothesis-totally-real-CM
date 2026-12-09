module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneFiveTorsion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Algebraic Helpers for `X₁(M')_O` Cusp Charts

Reusable ring-theoretic lemmas for cusp affine charts:
- `module_finite_localization_away`: localization of a finite `P`-algebra `D` away from `toD g`
- `locallyOfFinitePresentation_of_finite_away`: `Spec.algebraMap O B` locally of finite pres.
- `algebra_etale_of_yOneFive`, `module_finite_of_yOneFive`: transfer along `yOneFiveRing O ≃ₐ[O] Rf`
- `isLocalization_away_double`: iterated away localization at `d ^ a * f_d ^ b`
- `isIntegralClosure_cuspChart`: `IsIntegralClosure B R Y` via `xOneField O M'`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

lemma module_finite_localization_away {P D : Type} [CommRing P] [CommRing D]
    (toD : P →+* D) (hfin : toD.Finite) (g : P) :
    let R := Localization.Away g
    let B := Localization.Away (toD g)
    let toB : R →+* B := IsLocalization.Away.map R B toD g
    letI := toB.toAlgebra
    Module.Finite R B := by
  classical
  intro R B toB
  let : Algebra P D := toD.toAlgebra
  have hfin_alg : Module.Finite P D := hfin
  obtain ⟨s, hs⟩ := hfin_alg.fg_top
  let := toB.toAlgebra
  refine ⟨⟨s.image (algebraMap D B), eq_top_iff.mpr fun b hb ↦ ?_⟩⟩
  obtain ⟨k, d, hd⟩ := IsLocalization.Away.surj (toD g) b
  have hd_mem : d ∈ Submodule.span P (s : Set D) := hs ▸ Submodule.mem_top
  let invG : R := IsLocalization.mk' R 1 (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)
  have hinv : invG * algebraMap P R g = 1 := by
    simp [invG]
  have htoB_eq : ∀ r : P, toB (algebraMap P R r) = algebraMap D B (toD r) := fun r ↦ by
    dsimp [toB, IsLocalization.Away.map]
    exact IsLocalization.map_eq _ r
  have hb_eq : b = (invG ^ k : R) • algebraMap D B d := by
    have hmul : algebraMap D B (toD g) = algebraMap R B (algebraMap P R g) :=
      (htoB_eq g).symm
    have hpow : algebraMap D B (toD g) ^ k * algebraMap R B (invG ^ k) = 1 := by
      rw [hmul, ← map_pow, ← map_mul, ← mul_pow, mul_comm, hinv, one_pow, map_one]
    calc
      b = b * (algebraMap D B (toD g) ^ k * algebraMap R B (invG ^ k)) := by rw [hpow, mul_one]
      _ = (b * algebraMap D B (toD g) ^ k) * algebraMap R B (invG ^ k) := by ring
      _ = algebraMap D B d * algebraMap R B (invG ^ k) := by rw [hd]
      _ = (invG ^ k : R) • algebraMap D B d := by rw [Algebra.smul_def, mul_comm]
  rw [hb_eq]
  refine Submodule.smul_mem _ _ ?_
  suffices hspan : algebraMap D B d ∈ Submodule.span R (Finset.image (algebraMap D B) s : Set B) from
    hspan
  clear hb hd hb_eq b k
  induction hd_mem using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  | zero => simp
  | add x y _ _ hx hy => simpa [map_add] using Submodule.add_mem _ hx hy
  | smul r x _ hx =>
      have hcompat : algebraMap D B (r • x) = algebraMap P R r • algebraMap D B x := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        change algebraMap D B (toD r) * algebraMap D B x = toB (algebraMap P R r) * algebraMap D B x
        rw [htoB_eq r]
      rw [hcompat]
      exact Submodule.smul_mem _ _ hx

lemma locallyOfFinitePresentation_of_finite_away (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (g : O[X]) (B : Type) [CommRing B] [Algebra O B]
    (toB : Localization.Away g →+* B)
    (htower : toB.comp (algebraMap O (Localization.Away g)) = algebraMap O B)
    (hfin : letI := toB.toAlgebra; Module.Finite (Localization.Away g) B) :
    LocallyOfFinitePresentation (Spec.algebraMap O B) := by
  let : Algebra (Localization.Away g) B := toB.toAlgebra
  have : IsScalarTower O (Localization.Away g) B :=
    IsScalarTower.of_algebraMap_eq (fun r ↦ (RingHom.congr_fun htower r).symm)
  have hft_R : Algebra.FiniteType O (Localization.Away g) :=
    Algebra.FiniteType.trans (R := O) (S := O[X]) (A := Localization.Away g)
      inferInstance inferInstance
  have hft_B : Algebra.FiniteType (Localization.Away g) B := RingHom.Finite.finiteType hfin
  have hft_OB : Algebra.FiniteType O B :=
    Algebra.FiniteType.trans (R := O) (S := Localization.Away g) (A := B) hft_R hft_B
  have hfp_OB : Algebra.FinitePresentation O B :=
    Algebra.FinitePresentation.of_finiteType.mp hft_OB
  exact (LocallyOfFinitePresentation.SpecMap_iff (CommRingCat.ofHom (algebraMap O B))).mpr
    (RingHom.finitePresentation_algebraMap.mpr hfp_OB)

lemma algebra_etale_of_yOneFive {O Rf Y : Type} [CommRing O] [CommRing Rf] [CommRing Y]
    [Algebra O Rf] [Algebra O Y] (e : yOneFiveRing O ≃ₐ[O] Rf)
    (toY : yOneFiveRing O →+* Y) (het : letI := toY.toAlgebra; Algebra.Etale (yOneFiveRing O) Y)
    (toRfY : Rf →+* Y) (hcompat : toRfY.comp e.toRingHom = toY) :
    letI := toRfY.toAlgebra; Algebra.Etale Rf Y := by
  let := toRfY.toAlgebra
  let : Algebra Rf (yOneFiveRing O) := e.symm.toRingHom.toAlgebra
  have : Algebra.Etale Rf (yOneFiveRing O) :=
    RingHom.etale_algebraMap.mp (RingHom.Etale.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
  let : Algebra (yOneFiveRing O) Y := toY.toAlgebra
  have : IsScalarTower Rf (yOneFiveRing O) Y := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change toRfY r = toY (e.symm r)
    rw [← hcompat, RingHom.comp_apply]
    exact congrArg toRfY (e.apply_symm_apply r).symm
  exact Algebra.Etale.comp Rf (yOneFiveRing O) Y

lemma module_finite_of_yOneFive {O Rf Y : Type} [CommRing O] [CommRing Rf] [CommRing Y]
    [Algebra O Rf] [Algebra O Y] (e : yOneFiveRing O ≃ₐ[O] Rf)
    (toY : yOneFiveRing O →+* Y) (hfin : letI := toY.toAlgebra; Module.Finite (yOneFiveRing O) Y)
    (toRfY : Rf →+* Y) (hcompat : toRfY.comp e.toRingHom = toY) :
    letI := toRfY.toAlgebra; Module.Finite Rf Y := by
  let := toRfY.toAlgebra
  have hfin_hom : toY.Finite := by let := toY.toAlgebra; exact hfin
  rw [← hcompat] at hfin_hom
  have hcomp := hfin_hom.comp (RingHom.Finite.of_surjective (e.symm.toRingHom) e.symm.surjective)
  have hring : (toRfY.comp e.toRingHom).comp e.symm.toRingHom = toRfY := by ext x; simp
  rw [hring] at hcomp
  exact hcomp

lemma isLocalization_away_double {D Y : Type} [CommRing D] [IsDomain D] [CommRing Y] [IsDomain Y]
    (toY : D →+* Y) (d f_d : D) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlocY : letI := toY.toAlgebra; IsLocalization.Away (d ^ a * f_d ^ b) Y)
    (B : Type) [CommRing B] [Algebra D B] [IsLocalization.Away d B] :
    letI : Algebra D Y := toY.toAlgebra
    let hu : IsUnit (toY d) :=
      isUnit_of_dvd_unit (map_dvd toY (dvd_mul_of_dvd_left (dvd_pow_self d (by omega)) _))
        (IsLocalization.Away.algebraMap_isUnit (S := Y) (d ^ a * f_d ^ b))
    let toBY : B →+* Y := IsLocalization.Away.lift (g := toY) d hu
    letI := toBY.toAlgebra
    IsLocalization.Away (algebraMap D B f_d) Y := by
  let : Algebra D Y := toY.toAlgebra
  intro hu toBY
  let : Algebra B Y := toBY.toAlgebra
  have hf_unit : IsUnit (toBY (algebraMap D B f_d)) := by
    rw [IsLocalization.Away.lift_eq]
    exact isUnit_of_dvd_unit (map_dvd toY (dvd_mul_of_dvd_right (dvd_pow_self f_d (by omega)) _))
      (IsLocalization.Away.algebraMap_isUnit (S := Y) (d ^ a * f_d ^ b))
  refine IsLocalization.Away.mk (algebraMap D B f_d) hf_unit (fun y ↦ ?_) (fun x₁ x₂ hx ↦ ?_)
  · obtain ⟨k, c, hc⟩ := IsLocalization.Away.surj (d ^ a * f_d ^ b) y
    change y * toY (d ^ a * f_d ^ b) ^ k = toY c at hc
    let dak : Submonoid.powers d := ⟨d ^ (a * k), ⟨a * k, rfl⟩⟩
    refine ⟨b * k, IsLocalization.mk' B c dak, ?_⟩
    have hmk : algebraMap D B c = IsLocalization.mk' B c dak * algebraMap D B (d ^ (a * k)) := by
      rw [mul_comm]; exact (IsLocalization.mk'_spec' B c dak).symm
    have hmul := congrArg toBY hmk
    simp only [toBY, map_mul, IsLocalization.Away.lift_eq] at hmul
    have hpow : toBY (algebraMap D B f_d) ^ (b * k) = toY f_d ^ (b * k) := by
      simp [toBY, IsLocalization.Away.lift_eq]
    have hinv : toY (d ^ (a * k)) * (↑hu.unit⁻¹ : Y) ^ (a * k) = 1 := by
      rw [map_pow, ← mul_pow]; simp
    change y * toBY (algebraMap D B f_d) ^ (b * k) = toBY (IsLocalization.mk' B c dak)
    rw [hpow]
    calc
      y * toY f_d ^ (b * k)
        = (y * toY f_d ^ (b * k)) * (toY (d ^ (a * k)) * (↑hu.unit⁻¹ : Y) ^ (a * k)) := by
          rw [hinv, mul_one]
      _ = (y * toY (d ^ a * f_d ^ b) ^ k) * (↑hu.unit⁻¹ : Y) ^ (a * k) := by
          rw [map_mul, map_pow, map_pow, map_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ = toY c * (↑hu.unit⁻¹ : Y) ^ (a * k) := by rw [hc]
      _ = (toBY (IsLocalization.mk' B c dak) * toY (d ^ (a * k))) * (↑hu.unit⁻¹ : Y) ^ (a * k) := by
          rw [hmul]
      _ = toBY (IsLocalization.mk' B c dak) * (toY (d ^ (a * k)) * (↑hu.unit⁻¹ : Y) ^ (a * k)) := by
          ring
      _ = toBY (IsLocalization.mk' B c dak) := by rw [hinv, mul_one]
  · obtain ⟨k₁, c₁, hc₁⟩ := IsLocalization.Away.surj d x₁
    obtain ⟨k₂, c₂, hc₂⟩ := IsLocalization.Away.surj d x₂
    have hY_eq : toY (c₁ * d ^ k₂) = toY (c₂ * d ^ k₁) := by
      have h1 : toBY x₁ * toY d ^ k₁ = toY c₁ := by
        simpa [toBY, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg toBY hc₁
      have h2 : toBY x₂ * toY d ^ k₂ = toY c₂ := by
        simpa [toBY, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg toBY hc₂
      simp only [map_mul, map_pow]
      have hx' : toBY x₁ = toBY x₂ := hx
      linear_combination toY d ^ k₂ * h1.symm + toY d ^ k₁ * h2 + toY d ^ k₁ * toY d ^ k₂ * hx'
    obtain ⟨⟨z, hm⟩, hk⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (d ^ a * f_d ^ b)) (S := Y) hY_eq
    rcases (Submonoid.mem_powers_iff z _).mp hm with ⟨m, rfl⟩
    change (d ^ a * f_d ^ b) ^ m * (c₁ * d ^ k₂) = (d ^ a * f_d ^ b) ^ m * (c₂ * d ^ k₁) at hk
    refine ⟨b * m, ?_⟩
    have hB_eq := congrArg (algebraMap D B) hk
    simp only [map_mul, map_pow] at hB_eq
    have hd_unit : IsUnit (algebraMap D B d) := IsLocalization.Away.algebraMap_isUnit (S := B) d
    have hkill : (x₁ - x₂) * algebraMap D B f_d ^ (b * m) *
        algebraMap D B d ^ (k₁ + k₂ + a * m) = 0 := by
      have hexp1 : algebraMap D B d ^ (k₁ + k₂ + a * m) =
          algebraMap D B d ^ k₁ * algebraMap D B d ^ k₂ * algebraMap D B d ^ (a * m) := by
        rw [← pow_add, ← pow_add]
      rw [mul_pow, ← pow_mul, ← pow_mul] at hB_eq
      rw [hexp1]
      linear_combination
        (algebraMap D B d ^ k₂ * algebraMap D B d ^ (a * m) * algebraMap D B f_d ^ (b * m)) * hc₁ -
        (algebraMap D B d ^ k₁ * algebraMap D B d ^ (a * m) * algebraMap D B f_d ^ (b * m)) * hc₂ +
        hB_eq
    have hzero : (x₁ - x₂) * algebraMap D B f_d ^ (b * m) = 0 :=
      (hd_unit.pow _).mul_right_cancel (by simpa [zero_mul] using hkill)
    simpa [sub_mul, sub_eq_zero, map_pow, mul_comm] using hzero

lemma isIntegralClosure_cuspChart {O K Y D : Type} [CommRing O] [Field K] [CommRing Y] [IsDomain Y]
    [Algebra Y K] [IsFractionRing Y K] [CommRing D] [IsDomain D]
    (valD : D →+* K) (hvalD_inj : Function.Injective valD)
    (toField : O[X] →+* K)
    (hD_closed : ∀ z : K, (letI := toField.toAlgebra; IsIntegral O[X] z) → ∃ c : D, valD c = z)
    (toD : O[X] →+* D) (htoD : ∀ p, valD (toD p) = toField p)
    (g : O[X]) (hg_nz : toD g ≠ 0)
    (B : Type) [CommRing B] [Algebra D B] [IsLocalization.Away (toD g) B]
    (toY : B →+* Y)
    (htoY_compat : ∀ c : D, algebraMap Y K (toY (algebraMap D B c)) = valD c)
    (R : Type) [CommRing R] [Algebra O[X] R] [IsLocalization.Away g R]
    (toB : R →+* B) (htoB : ∀ p : O[X], toB (algebraMap O[X] R p) = algebraMap D B (toD p))
    (toRY : R →+* Y) (htower : toY.comp toB = toRY)
    (hfin_RB : letI := toB.toAlgebra; Module.Finite R B) :
    letI := toRY.toAlgebra
    letI := toY.toAlgebra
    IsIntegralClosure B R Y := by
  let := toRY.toAlgebra
  let := toY.toAlgebra
  have hB_dom : IsDomain B :=
    IsLocalization.isDomain_of_le_nonZeroDivisors B
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_nz))
  have hdg_nz : valD (toD g) ≠ 0 := fun h ↦ hg_nz (hvalD_inj (by simpa using h))
  have hinj_DB : Function.Injective (algebraMap D B) :=
    IsLocalization.injective B (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_nz))
  let valB : B →+* K := IsLocalization.Away.lift (g := valD) (toD g) (IsUnit.mk0 (valD (toD g)) hdg_nz)
  have hvalB_eq : ∀ y : B, algebraMap Y K (toY y) = valB y := fun y ↦ by
    obtain ⟨k, c, hc⟩ := IsLocalization.Away.surj (toD g) y
    have h1 := congrArg (fun z ↦ algebraMap Y K (toY z)) hc
    simp only [map_mul, map_pow, htoY_compat] at h1
    have h2 := congrArg valB hc
    simp only [map_mul, map_pow, valB, IsLocalization.Away.lift_eq] at h2
    exact mul_right_cancel₀ (pow_ne_zero k hdg_nz) (h1.trans h2.symm)
  have hvalB_inj : Function.Injective valB := fun y₁ y₂ h ↦ by
    obtain ⟨k₁, c₁, hc₁⟩ := IsLocalization.Away.surj (toD g) y₁
    obtain ⟨k₂, c₂, hc₂⟩ := IsLocalization.Away.surj (toD g) y₂
    have hy₁ : valB y₁ * valD (toD g) ^ k₁ = valD c₁ := by
      simpa [valB, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg valB hc₁
    have hy₂ : valB y₂ * valD (toD g) ^ k₂ = valD c₂ := by
      simpa [valB, map_mul, map_pow, IsLocalization.Away.lift_eq] using congrArg valB hc₂
    have hcD : c₁ * toD g ^ k₂ = c₂ * toD g ^ k₁ := hvalD_inj <| by
      simp only [map_mul, map_pow]
      linear_combination (valD (toD g) ^ k₂) * hy₁.symm + (valD (toD g) ^ k₁) * hy₂ +
        (valD (toD g) ^ k₁ * valD (toD g) ^ k₂) * h
    have hcB := congrArg (algebraMap D B) hcD
    simp only [map_mul, map_pow] at hcB
    have hunitB : algebraMap D B (toD g) ≠ 0 := fun h0 ↦ hg_nz (hinj_DB (by simpa using h0))
    have hzero : (y₁ - y₂) * (algebraMap D B (toD g) ^ k₁ * algebraMap D B (toD g) ^ k₂) = 0 := by
      linear_combination (algebraMap D B (toD g) ^ k₂) * hc₁ - (algebraMap D B (toD g) ^ k₁) * hc₂ + hcB
    exact sub_eq_zero.mp (mul_eq_zero.mp hzero |>.resolve_right
      (mul_ne_zero (pow_ne_zero k₁ hunitB) (pow_ne_zero k₂ hunitB)))
  refine ⟨fun y₁ y₂ h ↦ ?_, fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · change toY y₁ = toY y₂ at h
    exact hvalB_inj (by rw [← hvalB_eq, ← hvalB_eq, h])
  · obtain ⟨p, hp_monic, hp_eval⟩ := hx
    set n := p.natDegree
    have hsurj : ∀ i : ℕ, ∃ k : ℕ, ∃ a : O[X],
        p.coeff i * algebraMap O[X] R g ^ k = algebraMap O[X] R a := fun i ↦ by
      obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj g (p.coeff i)
      exact ⟨k, a, ha⟩
    let k_fn : ℕ → ℕ := fun i ↦ Classical.choose (hsurj i)
    let a_fn : ℕ → O[X] := fun i ↦ Classical.choose (Classical.choose_spec (hsurj i))
    have ha_eq : ∀ i, p.coeff i * algebraMap O[X] R g ^ k_fn i = algebraMap O[X] R (a_fn i) :=
      fun i ↦ Classical.choose_spec (Classical.choose_spec (hsurj i))
    let K_exp : ℕ := (Finset.range n).sup k_fn
    have hk_le : ∀ i ∈ Finset.range n, k_fn i ≤ K_exp := fun i hi ↦ Finset.le_sup hi
    have : Nontrivial O[X] := RingHom.domain_nontrivial toField
    let := toField.toAlgebra
    let q : (O[X])[X] :=
      Polynomial.X ^ n + ∑ i ∈ Finset.range n,
        Polynomial.C (a_fn i * g ^ (K_exp * (n - i) - k_fn i)) * Polynomial.X ^ i
    have hq_monic : q.Monic := by
      have hdeg_lt : (∑ i ∈ Finset.range n,
          Polynomial.C (a_fn i * g ^ (K_exp * (n - i) - k_fn i)) * Polynomial.X ^ i).degree <
            (n : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
        · simp [hn0]
        · refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr ?_
          intro i hi
          exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
            (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
      exact (Polynomial.monic_X_pow n).add_of_left
        ((@Polynomial.degree_X_pow O[X] _ _ n).symm ▸ hdeg_lt)
    have hR_poly : ∀ q0 : O[X], algebraMap Y K (toRY (algebraMap O[X] R q0)) = toField q0 := fun q0 ↦ by
      rw [← htower, RingHom.comp_apply, hvalB_eq, htoB, IsLocalization.Away.lift_eq, htoD]
    have hxK_sum : algebraMap Y K x ^ n + ∑ i ∈ Finset.range n,
        algebraMap Y K (toRY (p.coeff i)) * algebraMap Y K x ^ i = 0 := by
      have hp0 := congrArg (algebraMap Y K) hp_eval
      rw [Polynomial.eval₂_eq_sum_range] at hp0
      simp only [RingHom.algebraMap_toAlgebra] at hp0
      have hp1 : algebraMap Y K (∑ i ∈ Finset.range (n + 1), toRY (p.coeff i) * x ^ i) = 0 := by
        simpa [n] using hp0
      rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, map_one, one_mul, add_comm] at hp1
      simpa [map_add, map_sum, map_mul, map_pow] using hp1
    have hscale := congrArg (fun z ↦ toField g ^ (K_exp * n) * z) hxK_sum
    rw [mul_zero, mul_add, Finset.mul_sum] at hscale
    have hlead : toField g ^ (K_exp * n) * algebraMap Y K x ^ n =
        (toField g ^ K_exp * algebraMap Y K x) ^ n := by rw [mul_pow, ← pow_mul, mul_comm K_exp n]
    have hterms : ∀ i ∈ Finset.range n,
        toField g ^ (K_exp * n) * (algebraMap Y K (toRY (p.coeff i)) * algebraMap Y K x ^ i) =
          toField (a_fn i * g ^ (K_exp * (n - i) - k_fn i)) *
            (toField g ^ K_exp * algebraMap Y K x) ^ i := by
      intro i hi
      have hi_lt : i < n := Finset.mem_range.mp hi
      have hk_le_mul : k_fn i ≤ K_exp * (n - i) :=
        (hk_le i hi).trans (Nat.le_mul_of_pos_right K_exp (Nat.sub_pos_of_lt hi_lt))
      have hsc := congrArg (fun r ↦ algebraMap Y K (toRY r)) (ha_eq i)
      simp only [map_mul, map_pow, hR_poly] at hsc
      have hexp : K_exp * n = K_exp * (n - i) + K_exp * i := by
        rw [← mul_add, Nat.sub_add_cancel hi_lt.le]
      have hsplit : toField g ^ (K_exp * (n - i)) =
          toField g ^ k_fn i * toField g ^ (K_exp * (n - i) - k_fn i) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le_mul]
      rw [hexp, pow_add, hsplit, map_mul, map_pow, mul_pow, ← pow_mul]
      calc
        toField g ^ k_fn i * toField g ^ (K_exp * (n - i) - k_fn i) * toField g ^ (K_exp * i) *
            (algebraMap Y K (toRY (p.coeff i)) * algebraMap Y K x ^ i)
          = toField g ^ (K_exp * (n - i) - k_fn i) *
              (algebraMap Y K (toRY (p.coeff i)) * toField g ^ k_fn i) *
              (toField g ^ (i * K_exp) * algebraMap Y K x ^ i) := by rw [mul_comm K_exp i]; ring
        _ = toField (a_fn i) * toField g ^ (K_exp * (n - i) - k_fn i) *
              (toField g ^ (K_exp * i) * algebraMap Y K x ^ i) := by
            rw [hsc, mul_comm (toField (a_fn i)), mul_comm i K_exp]
    rw [hlead, Finset.sum_congr rfl hterms] at hscale
    have hq_eval : Polynomial.aeval (toField g ^ K_exp * algebraMap Y K x) q = 0 := by
      simp only [q, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      change (toField g ^ K_exp * algebraMap Y K x) ^ n + ∑ i ∈ Finset.range n,
          toField (a_fn i) * toField g ^ (K_exp * (n - i) - k_fn i) *
            (toField g ^ K_exp * algebraMap Y K x) ^ i = 0
      simpa only [map_mul, map_pow] using hscale
    obtain ⟨c, hc⟩ := hD_closed _ ⟨q, hq_monic, hq_eval⟩
    let dgK : Submonoid.powers (toD g) := ⟨toD g ^ K_exp, ⟨K_exp, rfl⟩⟩
    refine ⟨IsLocalization.mk' B c dgK, IsFractionRing.injective Y K ?_⟩
    have hmk : toY (IsLocalization.mk' B c dgK) * toY (algebraMap D B (toD g ^ K_exp)) =
        toY (algebraMap D B c) := by
      rw [← map_mul]; exact congrArg toY (by rw [mul_comm]; exact IsLocalization.mk'_spec' B c dgK)
    have hmkK := congrArg (algebraMap Y K) hmk
    rw [map_mul, htoY_compat, map_pow, htoY_compat, htoD, hc] at hmkK
    change algebraMap Y K (toY (IsLocalization.mk' B c dgK)) = algebraMap Y K x
    exact mul_right_cancel₀ (pow_ne_zero K_exp (fun h ↦ hdg_nz (by simpa [htoD] using h)))
      (by rw [hmkK, mul_comm (toField g ^ K_exp)])
  · rintro ⟨y, rfl⟩
    let := toB.toAlgebra
    let hy_int : IsIntegral R y := Algebra.IsIntegral.isIntegral y
    exact hy_int.map
      (AlgHom.mk' toY fun r x ↦ by
        change toY (toB r * x) = toRY r * toY x
        rw [map_mul, ← htower, RingHom.comp_apply])

end Lib.HilbertModularForms.Geometry.Classical.X1
