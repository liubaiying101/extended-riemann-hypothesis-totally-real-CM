module

public import Lib.BrumerStark.ClassNumber.FixedField
public import Lib.BrumerStark.ClassNumber.RayClassExtTower
import Lib.Adelic.Adeles.Basic
import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Star.Basic

/-!
# Injectivity of Ideal Extension on Minus Parts (DK Lemma 5.6)

For a CM subfield `K = H^N` (`c ∉ N`) of the CM abelian extension `H / F`, `ℓ` odd, and `T`
satisfying Condition (1), the extension map `Cl^T(K) → Cl^T(H)` is injective on the `ℓ`-primary
minus part (Dasgupta–Kakde (2023), Lemma 5.6: on the minus side generators of principal ideals are
unique since units congruent to `1` mod `T` with all archimedean absolute values `1` are trivial).
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum TauCeti.GlobalNumberFields
open scoped NumberField IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

private lemma mul_sub_one_mem {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a - 1 ∈ I) (hb : b - 1 ∈ I) : a * b - 1 ∈ I := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact I.add_mem (I.mul_mem_left a hb) ha

private lemma left_sub_one_mem_of_mul {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (hab : a * b - 1 ∈ I) (hb : b - 1 ∈ I) : a - 1 ∈ I := by
  rw [show a - 1 = (a * b - 1) - a * (b - 1) by ring]
  exact I.sub_mem hab (I.mul_mem_left a hb)

/-- **Minus-part capitulation is trivial.** If `x ∈ Cl^T(K)` is `ℓ`-primary (`ℓ` odd), inverted by
complex conjugation, and becomes trivial in `Cl^T(H)`, then `x = 1`.

Proof sketch: `y := x ^ ((ℓ^n + 1) / 2)` has `y² = x` and `c y = y⁻¹`, so `x = y^{1-c}`; represent
`y` by `b` and `x` by `b / c(b)`. If `b 𝓞_H / c(b) 𝓞_H = (β)` with `β ≡ 1 mod 𝔪_T`, then
`ε := β c(β)` is a unit `≡ 1 mod 𝔪_T` and `δ := β / c(β) = β² / ε` has `|δ|_v = 1` at all
archimedean `v`. For `σ ∈ Gal(H/K)`, `σ(δ)/δ` is a unit of absolute value `1` everywhere, hence a
root of unity (`NumberField.Units.mem_torsion`), `≡ 1 mod 𝔪_T`, hence `1` by `hT_cond1`; so
`δ ∈ K`, `δ ≡ 1 mod 𝔪_T(K)` and `(b / c(b))² 𝓞_K = (δ)`, i.e. `x² = 1`. As `ℓ` is odd, `x = 1`. -/
theorem rayClassExtTower_eq_one_of_minus
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (N : Subgroup (H ≃ₐ[F] H)) (hcN : cmConjAut F H ∉ N)
    (x : letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
      RayClassGroup (smoothingModulusT F (IntermediateField.fixedField N) T))
    (hx_ℓ : ∃ n : ℕ, x ^ (ℓ ^ n) = 1)
    (hx_minus :
      letI : NumberField (IntermediateField.fixedField N) := NumberField.of_intermediateField _
      letI : IsAbelianGalois F (IntermediateField.fixedField N) := IsAbelianGalois.tower_bot F _ H
      letI : NumberField.IsCMField (IntermediateField.fixedField N) := isCMField_fixedField N hcN
      rayClassAutT T (cmConjAut F (IntermediateField.fixedField N)) x = x⁻¹)
    (hx : rayClassExtTower F H (IntermediateField.fixedField N) T x = 1) :
    x = 1 := by
  classical
  let K := IntermediateField.fixedField N
  let _ : NumberField K := NumberField.of_intermediateField _
  let _ : IsAbelianGalois F K := IsAbelianGalois.tower_bot F _ H
  let _ : NumberField.IsCMField K := isCMField_fixedField N hcN
  obtain ⟨n, hn⟩ := hx_ℓ
  have hodd : Odd (ℓ ^ n) := ((Fact.out : ℓ.Prime).odd_of_ne_two hℓ).pow
  let k : ℕ := (ℓ ^ n + 1) / 2
  have hk : 2 * k = ℓ ^ n + 1 := Nat.mul_div_cancel' (hodd.add_odd odd_one).two_dvd
  let y := x ^ k
  have hy2 : y ^ 2 = x := by
    rw [← pow_mul, mul_comm k 2, hk, pow_succ, hn, one_mul]
  have hy_minus : rayClassAutT T (cmConjAut F K) y = y⁻¹ := by
    rw [map_pow, hx_minus, inv_pow]
  obtain ⟨J, hJ⟩ := idealClass_surjective (smoothingModulusT F K T) y
  let cK := cmConjAut F K
  let J_bar := mapIntegralIdealsPrimeToT T cK J
  have hJ_bar : idealClass (smoothingModulusT F K T) J_bar = y⁻¹ := by
    rw [← hy_minus, ← hJ, rayClassAutT_idealClass]
  have hJJ_bar : idealClass (smoothingModulusT F K T) (J * J_bar) = 1 := by
    rw [map_mul, hJ, hJ_bar, mul_inv_cancel]
  obtain ⟨α, hα1, -, hspanα⟩ := (idealClass_eq_one_iff_exists_generator (J * J_bar)).mp hJJ_bar
  have hxJ : idealClass (smoothingModulusT F K T) (J ^ 2) = x := by
    rw [map_pow, hJ, hy2]
  have hext : idealClass (smoothingModulusT F H T) (mapIntegralIdealsExt F H K T (J ^ 2)) = 1 := by
    rw [← rayClassExtTower_idealClass, hxJ, hx]
  obtain ⟨γ, hγ1, -, hspanγ⟩ :=
    (idealClass_eq_one_iff_exists_generator (mapIntegralIdealsExt F H K T (J ^ 2))).mp hext
  let ι : 𝓞 K →+* 𝓞 H := algebraMap (𝓞 K) (𝓞 H)
  let cH := cmConjAut F H
  let eH := RingOfIntegers.mapRingEquiv cH.toRingEquiv
  let eK := RingOfIntegers.mapRingEquiv cK.toRingEquiv
  have hconj_map : ∀ z : 𝓞 K, eH (ι z) = ι (eK z) := fun z ↦ by
    apply RingOfIntegers.ext
    change cH (algebraMap K H (z : K)) = algebraMap K H (cK (z : K))
    have h1 := AlgEquiv.restrictNormal_commutes cH K (z : K)
    have h2 : AlgEquiv.restrictNormal cH K = cK := by
      change AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K (cmConjAut F H) = cmConjAut F K
      exact restrictNormal_cmConjAut_fixedField N hcN
    rw [h2] at h1
    exact h1.symm
  have hγ_span : Ideal.span {γ} = (J ^ 2).1.map ι := hspanγ.symm
  have heHγ_span : Ideal.span {eH γ} = (J_bar ^ 2).1.map ι := by
    rw [← Set.image_singleton, ← Ideal.map_span, hγ_span]
    change Ideal.map eH.toRingHom (Ideal.map ι ↑(J ^ 2)) = Ideal.map ι ↑(J_bar ^ 2)
    rw [Ideal.map_map, show eH.toRingHom.comp ι = ι.comp eK.toRingHom from RingHom.ext hconj_map,
      ← Ideal.map_map]
    congr 1
    change Ideal.map eK.toRingHom (J.1 ^ 2) = J_bar.1 ^ 2
    rw [Ideal.map_pow]
    rfl
  have hprod_span : Ideal.span {γ * eH γ} = Ideal.span {ι α ^ 2} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hγ_span, heHγ_span, ← Ideal.map_mul]
    rw [show (J ^ 2).1 * (J_bar ^ 2).1 = (J * J_bar).1 ^ 2 by
      change J.1 ^ 2 * J_bar.1 ^ 2 = (J.1 * J_bar.1) ^ 2; ring]
    rw [hspanα, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hbot : (mapIntegralIdealsExt F H K T (J ^ 2)).1 = ⊥ := by
      rw [hspanγ, h0, Ideal.span_singleton_zero]
    exact (Modulus.isCoprimeTo_iff_sup_eq_top.mp
      (Modulus.mem_integralIdealsPrimeTo.mp (mapIntegralIdealsExt F H K T (J ^ 2)).2)).1 hbot
  obtain ⟨ε, hε⟩ := Ideal.span_singleton_eq_span_singleton.mp hprod_span.symm
  have hε_eq : γ * eH γ = (ε : 𝓞 H) * ι α ^ 2 := by
    rw [← hε, mul_comm]
  have heHγ1 : eH γ - 1 ∈ (smoothingModulusT F H T).finitePart := by
    rw [← map_ringOfIntegers_smoothingModulusT T cH, ← map_one eH, ← map_sub]
    exact Ideal.mem_map_of_mem eH.toRingHom hγ1
  have hια1 : ι α - 1 ∈ (smoothingModulusT F H T).finitePart := by
    rw [rayIdealT_tower_eq_map F H K T, ← map_one ι, ← map_sub]
    exact Ideal.mem_map_of_mem ι hα1
  have hε_mem : ε ∈ smoothUnitsT F H T := by
    rw [mem_smoothUnitsT_iff]
    refine left_sub_one_mem_of_mul ?_ (mul_sub_one_mem hια1 hια1)
    rw [← pow_two, ← hε_eq]
    exact mul_sub_one_mem hγ1 heHγ1
  have hε_inv_sub : ((ε⁻¹ : (𝓞 H)ˣ) : 𝓞 H) - 1 ∈ (smoothingModulusT F H T).finitePart :=
    (mem_smoothUnitsT_iff F H T ε⁻¹).mp ((smoothUnitsT F H T).inv_mem hε_mem)
  let δ : H := (γ : H) / cH (γ : H)
  have hcHγ_ne : cH (γ : H) ≠ 0 :=
    (map_ne_zero cH).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hγ_ne)
  have hδ_mem : δ ∈ K := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g hg
    let eg := RingOfIntegers.mapRingEquiv g.toRingEquiv
    have heg_map : ∀ z : 𝓞 K, eg (ι z) = ι z := fun z ↦ by
      apply RingOfIntegers.ext
      exact (z : K).2 ⟨g, hg⟩
    have hegγ_span : Ideal.span {eg γ} = Ideal.span {γ} := by
      rw [← Set.image_singleton, ← Ideal.map_span, hγ_span]
      change Ideal.map eg.toRingHom (Ideal.map ι ↑(J ^ 2)) = Ideal.map ι ↑(J ^ 2)
      rw [Ideal.map_map, show eg.toRingHom.comp ι = ι from RingHom.ext heg_map]
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hegγ_span.symm
    have hu_eq : eg γ = (u : 𝓞 H) * γ := by rw [← hu, mul_comm]
    have hegγ1 : eg γ - 1 ∈ (smoothingModulusT F H T).finitePart := by
      rw [← map_ringOfIntegers_smoothingModulusT T g, ← map_one eg, ← map_sub]
      exact Ideal.mem_map_of_mem eg.toRingHom hγ1
    have hu_mem : u ∈ smoothUnitsT F H T := by
      rw [mem_smoothUnitsT_iff]
      exact left_sub_one_mem_of_mul (hu_eq ▸ hegγ1) hγ1
    let u_conj : (𝓞 H)ˣ := Units.map eH.toMonoidHom u
    have hu_conj_mem : u_conj ∈ smoothUnitsT F H T := by
      rw [mem_smoothUnitsT_iff]
      have h1 : eH ((u : 𝓞 H) - 1) ∈
          Ideal.map eH.toRingHom (smoothingModulusT F H T).finitePart :=
        Ideal.mem_map_of_mem eH.toRingHom ((mem_smoothUnitsT_iff F H T u).mp hu_mem)
      rw [map_ringOfIntegers_smoothingModulusT T cH] at h1
      change _ ∈ rayIdealT F H T at h1
      simpa [u_conj] using h1
    let ζ : (𝓞 H)ˣ := u * u_conj⁻¹
    have hζ_mem : ζ ∈ smoothUnitsT F H T :=
      (smoothUnitsT F H T).mul_mem hu_mem ((smoothUnitsT F H T).inv_mem hu_conj_mem)
    have hζ_tor : ζ ∈ NumberField.Units.torsion H := by
      rw [NumberField.Units.mem_torsion]
      intro w
      have hw_conj : w (u_conj : H) = w (u : H) := by
        change w (NumberField.IsCMField.complexConj H (u : H)) = w (u : H)
        exact NumberField.IsCMField.infinitePlace_complexConj H w (u : H)
      have hwu_ne : w (u : H) ≠ 0 := by simp [u.ne_zero]
      have hinv : ((u_conj⁻¹ : (𝓞 H)ˣ) : H) = (u_conj : H)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by norm_cast; simp)
      change w ((u : H) * ((u_conj⁻¹ : (𝓞 H)ˣ) : H)) = 1
      rw [map_mul, hinv, map_inv₀, hw_conj, mul_inv_cancel₀ hwu_ne]
    have hζ_one : ζ = 1 := by
      have hbot : ζ ∈ smoothUnitsT F H T ⊓ NumberField.Units.torsion H := ⟨hζ_mem, hζ_tor⟩
      rwa [smoothUnitsT_inf_torsion_eq_bot F H T hT_cond1, Subgroup.mem_bot] at hbot
    have hu_eq_conj : (u : H) = (u_conj : H) := by
      have : u = u_conj := eq_of_mul_inv_eq_one hζ_one
      exact congrArg (fun v : (𝓞 H)ˣ ↦ ((v : 𝓞 H) : H)) this
    have hg_comm : g * cH = cH * g := mul_comm g cH
    have hgγ : g (γ : H) = (u : H) * (γ : H) := by
      change ((eg γ : 𝓞 H) : H) = (u : H) * (γ : H)
      rw [hu_eq]
      rfl
    have hgcγ : g (cH (γ : H)) = (u_conj : H) * cH (γ : H) := by
      have h1 : g (cH (γ : H)) = cH (g (γ : H)) :=
        AlgEquiv.congr_fun hg_comm (γ : H)
      rw [h1, hgγ, map_mul]
      rfl
    show g ((γ : H) / cH (γ : H)) = (γ : H) / cH (γ : H)
    rw [map_div₀, hgγ, hgcγ, hu_eq_conj, mul_div_mul_left _ _
      (RingOfIntegers.coe_ne_zero_iff.mpr u_conj.ne_zero)]
  let δK : K := ⟨δ, hδ_mem⟩
  let a : 𝓞 H := γ ^ 2 * ((ε⁻¹ : (𝓞 H)ˣ) : 𝓞 H)
  have ha_eq : algebraMap K H (δK * (α : K) ^ 2) = (a : H) := by
    rw [map_mul, map_pow]
    change δ * (algebraMap K H (α : K)) ^ 2 = (γ : H) ^ 2 * ((ε⁻¹ : (𝓞 H)ˣ) : H)
    have heH_coe : ((eH γ : 𝓞 H) : H) = cH (γ : H) := rfl
    have hια_coe : ((ι α : 𝓞 H) : H) = algebraMap K H (α : K) := rfl
    have hεH : (γ : H) * cH (γ : H) = (ε : H) * (algebraMap K H (α : K)) ^ 2 := by
      rw [← heH_coe, ← hια_coe]
      exact_mod_cast congrArg (algebraMap (𝓞 H) H) hε_eq
    have hε_ne : (ε : H) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
    have hε_inv : ((ε⁻¹ : (𝓞 H)ˣ) : H) = (ε : H)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by norm_cast; simp)
    rw [hε_inv]
    dsimp only [δ]
    field_simp [hcHγ_ne, hε_ne]
    calc
      (γ : H) * (algebraMap K H (α : K)) ^ 2 * (ε : H)
        = (γ : H) * ((ε : H) * (algebraMap K H (α : K)) ^ 2) := by ring
      _ = (γ : H) * ((γ : H) * cH (γ : H)) := by rw [← hεH]
      _ = (γ : H) ^ 2 * cH (γ : H) := by ring
  have haK_int : IsIntegral ℤ (δK * (α : K) ^ 2) := by
    rw [← isIntegral_algebraMap_iff (A := K) (B := H), ha_eq]
    exact a.isIntegral_coe
  let aK : 𝓞 K := ⟨δK * (α : K) ^ 2, haK_int⟩
  have hιaK : ι aK = a := RingOfIntegers.ext ha_eq
  have ha1 : a - 1 ∈ (smoothingModulusT F H T).finitePart := by
    change γ ^ 2 * ((ε⁻¹ : (𝓞 H)ˣ) : 𝓞 H) - 1 ∈ _
    rw [pow_two]
    exact mul_sub_one_mem (mul_sub_one_mem hγ1 hγ1) hε_inv_sub
  have haK1 : aK - 1 ∈ (smoothingModulusT F K T).finitePart := by
    have hmap : ι (aK - 1) ∈ (smoothingModulusT F K T).finitePart.map ι := by
      rw [map_sub, map_one, hιaK, ← rayIdealT_tower_eq_map F H K T]
      exact ha1
    rwa [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := 𝓞 K) (B := 𝓞 H)
      (smoothingModulusT F K T).finitePart, Ideal.mem_comap]
  have hspan_aK : (J ^ 4).1 = Ideal.span {aK} := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := 𝓞 K) (B := 𝓞 H) (J ^ 4).1,
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (A := 𝓞 K) (B := 𝓞 H) (Ideal.span {aK})]
    congr 1
    rw [Ideal.map_span, Set.image_singleton, hιaK]
    change (J.1 ^ 4).map ι = Ideal.span {γ ^ 2 * ((ε⁻¹ : (𝓞 H)ˣ) : 𝓞 H)}
    rw [Ideal.span_singleton_mul_right_unit (ε⁻¹).isUnit, ← Ideal.span_singleton_pow, hγ_span,
      ← Ideal.map_pow]
    congr 1
    change J.1 ^ 4 = (J.1 ^ 2) ^ 2
    ring
  have hx2 : x ^ 2 = 1 := by
    rw [← hxJ, ← map_pow, idealClass_eq_one_iff_exists_generator]
    refine ⟨aK, haK1, fun w hw ↦ by simp [smoothingModulusT] at hw, ?_⟩
    rw [← hspan_aK, ← pow_mul]
  calc
    x = 1 * x := (one_mul x).symm
    _ = x ^ (ℓ ^ n) * x := by rw [hn]
    _ = x ^ (ℓ ^ n + 1) := (pow_succ x (ℓ ^ n)).symm
    _ = x ^ (2 * k) := by rw [hk]
    _ = (x ^ 2) ^ k := pow_mul x 2 k
    _ = 1 ^ k := by rw [hx2]
    _ = 1 := one_pow k

end Lib.BrumerStark.ClassNumber
