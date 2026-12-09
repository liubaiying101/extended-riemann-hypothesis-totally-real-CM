module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
import Lib.HilbertGalois.Carayol.CarayolHyperbolicField
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Torsion-Freeness of `gPrimeGammaStab` (`G'(ℚ)⁺ ∩ g K g⁻¹`)

Proves `gPrimeGammaStab_torsionFree`: under `CarayolGPrimeNeatLevel`, every finite-order element
of `gPrimeGammaStab D d K c.out` is `1`.
-/

@[expose] public section

noncomputable section

open NumberField Lib.HilbertModularForms
open scoped ComplexConjugate Quaternion NumberField

namespace Lib.HilbertGalois.Carayol

section Cyclotomic

private lemma cyclotomic_root_deg_contradiction {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (τ₀ : InfinitePlace F) {p_neat : ℕ}
    (hp_prime : p_neat.Prime) (hp_deg : 2 * Module.finrank ℚ F + 2 ≤ p_neat)
    {t : F} {s : 𝓞 F} (ht_congr : t - 2 = (p_neat : F) * (s : F))
    {m : ℕ} (hm : 0 < m) {μ : ℂ} (hμ_pow : μ ^ m = 1)
    (hμ_quad : μ ^ 2 - Complex.ofReal (realEmb τ₀ t) * μ + 1 = 0) :
    μ = 1 := by
  by_contra hμ_ne
  have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hμ_pow⟩
  let n : ℕ := orderOf μ
  have hn_pos : 0 < n := orderOf_pos_iff.mpr hfin
  have hμ_n : μ ^ n = 1 := pow_orderOf_eq_one μ
  have htr_C : Complex.ofReal (realEmb τ₀ t) - 2 =
      (p_neat : ℂ) * Complex.ofReal (realEmb τ₀ (s : F)) := by
    have h1 : Complex.ofRealHom (realEmb τ₀ (t - 2)) =
        Complex.ofRealHom (realEmb τ₀ ((p_neat : F) * (s : F))) :=
      congrArg (Complex.ofRealHom.comp (realEmb τ₀)) ht_congr
    simpa [Complex.ofRealHom_eq_coe, map_ofNat] using h1
  let : Algebra F ℂ := (Complex.ofRealHom.comp (realEmb τ₀)).toAlgebra
  have : IsScalarTower ℚ F ℂ := IsScalarTower.of_algebraMap_eq' <| RingHom.ext fun q ↦ by
    simp [RingHom.algebraMap_toAlgebra]
  let L := IntermediateField.adjoin F ({μ} : Set ℂ)
  have hP_aeval : Polynomial.aeval μ
      (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 : Polynomial F) = 0 := by
    simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hμ_quad
  have hP_monic : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 : Polynomial F).Monic := by
    rw [show Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 =
        Polynomial.X ^ 2 + (Polynomial.C (-t) * Polynomial.X + 1) by simp [sub_eq_add_neg]; ring]
    exact Polynomial.monic_X_pow_add <|
      (Polynomial.degree_add_le (Polynomial.C (-t) * Polynomial.X) 1).trans_lt (max_lt
        ((Polynomial.degree_C_mul_X_le (-t)).trans_lt (by decide : (1 : WithBot ℕ) < 2))
        (Polynomial.degree_one_le.trans_lt (by decide : (0 : WithBot ℕ) < 2)))
  have hμ_intF : IsIntegral F μ := ⟨_, hP_monic, hP_aeval⟩
  have hrank_FL : Module.finrank F L ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hμ_intF]
    have hdeg_P : (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 1 : Polynomial F).natDegree ≤ 2 := by
      compute_degree!
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd F μ hP_aeval) hP_monic.ne_zero).trans hdeg_P
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional hμ_intF
  have : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ F L
  have : NumberField L := ⟨⟩
  have hrank_QL : Module.finrank ℚ L ≤ 2 * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F L, mul_comm]; exact Nat.mul_le_mul_right _ hrank_FL
  let μ_L : L := ⟨μ, IntermediateField.subset_adjoin F {μ} rfl⟩
  have hμL_pow : μ_L ^ m = 1 := Subtype.ext hμ_pow
  have hμL_n : μ_L ^ n = 1 := Subtype.ext hμ_n
  have hμL_intZ : IsIntegral ℤ μ_L :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C _ hm.ne', by simp [hμL_pow]⟩
  let μ_O : 𝓞 L := ⟨μ_L, hμL_intZ⟩
  have h1_sub_ne : (1 - μ_O : 𝓞 L) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hμ_ne (congrArg (fun x : 𝓞 L ↦ (x.1 : ℂ)) h).symm
  have hμO_n : μ_O ^ n = 1 := Subtype.ext hμL_n
  have hsum_zero : ∑ i ∈ Finset.range n, μ_O ^ i = 0 :=
    (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul_neg, hμO_n, sub_self])).resolve_left h1_sub_ne
  have hdvd_n : (1 - μ_O : 𝓞 L) ∣ (n : 𝓞 L) := by
    have hn_sum : (n : 𝓞 L) = ∑ i ∈ Finset.range n, (1 - μ_O ^ i) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        hsum_zero, sub_zero]
    rw [hn_sum]
    exact Finset.dvd_sum fun i _ ↦ ⟨∑ j ∈ Finset.range i, μ_O ^ j, by rw [mul_comm, geom_sum_mul_neg]⟩
  have hp_dvd_sq : (p_neat : 𝓞 L) ∣ (1 - μ_O : 𝓞 L) ^ 2 := by
    refine ⟨algebraMap (𝓞 F) (𝓞 L) s * μ_O, Subtype.ext (Subtype.ext ?_)⟩
    have hsq : (1 - μ) ^ 2 = (Complex.ofReal (realEmb τ₀ t) - 2) * μ := by
      have h1 : (1 - μ) ^ 2 = (μ ^ 2 - Complex.ofReal (realEmb τ₀ t) * μ + 1) +
          (Complex.ofReal (realEmb τ₀ t) - 2) * μ := by ring
      rw [h1, hμ_quad, zero_add]
    have hs_coe : ((algebraMap (𝓞 F) (𝓞 L) s : 𝓞 L) : ℂ) =
        Complex.ofReal (realEmb τ₀ (s : F)) := rfl
    change (1 - μ) ^ 2 = (p_neat : ℂ) * (((algebraMap (𝓞 F) (𝓞 L) s : 𝓞 L) : ℂ) * μ)
    rw [hs_coe, hsq, htr_C, mul_assoc]
  have hp_dvd_n : p_neat ∣ n := by
    obtain ⟨w, hw⟩ := hp_dvd_sq.trans (pow_dvd_pow_of_dvd hdvd_n 2)
    have hnorm := congrArg (Algebra.norm ℤ) hw
    have hnc (z : ℤ) : Algebra.norm ℤ (z : 𝓞 L) = z ^ Module.finrank ℚ L := by
      rw [← eq_intCast (algebraMap ℤ (𝓞 L)) z, Algebra.norm_algebraMap,
        NumberField.RingOfIntegers.rank L]
    rw [map_mul, map_pow, show (p_neat : 𝓞 L) = ((p_neat : ℤ) : 𝓞 L) by norm_cast,
      show (n : 𝓞 L) = ((n : ℤ) : 𝓞 L) by norm_cast, hnc, hnc] at hnorm
    have hp_Z : Prime (p_neat : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp_prime)
    have hpow_dvd : (p_neat : ℤ) ∣ (n : ℤ) ^ (2 * Module.finrank ℚ L) := by
      rw [mul_comm, pow_mul]
      exact (dvd_pow_self _ Module.finrank_pos.ne').trans ⟨Algebra.norm ℤ w, hnorm⟩
    exact Int.natCast_dvd_natCast.mp (hp_Z.dvd_of_dvd_pow hpow_dvd)
  obtain ⟨k, hk_eq⟩ := hp_dvd_n
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk_eq; omega
  let ζ : L := μ_L ^ k
  have : NeZero p_neat := ⟨hp_prime.ne_zero⟩
  have hζ_prim : IsPrimitiveRoot ζ p_neat := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by change (μ_L ^ k) ^ p_neat = 1; rw [← pow_mul, mul_comm, ← hk_eq, hμL_n], fun d hd ↦ ?_⟩
    have hdvd : n ∣ k * d := orderOf_dvd_iff_pow_eq_one.mpr <| by
      have h := congrArg Subtype.val hd
      change (μ ^ k) ^ d = 1 at h
      rwa [← pow_mul] at h
    rw [hk_eq, mul_comm p_neat k] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hk_pos hdvd
  have hmin : minpoly ℚ ζ = Polynomial.cyclotomic p_neat ℚ :=
    (hζ_prim.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hp_prime.pos)).symm
  have hdeg_le : p_neat - 1 ≤ Module.finrank ℚ L := by
    calc p_neat - 1 = p_neat.totient := (Nat.totient_prime hp_prime).symm
      _ = (Polynomial.cyclotomic p_neat ℚ).natDegree := (Polynomial.natDegree_cyclotomic p_neat ℚ).symm
      _ = (minpoly ℚ ζ).natDegree := by rw [hmin]
      _ ≤ Module.finrank ℚ L := minpoly.natDegree_le ζ
  omega

end Cyclotomic

section TorsionFree

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma quatTrd_mul_comm' {R : Type*} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    quatTrd (x * y) = quatTrd (y * x) := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; simp [quatTrd]; ring

omit [NumberField F] [Algebra F New.Ω] in
private lemma toGL2Real_injective (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) :
    Function.Injective (D.toGL2Real τ₀ hsplit) := by
  intro x y hxy
  let φ := Classical.choice hsplit
  have hq : quatMap (realEmb τ₀) x.1 = quatMap (realEmb τ₀) y.1 :=
    φ.injective (congrArg Units.val hxy)
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_)
  · exact (realEmb τ₀).injective (congrArg QuaternionAlgebra.re hq)
  · exact (realEmb τ₀).injective (congrArg QuaternionAlgebra.imI hq)
  · exact (realEmb τ₀).injective (congrArg QuaternionAlgebra.imJ hq)
  · exact (realEmb τ₀).injective (congrArg QuaternionAlgebra.imK hq)

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma quatMap_diag_inj (D : QuatAlg F) (d : ℕ) [Fact (d % 4 = 3)] :
    Function.Injective (quatMap (algebraMap F (cmCompositum F d)) :
      D.Carrier → carayolAlg D (cmCompositum F d)) :=
  fun _ _ h ↦ QuaternionAlgebra.ext
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.re h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imI h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imJ h))
    ((algebraMap F _).injective (congrArg QuaternionAlgebra.imK h))

private lemma conj_quatTrd_eq {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {g : carayolSimilAdelic D d}
    {e_g : (New.𝔸f (cmCompositum F d))ˣ} {q_g : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g)
    {γ : carayolSimilRatPos D d} {d₀ : D.Carrierˣ}
    (hγ_d₀ : γ.1.val = quatMap (algebraMap F (cmCompositum F d)) d₀.val) :
    quatTrd (g⁻¹ * carayolSimilRatPosToAdelic γ * g).val.val =
      algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (algebraMap F _ (D.trd d₀.val)) := by
  let E := cmCompositum F d
  have hfd (x : F) : New.finAdeleIncl F E (algebraMap F (New.𝔸f F) x) =
      algebraMap E (New.𝔸f E) (algebraMap F E x) := New.adeleMap_algebraMap (algebraMap F E) x
  have hγ_ad : (carayolSimilRatPosToAdelic γ).val.val =
      carayolQuatInclRing D E (D.diagEmb d₀).val := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      (change algebraMap E (New.𝔸f E) _ = New.finAdeleIncl F E (algebraMap F (New.𝔸f F) _);
       rw [hγ_d₀]; exact (hfd _).symm)
  let eU := Units.map (carayolCMInclAdelic D E).toMonoidHom e_g
  let qU := carayolQuatInclAdelic D E q_g
  have hc_inv : g.val⁻¹.val = qU⁻¹.val * eU⁻¹.val := by
    have h1 : g.val⁻¹ = qU⁻¹ * eU⁻¹ := by rw [hg, mul_inv_rev]
    exact congrArg Units.val h1
  have hcomm : carayolQuatInclRing D E (D.diagEmb d₀).val * eU.val =
      eU.val * carayolQuatInclRing D E (D.diagEmb d₀).val := by
    have h1 := congrArg Units.val (cmIncl_comm_quatIncl e_g (D.diagEmb d₀))
    change carayolQuatInclRing D E (D.diagEmb d₀).val * eU.val =
      eU.val * carayolQuatInclRing D E (D.diagEmb d₀).val at h1
    exact h1
  have hk_quat : (g⁻¹ * carayolSimilRatPosToAdelic γ * g).val.val =
      carayolQuatInclRing D E (q_g⁻¹ * D.diagEmb d₀ * q_g).val := by
    change g.val⁻¹.val * (carayolSimilRatPosToAdelic γ).val.val * g.val.val = _
    rw [hc_inv, hg, Units.val_mul, hγ_ad]
    calc (qU⁻¹.val * eU⁻¹.val) * carayolQuatInclRing D E (D.diagEmb d₀).val * (eU.val * qU.val)
        = qU⁻¹.val * (eU⁻¹.val * (carayolQuatInclRing D E (D.diagEmb d₀).val * eU.val)) * qU.val := by
          simp only [mul_assoc]
      _ = qU⁻¹.val * carayolQuatInclRing D E (D.diagEmb d₀).val * qU.val := by
          rw [hcomm, ← mul_assoc eU⁻¹.val, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = carayolQuatInclRing D E (q_g⁻¹ * D.diagEmb d₀ * q_g).val := by
          have hqi : qU⁻¹.val = carayolQuatInclRing D E q_g⁻¹.val :=
            congrArg Units.val (map_inv (carayolQuatInclAdelic D E) q_g).symm
          have hq : qU.val = carayolQuatInclRing D E q_g.val := rfl
          rw [hqi, hq, ← map_mul, ← map_mul]; rfl
  rw [hk_quat]
  have h1 : quatTrd (carayolQuatInclRing D E (q_g⁻¹ * D.diagEmb d₀ * q_g).val) =
      New.finAdeleIncl F E (quatTrd (q_g⁻¹ * D.diagEmb d₀ * q_g).val) := by
    rcases (q_g⁻¹ * D.diagEmb d₀ * q_g).val with ⟨_, _, _, _⟩
    simp [carayolQuatInclRing, quatTrd, map_ofNat]
  have h2 : quatTrd (q_g⁻¹ * D.diagEmb d₀ * q_g).val = quatTrd (D.diagEmb d₀).val := by
    change quatTrd ((q_g⁻¹.val * (D.diagEmb d₀).val) * q_g.val) = _
    rw [quatTrd_mul_comm', ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have h3 : quatTrd (D.diagEmb d₀).val = algebraMap F (New.𝔸f F) (D.trd d₀.val) := by
    change 2 * algebraMap F (New.𝔸f F) d₀.val.re = algebraMap F (New.𝔸f F) (2 * d₀.val.re)
    simp [map_mul, map_ofNat]
  rw [h1, h2, h3, hfd]

private lemma trace_congr_mod_pneat {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {K : Subgroup (carayolSimilAdelic D d)}
    (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K) (k : carayolSimilAdelic D d) (hk : k ∈ K) {t : F}
    (ht_int_F : IsIntegral ℤ t)
    (htr_k : quatTrd k.val.val =
      algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (algebraMap F _ t)) :
    ∃ s_F : 𝓞 F, t - 2 = (hNeat.p_neat : F) * s_F.1 := by
  let E := cmCompositum F d
  have hdiv_mem : algebraMap E (New.𝔸f E) ((algebraMap F E t - 2) / (hNeat.p_neat : E)) ∈ New.Ô E :=
    New.mem_Ô.mpr fun w' ↦ New.mem_LocInt.mpr <| by
      have hcomp : algebraMap E (New.𝔸f E) ((algebraMap F E t - 2) / (hNeat.p_neat : E)) w' =
          (quatTrd k.val.val w' - 2) / (hNeat.p_neat : New.LocField w') := by
        have h1 : quatTrd k.val.val w' =
            algebraMap E (New.LocField w') (algebraMap F E t) := by
          rw [htr_k]; rfl
        rw [h1]; change algebraMap E (New.LocField w') ((algebraMap F E t - 2) / (hNeat.p_neat : E)) = _
        rw [map_div₀, map_sub, map_ofNat, map_natCast]
      rw [hcomp]
      by_cases hpw' : (hNeat.p_neat : 𝓞 E) ∈ w'.asIdeal
      · exact New.mem_LocInt.mp (hNeat.hK_congr_p k hk w' hpw').1
      · have hv_num : Valued.v (quatTrd k.val.val w' - 2) ≤ 1 := by
          let tO : 𝓞 E := algebraMap (𝓞 F) (𝓞 E) ⟨t, ht_int_F⟩ - 2
          have h1 : quatTrd k.val.val w' - 2 = algebraMap E (New.LocField w') tO.1 := by
            rw [htr_k]; change algebraMap E (New.LocField w') (algebraMap F E t) - 2 =
              algebraMap E (New.LocField w') (algebraMap F E t - 2)
            rw [map_sub, map_ofNat]
          rw [h1]
          exact New.mem_LocInt.mp (New.mem_Ô.mp (New.coe_mem_Ô tO) w')
        have hv_p : Valued.v (hNeat.p_neat : New.LocField w') = 1 := by
          rw [show (hNeat.p_neat : New.LocField w') = algebraMap E (New.LocField w') ((hNeat.p_neat : 𝓞 E) : E) by simp,
            New.v_algebraMap_eq_intValuation]
          exact (w'.intValuation_eq_one_iff.mpr hpw')
        rw [div_eq_mul_inv, map_mul, map_inv₀, hv_p, inv_one, mul_one]; exact hv_num
  let s_E : 𝓞 E := ⟨_, New.algebraMap_mem_Ô.mp hdiv_mem⟩
  have hs_E : algebraMap F E t - 2 = (hNeat.p_neat : E) * s_E.1 :=
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero)).symm
  let t_rem : F := (t - 2) / (hNeat.p_neat : F)
  have ht_int : IsIntegral ℤ t_rem := by
    have hs_int : IsIntegral ℤ (algebraMap F E t_rem) := by
      have heq : algebraMap F E t_rem = s_E.1 := by
        apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero : (hNeat.p_neat : E) ≠ 0)
        rw [← hs_E]
        have h1 := congrArg (algebraMap F E)
          (mul_div_cancel₀ (t - 2) (Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero : (hNeat.p_neat : F) ≠ 0))
        simpa [t_rem, map_mul, map_sub, map_natCast, map_ofNat] using h1
      rw [heq]; exact s_E.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F E) (algebraMap F E).injective).mp hs_int
  exact ⟨⟨t_rem, ht_int⟩, (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hNeat.hp_prime.ne_zero)).symm⟩

omit [Algebra F New.Ω] in
private lemma gl2_pow_one_and_congr_eq_one (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d₀ : D.Carrierˣ} {m : ℕ} (hm : 0 < m)
    (hd₀_pow : d₀ ^ m = 1) (hnrd : D.nrd d₀.val = 1) {p_neat : ℕ} (hp_prime : p_neat.Prime)
    (hp_deg : 2 * Module.finrank ℚ F + 2 ≤ p_neat) {s_F : 𝓞 F}
    (ht_congr : D.trd d₀.val - 2 = (p_neat : F) * s_F.1) : d₀ = 1 := by
  let N : Matrix (Fin 2) (Fin 2) ℝ := (D.toGL2Real τ₀ hsplit d₀).val
  let M : Matrix (Fin 2) (Fin 2) ℂ := N.map Complex.ofRealHom
  obtain ⟨μ, hμ_eig⟩ := Module.End.exists_eigenvalue M.mulVecLin
  obtain ⟨v, hv_eig⟩ := hμ_eig.exists_hasEigenvector
  have hv_ne : v ≠ 0 := hv_eig.right
  have hv_mul : M.mulVec v = μ • v := hv_eig.apply_eq_smul
  have hN_pow : N ^ m = 1 := by
    change ((D.toGL2Real τ₀ hsplit d₀) ^ m).val = 1; rw [← map_pow, hd₀_pow, map_one]; rfl
  have hM_pow : M ^ m = 1 := by
    change (Complex.ofRealHom.mapMatrix N) ^ m = 1; rw [← map_pow, hN_pow, map_one]
  have hμ_pow : μ ^ m = 1 := by
    have h1 : ∀ k : ℕ, 0 < k → (M ^ k).mulVec v = μ ^ k • v := fun k hk ↦ by
      induction k with
      | zero => simp at hk
      | succ j ih =>
        by_cases hj : j = 0
        · subst hj; simpa using hv_mul
        · rw [pow_succ, ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_smul,
            ih (Nat.pos_of_ne_zero hj), smul_smul, mul_comm μ, pow_succ]
    have h2 := h1 m hm
    rw [hM_pow, Matrix.one_mulVec] at h2
    exact smul_left_injective ℂ hv_ne (h2.symm.trans (one_smul ℂ v).symm)
  have hN_quad : N ^ 2 - (realEmb τ₀ (D.trd d₀.val)) • N + 1 = 0 := by
    have htd := toGL2Real_trace_and_det D τ₀ hsplit d₀
    have hdet : N.det = 1 := by
      have : ((D.toGL2Real τ₀ hsplit d₀).det : ℝ) = N.det := rfl
      rw [← this, htd.2, hnrd, map_one]
    have hCH : N ^ 2 - N.trace • N + N.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
    rwa [htd.1, hdet, one_smul] at hCH
  have hμ_quad : μ ^ 2 - Complex.ofReal (realEmb τ₀ (D.trd d₀.val)) * μ + 1 = 0 := by
    have hM_quad : M ^ 2 - (Complex.ofReal (realEmb τ₀ (D.trd d₀.val))) • M + 1 = 0 := by
      ext i j
      have h0 := congrArg Complex.ofRealHom (congrFun (congrFun hN_quad i) j)
      simpa [M, pow_two, Matrix.mul_apply, smul_eq_mul, Complex.ofRealHom_eq_coe,
        Matrix.one_apply, apply_ite] using h0
    have hmul : (M ^ 2 - (Complex.ofReal (realEmb τ₀ (D.trd d₀.val))) • M + 1).mulVec v = 0 := by
      rw [hM_quad, Matrix.zero_mulVec]
    have h2 : (M ^ 2).mulVec v = μ ^ 2 • v := by
      rw [pow_two, ← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_smul, hv_mul, smul_smul, ← pow_two]
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, h2, hv_mul, Matrix.one_mulVec] at hmul
    conv at hmul => lhs; rhs; rw [← one_smul ℂ v]
    rw [smul_smul, ← sub_smul, ← add_smul] at hmul
    exact (smul_eq_zero.mp hmul).resolve_right hv_ne
  have hμ_one : μ = 1 := cyclotomic_root_deg_contradiction τ₀ hp_prime hp_deg ht_congr hm hμ_pow hμ_quad
  have htr_2 : D.trd d₀.val = 2 := by
    rw [hμ_one, one_pow, mul_one] at hμ_quad
    have hc : Complex.ofReal (realEmb τ₀ (D.trd d₀.val)) = Complex.ofReal 2 := by
      rw [show (Complex.ofReal 2 : ℂ) = 1 + 1 by norm_num]
      exact (sub_eq_zero.mp (by rw [← hμ_quad]; ring)).symm
    exact (realEmb τ₀).injective ((Complex.ofReal_injective hc).trans (map_ofNat (realEmb τ₀) 2).symm)
  have hX_sq : (N - 1) ^ 2 = 0 := by
    rw [htr_2, map_ofNat] at hN_quad
    have h1 : (N - 1) ^ 2 = N ^ 2 - (2 : ℝ) • N + 1 := by
      rw [pow_two, mul_sub, sub_mul, mul_one, one_mul, ← pow_two, two_smul]; abel
    rw [h1, hN_quad]
  let X : Matrix (Fin 2) (Fin 2) ℝ := N - 1
  have hpow_m : ∀ k : ℕ, 0 < k → (1 + X) ^ k = 1 + (k : ℝ) • X := fun k hk ↦ by
    induction k with
    | zero => simp at hk
    | succ j ih =>
      by_cases hj : j = 0
      · subst hj; simp
      · rw [pow_succ, ih (Nat.pos_of_ne_zero hj), add_mul, one_mul, mul_add, mul_one,
          smul_mul_assoc, ← pow_two, hX_sq, smul_zero, add_zero, add_assoc]
        congr 1
        rw [add_comm X, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  have h1X_pow : (1 + X) ^ m = 1 := by rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + X = N by simp [X]]; exact hN_pow
  have hmX : (m : ℝ) • X = 0 := add_eq_left.mp ((hpow_m m hm).symm.trans h1X_pow)
  have hN_one : N = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hmX).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  exact toGL2Real_injective D τ₀ hsplit
    (Units.ext (hN_one.trans (congrArg Units.val (map_one (D.toGL2Real τ₀ hsplit)).symm)))

private lemma gPrimeGammaStab_torsionFree_at_g {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    {g : carayolSimilAdelic D d} {e_g : (New.𝔸f (cmCompositum F d))ˣ} {q_g : D.QuatAdelic}
    (hg : g.val = Units.map (carayolCMInclAdelic D (cmCompositum F d)).toMonoidHom e_g *
      carayolQuatInclAdelic D (cmCompositum F d) q_g)
    (γ : gPrimeGammaStab D d K g) {m : ℕ} (hm : 0 < m) (hpow : γ ^ m = 1) : γ = 1 := by
  let E := cmCompositum F d
  obtain ⟨d₀, hnrd, hγ_d₀, _, _⟩ := gPrimeGammaStab_eq_quatOne τ₀ 𝒪 hNeat hg γ.2
  have hd₀_pow : d₀.1 ^ m = 1 := by
    apply Units.ext
    have hpow_val : (γ.1 ^ m).1.val = 1 := by
      have := congrArg (fun x : gPrimeGammaStab D d K g ↦ x.1.1.val) hpow
      simpa using this
    have hqm : (γ.1 ^ m).1.val = quatMap (algebraMap F E) (d₀.1 ^ m).val := by
      change γ.1.1.val ^ m = quatMap (algebraMap F E) (d₀.1.val ^ m)
      rw [hγ_d₀, map_pow]
    exact quatMap_diag_inj D d (hqm.symm.trans (hpow_val.trans (map_one _).symm))
  have htr_k := conj_quatTrd_eq hg hγ_d₀
  obtain ⟨s_F, ht_congr⟩ := trace_congr_mod_pneat hNeat _ γ.2
    (trd_isIntegral_of_pow_eq_one hm hd₀_pow hnrd) htr_k
  have hd₀_one := gl2_pow_one_and_congr_eq_one D τ₀ hsplit hm hd₀_pow hnrd
    hNeat.hp_prime hNeat.hp_deg ht_congr
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  change γ.1.1.val = 1
  rw [hγ_d₀, hd₀_one, Units.val_one, map_one]

/-- `gPrimeGammaStab K c.out` is torsion-free under `CarayolGPrimeNeatLevel`. -/
theorem gPrimeGammaStab_torsionFree {D : QuatAlg F} (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) :
    ∀ γ : gPrimeGammaStab D d K c.out, ∀ m : ℕ, 0 < m → γ ^ m = 1 → γ = 1 :=
  fun γ _ hm hpow ↦ gPrimeGammaStab_torsionFree_at_g τ₀ hsplit 𝒪 hNeat (gPrimeCurveFactor_spec c) γ hm hpow

end TorsionFree

end Lib.HilbertGalois.Carayol
