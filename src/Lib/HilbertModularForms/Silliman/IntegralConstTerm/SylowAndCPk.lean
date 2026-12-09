module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Hecke.CuspConstantTerms
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.AnalyticConstTerm
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.MonoidAlgebra.TwistedProj

/-!
# Pure-Analytic `C_pkChar`, Non-`ω` `S.Θ ∈ S.R⁰`, and Opaque `R` Helpers (`FT1`)

Provides:
1. `constTermMap_mem_C_pkChar_pure`: `constTermMap P p k 𝔫 f ∈ C_pkChar p k 𝔫 ℂ χ` directly
   from `normConstTerm_eq_diff_mul_adelicNormConstTerm` (zero `AlgHMFData`, zero `flatBridge`).
2. `oddR_theta_mem_nonZeroDivisors_noOmega`: `S.Θ ∈ S.R⁰` without adjoining `|Gal(H/F)|`-roots `ω`.
3. Opaque `R` / character / `isTorsionFree` helpers keeping kernel `whnf` fast.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
  Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Silliman
open scoped Matrix MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

section CPkPure

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Pure-analytic proof (zero `AlgHMFData`, zero `flatBridge_of_complex`) that
`constTermMap P p k 𝔫 f ∈ C_pkChar p k 𝔫 ℂ χ` for every `f ∈ ModularFormsChar k 𝔫 χ`. -/
theorem constTermMap_mem_C_pkChar_pure (P : PolarizationData F) {p : ℕ} {k : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) :
    constTermMap P p k 𝔫 f ∈ C_pkChar p k 𝔫 ℂ χ := by
  classical
  let C₀ : ℂ := ((((FractionalIdeal.absNorm
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ)
  have hval : ∀ g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F],
      normConstTermAdelic P k 𝔫 f g = C₀ * adelicNormConstTerm k 𝔫 f g := fun g ↦ by
    unfold normConstTermAdelic
    rw [normConstTerm_eq_diff_mul_adelicNormConstTerm]
    obtain ⟨_, hu, hg⟩ := componentDecomp_spec P 𝔫 g
    have hrep : g = cuspRepToGL P (cuspRepOfGL P 𝔫 g) * (componentDecomp P 𝔫 g).2.2 := by
      simpa [cuspRepToGL, cuspRepOfGL] using hg
    conv_rhs => rw [hrep]
    rw [adelicNormConstTerm_mul_K1 hf.1 hu]
  have hcmap : constTermMap P p k 𝔫 f =
      fun g ↦ if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then C₀ * adelicNormConstTerm k 𝔫 f g else 0 := by
    funext g; unfold constTermMap; split_ifs <;> simp [hval g]
  have hspace : constTermMap P p k 𝔫 f ∈ C_pkSpace p k 𝔫 ℂ := by
    rw [hcmap]
    refine ⟨fun g hg ↦ ite_eq_right hg, fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
    · have hmk : mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g :=
        Quotient.sound ⟨1, one_mem _, u⁻¹, inv_mem hu, by simp [mul_assoc]⟩
      dsimp only; rw [hmk, adelicNormConstTerm_mul_K1 hf.1 hu g]
    · have hmk : mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
        Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by simp [← mul_assoc]⟩
      dsimp only; rw [hmk]
      by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
      · simp only [ite_eq_left hg, adelicNormConstTerm_mul_borel hf.1 hb g]; ring
      · simp only [ite_eq_right hg, mul_zero]
  refine ⟨hspace, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  funext g
  change constTermMap P p k 𝔫 f (g * scalarGL (primeToIdele 𝔫 𝔞)) =
    (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * constTermMap P p k 𝔫 f g
  rw [hcmap]
  let x := primeToIdele 𝔫 𝔞
  have hinv_sc : ∀ i v, invCol (g * scalarGL x) i v =
      (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) * invCol g i v := fun i v ↦ by
    have hm : (↑(g * scalarGL x)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        (↑(scalarGL x⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      rw [mul_inv_rev, ← map_inv]; rfl
    change (((↑(g * scalarGL x)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
    rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [scalarGL, Matrix.GeneralLinearGroup.scalar, invCol]
  have hpUnram_iff : mkAdelicCusp 𝔫 (g * scalarGL x) ∈ CuspPUnram p 𝔫 ↔
      mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 := by
    change cuspInftyPred (pPartIdeal p 𝔫) 𝔫 (g * scalarGL x) ↔ cuspInftyPred (pPartIdeal p 𝔫) 𝔫 g
    refine forall_congr' fun v ↦ ?_
    have hv0 : 0 < Valued.v (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) :=
      pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero x⁻¹ v)
    rw [hinv_sc 0 v, hinv_sc 1 v, map_mul, map_mul]
    have hmax : max (Valued.v (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) * Valued.v (invCol g 0 v))
          (Valued.v (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) * Valued.v (invCol g 1 v)) =
        Valued.v (((x⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v) *
          max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
      rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_left hle zero_le)]
      · rw [max_eq_left hle, max_eq_left (mul_le_mul_of_nonneg_left hle zero_le)]
    rw [hmax, mul_left_comm, mul_le_mul_iff_right₀ hv0]
  have hcol_sc : toFractionalIdeal (colIdele (g * scalarGL x))⁻¹ =
      toFractionalIdeal (colIdele g)⁻¹ * toFractionalIdeal x := by
    rw [map_inv, map_inv, ← inv_inv (toFractionalIdeal x), ← mul_inv]
    congr 1; rw [← map_inv, ← map_mul]
    refine toFractionalIdeal_eq_of_valued_eq fun v ↦ ?_
    rw [Units.val_mul, FiniteAdeleRing.mul_apply, map_mul, valued_colIdele, valued_colIdele,
      hinv_sc 0 v, hinv_sc 1 v, map_mul, map_mul, valued_coe_units_inv_apply,
      mul_comm _ (Valued.v (invCol g 0 v)), mul_comm _ (Valued.v (invCol g 1 v))]
    rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with hle | hle
    · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_right hle zero_le), mul_comm]
    · rw [max_eq_left hle, max_eq_left (mul_le_mul_of_nonneg_right hle zero_le), mul_comm]
  have hdet_sc : toFractionalIdeal (g * scalarGL x).det =
      toFractionalIdeal g.det * (toFractionalIdeal x) ^ 2 := by
    have hd : (g * scalarGL x).det = g.det * x ^ 2 := by
      rw [map_mul]; congr 1; apply Units.ext
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Units.val_pow_eq_pow_val, sq]
      simp [scalarGL, Matrix.GeneralLinearGroup.scalar]
    rw [hd, map_mul, map_pow]
  have hweight_sc : adelicConstWeight k (g * scalarGL x) = adelicConstWeight k g := by
    have hx_pos : (0 : ℝ) < FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) :=
      absNorm_toFractionalIdeal_pos x
    have hcol_pos : (0 : ℝ) < FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :=
      absNorm_toFractionalIdeal_pos _
    have hdet_pos : (0 : ℝ) < FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) :=
      absNorm_toFractionalIdeal_pos _
    unfold adelicConstWeight
    rw [hcol_sc, hdet_sc, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      map_mul, map_mul, map_pow, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow,
      ← Real.rpow_intCast _ k, ← Real.rpow_intCast _ k,
      Real.mul_rpow hcol_pos.le hx_pos.le, Real.mul_rpow hdet_pos.le (pow_nonneg hx_pos.le 2),
      ← Real.rpow_natCast (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) 2,
      ← Real.rpow_mul hx_pos.le]
    have hx1 : (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ) *
        (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ ((2 : ℝ) * (-(k : ℝ) / 2)) = 1 := by
      rw [← Real.rpow_add hx_pos]; convert Real.rpow_zero _ using 2; ring
    calc _ = ((FractionalIdeal.absNorm (toFractionalIdeal (colIdele g)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ) *
          (FractionalIdeal.absNorm (toFractionalIdeal g.det : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (-(k : ℝ) / 2)) *
          ((FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ (k : ℝ) *
          (FractionalIdeal.absNorm (toFractionalIdeal x : FractionalIdeal (𝓞 F)⁰ F) : ℝ) ^ ((2 : ℝ) * (-(k : ℝ) / 2))) := by ring_nf
      _ = _ := by rw [hx1, mul_one]
  have hdia := (Submodule.mem_iInf _).1 hf.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdia
  have hraw_sc : rawConstTerm 𝔫 f (g * scalarGL x) =
      (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * rawConstTerm 𝔫 f g := by
    refine rawConstTerm_eq_of_tendsto hf.1 ?_
    have hfun : (fun z ↦ f z (g * scalarGL x)) = fun z ↦
        (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * f z g := by
      ext z; exact congrFun (congrFun hdia z) g
    rw [hfun]; exact (tendsto_rawConstTerm hf.1 g).const_mul _
  have hadel_sc : adelicNormConstTerm k 𝔫 f (g * scalarGL x) =
      (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * adelicNormConstTerm k 𝔫 f g := by
    unfold adelicNormConstTerm; rw [hweight_sc, hraw_sc]; ring
  change (if mkAdelicCusp 𝔫 (g * scalarGL x) ∈ CuspPUnram p 𝔫 then
      C₀ * adelicNormConstTerm k 𝔫 f (g * scalarGL x) else 0) =
    (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) *
      (if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then C₀ * adelicNormConstTerm k 𝔫 f g else 0)
  by_cases hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫
  · simp only [hpUnram_iff.mpr hg, hg, ↓reduceIte, hadel_sc]; ring
  · simp only [mt hpUnram_iff.mp hg, hg, ↓reduceIte, mul_zero]

end CPkPure

section OddThetaNzd

private theorem exists_complement_noOmega {G : Type*} [CommGroup G] [Finite G]
    {G' : Subgroup G} {ℓ : ℕ} (hcop : Nat.Coprime (Nat.card G') ℓ)
    (hidx : ∃ k : ℕ, G'.index = ℓ ^ k) :
    ∃ P : Subgroup G, P.IsComplement' G' ∧ IsPGroup ℓ P := by
  obtain ⟨k, hk⟩ := hidx
  let P : Subgroup G := (powMonoidHom (ℓ ^ k) : G →* G).ker
  refine ⟨P, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_, fun p ↦ ⟨k, Subtype.ext p.2⟩⟩
  · rw [Subgroup.disjoint_def]; intro g hgP hgG'
    have h2 : g ^ Nat.card G' = 1 := by
      let := Fintype.ofFinite G'; rw [Nat.card_eq_fintype_card]
      exact congrArg Subtype.val (pow_card_eq_one (x := (⟨g, hgG'⟩ : G')))
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hdvd : orderOf g ∣ Nat.gcd (Nat.card G') (ℓ ^ k) :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr h2) (orderOf_dvd_iff_pow_eq_one.mpr hgP)
    rw [hcopk.gcd_eq_one, Nat.dvd_one] at hdvd; exact orderOf_eq_one_iff.mp hdvd
  · refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    have hcopk : Nat.Coprime (Nat.card G') (ℓ ^ k) := hcop.pow_right k
    have hbez : (1 : ℤ) = (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) +
        ((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k) := by
      simpa [hcopk.gcd_eq_one] using Nat.gcd_eq_gcd_ab (Nat.card G') (ℓ ^ k)
    refine ⟨g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k)), ?_,
      g ^ (((ℓ ^ k : ℕ) : ℤ) * (Nat.card G').gcdB (ℓ ^ k)), ?_, ?_⟩
    · change (g ^ ((Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k))) ^ (ℓ ^ k) = 1
      have hcard : Nat.card G' * (ℓ ^ k) = Nat.card G := by rw [← hk, Subgroup.card_mul_index]
      have hgcard : g ^ Nat.card G = 1 := by
        let := Fintype.ofFinite G; rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [← zpow_natCast, ← zpow_mul,
        show (Nat.card G' : ℤ) * (Nat.card G').gcdA (ℓ ^ k) * (ℓ ^ k : ℕ) =
          (Nat.card G : ℤ) * (Nat.card G').gcdA (ℓ ^ k) by push_cast [← hcard]; ring,
        zpow_mul, zpow_natCast, hgcard, one_zpow]
    · have hgℓ : g ^ (ℓ ^ k) ∈ G' := by
        let := Fintype.ofFinite (G ⧸ G')
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hk, Subgroup.index_eq_card,
          Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [zpow_mul, zpow_natCast]; exact G'.zpow_mem hgℓ _
    · dsimp only; rw [← zpow_add, ← hbez, zpow_one]

private noncomputable def chiComponentEquivMonoidAlgebraNoOmega {O G : Type}
    [CommRing O] [CommGroup G] {P G' : Subgroup G} (hPG' : P.IsComplement' G') (χ : G' →* Oˣ) :
    chiComponent O G G' χ ≃ₐ[O] MonoidAlgebra O P := by
  let I : Ideal (MonoidAlgebra O G) := Ideal.span (Set.range fun g : G' ↦
    MonoidAlgebra.single (g : G) (1 : O) - MonoidAlgebra.single (1 : G) (χ g : O))
  let f := MonoidAlgebra.componentProj hPG' χ
  let ι := MonoidAlgebra.mapDomainAlgHom O O P.subtype
  have hker : I = RingHom.ker f := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]; rintro _ ⟨g, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, MonoidAlgebra.componentProj_single_right,
        ← OneMemClass.coe_one P, MonoidAlgebra.componentProj_single_left, one_mul, sub_self]
    · intro x hx
      have hsub : ∀ z : MonoidAlgebra O G, z - ι (f z) ∈ I := fun z ↦ by
        induction z using MonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact I.add_mem ha hb
        | single g a =>
          obtain ⟨⟨p, h⟩, rfl⟩ := hPG'.prodMulEquiv.surjective g
          rw [Subgroup.IsComplement'.prodMulEquiv_apply, MonoidAlgebra.componentProj_single_mul]
          have heq : MonoidAlgebra.single ((p : G) * (h : G)) a -
              ι (MonoidAlgebra.single p (a * (χ h : O))) =
              MonoidAlgebra.single (p : G) a *
                (MonoidAlgebra.single (h : G) (1 : O) - MonoidAlgebra.single 1 (χ h : O)) := by
            simp [ι, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
              mul_sub, MonoidAlgebra.single_mul_single]
          rw [heq]; exact I.mul_mem_left _ (Ideal.subset_span ⟨h, rfl⟩)
      have hx0 : f x = 0 := RingHom.mem_ker.mp hx
      simpa [hx0] using hsub x
  exact (Ideal.quotientEquivAlgOfEq O hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (MonoidAlgebra.componentProj_surjective hPG' χ))

/-- `S.Θ ∈ S.R⁰` WITHOUT adjoining `|Gal(H/F)|`-th roots of unity `ω`. -/
theorem oddR_theta_mem_nonZeroDivisors_noOmega
    {ℓ : ℕ} [Fact ℓ.Prime] {F H : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H]
    [Algebra F H] [IsAbelianGalois F H] (S : OddHMFSetup ℓ F H) :
    S.Θ ∈ S.R⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro r hr
  obtain ⟨r0, rfl⟩ := Ideal.Quotient.mk_surjective r
  let G := H ≃ₐ[F] H
  let θ : chiComponent S.O G S.G' S.χ := algebraMap (MonoidAlgebra ℤ G) _ S.Θ_sharp
  have hθ2 : θ * (θ * r0) = 0 := by
    rw [← (Ideal.Quotient.mk (annihilatorIdeal θ)).map_mul] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hsq : (θ * r0) ^ 2 = 0 := by
    calc (θ * r0) ^ 2 = (θ * (θ * r0)) * r0 := by ring
      _ = 0 * r0 := by rw [hθ2]
      _ = 0 := zero_mul _
  obtain ⟨P, hPG', _⟩ := exists_complement_noOmega S.hG'_coprime S.hG'_index
  let e := chiComponentEquivMonoidAlgebraNoOmega hPG' S.χ
  let K := FractionRing S.O
  let Kbar := AlgebraicClosure K
  have : Module.Finite ℤ_[ℓ] S.O := S.finiteO
  have hinjO : Function.Injective (algebraMap ℤ_[ℓ] S.O) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero S.O := ⟨fun m n h ↦ CharZero.cast_injective <| hinjO <| by simpa using h⟩
  have hOK : Function.Injective (algebraMap S.O K) := IsFractionRing.injective S.O K
  let ι : S.O →+* Kbar := (algebraMap K Kbar).comp (algebraMap S.O K)
  have hι : Function.Injective ι := (algebraMap K Kbar).injective.comp hOK
  have : CharZero Kbar := ⟨fun m n h ↦ CharZero.cast_injective <| hι <| by simpa using h⟩
  let := Fintype.ofFinite P
  have hexp : Monoid.exponent P ∣ Fintype.card P :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun _ ↦ pow_card_eq_one
  have hne0 : Monoid.exponent P ≠ 0 := fun h0 ↦ Fintype.card_ne_zero (zero_dvd_iff.mp (h0 ▸ hexp))
  have : NeZero ((Monoid.exponent P : ℕ) : Kbar) := ⟨Nat.cast_ne_zero.mpr hne0⟩
  have : HasEnoughRootsOfUnity Kbar (Monoid.exponent P) := inferInstance
  let j : MonoidAlgebra S.O P →+* MonoidAlgebra Kbar P := MonoidAlgebra.mapRingHom P ι
  have hj : Function.Injective j := fun a b hab ↦ by
    ext p; apply hι; simpa [j] using congrArg (fun z : MonoidAlgebra Kbar P ↦ z.coeff p) hab
  let Φ : chiComponent S.O G S.G' S.χ →+* ((P →* Kbarˣ) → Kbar) :=
    RingHom.pi fun ψ : P →* Kbarˣ ↦ ψ.charEval.toRingHom.comp (j.comp e.toRingHom)
  have hΦ : Function.Injective Φ := fun a b hab ↦
    e.injective <| hj <| Set.jointEval_injective <| funext fun ⟨ψ, _⟩ ↦ by
      simpa [Set.jointEval_apply, Φ] using congrFun hab ψ
  have hθr : θ * r0 = 0 := hΦ (by
    rw [map_zero]; funext ψ
    have h0 : Φ (θ * r0) ψ ^ 2 = 0 := by
      have := congrArg (fun z ↦ Φ z ψ) hsq
      simpa [map_pow, map_zero] using this
    exact sq_eq_zero_iff.mp h0)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hθr

end OddThetaNzd

section OpaqueHelpers

/-- Opaque cast of `NarrowRayClassGroup` characters across equal ideals. -/
def castRayClassHom {F : Type*} [Field F] [NumberField F] {R : Type*} [CommRing R]
    {I J : (Ideal (𝓞 F))⁰} (h : I = J) (ψ : NarrowRayClassGroup J →* Rˣ) :
    NarrowRayClassGroup I →* Rˣ := by
  subst h; exact ψ

theorem wkChar_one_eq_castRayClassHom_comp {F : Type*} [Field F] [NumberField F]
    {R : Type*} [CommRing R] {I 𝔠 : (Ideal (𝓞 F))⁰} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hI : I = 𝔠) (hdivI : I.1 ∣ (wkLevel 𝔠 T ∅ .one).1)
    (ψ : NarrowRayClassGroup 𝔠 →* Rˣ) :
    wkChar 𝔠 T ∅ .one ψ = (castRayClassHom hI ψ).comp (TauCeti.GlobalNumberFields.classMap
      (𝔪 := narrowRayModulus I) (𝔫 := narrowRayModulus (wkLevel 𝔠 T ∅ .one))
      (Modulus.dvd_iff.mpr ⟨show (narrowRayModulus I).finitePart ∣
        (narrowRayModulus (wkLevel 𝔠 T ∅ .one)).finitePart from hdivI, Finset.Subset.refl _⟩)) := by
  subst hI; exact MonoidHom.ext fun _ ↦ rfl

theorem unitsMap_comp_wkChar {F : Type*} [Field F] [NumberField F]
    {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (𝔠 : (Ideal (𝓞 F))⁰) (T : Finset (HeightOneSpectrum (𝓞 F)))
    (ψ : NarrowRayClassGroup 𝔠 →* Aˣ) :
    (Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψ) =
      wkChar 𝔠 T ∅ .one ((Units.map φ.toMonoidHom).comp ψ) :=
  MonoidHom.ext fun _ ↦ Units.ext rfl

theorem mem_modularFormsChar_unitsMap_wkChar {F : Type*} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F]
    {R : Type*} [CommRing R] {f : AdelicFn F} {k : ℤ} {𝔠 : (Ideal (𝓞 F))⁰}
    {T : Finset (HeightOneSpectrum (𝓞 F))} (φ : R →+* ℂ) (ψ : NarrowRayClassGroup 𝔠 →* Rˣ)
    (h : f ∈ ModularFormsChar k (wkLevel 𝔠 T ∅ .one)
      (wkChar 𝔠 T ∅ .one ((Units.map φ.toMonoidHom).comp ψ))) :
    f ∈ ModularFormsChar k (wkLevel 𝔠 T ∅ .one)
      ((Units.map φ.toMonoidHom).comp (wkChar 𝔠 T ∅ .one ψ)) := by
  rwa [unitsMap_comp_wkChar]

end OpaqueHelpers

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
