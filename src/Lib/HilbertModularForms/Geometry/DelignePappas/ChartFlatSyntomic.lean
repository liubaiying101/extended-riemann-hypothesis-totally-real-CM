module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.Syntomic.StandardSyntomic
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFiberDim
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.RegularLocalRing.MiracleFlatness

/-!
# Chart Flatness and Standard Syntomicity via Miracle Flatness

Proves that `univFactorMap r s : ℤ[c_0, …, c_{r+s-1}] → ℤ[a, c, b, d]` is flat via Miracle
Flatness (`TauCeti.Algebra.flat_of_isCohenMacaulay`) and `ringKrullDim_dpChartRing_field`, and
deduces by base change that `DPChartRing E r s` is flat and standard syntomic of relative
dimension `r + s` over any commutative ring `R`.
-/

@[expose] public section

noncomputable section

open TensorProduct MvPolynomial Polynomial
open TauCeti

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- The universal polynomial-factorization map `ℤ[c_0, …, c_{r+s-1}] →ₐ[ℤ] ℤ[a, c, b, d]` sending
`c_k` to the `T^k`-coefficient of `P₁(T) P₂(T) - Q₁(T) Q₂(T)`. -/
def univFactorMap (r s : ℕ) :
    MvPolynomial (Fin (r + s)) ℤ →ₐ[ℤ] MvPolynomial (ChartVar r s) ℤ :=
  MvPolynomial.aeval fun k ↦ (polyP₁ ℤ r s * polyP₂ ℤ r s - polyQ₁ ℤ r s * polyQ₂ ℤ r s).coeff k

private noncomputable def chartBaseChangeEquiv {R : Type u} [CommRing R] {r s : ℕ}
    [Algebra (MvPolynomial (Fin (r + s)) ℤ) R] (E : Polynomial R)
    (hcoeff : ∀ k : Fin (r + s),
      algebraMap (MvPolynomial (Fin (r + s)) ℤ) R (MvPolynomial.X k) = E.coeff k) :
    letI : Algebra (MvPolynomial (Fin (r + s)) ℤ) (MvPolynomial (ChartVar r s) ℤ) :=
      (univFactorMap r s).toRingHom.toAlgebra
    (R ⊗[MvPolynomial (Fin (r + s)) ℤ] MvPolynomial (ChartVar r s) ℤ) ≃ₐ[R]
      DPChartRing E r s := by
  let A := MvPolynomial (Fin (r + s)) ℤ
  let B := MvPolynomial (ChartVar r s) ℤ
  let _ : Algebra A B := (univFactorMap r s).toRingHom.toAlgebra
  let _ : Algebra A (DPChartRing E r s) :=
    { algebraMap := (algebraMap R (DPChartRing E r s)).comp (algebraMap A R)
      commutes' := fun _ _ ↦ mul_comm _ _
      smul_def' := fun a x ↦ by
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [← IsScalarTower.algebraMap_smul R a x, Algebra.smul_def] }
  let ψ : B →+* MvPolynomial (ChartVar r s) R := MvPolynomial.map (Int.castRingHom R)
  have hψX (v : ChartVar r s) : ψ (MvPolynomial.X v) = MvPolynomial.X v := by
    rw [MvPolynomial.map_X]
  have hψ_P1 : (polyP₁ ℤ r s).map ψ = polyP₁ R r s := by
    simp only [polyP₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hψX]
  have hψ_P2 : (polyP₂ ℤ r s).map ψ = polyP₂ R r s := by
    simp only [polyP₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hψX]
  have hψ_Q1 : (polyQ₁ ℤ r s).map ψ = polyQ₁ R r s := by
    simp only [polyQ₁, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hψX]
  have hψ_Q2 : (polyQ₂ ℤ r s).map ψ = polyQ₂ R r s := by
    simp only [polyQ₂, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, hψX]
  have hψ_univ (k : Fin (r + s)) :
      ψ (univFactorMap r s (MvPolynomial.X k)) =
        (polyP₁ R r s * polyP₂ R r s - polyQ₁ R r s * polyQ₂ R r s).coeff k := by
    simp only [univFactorMap, MvPolynomial.aeval_X]
    rw [← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul,
      hψ_P1, hψ_P2, hψ_Q1, hψ_Q2]
  let φ₀ : B →+* DPChartRing E r s := (Ideal.Quotient.mk (chartIdeal E r s)).comp ψ
  let φ : B →ₐ[A] DPChartRing E r s :=
    { toRingHom := φ₀
      commutes' := fun a ↦ by
        change φ₀ (univFactorMap r s a) =
          (algebraMap R (DPChartRing E r s)) (algebraMap A R a)
        induction a using MvPolynomial.induction_on with
        | C n => simp [φ₀, ψ]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p k hp =>
          simp only [map_mul, hp]
          congr 1
          have hrel : Ideal.Quotient.mk (chartIdeal E r s) (chartRelation E r s k) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
          rw [chartRelation, chartRelPoly, Polynomial.coeff_sub, map_sub, sub_eq_zero] at hrel
          change Ideal.Quotient.mk (chartIdeal E r s) (ψ (univFactorMap r s (MvPolynomial.X k))) = _
          rw [hψ_univ k, hrel, hcoeff k, Polynomial.coeff_map]
          rfl }
  let toFun : (R ⊗[A] B) →ₐ[R] DPChartRing E r s :=
    Algebra.TensorProduct.lift (Algebra.ofId R _) φ fun _ _ ↦ Commute.all _ _
  let g : ChartVar r s → R ⊗[A] B := fun v ↦ (1 : R) ⊗ₜ[A] MvPolynomial.X v
  have hg_comp : ((MvPolynomial.aeval g).toRingHom.comp ψ) =
      (Algebra.TensorProduct.includeRight : B →ₐ[A] R ⊗[A] B).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro n; simp [ψ]
    · intro v; simp [ψ, g]
  let invFun : DPChartRing E r s →ₐ[R] R ⊗[A] B :=
    Ideal.Quotient.liftₐ (chartIdeal E r s) (MvPolynomial.aeval g) fun a ha ↦ by
      change a ∈ RingHom.ker _
      refine Ideal.span_le.mpr ?_ ha
      rintro _ ⟨k, rfl⟩
      change MvPolynomial.aeval g (chartRelation E r s k) = 0
      rw [chartRelation, chartRelPoly, Polynomial.coeff_sub, map_sub, sub_eq_zero, ← hψ_univ k]
      have hinc : (MvPolynomial.aeval g) (ψ (univFactorMap r s (MvPolynomial.X k))) =
          (1 : R) ⊗ₜ[A] algebraMap A B (MvPolynomial.X k) :=
        DFunLike.congr_fun hg_comp (univFactorMap r s (MvPolynomial.X k))
      rw [hinc, Polynomial.coeff_map, MvPolynomial.aeval_C, ← hcoeff k]
      trans (algebraMap A R (MvPolynomial.X k)) ⊗ₜ[A] (1 : B)
      · rw [Algebra.algebraMap_eq_smul_one (R := A) (A := B),
          Algebra.algebraMap_eq_smul_one (R := A) (A := R)]
        exact (TensorProduct.smul_tmul (MvPolynomial.X k : A) (1 : R) (1 : B)).symm
      · rfl
  have hinv (q : MvPolynomial (ChartVar r s) R) :
      invFun (Ideal.Quotient.mk (chartIdeal E r s) q) = MvPolynomial.aeval g q := rfl
  have hto (x : B) : toFun ((1 : R) ⊗ₜ[A] x) = φ x := by simp [toFun]
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun v ↦ ?_)
    change toFun (invFun (Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v))) =
      Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)
    rw [hinv, MvPolynomial.aeval_X]
    change toFun ((1 : R) ⊗ₜ[A] MvPolynomial.X v) = _
    rw [hto]
    simp [φ, φ₀, ψ, hψX]
  · refine Algebra.TensorProduct.ext (by ext) (AlgHom.ext fun b ↦ ?_)
    change invFun (toFun ((1 : R) ⊗ₜ[A] b)) = (1 : R) ⊗ₜ[A] b
    rw [hto]
    induction b using MvPolynomial.induction_on with
    | C n =>
      change invFun (φ (n : B)) = (1 : R) ⊗ₜ[A] (n : B)
      rw [map_intCast φ, map_intCast invFun]
      exact (map_intCast (Algebra.TensorProduct.includeRight : B →ₐ[A] R ⊗[A] B) n).symm
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | mul_X p v hp =>
      have hv : invFun (φ (MvPolynomial.X v)) = (1 : R) ⊗ₜ[A] MvPolynomial.X v := by
        change invFun (Ideal.Quotient.mk (chartIdeal E r s) (ψ (MvPolynomial.X v))) = _
        rw [hinv, hψX, MvPolynomial.aeval_X]
      rw [map_mul, map_mul, hp, hv, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  rcases eq_or_ne P ⊥ with rfl | hP0
  · refine eq_bot_iff.mpr fun n hn ↦ ?_
    by_contra hn0
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (n.natAbs + 1)
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Int.prime_iff_natAbs_prime.mpr (by simpa)).irreducible
    have hdvd : (p : ℤ) ∣ n := Ideal.mem_span_singleton.mp (Ideal.mem_sInf.mp hn ⟨bot_le, hm⟩)
    have hle : p ≤ n.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hn0) (Int.natCast_dvd.mp hdvd)
    omega
  · have : P.IsMaximal := hP.isMaximal hP0
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem mvPolynomial_int_height_of_isMaximal {ι : Type*} [Finite ι]
    (M : Ideal (MvPolynomial ι ℤ)) [M.IsMaximal] : M.height = 1 + Nat.card ι := by
  revert M
  induction ι using Finite.induction_empty_option with
  | of_equiv e H =>
    intro M _
    have := H (M.comap (MvPolynomial.renameEquiv ℤ e).toRingEquiv)
    rwa [RingEquiv.height_comap, Nat.card_congr e] at this
  | h_empty =>
    intro M _
    let e := MvPolynomial.isEmptyRingEquiv ℤ PEmpty
    let P := M.map e
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have hnot : ¬ IsField ℤ := fun h ↦ by
      obtain ⟨x, hx⟩ := h.mul_inv_cancel (show (2 : ℤ) ≠ 0 by omega)
      omega
    rw [← e.height_map M, IsPrincipalIdealRing.height_eq_one_of_isMaximal P hnot]
    simp
  | h_option IH =>
    rename_i α _
    intro M _
    have _ : IsJacobsonRing ℤ := isJacobsonRing_int
    let e := (MvPolynomial.optionEquivLeft ℤ α).toRingEquiv
    let P := M.map e
    have : P.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have : (P.under (MvPolynomial α ℤ)).IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing P
    rw [← e.height_map M, Polynomial.height_eq_height_add_one (P.under (MvPolynomial α ℤ)) P,
      IH, Finite.card_option, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Miracle flatness for `univFactorMap r s`: both polynomial rings over `ℤ` are regular (hence
Cohen–Macaulay), and every fibre has Krull dimension `r + s`. -/
theorem flat_univFactorMap (r s : ℕ) :
    (univFactorMap r s).toRingHom.Flat := by
  let A := MvPolynomial (Fin (r + s)) ℤ
  let B := MvPolynomial (ChartVar r s) ℤ
  let f : A →+* B := (univFactorMap r s).toRingHom
  let _ : Algebra A B := f.toAlgebra
  change (algebraMap A B).Flat
  rw [RingHom.flat_algebraMap_iff]
  refine Module.flat_of_isLocalized_maximal B B (fun M ↦ Localization.AtPrime M)
    (fun M ↦ Algebra.linearMap B _) fun M _ ↦ ?_
  let p : Ideal A := M.comap f
  have _ : p.IsPrime := Ideal.comap_isPrime f M
  have _ : p.IsMaximal := by
    have _ : IsJacobsonRing ℤ := isJacobsonRing_int
    let _ := Ideal.Quotient.field M
    have hftB : Algebra.FiniteType ℤ B := inferInstance
    have hftBM : Algebra.FiniteType B (B ⧸ M) := inferInstance
    have _ : Algebra.FiniteType ℤ (B ⧸ M) := Algebra.FiniteType.trans hftB hftBM
    have _ : Module.Finite ℤ (B ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℤ (B ⧸ M)
    have hintZ : Algebra.IsIntegral ℤ (B ⧸ M) := inferInstance
    let gA : A →+* B ⧸ M := (Ideal.Quotient.mk M).comp f
    have hcomp : gA.comp (algebraMap ℤ A) = algebraMap ℤ (B ⧸ M) := RingHom.ext_int _ _
    have hintA : gA.IsIntegral := fun x ↦ by
      obtain ⟨P, hPm, hPx⟩ := hintZ.isIntegral x
      refine ⟨P.map (algebraMap ℤ A), hPm.map _, ?_⟩
      rw [Polynomial.eval₂_map, hcomp]
      exact hPx
    have hp_eq : p = (⊥ : Ideal (B ⧸ M)).comap gA := by
      ext x
      simp [p, gA, Ideal.Quotient.eq_zero_iff_mem]
    rw [hp_eq]
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal gA hintA ⊥
  let R := Localization.AtPrime p
  let S := Localization.AtPrime M
  let _ : Algebra R S := (Localization.localRingHom p M f rfl).toAlgebra
  have _ : IsScalarTower A R S :=
    .of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map p M f rfl x).symm
  have _ : IsLocalHom (algebraMap R S) := Localization.isLocalHom_localRingHom p M f rfl
  have _ : Module.Flat A R := IsLocalization.flat R p.primeCompl
  suffices hRS : Module.Flat R S from Module.Flat.trans A R S
  have _ : IsNoetherianRing S := IsLocalization.isNoetherianRing M.primeCompl S inferInstance
  have hS_cm : Module.IsCohenMacaulay S S :=
    (TauCeti.Ring.IsCohenMacaulay.of_isRegularRing (R := B)).isCohenMacaulay_localization M
  refine TauCeti.Algebra.flat_of_isCohenMacaulay hS_cm ?_
  have hdimS : ringKrullDim S = (1 + 2 * (r + s) : ℕ) := by
    have hcard : Nat.card (ChartVar r s) = 2 * (r + s) := by
      simp [ChartVar]; omega
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height M S, mvPolynomial_int_height_of_isMaximal,
      hcard]
    norm_cast
  have hdimR : ringKrullDim R = (1 + (r + s) : ℕ) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R, mvPolynomial_int_height_of_isMaximal]
    simp
  have _ : M.IsPrime := Ideal.IsMaximal.isPrime ‹_›
  have _ : M.LiesOver p := ⟨rfl⟩
  let Q' := PrimeSpectrum.primesOverOrderIsoFiber A B p ⟨M, ‹_›, ‹_›⟩
  let Q : Ideal (p.Fiber B) := Q'.asIdeal
  have _ : Q.IsPrime := Q'.isPrime
  have hQM : Q.comap Algebra.TensorProduct.includeRight = M :=
    congrArg (fun x : p.primesOver B ↦ (x : Ideal B))
      ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm_apply_apply ⟨M, ‹_›, ‹_›⟩)
  have _ : Q.IsMaximal := by
    refine ⟨Q'.isPrime.ne_top, fun J hQJ ↦ by_contra fun hJtop ↦ ?_⟩
    obtain ⟨m', hm', hJm'⟩ := Ideal.exists_le_maximal J hJtop
    have hm'_prime : m'.IsPrime := hm'.isPrime
    have hlt : Q' < (⟨m', hm'_prime⟩ : PrimeSpectrum (p.Fiber B)) := hQJ.trans_le hJm'
    have hlt' := (PrimeSpectrum.primesOverOrderIsoFiber A B p).symm.strictMono hlt
    have hlt'' : (⟨M, ‹_›, ‹_›⟩ : p.primesOver B) <
        (PrimeSpectrum.primesOverOrderIsoFiber A B p).symm ⟨m', hm'_prime⟩ :=
      ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm_apply_apply ⟨M, ‹_›, ‹_›⟩) ▸ hlt'
    have hMlt : M < ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm ⟨m', hm'_prime⟩).1 := hlt''
    exact absurd (‹M.IsMaximal›.eq_of_le
      ((PrimeSpectrum.primesOverOrderIsoFiber A B p).symm ⟨m', hm'_prime⟩).2.1.ne_top hMlt.le)
      hMlt.ne
  have hI : (IsLocalRing.maximalIdeal R).map (algebraMap R S) = p.map (algebraMap A S) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  let r0 := Q.comap (Algebra.TensorProduct.includeRight : B →ₐ[A] p.Fiber B)
  let _ : Algebra R (Localization.AtPrime r0) := Localization.AtPrime.algebraOfLiesOver p r0
  let _ : IsScalarTower A R (Localization.AtPrime r0) :=
    .of_algebraMap_eq fun x ↦ (Localization.localRingHom_to_map p r0 f _ x).symm
  have hprime : r0.primeCompl = M.primeCompl := Submonoid.ext fun x ↦ by simp [r0, hQM]
  have _ : IsLocalization r0.primeCompl S := by rw [hprime]; infer_instance
  let e_loc : Localization.AtPrime r0 ≃ₐ[B] S :=
    IsLocalization.algEquiv r0.primeCompl (Localization.AtPrime r0) S
  have he_map : p.map (algebraMap A S) =
      (p.map (algebraMap A (Localization.AtPrime r0))).map e_loc.toRingEquiv := by
    rw [← Ideal.map_coe e_loc.toRingEquiv, Ideal.map_map]
    congr 1
    refine RingHom.ext fun x ↦ ?_
    change algebraMap B S (f x) = e_loc (algebraMap B (Localization.AtPrime r0) (f x))
    exact (e_loc.commutes (f x)).symm
  let e_quot : (Localization.AtPrime Q) ≃+*
      (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) :=
    (Ideal.Fiber.localizationAlgEquivQuotient p Q).toRingEquiv.trans
      ((Ideal.quotientEquiv _ _ e_loc.toRingEquiv he_map).trans (Ideal.quotEquivOfEq hI.symm))
  have hdim_fib : ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map (algebraMap R S)) =
      (r + s : ℕ) := by
    rw [← ringKrullDim_eq_of_ringEquiv e_quot, IsLocalization.AtPrime.ringKrullDim_eq_height Q]
    let K := p.ResidueField
    let EK : Polynomial K := Polynomial.X ^ (r + s) +
      ∑ k : Fin (r + s), Polynomial.C (algebraMap A K (MvPolynomial.X k)) * Polynomial.X ^ (k : ℕ)
    have hEK_deg_sum :
        (∑ k : Fin (r + s),
          Polynomial.C (algebraMap A K (MvPolynomial.X k)) * Polynomial.X ^ (k : ℕ)).degree <
          (Polynomial.X ^ (r + s) : Polynomial K).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (r + s))).mpr fun k _ ↦ ?_
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
    have hEK_monic : EK.Monic := (Polynomial.monic_X_pow (r + s)).add_of_left hEK_deg_sum
    have hEK_deg : EK.natDegree = r + s := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hEK_deg_sum, Polynomial.natDegree_X_pow]
    have hEK_coeff (k : Fin (r + s)) : algebraMap A K (MvPolynomial.X k) = EK.coeff k := by
      simp [EK, k.isLt.ne]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj]
      · simp
    let e_fib := chartBaseChangeEquiv EK hEK_coeff
    have hQ_ht : Q.height = (Q.map e_fib).height := (e_fib.toRingEquiv.height_map Q).symm
    have _ : (Q.map e_fib).IsMaximal := Ideal.map_isMaximal_of_equiv e_fib.toRingEquiv
    have h_le := (dpChartPresentation EK r s).dimension_le_height_of_isMaximal (Q.map e_fib)
    have h_dim : ringKrullDim (DPChartRing EK r s) = (r + s : ℕ) :=
      ringKrullDim_dpChartRing_field hEK_monic hEK_deg
    have h_ge := Ideal.height_le_ringKrullDim_of_isPrime (I := Q.map e_fib)
    rw [h_dim] at h_ge
    have h_le' : ((r + s : ℕ) : ℕ∞) ≤ (Q.map e_fib).height := by
      simpa [Algebra.Presentation.dimension, Nat.card_sum, Nat.card_fin,
        show r + s + (s + r) - (r + s) = r + s by omega] using h_le
    have h_ge' : (Q.map e_fib).height ≤ ((r + s : ℕ) : ℕ∞) := by exact_mod_cast h_ge
    rw [hQ_ht, le_antisymm h_ge' h_le']
    norm_cast
  rw [hdimS, hdimR, hdim_fib]
  norm_cast
  omega

/-- Base change of `flat_univFactorMap`: for ANY commutative ring `R` and ANY monic `E ∈ R[T]` of
degree `r + s`, `DPChartRing E r s` is flat over `R`. -/
theorem flat_dpChartRing {R : Type u} [CommRing R] {E : Polynomial R} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    Module.Flat R (DPChartRing E r s) := by
  let _ := hE
  let _ := hdeg
  let A := MvPolynomial (Fin (r + s)) ℤ
  let B := MvPolynomial (ChartVar r s) ℤ
  let _ : Algebra A B := (univFactorMap r s).toRingHom.toAlgebra
  let _ : Algebra A R :=
    (MvPolynomial.eval₂Hom (Int.castRingHom R) (fun k : Fin (r + s) ↦ E.coeff k)).toAlgebra
  have hflat : Module.Flat A B := (RingHom.flat_algebraMap_iff).mp (flat_univFactorMap r s)
  have hbc : Module.Flat R (R ⊗[A] B) := Module.Flat.baseChange A R B
  exact Module.Flat.of_linearEquiv
    (chartBaseChangeEquiv E (fun k ↦ by
      simp [RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_X'])).symm.toLinearEquiv

/-- Every chart `DPChartRing E r s` is standard syntomic (flat LCI) of relative dimension `r + s`
over `R`. -/
theorem isStandardSyntomic_dpChartRing {R : Type u} [CommRing R] {E : Polynomial R} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension (r + s) R (DPChartRing E r s) := by
  have : Module.Flat R (DPChartRing E r s) := flat_dpChartRing hE hdeg
  refine (dpChartPresentation E r s).isStandardSyntomicOfRelativeDimension
    (by simp [ChartVar]; omega) fun p _ _ ↦ ?_
  obtain ⟨e⟩ := exists_algEquiv_dpChartRing_baseChange (R' := p.ResidueField) E r s
  rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv]
  exact ringKrullDim_dpChartRing_field (hE.map _) (by rw [hE.natDegree_map, hdeg])

end Lib.HilbertModularForms.Geometry.DelignePappas
