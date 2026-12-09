module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.NumberTheory.Padics.PadicIntAdicCompletion
public import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

/-!
# Local Decomposition of `𝓞_F ⊗ ℤ_p` and Eisenstein Data

Proves the finiteness of primes above `p`, the local decomposition
`ℤ_[p] ⊗[ℤ] 𝓞 F ≃+* ∏_{𝔭 ∣ p} 𝓞_{F_𝔭}`, and the ramification-inertia identity
`∑_{𝔭 ∣ p} e_𝔭 f_𝔭 = [F : ℚ]`. Also defines `EisensteinDatum`.
-/

@[expose] public section

noncomputable section

open TensorProduct IsDedekindDomain NumberField
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- Height-one primes of `𝓞 F` lying over a rational prime `p`. -/
abbrev PrimesAbove (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] : Type :=
  {v : HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

/-- A monic Eisenstein polynomial of positive degree over `R` at an ideal `I`. -/
structure EisensteinDatum (R : Type u) [CommRing R] (I : Ideal R) where
  poly : Polynomial R
  monic : poly.Monic
  eisenstein : poly.IsEisensteinAt I
  pos_deg : 0 < poly.natDegree

/-- The height-one prime `(p)` of `ℤ`. -/
def intPrimeSpectrum (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p : ℤ)}
  isPrime := Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) |>.mpr
    (Nat.prime_iff_prime_int.mp Fact.out)
  ne_bot := by simp [(Fact.out : p.Prime).ne_zero]

/-- Any prime of `𝓞 F` containing `p` lies over `intPrimeSpectrum p`. -/
lemma liesOver_intPrimeSpectrum {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {v : HeightOneSpectrum (𝓞 F)} (hv : (p : 𝓞 F) ∈ v.asIdeal) :
    v.asIdeal.LiesOver (intPrimeSpectrum p).asIdeal := by
  have hmax : (intPrimeSpectrum p).asIdeal.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      ((Nat.prime_iff_prime_int.mp Fact.out).irreducible)
  have hle : (intPrimeSpectrum p).asIdeal ≤ Ideal.under ℤ v.asIdeal := by
    rw [intPrimeSpectrum, Ideal.span_singleton_le_iff_mem]
    simpa [Ideal.under_def] using hv
  exact ⟨hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle⟩

/-- Only finitely many height-one primes of `𝓞 F` lie above `p`. -/
theorem finite_primesAbove (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Finite (PrimesAbove F p) := by
  have : Finite {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver (intPrimeSpectrum p).asIdeal} :=
    HeightOneSpectrum.finite_liesOver (𝓞 F) (intPrimeSpectrum p)
  exact Finite.of_injective
    (fun v : PrimesAbove F p ↦
      (⟨v.1, liesOver_intPrimeSpectrum v.2⟩ :
        {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver (intPrimeSpectrum p).asIdeal}))
    (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- Equivalence between `ℤ_[p]` and `(intPrimeSpectrum p).adicCompletionIntegers ℚ`. -/
def padicIntEquivCompletion (p : ℕ) [Fact p.Prime] :
    ℤ_[p] ≃+* (intPrimeSpectrum p).adicCompletionIntegers ℚ := by
  let pZ := intPrimeSpectrum p
  let O := pZ.adicCompletionIntegers ℚ
  have hle : pZ.asIdeal ≤ (IsLocalRing.maximalIdeal O).comap (algebraMap ℤ O) :=
    (pZ.under_maximalIdeal_adicCompletionIntegers (K := ℚ)).ge
  let f := AdicCompletion.mapₐ (R := ℤ) (Algebra.ofId ℤ O) hle
  have hf : Function.Bijective f := AdicCompletion.mapₐ_bijective _ hle fun n ↦
    pZ.quotientMap_maximalIdeal_pow_bijective n
  exact (PadicInt.adicCompletionRingEquiv p).trans <|
    (RingEquiv.ofBijective f hf).trans
      (AdicCompletion.ofAlgEquiv (IsLocalRing.maximalIdeal O)).toRingEquiv.symm

private lemma exists_tmul_add_pow_smul {M : Type*} [AddCommGroup M] (p n : ℕ) [Fact p.Prime]
    (t : ℤ_[p] ⊗[ℤ] M) :
    ∃ (a : M) (t' : ℤ_[p] ⊗[ℤ] M), t = 1 ⊗ₜ[ℤ] a + (p : ℤ_[p]) ^ n • t' := by
  induction t using TensorProduct.inductionOn with
  | tmul z m =>
    let r : ℤ := (PadicInt.toZModPow n z).cast
    have hmem : z - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_cast,
        ZMod.cast_id]
      exact sub_self _
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
    refine ⟨r • m, w ⊗ₜ[ℤ] m, ?_⟩
    rw [eq_add_of_sub_eq' hw, add_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      show (r : ℤ_[p]) = r • (1 : ℤ_[p]) from (zsmul_one r).symm, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨a₁, t₁, rfl⟩ := hx; obtain ⟨a₂, t₂, rfl⟩ := hy
    exact ⟨a₁ + a₂, t₁ + t₂, by rw [tmul_add, smul_add]; abel⟩

private lemma eval_pow_smul_tensor {M : Type} [AddCommGroup M] [Module.Finite ℤ M] (p n : ℕ)
    [Fact p.Prime] (t' : ℤ_[p] ⊗[ℤ] M) :
    AdicCompletion.eval (Ideal.span {(p : ℤ)}) M n
        (PadicInt.tensorAdicCompletionEquiv p M ((p : ℤ_[p]) ^ n • t')) = 0 := by
  rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul]
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
    (AdicCompletion.eval (Ideal.span {(p : ℤ)}) M n (PadicInt.tensorAdicCompletionEquiv p M t'))
  rw [← hm, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    ← Nat.cast_smul_eq_nsmul ℤ]
  exact Submodule.smul_mem_smul (by rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    Nat.cast_pow]) trivial

/-- Local decomposition `ℤ_[p] ⊗[ℤ] 𝓞 F ≃+* ∏_{𝔭 ∣ p} 𝓞_{F_𝔭}` compatible with the canonical
embeddings of `𝓞 F`. -/
theorem exists_localDecompEquiv (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    ∃ e : (ℤ_[p] ⊗[ℤ] 𝓞 F) ≃+* ∀ v : PrimesAbove F p, v.1.adicCompletionIntegers F,
      ∀ (x : 𝓞 F) (v : PrimesAbove F p),
        e (1 ⊗ₜ[ℤ] x) v = algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) x := by
  have : Finite (PrimesAbove F p) := finite_primesAbove F p
  let : Fintype (PrimesAbove F p) := Fintype.ofFinite _
  let pZ := intPrimeSpectrum p
  let φ : ℤ_[p] ⊗[ℤ] 𝓞 F →+* ∀ v : PrimesAbove F p, v.1.adicCompletionIntegers F :=
    RingHom.pi fun v ↦
      have : v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum v.2
      (Algebra.TensorProduct.lift
        (RingHom.toIntAlgHom ((HeightOneSpectrum.adicCompletionIntegersExtension ℚ F pZ v.1).comp
          (padicIntEquivCompletion p).toRingHom))
        (IsScalarTower.toAlgHom ℤ (𝓞 F) (v.1.adicCompletionIntegers F))
        fun _ _ ↦ mul_comm _ _).toRingHom
  have hφ_tmul (x : 𝓞 F) (v : PrimesAbove F p) :
      φ (1 ⊗ₜ[ℤ] x) v = algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) x := by simp [φ]
  have hφ_pow_smul (n : ℕ) (t' : ℤ_[p] ⊗[ℤ] 𝓞 F) (v : PrimesAbove F p) :
      φ ((p : ℤ_[p]) ^ n • t') v = (p : v.1.adicCompletionIntegers F) ^ n * φ t' v := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
      Nat.cast_pow]
  let I₀ : Ideal (𝓞 F) := Ideal.span {(p : 𝓞 F)}
  have hI₀ : I₀ ≠ ⊥ := by simp [I₀, (Fact.out : p.Prime).ne_zero]
  let e_v (v : PrimesAbove F p) : ℕ := (UniqueFactorizationMonoid.normalizedFactors I₀).count v.1.asIdeal
  have hev_mem (v : PrimesAbove F p) :
      v.1.asIdeal ∈ UniqueFactorizationMonoid.normalizedFactors I₀ :=
    (Ideal.mem_normalizedFactors_iff hI₀).mpr
      ⟨v.1.isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr v.2)⟩
  have hev_pos (v : PrimesAbove F p) : 0 < e_v v := Multiset.count_pos.mpr (hev_mem v)
  have hprod : ∏ v : PrimesAbove F p, v.1.asIdeal ^ e_v v = I₀ := by
    have hsub : (UniqueFactorizationMonoid.normalizedFactors I₀).toFinset =
        Finset.image (fun v : PrimesAbove F p ↦ v.1.asIdeal) Finset.univ := by
      ext P
      simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hP
        obtain ⟨hPp, hle⟩ := (Ideal.mem_normalizedFactors_iff hI₀).mp hP
        exact ⟨⟨⟨P, hPp, fun h0 ↦ hI₀ (le_bot_iff.mp (h0 ▸ hle))⟩,
          hle (Ideal.subset_span rfl)⟩, rfl⟩
      · rintro ⟨v, rfl⟩; exact hev_mem v
    calc ∏ v : PrimesAbove F p, v.1.asIdeal ^ e_v v
        = ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors I₀).toFinset,
            P ^ (UniqueFactorizationMonoid.normalizedFactors I₀).count P := by
          rw [hsub, Finset.prod_image (fun a _ b _ hab ↦ Subtype.ext (HeightOneSpectrum.ext hab))]
      _ = ((UniqueFactorizationMonoid.normalizedFactors I₀).map id).prod :=
          (Finset.prod_multiset_map_count _ id).symm
      _ = I₀ := by rw [Multiset.map_id, Ideal.prod_normalizedFactors_eq_self hI₀]
  have hprod_pow (n : ℕ) : ∏ v : PrimesAbove F p, v.1.asIdeal ^ (n * e_v v) = I₀ ^ n := by
    calc ∏ v : PrimesAbove F p, v.1.asIdeal ^ (n * e_v v)
        = ∏ v : PrimesAbove F p, (v.1.asIdeal ^ e_v v) ^ n := by simp_rw [mul_comm n, pow_mul]
      _ = (∏ v : PrimesAbove F p, v.1.asIdeal ^ e_v v) ^ n := by rw [Finset.prod_pow]
      _ = I₀ ^ n := by rw [hprod]
  have hle_pow (n : ℕ) (v : PrimesAbove F p) : I₀ ^ n ≤ v.1.asIdeal ^ (n * e_v v) :=
    hprod_pow n ▸ Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
  have hp_mem (n : ℕ) (v : PrimesAbove F p) :
      (p : v.1.adicCompletionIntegers F) ^ n ∈
        IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
    have h1 : (p : 𝓞 F) ^ n ∈ v.1.asIdeal ^ (n * e_v v) :=
      (hle_pow n v) (by dsimp only [I₀]; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton])
    rw [← v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := F), Ideal.under_def,
      Ideal.mem_comap] at h1
    simpa only [map_pow, map_natCast] using h1
  have hsmul_eq (n : ℕ) :
      (pZ.asIdeal ^ n • (⊤ : Submodule ℤ (𝓞 F))) = (I₀ ^ n).restrictScalars ℤ := by
    refine le_antisymm (Submodule.smul_le.mpr fun r hr m _ ↦ ?_) fun x hx ↦ ?_
    · dsimp only [pZ, intPrimeSpectrum] at hr
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
      obtain ⟨k, rfl⟩ := hr
      rw [mul_comm, mul_smul]
      refine Submodule.smul_mem _ k ?_
      rw [Submodule.restrictScalars_mem, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast]
      exact Ideal.mul_mem_right _ _ (by
        dsimp only [I₀]; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton])
    · rw [Submodule.restrictScalars_mem] at hx
      dsimp only [I₀] at hx; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      have hp : ((p : ℤ) ^ n) ∈ pZ.asIdeal ^ n := by
        dsimp only [pZ, intPrimeSpectrum]; rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact (show (p : 𝓞 F) ^ n * y = ((p : ℤ) ^ n) • y by simp [zsmul_eq_mul]) ▸
        Submodule.smul_mem_smul hp trivial
  let hcrt (n : ℕ) := HeightOneSpectrum.quotientEquivPiOfProdEq (I₀ ^ n)
    (fun v : PrimesAbove F p ↦ v.1) (fun v ↦ n * e_v v)
    (fun a b hab heq ↦ hab (Subtype.ext heq)) (hprod_pow n)
  have hcrt_mk (n : ℕ) (x : 𝓞 F) (v : PrimesAbove F p) :
      hcrt n (Ideal.Quotient.mk (I₀ ^ n) x) v = Ideal.Quotient.mk _ x := rfl
  have hbi : Function.Bijective φ := by
    constructor
    · intro t₁ t₂ h
      rw [← sub_eq_zero] at h ⊢
      have ht : φ (t₁ - t₂) = 0 := by rw [map_sub, h]
      apply (PadicInt.tensorAdicCompletionEquiv p (𝓞 F)).injective
      rw [map_zero]
      refine AdicCompletion.ext fun n ↦ ?_
      obtain ⟨a, t', hbt'⟩ := exists_tmul_add_pow_smul p n (t₁ - t₂)
      have ha_mem : a ∈ I₀ ^ n := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingEquiv.map_eq_zero_iff (hcrt n)]
        ext v
        have hpa : algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) a ∈
            IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
          have hv0 : φ (1 ⊗ₜ[ℤ] a + (p : ℤ_[p]) ^ n • t') v = 0 := hbt' ▸ congrFun ht v
          rw [map_add, Pi.add_apply, hφ_tmul, hφ_pow_smul] at hv0
          rw [eq_neg_of_add_eq_zero_left hv0]
          exact neg_mem (Ideal.mul_mem_right _ _ (hp_mem n v))
        have ha_v : a ∈ v.1.asIdeal ^ (n * e_v v) := by
          rw [← v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := F)]; exact hpa
        rw [hcrt_mk, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact ha_v
      change AdicCompletion.eval (Ideal.span {(p : ℤ)}) (𝓞 F) n
          (PadicInt.tensorAdicCompletionEquiv p (𝓞 F) (t₁ - t₂)) = 0
      rw [hbt', map_add, map_add, PadicInt.tensorAdicCompletionEquiv_tmul, map_one, one_smul,
        AdicCompletion.eval_of, eval_pow_smul_tensor, add_zero, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, show Ideal.span {(p : ℤ)} = pZ.asIdeal from rfl, hsmul_eq n]
      exact ha_mem
    · intro y
      have hex (n : ℕ) : ∃ a : 𝓞 F, ∀ v : PrimesAbove F p,
          algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) a - y v ∈
            IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
        choose b hb using fun v : PrimesAbove F p ↦
          v.1.exists_algebraMap_sub_mem_maximalIdeal_pow (y v) (n * e_v v)
        obtain ⟨c, hc⟩ := (hcrt n).surjective (fun v ↦ Ideal.Quotient.mk _ (b v))
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
        refine ⟨a, fun v ↦ ?_⟩
        have hv : a - b v ∈ v.1.asIdeal ^ (n * e_v v) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hcrt_mk n]
          exact congrFun hc v
        have hba : algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) (a - b v) ∈
            IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
          rwa [← v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := F)] at hv
        rw [map_sub] at hba
        simpa using Ideal.add_mem _ hba (hb v)
      choose a ha using hex
      let c : AdicCompletion (Ideal.span {(p : ℤ)}) (𝓞 F) :=
        ⟨fun n ↦ Submodule.Quotient.mk (a n), fun {m n} hmn ↦ by
          change Submodule.Quotient.mk (a n) = Submodule.Quotient.mk (a m)
          rw [Submodule.Quotient.eq, show Ideal.span {(p : ℤ)} = pZ.asIdeal from rfl,
            hsmul_eq m, Submodule.restrictScalars_mem, ← hprod_pow m,
            ← HeightOneSpectrum.inf_pow_eq_prod Finset.univ (fun v ↦ m * e_v v)
              (fun v ↦ v.1) (fun i _ j _ hij heq ↦ hij (Subtype.ext heq)),
            Finset.inf_eq_iInf, Ideal.mem_iInf]
          intro v; rw [Ideal.mem_iInf]; intro _
          rw [← v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := F), Ideal.under_def,
            Ideal.mem_comap, map_sub]
          simpa using Ideal.sub_mem _
            (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ hmn) (ha n v)) (ha m v)⟩
      refine ⟨(PadicInt.tensorAdicCompletionEquiv p (𝓞 F)).symm c, funext fun v ↦ ?_⟩
      refine (IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal
        (v.1.adicCompletionIntegers F))).mpr fun n ↦ ?_
      rw [SModEq.sub_mem]
      obtain ⟨b, t', hbt'⟩ := exists_tmul_add_pow_smul p n
        ((PadicInt.tensorAdicCompletionEquiv p (𝓞 F)).symm c)
      have hc_eq : AdicCompletion.eval (Ideal.span {(p : ℤ)}) (𝓞 F) n c =
          Submodule.Quotient.mk b := by
        have h1 := congrArg (AdicCompletion.eval (Ideal.span {(p : ℤ)}) (𝓞 F) n)
          (congrArg (PadicInt.tensorAdicCompletionEquiv p (𝓞 F)) hbt')
        rw [LinearEquiv.apply_symm_apply, map_add, map_add, PadicInt.tensorAdicCompletionEquiv_tmul,
          map_one, one_smul, AdicCompletion.eval_of, eval_pow_smul_tensor, add_zero] at h1
        exact h1
      have hba_v : algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) (b - a n) ∈
          IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
        have hba : b - a n ∈ I₀ ^ n := by
          rw [← Submodule.restrictScalars_mem ℤ, ← hsmul_eq n,
            show pZ.asIdeal = Ideal.span {(p : ℤ)} from rfl, ← Submodule.Quotient.eq]
          exact hc_eq.symm
        have hba' : b - a n ∈ v.1.asIdeal ^ (n * e_v v) := hle_pow n v hba
        rw [← v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := F)] at hba'
        exact hba'
      have hφt : φ ((PadicInt.tensorAdicCompletionEquiv p (𝓞 F)).symm c) v -
          algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) b ∈
            IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) := by
        rw [hbt', map_add, Pi.add_apply, hφ_tmul, hφ_pow_smul, add_sub_cancel_left]
        exact Ideal.mul_mem_right _ _ (hp_mem n v)
      have hba_v' : algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) b -
          algebraMap (𝓞 F) (v.1.adicCompletionIntegers F) (a n) ∈
            IsLocalRing.maximalIdeal (v.1.adicCompletionIntegers F) ^ (n * e_v v) :=
        map_sub (algebraMap (𝓞 F) (v.1.adicCompletionIntegers F)) b (a n) ▸ hba_v
      have hdiff := add_mem hφt (add_mem hba_v' (ha n v))
      simpa using (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_right n (hev_pos v))) hdiff
  exact ⟨RingEquiv.ofBijective φ hbi, hφ_tmul⟩

/-- Fundamental identity `∑_{𝔭 ∣ p} e_𝔭 f_𝔭 = [F : ℚ]`. -/
theorem sum_ramificationIdx_mul_inertiaDeg (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    ∑ᶠ v : PrimesAbove F p,
      v.1.asIdeal.ramificationIdx ℤ * v.1.asIdeal.inertiaDeg ℤ =
      Module.finrank ℚ F := by
  have : Finite (PrimesAbove F p) := finite_primesAbove F p
  let : Fintype (PrimesAbove F p) := Fintype.ofFinite _
  let pZ := (intPrimeSpectrum p).asIdeal
  have : pZ.IsPrime := (intPrimeSpectrum p).isPrime
  let e : PrimesAbove F p ≃ pZ.primesOver (𝓞 F) :=
    { toFun v := ⟨v.1.asIdeal, v.1.isPrime, liesOver_intPrimeSpectrum v.2⟩
      invFun q :=
        have hq : q.1 ≠ ⊥ := fun h ↦ (intPrimeSpectrum p).ne_bot <| by
          rw [show (intPrimeSpectrum p).asIdeal = pZ from rfl, q.2.2.over, Ideal.under_def, h,
            Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 F))]
        ⟨⟨q.1, q.2.1, hq⟩, by
          have hmem : (p : ℤ) ∈ Ideal.under ℤ q.1 := by
            rw [← q.2.2.over]; exact Ideal.subset_span rfl
          simpa [Ideal.under_def] using hmem⟩
      left_inv v := Subtype.ext (HeightOneSpectrum.ext rfl)
      right_inv q := Subtype.ext rfl }
  have : Finite (pZ.primesOver (𝓞 F)) := Finite.of_equiv _ e
  let : Fintype (pZ.primesOver (𝓞 F)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype,
    Fintype.sum_equiv e (fun v : PrimesAbove F p ↦
      v.1.asIdeal.ramificationIdx ℤ * v.1.asIdeal.inertiaDeg ℤ)
      (fun q : pZ.primesOver (𝓞 F) ↦ q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) (fun _ ↦ rfl),
    Ideal.sum_ramification_inertia_eq_finrank pZ (𝓞 F),
    NumberField.RingOfIntegers.rank]

end Lib.HilbertModularForms.Geometry.DelignePappas
