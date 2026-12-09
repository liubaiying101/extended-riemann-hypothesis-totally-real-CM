module

public import Lib.BrumerStark.Interface.DyadicCongruenceDatum
import Lib.BrumerStark.DyadicRibet.Cor72Algebra
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma

/-!
# Helper part 1 for `Cor72GaloisSetup`
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.DyadicRibet

namespace Cor72GaloisSetupHelper

section GaloisSetupDefs

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- The Eisenstein ideal `I := ker(φ : 𝕋 ↠ R / (x))` (`BS2` L531). -/
def dyadicEisensteinIdeal (E : DyadicCongruenceDatum F H D Θ_sharp) : Ideal E.Hecke :=
  RingHom.ker E.φ.toRingHom

/-- Structure map `ℤ_[2] →+* E.Hecke` factoring through `E.O₀`. -/
def padicIntToHecke (E : DyadicCongruenceDatum F H D Θ_sharp) : ℤ_[2] →+* E.Hecke :=
  (algebraMap E.O₀ E.Hecke).comp (algebraMap ℤ_[2] E.O₀)

/-- Structure map `ℤ[Gal(H/F)] →+* E.Hecke` factoring through `R = dyadicHiRingOver F H E.O₀ D.τ`. -/
def groupRingToHecke (E : DyadicCongruenceDatum F H D Θ_sharp) :
    MonoidAlgebra ℤ (H ≃ₐ[F] H) →+* E.Hecke :=
  (algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke).comp
    (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H E.O₀ D.τ))

/-- The character `χ = ε₂^{k-1} : Gal(Ω/F) →* E.Heckeˣ` (`BS2` L531). -/
def dyadicCycChar (E : DyadicCongruenceDatum F H D Θ_sharp) [Algebra F New.Ω] :
    Gal(New.Ω/F) →* E.Heckeˣ where
  toFun g :=
    (Units.map (padicIntToHecke E).toMonoidHom (New.cyclotomicChar New.Ω 2 g)) ^ (E.k - 1)
  map_one' := by simp
  map_mul' g h := by simp [mul_pow]

/-- The tautological character `ψ : Gal(Ω/F) →* E.Heckeˣ` (`g ↦ [g|_H]`, `BS2` L531). -/
def dyadicTautChar (E : DyadicCongruenceDatum F H D Θ_sharp)
    [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω] :
    Gal(New.Ω/F) →* E.Heckeˣ where
  toFun g :=
    let σ : H ≃ₐ[F] H := AlgEquiv.restrictNormalHom H g
    { val := groupRingToHecke E (MonoidAlgebra.single σ (1 : ℤ))
      inv := groupRingToHecke E (MonoidAlgebra.single σ⁻¹ (1 : ℤ))
      val_inv := by rw [← map_mul, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one]; exact map_one _
      inv_val := by rw [← map_mul, MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one]; exact map_one _ }
  map_one' := by
    ext
    change groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (1 : Gal(New.Ω/F))) (1 : ℤ)) = 1
    rw [map_one, ← MonoidAlgebra.one_def, map_one]
  map_mul' g h := by
    ext
    change groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H (g * h)) (1 : ℤ)) =
      groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ)) *
      groupRingToHecke E (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H h) (1 : ℤ))
    rw [← map_mul, MonoidAlgebra.single_mul_single, mul_one, map_mul]

/-- Every finite prime `v` of `F` lifts to a valuation subring `A` of `New.Ω` lying over `v`. -/
theorem exists_placeOver_omega [Algebra F New.Ω] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ A : ValuationSubring New.Ω, New.IsPlaceOver A v := by
  let _ := ‹NumberField.IsTotallyReal F›
  exact ⟨New.placeOver v, New.FinPlace.isPlaceOver_placeOver v⟩

/-- Index type `ι = {v // v ∈ D.S}` of primes above `2`. -/
abbrev DyadicPlaceIdx (D : DyadicData F H) : Type := { v : HeightOneSpectrum (𝓞 F) // v ∈ D.S }

/-- Chosen place `A_v` of `New.Ω` lying over `v ∈ D.S`. -/
def dyadicChosenPlace [Algebra F New.Ω] (v : DyadicPlaceIdx D) : ValuationSubring New.Ω :=
  (exists_placeOver_omega (F := F) v.1).choose

theorem dyadicChosenPlace_isPlaceOver [Algebra F New.Ω] (v : DyadicPlaceIdx D) :
    New.IsPlaceOver (dyadicChosenPlace v) v.1 :=
  (exists_placeOver_omega (F := F) v.1).choose_spec

/-- Decomposition group `𝒢_v = decompGroup Gal(Ω/F) A_v` at the chosen place over `v ∈ D.S`. -/
def dyadicDecompGroup [Algebra F New.Ω] (v : DyadicPlaceIdx D) : Subgroup Gal(New.Ω/F) :=
  New.decompGroup Gal(New.Ω/F) (dyadicChosenPlace v)

end GaloisSetupDefs

section HypothesisVerification

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DyadicData F H} {Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H)}

/-- `D.S = S_2(F)` is nonempty (`2` is a nonzero non-unit in `𝓞 F`). -/
theorem dyadicS_nonempty (D : DyadicData F H) : D.S.Nonempty := by
  have hnot : ¬ IsUnit (2 : 𝓞 F) := by
    intro h
    have hnorm : IsUnit (Algebra.norm ℤ (2 : 𝓞 F)) := h.map (Algebra.norm ℤ)
    have h2 : Algebra.norm ℤ (2 : 𝓞 F) = (2 : ℤ) ^ Module.finrank ℤ (𝓞 F) := by
      simpa using Algebra.norm_algebraMap (R := ℤ) (S := 𝓞 F) (2 : ℤ)
    rw [h2, Int.isUnit_iff] at hnorm
    have hpos : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    have hgt : (1 : ℤ) < 2 ^ Module.finrank ℤ (𝓞 F) :=
      one_lt_pow₀ (by norm_num) hpos.ne'
    omega
  have hne : Ideal.span {(2 : 𝓞 F)} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hPmax, hPle⟩ := Ideal.exists_le_maximal _ hne
  have hPne : P ≠ ⊥ := fun hbot ↦ by
    have h2 : (2 : 𝓞 F) ∈ P := hPle (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at h2
    exact two_ne_zero h2
  exact ⟨⟨P, hPmax.isPrime, hPne⟩, D.hS_all _ (hPle (Ideal.subset_span rfl))⟩

lemma moduleFinite_O₀_hiRing (E : DyadicCongruenceDatum F H D Θ_sharp) :
    Module.Finite E.O₀ (dyadicHiRingOver F H E.O₀ D.τ) := by
  have : Module.Finite E.O₀ (MonoidAlgebra E.O₀ (H ≃ₐ[F] H)) := inferInstance
  have : Module.Finite E.O₀ (minusGroupRing E.O₀ (H ≃ₐ[F] H) (cmConjAut F H)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ E.O₀ _).toLinearMap Ideal.Quotient.mk_surjective
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ E.O₀ _).toLinearMap
    Ideal.Quotient.mk_surjective

lemma moduleFinite_padicInt_hecke (E : DyadicCongruenceDatum F H D Θ_sharp) :
    let : Algebra ℤ_[2] E.Hecke := (padicIntToHecke E).toAlgebra
    Module.Finite ℤ_[2] E.Hecke := by
  let : Algebra ℤ_[2] E.Hecke := (padicIntToHecke E).toAlgebra
  have : IsScalarTower ℤ_[2] E.O₀ E.Hecke := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := E.finiteO
  have := E.finite
  have := moduleFinite_O₀_hiRing E
  have : Module.Finite E.O₀ E.Hecke :=
    Module.Finite.trans (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
  exact Module.Finite.trans E.O₀ E.Hecke

/-- `E.Hecke` is Noetherian (finite over `R_hi(E.O₀)`, which is finite over the DVR `E.O₀`). -/
theorem dyadicHecke_isNoetherian (E : DyadicCongruenceDatum F H D Θ_sharp) :
    IsNoetherianRing E.Hecke := by
  let : Algebra ℤ_[2] E.Hecke := (padicIntToHecke E).toAlgebra
  have := moduleFinite_padicInt_hecke E
  exact IsNoetherianRing.of_finite ℤ_[2] E.Hecke

/-- Every nonzero natural number is a non-zerodivisor in `E.Hecke` (`CharZero E.O₀` + `E.torsionFree`). -/
theorem dyadicHecke_charZero_nonZeroDivisors (E : DyadicCongruenceDatum F H D Θ_sharp) :
    ∀ n : ℕ, n ≠ 0 → (n : E.Hecke) ∈ nonZeroDivisors E.Hecke := by
  have := E.finiteO
  have : CharZero E.O₀ := charZero_of_finite_dvr_padic E.O₀
  intro n hn
  refine mem_nonZeroDivisors_iff.mpr ?_
  have hreg : ∀ y : E.Hecke, (n : E.Hecke) * y = 0 → y = 0 := fun y hy ↦ by
    have hn0 : (n : E.O₀) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsmul : (n : E.O₀) • y = (n : E.O₀) • (0 : E.Hecke) := by
      rw [smul_zero, Algebra.smul_def, map_natCast, hy]
    exact E.torsionFree.isSMulRegular (IsRegular.of_ne_zero hn0) hsmul
  exact ⟨hreg, fun y hy ↦ hreg y (mul_comm y _ ▸ hy)⟩

/-- `I = ker E.φ` is a proper ideal of `E.Hecke` (since `¬ IsUnit E.x`). -/
theorem dyadicEisensteinIdeal_ne_top (E : DyadicCongruenceDatum F H D Θ_sharp) :
    dyadicEisensteinIdeal E ≠ ⊤ := by
  intro htop
  have h1 : (1 : E.Hecke) ∈ dyadicEisensteinIdeal E := htop ▸ Submodule.mem_top
  have h0 : (1 : dyadicHiRingOver F H E.O₀ D.τ ⧸ Ideal.span {E.x}) = 0 := by
    simpa [dyadicEisensteinIdeal] using h1
  have hmem : (1 : dyadicHiRingOver F H E.O₀ D.τ) ∈ Ideal.span {E.x} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0)
  exact E.x_not_isUnit (Ideal.span_singleton_eq_top.mp (Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one))

lemma padicInt_algebraMap_inj (O₀ : Type) [CommRing O₀] [IsDomain O₀]
    [IsDiscreteValuationRing O₀] [Algebra ℤ_[2] O₀] [Module.Finite ℤ_[2] O₀] :
    Function.Injective (algebraMap ℤ_[2] O₀) := by
  have : CharZero O₀ := charZero_of_finite_dvr_padic O₀
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 PadicInt.irreducible_p
  rw [map_mul, map_pow, (u.isUnit.map (algebraMap ℤ_[2] O₀)).mul_right_eq_zero] at ha
  have h20 : algebraMap ℤ_[2] O₀ (2 : ℤ_[2]) ≠ 0 := by rw [map_ofNat]; exact two_ne_zero
  exact pow_ne_zero k h20 ha

lemma exists_pow_two_mem_span_of_finite_torsionFree (A : Type) [CommRing A]
    [Algebra ℤ_[2] A] [Module.Finite ℤ_[2] A] [Module.IsTorsionFree ℤ_[2] A]
    {z : A} (hz : z ∈ nonZeroDivisors A) :
    ∃ m : ℕ, (2 : A) ^ m ∈ Ideal.span {z} := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ_[2]) (M := A)
  let f : A →ₗ[ℤ_[2]] A := Algebra.lmul ℤ_[2] A z
  have hf_inj : Function.Injective f := fun x y hxy ↦
    sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hz).1 (x - y) (by
      have h : z * x = z * y := hxy; linear_combination h))
  let A_mat : Matrix (Fin n) (Fin n) ℤ_[2] := LinearMap.toMatrix b b f
  have hdet_ne : A_mat.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hfy : f (∑ j : Fin n, v j • b j) = 0 := b.repr.injective <| Finsupp.ext fun i ↦ by
      have hi := congrFun hAv i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A_mat, LinearMap.toMatrix_apply] at hi
      simpa [map_sum, map_smul, Finset.sum_apply, mul_comm] using hi
    exact hv0 <| funext fun i ↦ by
      simpa [Finsupp.single_apply] using congrArg (b.coord i)
        (hf_inj (hfy.trans (map_zero f).symm))
  obtain ⟨r, u, hdet_eq⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hdet_ne PadicInt.irreducible_p
  let M : Matrix (Fin n) (Fin n) A := z • 1 - A_mat.map (algebraMap ℤ_[2] A)
  have hMb : M.transpose.mulVec (b : Fin n → A) = 0 := by
    ext j
    have hfz : z * b j = ∑ i : Fin n, algebraMap ℤ_[2] A (A_mat i j) * b i := by
      change f (b j) = _
      conv_lhs => rw [← b.sum_repr (f (b j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def]
      exact congrArg (algebraMap ℤ_[2] A · * b i) (LinearMap.toMatrix_apply b b f i j).symm
    change ∑ i : Fin n, (z * (if i = j then (1 : A) else 0) - algebraMap ℤ_[2] A (A_mat i j)) * b i = 0
    have hsum : (∑ i : Fin n, (z * (if i = j then (1 : A) else 0) - algebraMap ℤ_[2] A (A_mat i j)) * b i) =
        z * b j - ∑ i : Fin n, algebraMap ℤ_[2] A (A_mat i j) * b i := by
      simp [sub_mul, Finset.sum_sub_distrib]
    rw [hsum, sub_eq_zero.mpr hfz]
  have hMdet : M.det = 0 := by
    have hmul : (M.transpose.adjugate * M.transpose).mulVec (b : Fin n → A) = 0 := by
      rw [← Matrix.mulVec_mulVec, hMb, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
    calc M.det = M.det * (1 : A) := (mul_one _).symm
      _ = M.det * ∑ j : Fin n, algebraMap ℤ_[2] A (b.repr 1 j) * b j := by
          congr 1; conv_lhs => rw [← b.sum_repr 1]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def]
      _ = ∑ j : Fin n, algebraMap ℤ_[2] A (b.repr 1 j) * (M.det * b j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
          have hj : M.det * b j = 0 := congrFun hmul j
          rw [hj, mul_zero]
  let q := Ideal.Quotient.mk (Ideal.span {z})
  have hqz : q z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqM : M.map q = -(A_mat.map (q.comp (algebraMap ℤ_[2] A))) := by ext i j; simp [M, q, hqz]
  have hqdet : q (algebraMap ℤ_[2] A A_mat.det) = 0 := by
    have h0 : (M.map q).det = 0 := by
      change (q.mapMatrix M).det = 0; rw [← RingHom.map_det, hMdet, map_zero]
    rw [hqM, Matrix.det_neg, Fintype.card_fin] at h0
    change (-1 : A ⧸ Ideal.span {z}) ^ n * ((q.comp (algebraMap ℤ_[2] A)).mapMatrix A_mat).det = 0 at h0
    rw [← RingHom.map_det, RingHom.comp_apply] at h0
    simpa [← mul_assoc, ← pow_add, ← two_mul, pow_mul] using
      congrArg ((-1 : A ⧸ Ideal.span {z}) ^ n * ·) h0
  refine ⟨r, ?_⟩
  have h2r : ((2 : ℕ) : ℤ_[2]) ^ r = (u⁻¹ : ℤ_[2]ˣ) * A_mat.det := by
    rw [hdet_eq, ← mul_assoc, Units.inv_mul, one_mul]
  rw [show (2 : A) ^ r = algebraMap ℤ_[2] A (((2 : ℕ) : ℤ_[2]) ^ r) by
    rw [map_pow, map_natCast, Nat.cast_ofNat], h2r, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.Quotient.eq_zero_iff_mem.mp hqdet)

lemma exists_two_pow_mem_dyadicEisensteinIdeal (E : DyadicCongruenceDatum F H D Θ_sharp) :
    ∃ M : ℕ, (2 : E.Hecke) ^ M ∈ dyadicEisensteinIdeal E := by
  have := E.finiteO
  have := moduleFinite_O₀_hiRing E
  have : Module.Finite ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) := Module.Finite.trans E.O₀ _
  have h2 := dyadicHiRingOver_two_mem_nonZeroDivisors D E.O₀
  have : Module.IsTorsionFree ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) := ⟨fun {a} ha x y hxy ↦ by
    obtain ⟨k, u, rfl⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha.ne_zero PadicInt.irreducible_p
    rw [← sub_eq_zero] at hxy ⊢
    have h0 : ((u : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ k) • (x - y) = 0 := by
      rw [smul_sub]; exact hxy
    rw [Algebra.smul_def, map_mul, mul_assoc] at h0
    have h1 : algebraMap ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ) (((2 : ℕ) : ℤ_[2]) ^ k) * (x - y) = 0 :=
      (u.isUnit.map (algebraMap ℤ_[2] (dyadicHiRingOver F H E.O₀ D.τ))).mul_right_eq_zero.mp h0
    rw [map_pow, map_natCast, Nat.cast_ofNat] at h1
    exact (mem_nonZeroDivisors_iff.mp (pow_mem h2 k)).1 (x - y) h1⟩
  obtain ⟨M, hM⟩ := exists_pow_two_mem_span_of_finite_torsionFree _ E.x_mem_nonZeroDivisors
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hM
  refine ⟨M, ?_⟩
  change E.φ ((2 : E.Hecke) ^ M) = 0
  have h2eq : (2 : E.Hecke) ^ M = algebraMap (dyadicHiRingOver F H E.O₀ D.τ) E.Hecke
      ((2 : dyadicHiRingOver F H E.O₀ D.τ) ^ M) := by rw [map_pow, map_ofNat]
  rw [h2eq, AlgHom.commutes, hc]
  have hx0 : Ideal.Quotient.mk (Ideal.span {E.x}) E.x = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change Ideal.Quotient.mk (Ideal.span {E.x}) (E.x * c) = 0
  rw [map_mul, hx0, zero_mul]

lemma exists_two_pow_mem_span_hecke (E : DyadicCongruenceDatum F H D Θ_sharp)
    {d : E.Hecke} (hd : d ∈ nonZeroDivisors E.Hecke) :
    ∃ N : ℕ, (2 : E.Hecke) ^ N ∈ Ideal.span {d} := by
  let : Algebra ℤ_[2] E.Hecke := (padicIntToHecke E).toAlgebra
  have := moduleFinite_padicInt_hecke E
  have := E.finiteO
  have hinj := padicInt_algebraMap_inj E.O₀
  have : Module.IsTorsionFree ℤ_[2] E.Hecke := ⟨fun {a} ha x y hxy ↦ by
    have ha0 : algebraMap ℤ_[2] E.O₀ a ≠ 0 :=
      fun h0 ↦ ha.ne_zero (hinj (h0.trans (map_zero _).symm))
    have hxy' : algebraMap ℤ_[2] E.O₀ a • x = algebraMap ℤ_[2] E.O₀ a • y := by
      rw [Algebra.smul_def, Algebra.smul_def]
      exact hxy
    exact E.torsionFree.isSMulRegular (IsRegular.of_ne_zero ha0) hxy'⟩
  exact exists_pow_two_mem_span_of_finite_torsionFree E.Hecke hd

end HypothesisVerification

end Cor72GaloisSetupHelper

end Lib.BrumerStark.DyadicRibet
