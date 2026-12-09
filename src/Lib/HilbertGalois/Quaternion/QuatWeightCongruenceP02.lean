module

public import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP01
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section WeightMatrixHelpers
section SymWronskian
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
lemma pderiv_symLinHom (g : Matrix (Fin 2) (Fin 2) K) (a : Fin 2)
    (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.pderiv a (symLinHom g P) =
      MvPolynomial.C (g a 0) * symLinHom g (MvPolynomial.pderiv 0 P) +
        MvPolynomial.C (g a 1) * symLinHom g (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [symLinHom]
  | add P₁ P₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂]
    ring
  | mul_X P₁ b h₁ =>
    have hb : MvPolynomial.pderiv a (symLinHom g (MvPolynomial.X b)) = MvPolynomial.C (g a b) := by
      fin_cases a <;> simp [symLinHom]
    simp only [map_mul, map_add, MvPolynomial.pderiv_mul, hb, h₁]
    rcases b with ⟨_ | _ | _, hb_lt⟩
    · simp only [show (⟨0, hb_lt⟩ : Fin 2) = 0 from rfl, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        map_one, map_zero, mul_one, mul_zero, add_zero]
      ring
    · simp only [show (⟨1, hb_lt⟩ : Fin 2) = 1 from rfl, MvPolynomial.pderiv_X_self,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        map_one, map_zero, mul_one, mul_zero, zero_add]
      ring
    · omega

lemma symExp_inj' (n : ℕ) : Function.Injective (symExp n) := fun i j h ↦
  Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)

lemma symMatrix_cast {R : Type*} [CommRing R] {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (m₁ + 1)) :
    symMatrix m₁ g i j = symMatrix m₂ g ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ := by
  subst h; rfl

omit [IsTotallyReal F] in
lemma symMatrix_map' {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    f (symMatrix n g i j) = symMatrix n (g.map f) i j := by
  have hhom : (MvPolynomial.map f).comp (symLinHom g).toRingHom =
      (symLinHom (g.map f)).toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro _; simp
    · intro k; fin_cases k <;> simp [symLinHom]
  simpa [symMatrix, MvPolynomial.coeff_map, MvPolynomial.map_monomial] using congrArg
    (fun φ : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S ↦
      (φ (MvPolynomial.monomial (symExp n j) (1 : R))).coeff (symExp n i)) hhom

omit [IsTotallyReal F] in
lemma ιℓ_weightRep' (D : QuatAlg F) (ℓ : ℕ) [New.ThePrime ℓ] [New.PadicIso ℓ]
    (w : QuatWeight F) (γ : D.Carrierˣ) (v : QuatWeightSpace F w) (i : QuatWeightIdx F w) :
    New.ιℓ (D.weightRep w γ v i) = (quatPadicWeightMatrix ℓ w
      (fun τ ↦ Matrix.GeneralLinearGroup.map New.ιℓ.toRingHom (D.toGL2Complex τ γ)) *ᵥ
        fun j ↦ New.ιℓ (v j)) i := by
  change New.ιℓ (∑ j : QuatWeightIdx F w, ((∏ τ : InfinitePlace F, ((D.toGL2Complex τ γ).det.val) ^ w.detPow τ) *
    ∏ τ : InfinitePlace F, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (i τ) (j τ)) * v j) = _
  simp only [map_sum, map_mul, map_prod, map_zpow₀, Matrix.mulVec, dotProduct, quatPadicWeightMatrix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2
  · refine Finset.prod_congr rfl fun τ _ ↦ ?_; congr 1
    simpa [Matrix.GeneralLinearGroup.map] using RingHom.map_det New.ιℓ.toRingHom (D.toGL2Complex τ γ).val
  · exact Finset.prod_congr rfl fun τ _ ↦ symMatrix_map' New.ιℓ.toRingHom _ _ _ _

omit [CharZero K] in
lemma symWronskian_symLinHom (g : Matrix (Fin 2) (Fin 2) K) (P Q : MvPolynomial (Fin 2) K) :
    symWronskian (symLinHom g P) (symLinHom g Q) =
      g.det • symLinHom g (symWronskian P Q) := by
  simp only [symWronskian, pderiv_symLinHom, map_sub, map_mul, Matrix.det_fin_two,
    Algebra.smul_def, MvPolynomial.algebraMap_eq]
  ring

omit [CharZero K] in
lemma symLinHom_homogeneous (g : Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (j : Fin (m + 1)) :
    symLinHom g (MvPolynomial.monomial (symExp m j) (1 : K)) =
      ∑ i : Fin (m + 1),
        MvPolynomial.C (symMatrix m g i j) * MvPolynomial.monomial (symExp m i) 1 := by
  have hhom : (symLinHom g (MvPolynomial.monomial (symExp m j) (1 : K))).IsHomogeneous m := by
    have hlin (c : Fin 2) : (MvPolynomial.C (g 0 c) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (g 1 c) * MvPolynomial.X 1).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g 0 c)).mul (MvPolynomial.isHomogeneous_X K (0 : Fin 2))).add
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g 1 c)).mul (MvPolynomial.isHomogeneous_X K (1 : Fin 2)))
    have hmon : MvPolynomial.monomial (symExp m j) (1 : K) =
        MvPolynomial.X (0 : Fin 2) ^ (m - j.1) * MvPolynomial.X 1 ^ j.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hmon, map_mul, map_pow, map_pow]
    convert ((hlin 0).pow (m - j.1)).mul ((hlin 1).pow j.1) using 1
    simp [symLinHom]; omega
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hd : d 0 + d 1 = m
  · let k₀ : Fin (m + 1) := ⟨d 1, by omega⟩
    have hd_eq : symExp m k₀ = d := by ext a; fin_cases a <;> simp [symExp, k₀]; omega
    rw [Finset.sum_eq_single k₀ (fun i _ hi ↦ by
        simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ← hd_eq,
          (symExp_inj' m).eq_iff, hi])
      (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    simp [← hd_eq, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, symMatrix]
  · have h0 : (symLinHom g (MvPolynomial.monomial (symExp m j) (1 : K))).coeff d = 0 := by
      by_contra hne
      have hdeg := hhom hne
      simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hdeg
      exact hd hdeg
    rw [h0]; symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : symExp m i ≠ d := fun h ↦ hd (by
      have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp [symExp] at h0' h1'; omega)
    simp [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, hne]

lemma symExp_inj_iff {m : ℕ} {i j : Fin (m + 1)} : symExp m i = symExp m j ↔ i = j :=
  (symExp_inj' m).eq_iff

lemma symExp_add_X {m : ℕ} (j : Fin (m + 1)) (b : Fin 2) :
    symExp m j + Finsupp.single b 1 = symExp (m + 1) ⟨j.1 + b.1, by omega⟩ := by
  ext c; fin_cases b <;> fin_cases c <;> simp [symExp]; omega

lemma symExp_add_single_zero {m : ℕ} (s : Fin m) :
    symExp (m - 1) ⟨s.1, by omega⟩ + Finsupp.single 0 1 = symExp m ⟨s.1, by omega⟩ := by
  ext c; fin_cases c <;> simp [symExp]; omega

lemma symExp_add_single_one {m : ℕ} (s : Fin m) :
    symExp (m - 1) ⟨s.1, by omega⟩ + Finsupp.single 1 1 = symExp m ⟨s.1 + 1, by omega⟩ := by
  ext c; fin_cases c <;> simp [symExp]; omega

lemma symExp_mul_X_eq_iff {m : ℕ} (i : Fin (m + 1)) (a : Fin 2) (r : Fin (m + 2)) :
    symExp m i + Finsupp.single a 1 = symExp (m + 1) r ↔ i.1 + a.1 = r.1 := by
  have hi := i.isLt; have hr := r.isLt
  constructor
  · intro h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    fin_cases a <;> simpa [symExp] using h1
  · intro h
    ext c
    fin_cases a <;> fin_cases c <;>
      simp only [Finsupp.coe_add, Pi.add_apply, symExp, Finsupp.single_apply, Fin.ext_iff] at h ⊢ <;>
      simp <;> omega

end SymWronskian
end WeightMatrixHelpers

end Lib.HilbertGalois.QWC
