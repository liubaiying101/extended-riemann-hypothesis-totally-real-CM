module

public import Lib.HilbertModularForms.Interface.HilbertNewforms
import Lib.HilbertModularForms.Hecke.Commutative
import Lib.HilbertModularForms.Hecke.QExpCompat
import Lib.HilbertModularForms.Newforms.CasselmanEigenspaceDecomp
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalCentralChar
import Lib.HilbertModularForms.Newforms.UOperator
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dual `U_𝔭`-eigenfunctional on `localSubrep 𝔭 f ∩ CuspFormsChar k 𝔫 ψ`

Re-exports `heckeU_eq_of_dvd`, `heckeU_levelLower`, and `heckeU_eigenspace_eq_span_self`, and
constructs a nonzero `U_𝔭`-eigenfunctional on `localSubrep 𝔭 f ∩ CuspFormsChar k 𝔫 ψ` covering
both `𝔭 ∣ 𝔪` and `𝔭 ∤ 𝔪` (including equal roots via `GL₂(𝓞_𝔭)`-averaging).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma diagGL_mul (a b c d : 𝔸ᶠ[𝓞 F, F]ˣ) : diagGL (a * c) (b * d) = diagGL a b * diagGL c d := by
  dsimp only [diagGL]; rw [← map_mul]; congr 1; ext i; fin_cases i <;> rfl

private lemma levelRaise_eq_primeUniformizer' {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    (𝔭 : HeightOneSpectrum (𝓞 F)) {h : AdelicFn F} (hh : h ∈ ModularForms k (K1 𝔪)) :
    levelRaise k (primeIdeal0 𝔭) h = (((Ideal.absNorm (primeIdeal0 𝔭).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
      rightTranslate (diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)⁻¹ 1) h := by
  let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime; let ι := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔭))
  have hu : ι * ϖ⁻¹ ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv]; exact (congrArg (· * (toFractionalIdeal ϖ)⁻¹) (toFractionalIdeal_idealIdele _)).trans (by rw [toFractionalIdeal_primeUniformizer _ 𝔭.isPrime, mul_inv_cancel])
  have hrt : rightTranslate (diagGL ϖ⁻¹ 1) h = rightTranslate (diagGL ι⁻¹ 1) h := by ext z x; change h z (x * diagGL ϖ⁻¹ 1) = h z (x * diagGL ι⁻¹ 1); rw [show diagGL ϖ⁻¹ 1 = diagGL ι⁻¹ 1 * diagGL (ι * ϖ⁻¹) 1 by rw [← diagGL_mul, inv_mul_cancel_left, one_mul], ← mul_assoc]; exact mem_invariantSubmodule_iff.mp hh.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔪 hu) z _
  rw [levelRaise, hrt]; rfl
omit [NumberField.IsTotallyReal F] in
private lemma singlePlaceGL_mem_K1_of_not_dvd {𝔪 : (Ideal (𝓞 F))⁰} {𝔭 : HeightOneSpectrum (𝓞 F)}
    (hndvd : ¬ 𝔭.asIdeal ∣ 𝔪.1) {γ : GL (Fin 2) (New.LocField 𝔭)}
    (hγ : ∀ i j, γ.1 i j ∈ New.LocInt 𝔭) (hγinv : ∀ i j, γ⁻¹.1 i j ∈ New.LocInt 𝔭) : singlePlaceGL 𝔭 γ ∈ K1 𝔪 := by
  have hint : ∀ (M : GL (Fin 2) (New.LocField 𝔭)), (∀ i j, M.1 i j ∈ New.LocInt 𝔭) →
      ∀ i j, ((singlePlaceGL 𝔭 M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F :=
    fun M hM i j ↦ mem_integralAdeles.mpr fun v ↦ by
      by_cases hv : v = 𝔭; · rw [hv, singlePlaceGL_apply_self]; exact hM i j
      · rw [singlePlaceGL_apply_ne 𝔭 M i j hv]; split_ifs <;> simp [one_mem, zero_mem]
  have hcomp : ∀ (x : 𝔸ᶠ[𝓞 F, F]) (hx : x ∈ integralAdeles (𝓞 F) F), x 𝔭 ∈ New.LocInt 𝔭 →
      (∀ v, v ≠ 𝔭 → x v = 0) → (⟨x, hx⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 :=
    fun x hx hp hne ↦ mem_completedIdeal_iff_forall_val.mpr fun v ↦ by
      by_cases hv : v = 𝔭
      · rw [hv, (FractionalIdeal.count_coeIdeal_eq_zero_iff (ne_zero_ideal0 𝔪)).mpr hndvd, neg_zero, WithZero.exp_zero]
        exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mp hp
      · rw [hne v hv, map_zero]; exact zero_le
  refine mem_level1_iff.mpr ⟨hint γ hγ, fun i j ↦ (map_inv (singlePlaceGL 𝔭) γ).symm ▸ hint γ⁻¹ hγinv i j,
    hcomp _ (hint γ hγ 1 0) (by simpa [singlePlaceGL_apply_self] using hγ 1 0) (fun v hv ↦ by simp [singlePlaceGL_apply_ne 𝔭 γ 1 0 hv]),
    hcomp _ (sub_mem (hint γ hγ 1 1) (one_mem _)) (by simpa [singlePlaceGL_apply_self] using sub_mem (hγ 1 1) (one_mem _))
      (fun v hv ↦ by simp [singlePlaceGL_apply_ne 𝔭 γ 1 1 hv])⟩
private lemma rightTranslate_scalarGL_primeUniformizer {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰}
    {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ} {𝔭 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔭.asIdeal ∣ 𝔪.1)
    {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔪 χ₀) :
    rightTranslate (scalarGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime)) g = charOnIdeal χ₀ 𝔭.asIdeal • g := by
  have hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) := mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime hndvd
  let 𝔞 := TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔪).support ⟨𝔭.asIdeal, hmem⟩
  have hfrac : toFractionalIdeal (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) = (𝔞 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by rw [toFractionalIdeal_primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime]; exact Units.ext (by rw [FractionalIdeal.coe_mk0, TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]; rfl)
  have hx1 : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔪.1 → ((primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 :=
    fun v hv ↦ primeUniformizer_apply_ne _ 𝔭.isPrime fun e ↦ hndvd (by rw [show 𝔭 = primePlace (primeIdeal0 𝔭) 𝔭.isPrime from rfl, ← e]; exact hv)
  rw [diamond_eq_rightTranslate_scalarGL 𝔞 hfrac hx1 (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1]; have hdiam := (Submodule.mem_iInf _).1 hg.1.2 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hdiam
  change diamond 𝔪 𝔞 g = _ at hdiam; rw [hdiam, ← idealClass_apply (narrowRayModulus 𝔪) ⟨𝔭.asIdeal, hmem⟩]; simp only [charOnIdeal, hmem, ↓reduceDIte]
omit [NumberField.IsTotallyReal F] in
private lemma eq_singlePlaceGL_of_apply {𝔭 : HeightOneSpectrum (𝓞 F)}
    {M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} {L : GL (Fin 2) (New.LocField 𝔭)}
    (hp : ∀ i j, M.1 i j 𝔭 = L.1 i j) (hne : ∀ v, v ≠ 𝔭 → ∀ i j, M.1 i j v = if i = j then 1 else 0) :
    M = singlePlaceGL 𝔭 L := by
  apply Units.ext; apply Matrix.ext; intro i j; apply FiniteAdeleRing.ext F; intro v
  by_cases hv : v = 𝔭; · rw [hv, singlePlaceGL_apply_self, hp i j]
  · rw [singlePlaceGL_apply_ne 𝔭 L i j hv, hne v hv i j]
omit [NumberField.IsTotallyReal F] in
private lemma diagGL_eq_singlePlaceGL {𝔭 : HeightOneSpectrum (𝓞 F)} {a b : 𝔸ᶠ[𝓞 F, F]ˣ}
    (ha : ∀ v, v ≠ 𝔭 → (a : 𝔸ᶠ[𝓞 F, F]) v = 1) (hb : ∀ v, v ≠ 𝔭 → (b : 𝔸ᶠ[𝓞 F, F]) v = 1)
    (ua ub : (New.LocField 𝔭)ˣ) (hua : (ua : New.LocField 𝔭) = (a : 𝔸ᶠ[𝓞 F, F]) 𝔭)
    (hub : (ub : New.LocField 𝔭) = (b : 𝔸ᶠ[𝓞 F, F]) 𝔭) :
    diagGL a b = singlePlaceGL 𝔭 (TauCeti.diagGL ![ua, ub]) :=
  eq_singlePlaceGL_of_apply
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, hua, hub])
    (fun v hv i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, ha v hv, hb v hv])
omit [NumberField.IsTotallyReal F] in
private lemma scalarGL_eq_singlePlaceGL {𝔭 : HeightOneSpectrum (𝓞 F)} {a : 𝔸ᶠ[𝓞 F, F]ˣ}
    (ha : ∀ v, v ≠ 𝔭 → (a : 𝔸ᶠ[𝓞 F, F]) v = 1)
    (ua : (New.LocField 𝔭)ˣ) (hua : (ua : New.LocField 𝔭) = (a : 𝔸ᶠ[𝓞 F, F]) 𝔭) :
    scalarGL a = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) ua) :=
  eq_singlePlaceGL_of_apply
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, hua])
    (fun v hv i j ↦ by fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, ha v hv])
omit [NumberField.IsTotallyReal F] in
private lemma upperRightHom_localAdele_eq {𝔭 : HeightOneSpectrum (𝓞 F)} (a : 𝓞 F) :
    Matrix.GeneralLinearGroup.upperRightHom (localAdele 𝔭 a) =
      singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.upperRightHom (algebraMap (𝓞 F) (New.LocField 𝔭) a)) :=
  eq_singlePlaceGL_of_apply
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [localAdele, single_apply_self])
    (fun v hv i j ↦ by fin_cases i <;> fin_cases j <;> simp [localAdele, single_apply_of_ne hv])
private lemma gl2_coset_matrix_eq {K : Type*} [Field K] (u : Kˣ) (x : K) :
    (⟨!![x, 1; 1, 0], !![0, 1; 1, -x], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩ : GL (Fin 2) K) * TauCeti.diagGL ![u⁻¹, (1 : Kˣ)] =
      (Matrix.GeneralLinearGroup.upperRightHom x * TauCeti.diagGL ![u, (1 : Kˣ)]) *
      ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩ * Matrix.GeneralLinearGroup.scalar (Fin 2) u⁻¹ := by
  apply Units.ext; apply Matrix.ext; intro i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hd1 : ∀ a b : Fin 2, (TauCeti.diagGL ![u⁻¹, (1 : Kˣ)]).1 a b = if a = b then (![u⁻¹, (1 : Kˣ)] a : K) else 0 := fun a b ↦ by simp
  have hd2 : ∀ a b : Fin 2, (TauCeti.diagGL ![u, (1 : Kˣ)]).1 a b = if a = b then (![u, (1 : Kˣ)] a : K) else 0 := fun a b ↦ by simp
  have hur : ∀ a b : Fin 2, (Matrix.GeneralLinearGroup.upperRightHom x).1 a b = !![1, x; 0, 1] a b := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
  simp only [hd1, hd2, hur]; fin_cases i <;> fin_cases j <;> simp [mul_comm]
private lemma gl2_diag_inf_eq {K : Type*} [Field K] (u : Kˣ) :
    TauCeti.diagGL ![(1 : Kˣ), u] = TauCeti.diagGL ![u⁻¹, (1 : Kˣ)] * Matrix.GeneralLinearGroup.scalar (Fin 2) u := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.diagGL_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two]
private lemma gl2_avg_equal_roots {k : ℤ} (hk : 3 ≤ k) {𝔪 : (Ideal (𝓞 F))⁰} {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hndvd : ¬ 𝔭.asIdeal ∣ 𝔪.1) {g : AdelicFn F} (hg : g ∈ CuspFormsChar k 𝔪 χ₀)
    {c𝔭 lam : ℂ} (hlam : lam ≠ 0) (hc𝔭 : c𝔭 = 2 * lam) (heig_g : heckeT k 𝔪 (primeIdeal0 𝔭) g = c𝔭 • g)
    (hd𝔭 : charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat = lam ^ 2)
    {a₀ : ℂ} {v₀ : AdelicFn F} (hv₀ : v₀ = a₀ • (g - lam • levelRaise k (primeIdeal0 𝔭) g)) :
    ∃ (n : ℕ) (γ : Fin n → GL (Fin 2) (New.LocField 𝔭)),
      (∑ i : Fin n, rightTranslate (singlePlaceGL 𝔭 (γ i)) v₀) = (a₀ * ((Ideal.absNorm 𝔭.asIdeal : ℂ) - 1)) • g := by
  have : Finite (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Ideal.finiteQuotientOfFreeOfNeBot _ 𝔭.ne_bot
  let : Fintype (𝓞 F ⧸ (primeIdeal0 𝔭).1) := Fintype.ofFinite _
  let rLoc (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : New.LocField 𝔭 := algebraMap (𝓞 F) (New.LocField 𝔭) r.out
  have hrLoc_int (r) : rLoc r ∈ New.LocInt 𝔭 := by dsimp only [rLoc]; rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField 𝔭)]; exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F 𝔭).mpr (by erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', HeightOneSpectrum.valuation_of_algebraMap]; exact 𝔭.intValuation_le_one _)
  let γR (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : GL (Fin 2) (New.LocField 𝔭) := ⟨!![rLoc r, 1; 1, 0], !![0, 1; 1, -rLoc r],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let γ : Option (𝓞 F ⧸ (primeIdeal0 𝔭).1) → GL (Fin 2) (New.LocField 𝔭) := fun o ↦ o.elim 1 γR
  let eqv := (Fintype.equivFin (Option (𝓞 F ⧸ (primeIdeal0 𝔭).1))).symm
  refine ⟨Fintype.card (Option (𝓞 F ⧸ (primeIdeal0 𝔭).1)), fun i ↦ γ (eqv i), ?_⟩; rw [Fintype.sum_equiv eqv _ (fun o ↦ rightTranslate (singlePlaceGL 𝔭 (γ o)) v₀) (fun _ ↦ rfl)]
  have hfix : ∀ M : GL (Fin 2) (New.LocField 𝔭), (∀ i j, M.1 i j ∈ New.LocInt 𝔭) → (∀ i j, M⁻¹.1 i j ∈ New.LocInt 𝔭) → rightTranslate (singlePlaceGL 𝔭 M) g = g := fun M hM hMi ↦ by ext z y; exact mem_invariantSubmodule_iff.mp (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1.1.1.2 _ (singlePlaceGL_mem_K1_of_not_dvd hndvd hM hMi) z y
  let wLoc : GL (Fin 2) (New.LocField 𝔭) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hγ_fix (r) : rightTranslate (singlePlaceGL 𝔭 (γR r)) g = g := hfix (γR r)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [γR, hrLoc_int r, one_mem, zero_mem])
    (fun i j ↦ by change (!![0, 1; 1, -rLoc r] : Matrix _ _ _) i j ∈ New.LocInt 𝔭; fin_cases i <;> fin_cases j <;> simp [neg_mem (hrLoc_int r), one_mem, zero_mem])
  have hw_fix : rightTranslate (singlePlaceGL 𝔭 wLoc) g = g := hfix wLoc
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [wLoc, one_mem, zero_mem])
    (fun i j ↦ by change (!![0, 1; 1, 0] : Matrix _ _ _) i j ∈ New.LocInt 𝔭; fin_cases i <;> fin_cases j <;> simp [one_mem, zero_mem])
  let ϖ := primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime; let q : ℕ := Ideal.absNorm 𝔭.asIdeal
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)
  let s_lr : ℂ := (((q : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ); let s_hk : ℂ := heckeNormFactor k (primeIdeal0 𝔭)
  have hs_lr_ne : s_lr ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos _).ne'
  have hs_hk_ne : s_hk ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq_pos _).ne'
  let ζ : ℂ := charOnIdeal χ₀ 𝔭.asIdeal
  have hζ_ne : ζ ≠ 0 := by have hmem : 𝔭.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔪) := mem_integralIdealsPrimeTo_of_not_dvd (𝔮 := primeIdeal0 𝔭) 𝔭.isPrime hndvd; simp only [ζ, charOnIdeal, hmem, ↓reduceDIte]; exact Units.ne_zero _
  have hlr_eq : levelRaise k (primeIdeal0 𝔭) g = s_lr • rightTranslate (diagGL ϖ⁻¹ 1) g := levelRaise_eq_primeUniformizer' 𝔭 (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1
  have hscal_ϖ : rightTranslate (scalarGL ϖ) g = ζ • g := rightTranslate_scalarGL_primeUniformizer hndvd hg
  have hscal_ϖinv : rightTranslate (scalarGL ϖ⁻¹) g = ζ⁻¹ • g := by have h1 : rightTranslate (scalarGL ϖ⁻¹) (rightTranslate (scalarGL ϖ) g) = g := (by ext z y; simp [rightTranslate, mul_assoc]); rw [hscal_ϖ, map_smul] at h1; rw [← one_smul ℂ (rightTranslate (scalarGL ϖ⁻¹) g), ← inv_mul_cancel₀ hζ_ne, ← smul_smul, h1]
  let uϖ : (New.LocField 𝔭)ˣ := Units.mk0 ((ϖ : 𝔸ᶠ[𝓞 F, F]) 𝔭) (coe_units_apply_ne_zero ϖ 𝔭)
  have hϖ_ne : ∀ v, v ≠ 𝔭 → (ϖ : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun v hv ↦ primeUniformizer_apply_ne (primeIdeal0 𝔭) 𝔭.isPrime hv
  have hϖinv_ne : ∀ v, v ≠ 𝔭 → ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v = 1 := fun v hv ↦ by have h1 := congrArg (fun x : 𝔸ᶠ[𝓞 F, F] ↦ x v) (Units.inv_mul ϖ); rwa [FiniteAdeleRing.mul_apply, hϖ_ne v hv, mul_one] at h1
  have huϖinv : (uϖ⁻¹ : (New.LocField 𝔭)ˣ).1 = ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 :=
    (Units.val_inv_eq_inv_val uϖ).trans (eq_inv_of_mul_eq_one_right (by change (ϖ : 𝔸ᶠ[𝓞 F, F]) 𝔭 * ((ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔭 = 1; rw [← FiniteAdeleRing.mul_apply, Units.mul_inv, FiniteAdeleRing.one_apply])).symm
  have hdiag1 : diagGL ϖ 1 = singlePlaceGL 𝔭 (TauCeti.diagGL ![uϖ, 1]) := diagGL_eq_singlePlaceGL hϖ_ne (fun _ _ ↦ rfl) uϖ 1 rfl rfl
  have hdiag2 : diagGL ϖ⁻¹ 1 = singlePlaceGL 𝔭 (TauCeti.diagGL ![uϖ⁻¹, 1]) := diagGL_eq_singlePlaceGL hϖinv_ne (fun _ _ ↦ rfl) uϖ⁻¹ 1 huϖinv rfl
  have hdiag3 : diagGL 1 ϖ = singlePlaceGL 𝔭 (TauCeti.diagGL ![1, uϖ]) := diagGL_eq_singlePlaceGL (fun _ _ ↦ rfl) hϖ_ne 1 uϖ rfl rfl
  have hscal1 : scalarGL ϖ = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) uϖ) := scalarGL_eq_singlePlaceGL hϖ_ne uϖ rfl
  have hscal2 : scalarGL ϖ⁻¹ = singlePlaceGL 𝔭 (Matrix.GeneralLinearGroup.scalar (Fin 2) uϖ⁻¹) := scalarGL_eq_singlePlaceGL hϖinv_ne uϖ⁻¹ huϖinv
  have hcoset_r (r : 𝓞 F ⧸ (primeIdeal0 𝔭).1) : singlePlaceGL 𝔭 (γR r) * diagGL ϖ⁻¹ 1 = heckeCosetRep (primeIdeal0 𝔭) 𝔭.isPrime r * singlePlaceGL 𝔭 wLoc * scalarGL ϖ⁻¹ := by
    change _ = (Matrix.GeneralLinearGroup.upperRightHom (localAdele (primePlace (primeIdeal0 𝔭) 𝔭.isPrime) r.out) * diagGL ϖ 1) * singlePlaceGL 𝔭 wLoc * scalarGL ϖ⁻¹
    rw [show primePlace (primeIdeal0 𝔭) 𝔭.isPrime = 𝔭 from rfl, upperRightHom_localAdele_eq, hdiag1, hdiag2, hscal2, ← map_mul, ← map_mul, ← map_mul, ← map_mul]; exact congrArg (singlePlaceGL 𝔭) (gl2_coset_matrix_eq uϖ (rLoc r))
  have hrt_mul : ∀ a b : GL (Fin 2) 𝔸ᶠ[𝓞 F, F], ∀ h : AdelicFn F, rightTranslate (a * b) h = rightTranslate a (rightTranslate b h) := fun _ _ _ ↦ by ext _ _; simp [rightTranslate, mul_assoc]
  have hinf_g : rightTranslate (heckeInfRep (primeIdeal0 𝔭) 𝔭.isPrime) g = (ζ * s_lr⁻¹) • levelRaise k (primeIdeal0 𝔭) g := by
    have hinf_eq : heckeInfRep (primeIdeal0 𝔭) 𝔭.isPrime = diagGL ϖ⁻¹ 1 * scalarGL ϖ := by
      change diagGL 1 ϖ = _; rw [hdiag3, hdiag2, hscal1, ← map_mul]; exact congrArg (singlePlaceGL 𝔭) (gl2_diag_inf_eq uϖ)
    rw [hinf_eq, hrt_mul, hscal_ϖ, map_smul, hlr_eq, smul_smul]; congr 1; field_simp [hs_lr_ne]
  have hsum_lr : ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate (singlePlaceGL 𝔭 (γR r)) (levelRaise k (primeIdeal0 𝔭) g) +
        levelRaise k (primeIdeal0 𝔭) g = (2 * lam⁻¹) • g := by
    have hterm_r (r) : rightTranslate (singlePlaceGL 𝔭 (γR r)) (levelRaise k (primeIdeal0 𝔭) g) =
        (s_lr * ζ⁻¹) • rightTranslate (heckeCosetRep (primeIdeal0 𝔭) 𝔭.isPrime r) g := by
      rw [hlr_eq, map_smul, ← hrt_mul, hcoset_r, hrt_mul, hrt_mul, hscal_ϖinv, map_smul, map_smul, hw_fix, smul_smul]
    simp_rw [hterm_r, ← Finset.smul_sum]
    have h1 := congrArg (s_hk⁻¹ • ·) (show c𝔭 • g = s_hk • (∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1,
        rightTranslate (heckeCosetRep (primeIdeal0 𝔭) 𝔭.isPrime r) g + rightTranslate (heckeInfRep (primeIdeal0 𝔭) 𝔭.isPrime) g) by
      rw [← heig_g, heckeT_eq_sum_of_not_dvd (𝔮 := primeIdeal0 𝔭) (𝔫 := 𝔪) k 𝔭.isPrime hndvd (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hg).1.1.1.2])
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hs_hk_ne, one_smul, hinf_g] at h1
    rw [eq_sub_of_add_eq h1.symm, smul_sub, smul_smul, smul_smul, show s_lr * ζ⁻¹ * (ζ * s_lr⁻¹) = 1 from by field_simp [hs_lr_ne, hζ_ne], one_smul, sub_add_cancel]; congr 1
    have hs_prod : s_hk * s_lr⁻¹ = ((q : ℂ) ^ (k - 1).toNat) := by
      have hk1 : ((k - 1).toNat : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hrp : s_hk * s_lr⁻¹ = (((q : ℝ) ^ ((k : ℝ) - 1) : ℝ) : ℂ) := by
        dsimp only [s_hk, heckeNormFactor, s_lr]; rw [primeIdeal0_val, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos]; congr 2; ring
      rw [hrp, ← hk1, Real.rpow_natCast]; push_cast; rfl
    calc s_lr * ζ⁻¹ * (s_hk⁻¹ * c𝔭) = (ζ * (s_hk * s_lr⁻¹))⁻¹ * c𝔭 := by field_simp [hs_lr_ne, hs_hk_ne, hζ_ne]
      _ = (lam ^ 2)⁻¹ * (2 * lam) := by rw [hs_prod, hd𝔭, hc𝔭]
      _ = 2 * lam⁻¹ := by field_simp [hlam]
  have hsum_g : ∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate (singlePlaceGL 𝔭 (γR r)) g = (q : ℂ) • g := by
    have hcard : (Fintype.card (𝓞 F ⧸ (primeIdeal0 𝔭).1) : ℂ) = (q : ℂ) := by rw [← Nat.card_eq_fintype_card]; exact_mod_cast (Ideal.absNorm_eq_natCard (primeIdeal0 𝔭).1).symm
    rw [Finset.sum_congr rfl fun r _ ↦ hγ_fix r, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hcard]
  have hrt_1 : rightTranslate (singlePlaceGL 𝔭 (1 : GL (Fin 2) (New.LocField 𝔭))) v₀ = v₀ := by rw [map_one]; ext z y; simp [rightTranslate]
  have hsum_v₀ : (∑ r : 𝓞 F ⧸ (primeIdeal0 𝔭).1, rightTranslate (singlePlaceGL 𝔭 (γR r)) v₀) = a₀ • ((q : ℂ) • g - lam • ∑ r, rightTranslate (singlePlaceGL 𝔭 (γR r)) (levelRaise k (primeIdeal0 𝔭) g)) := by simp_rw [hv₀, map_smul, map_sub, map_smul]; rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum_g, ← Finset.smul_sum]
  rw [Fintype.sum_option, add_comm]; dsimp only [γ, Option.elim_none, Option.elim_some]; rw [hrt_1, hsum_v₀]
  rw [show a₀ • ((q : ℂ) • g - lam • ∑ r, rightTranslate (singlePlaceGL 𝔭 (γR r)) (levelRaise k (primeIdeal0 𝔭) g)) + v₀ =
      (a₀ • g + (a₀ * (q : ℂ)) • g) - (a₀ * lam) • (∑ r, rightTranslate (singlePlaceGL 𝔭 (γR r)) (levelRaise k (primeIdeal0 𝔭) g) + levelRaise k (primeIdeal0 𝔭) g) by
    rw [hv₀]; simp only [smul_sub, smul_add, smul_smul]; abel, hsum_lr, smul_smul, ← add_smul, ← sub_smul]
  congr 1; rw [show a₀ * lam * (2 * lam⁻¹) = 2 * a₀ from by field_simp [hlam]]; ring
private lemma heckeU_on_basis_succ {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {χ₀ : NarrowRayClassGroup 𝔪 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} {g : AdelicFn F} (hgC : g ∈ CuspFormsChar k 𝔪 χ₀)
    {r : ℕ} (hk : 1 ≤ k) (h𝔭𝔫₀ : 𝔭.asIdeal ∣ (𝔪 * primeIdeal0 𝔭 ^ r).1) (j : Fin r) :
    heckeU k (𝔪 * primeIdeal0 𝔭 ^ r) (primeIdeal0 𝔭) (levelRaise k (primeIdeal0 𝔭 ^ (j.succ : ℕ)) g) = levelRaise k (primeIdeal0 𝔭 ^ (j.castSucc : ℕ)) g := by
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F); let 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r; have hgM := (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hgC).1
  have hdiv_pow : (𝔪 * primeIdeal0 𝔭 ^ (j : ℕ)).1 ∣ (idealDiv 𝔫₀ (primeIdeal0 𝔭)).1 := by
    have hdiv_id : idealDiv 𝔫₀ (primeIdeal0 𝔭) = 𝔪 * primeIdeal0 𝔭 ^ (r - 1) := by
      have hspec : (primeIdeal0 𝔭).1 * (idealDiv 𝔫₀ (primeIdeal0 𝔭)).1 = 𝔫₀.1 := by rw [← Submonoid.coe_mul]; exact congrArg Subtype.val (idealDiv_spec (𝔪 := 𝔫₀) (𝔮 := primeIdeal0 𝔭) h𝔭𝔫₀).symm
      have hrhs : (primeIdeal0 𝔭).1 * (𝔪 * primeIdeal0 𝔭 ^ (r - 1)).1 = 𝔫₀.1 := by dsimp only [𝔫₀]; rw [Submonoid.coe_mul, Submonoid.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, ← mul_left_comm, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (Fin.pos j).ne')]
      exact Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero (primeIdeal0 𝔭).2) (hspec.trans hrhs.symm))
    rw [hdiv_id, Submonoid.coe_mul, Submonoid.coe_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.le_pred_of_lt j.isLt))
  have hbj_cusp : levelRaise k (primeIdeal0 𝔭 ^ (j.castSucc : ℕ)) g ∈ CuspForms k (K1 (idealDiv 𝔫₀ (primeIdeal0 𝔭))) :=
    ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd hdiv_pow)) (levelRaise_mem hgM), (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔪 χ₀ hgC)).2⟩
  have hmul_lr : levelRaise k (primeIdeal0 𝔭 ^ (j.succ : ℕ)) g = levelRaise k (primeIdeal0 𝔭) (levelRaise k (primeIdeal0 𝔭 ^ (j.castSucc : ℕ)) g) := by
    have hb := levelRaise_mem (𝔮 := primeIdeal0 𝔭 ^ (j.castSucc : ℕ)) hgM
    have hab : levelRaise k (primeIdeal0 𝔭) (levelRaise k (primeIdeal0 𝔭 ^ (j.castSucc : ℕ)) g) ∈ ModularForms k (K1 (𝔪 * (primeIdeal0 𝔭 * primeIdeal0 𝔭 ^ (j.castSucc : ℕ)))) := by
      simpa [mul_assoc, mul_comm (primeIdeal0 𝔭)] using levelRaise_mem (𝔮 := primeIdeal0 𝔭) hb
    rw [show primeIdeal0 𝔭 ^ (j.succ : ℕ) = primeIdeal0 𝔭 * primeIdeal0 𝔭 ^ (j.castSucc : ℕ) by simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']]
    refine qExp_injOn P k _ (levelRaise_mem hgM) hab ?_; rw [qExp_levelRaise P hgM, qExp_levelRaise P hb, qExp_levelRaise P hgM, levelRaiseQ_comp]
  rw [hmul_lr]; exact heckeU_levelRaise_self hk h𝔭𝔫₀ hbj_cusp

/-- Existence of a `U_𝔭`-eigenfunctional `ℓ : AdelicFn F →ₗ[ℂ] ℂ` on
`localSubrep 𝔭 f ⊓ CuspFormsChar k 𝔫 ψ` with eigenvalue `α · q^{(k-1)/2}`, nonzero on
`localSubrep 𝔭 f ⊓ CuspFormsChar k 𝔫 ψ` (uniformly covering `𝔭 ∣ 𝔪` and `𝔭 ∤ 𝔪`, including
equal roots). -/
theorem exists_heckeU_eigenfunctional_on_level
    {k : ℤ} (hk : 3 ≤ k) {𝔫 : (Ideal (𝓞 F))⁰} {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (h𝔭 : 𝔭.asIdeal ∣ 𝔫.1) {α : ℂˣ}
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 ψ) (hf0 : f ≠ 0)
    (heig : ∀ v : HeightOneSpectrum (𝓞 F), ¬ v.asIdeal ∣ 𝔫.1 → ∃ a : ℂ, heckeT k 𝔫 (primeIdeal0 v) f = a • f)
    (hU : heckeU k 𝔫 (primeIdeal0 𝔭) f =
      ((α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)) • f) :
    let lam : ℂ := (α : ℂ) * (((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (((k : ℝ) - 1) / 2) : ℝ) : ℂ)
    ∃ ℓ : AdelicFn F →ₗ[ℂ] ℂ,
      (∀ v ∈ localSubrep 𝔭 f, v ∈ CuspFormsChar k 𝔫 ψ → ℓ (heckeU k 𝔫 (primeIdeal0 𝔭) v) = lam * ℓ v) ∧
      ∃ w ∈ localSubrep 𝔭 f, w ∈ CuspFormsChar k 𝔫 ψ ∧ ℓ w ≠ 0 := by
  classical
  intro lam; let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨𝔪, hdiv, χ₀, g, T, v₀, hg_new, hψ, hTv₀, hv₀_mem, hv₀_U, hlin, hT_inj, hT_eqv, hT_compat, hT_surj⟩ := exists_local_newform_decomp P hk h𝔭 hf hf0 heig hU
  set r := (narrowRayModulus 𝔫).exponent 𝔭 - (narrowRayModulus 𝔪).exponent 𝔭; set 𝔫₀ := 𝔪 * primeIdeal0 𝔭 ^ r
  set b : Fin (r + 1) → AdelicFn F := fun j ↦ levelRaise k (primeIdeal0 𝔭 ^ (j : ℕ)) g
  set M_𝔭 : Submodule ℂ (AdelicFn F) := Submodule.span ℂ (Set.range b)
  have hlam : lam ≠ 0 := mul_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (New.FinPlace.q_pos 𝔭)) _).ne')
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hf0 (by rw [← hTv₀, h0, map_zero])
  have hgC : g ∈ CuspFormsChar k 𝔪 χ₀ := hg_new.1
  have hb0 : b 0 = g := by have hgM := (CuspFormsChar_le_ModularFormsChar k 𝔪 χ₀ hgC).1; rw [show b 0 = levelRaise k 1 g by simp [b]]; refine qExp_injOn P k 𝔪 (by simpa using levelRaise_mem (𝔮 := 1) hgM) hgM ?_; rw [qExp_levelRaise P hgM]; ext 𝔞 <;> simp [levelRaiseQ, QExpansion.coeff, QExpansion.const]
  let b_sub (j : Fin (r + 1)) : M_𝔭 := ⟨b j, Submodule.subset_span ⟨j, rfl⟩⟩
  let B : Module.Basis (Fin (r + 1)) ℂ M_𝔭 := Module.Basis.span hlin
  have hB (j : Fin (r + 1)) : B j = b_sub j := Module.Basis.span_apply hlin j
  let a : Fin (r + 1) → ℂ := fun j ↦ B.repr ⟨v₀, hv₀_mem⟩ j
  have hv₀_sum : v₀ = ∑ j : Fin (r + 1), a j • b j := by
    simpa only [Submodule.coe_subtype, map_sum, map_smul, congrArg Subtype.val (hB _)] using congrArg M_𝔭.subtype (B.sum_repr ⟨v₀, hv₀_mem⟩).symm
  set c𝔭 : ℂ := (qExp P k g).coeff (primeIdeal0 𝔭)
  have heig_g : heckeT k 𝔪 (primeIdeal0 𝔭) g = c𝔭 • g := hg_new.2.2.1 𝔭
  let φ : Fin (r + 1) → ℂ := fun j ↦ if 𝔭.asIdeal ∣ 𝔪.1 then lam ^ (-(j : ℤ)) else lam ^ (1 - (j : ℤ))
  let ℓ₀ : M_𝔭 →ₗ[ℂ] ℂ := B.constr ℂ φ
  have hℓ₀_b (j : Fin (r + 1)) : ℓ₀ (b_sub j) = φ j := by rw [← hB j]; exact Module.Basis.constr_basis B ℂ φ j
  have hhr1 : ¬ 𝔭.asIdeal ∣ 𝔪.1 → 1 ≤ r := fun h𝔭𝔪 ↦ by have hm_exp : (narrowRayModulus 𝔪).exponent 𝔭 = 0 := (by by_contra hne; exact h𝔭𝔪 ((Modulus.mem_support_iff (narrowRayModulus 𝔪) 𝔭).mp ((Modulus.mem_support_iff_exponent_ne_zero _ 𝔭).mpr hne))); have hn_exp : 0 < (narrowRayModulus 𝔫).exponent 𝔭 := Nat.pos_of_ne_zero ((Modulus.mem_support_iff_exponent_ne_zero (narrowRayModulus 𝔫) 𝔭).mp ((Modulus.mem_support_iff _ 𝔭).mpr h𝔭)); dsimp only [r]; omega
  have h𝔭𝔫₀ : 𝔭.asIdeal ∣ 𝔫₀.1 := by
    by_cases h𝔭𝔪 : 𝔭.asIdeal ∣ 𝔪.1
    · exact dvd_trans h𝔭𝔪 (dvd_mul_right _ _)
    · have := hhr1 h𝔭𝔪; dsimp only [𝔫₀]; rw [Submonoid.coe_mul, SubmonoidClass.coe_pow, primeIdeal0_val]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  let d𝔭 : ℂ := charOnIdeal χ₀ 𝔭.asIdeal * (Ideal.absNorm 𝔭.asIdeal : ℂ) ^ (k - 1).toNat
  let δ : ℂ := if 𝔭.asIdeal ∣ 𝔪.1 then 0 else d𝔭; let b₁ : AdelicFn F := if h : 1 ≤ r then b ⟨1, by omega⟩ else 0
  have hnd : ¬ 𝔭.asIdeal ∣ (1 : (Ideal (𝓞 F))⁰).1 := fun h ↦ 𝔭.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.le_of_dvd h (by simp)) isUnit_one)
  have h1m : (𝔪 * 1).1 ∣ 𝔫₀.1 := by rw [mul_one]; exact dvd_mul_right _ _
  have hU0 : heckeU k 𝔫₀ (primeIdeal0 𝔭) (b 0) = c𝔭 • b 0 - δ • b₁ := by
    dsimp only [b]; simp only [Fin.val_zero, pow_zero]
    by_cases h𝔭𝔪 : 𝔭.asIdeal ∣ 𝔪.1
    · simp only [δ, h𝔭𝔪, ↓reduceIte, zero_smul, sub_zero]
      rw [heckeU_levelRaise_coprime_of_dvd (by omega) h𝔭𝔫₀ h𝔭𝔪 hnd h1m hgC, heig_g, map_smul]
    · have h1r := hhr1 h𝔭𝔪; simp only [δ, b₁, h𝔭𝔪, ↓reduceIte, h1r, ↓reduceDIte]
      rw [heckeU_levelRaise_coprime_of_not_dvd (by omega) h𝔭𝔫₀ h𝔭𝔪 hnd h1m hgC, heig_g, map_smul, one_mul]; simp [b, d𝔭]
  have hcoeff (m : Fin (r + 1)) : (if m = 0 then a 0 * c𝔭 else 0) + (if m.1 = 1 then -(a 0 * δ) else 0) +
      (if h : m.1 < r then a ⟨m.1 + 1, by omega⟩ else 0) = lam * a m := by
    let c : Fin (r + 1) → ℂ := fun m ↦ (if m = 0 then a 0 * c𝔭 else 0) + (if m.1 = 1 then -(a 0 * δ) else 0) + (if h : m.1 < r then a ⟨m.1 + 1, by omega⟩ else 0)
    refine sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (fun m ↦ c m - lam * a m) ?_ m)
    have hUv₀ : heckeU k 𝔫₀ (primeIdeal0 𝔭) v₀ = (a 0 * c𝔭) • b 0 + (-(a 0 * δ)) • b₁ + ∑ j : Fin r, a j.succ • b j.castSucc := by
      conv_lhs => rw [hv₀_sum, map_sum, Fin.sum_univ_succ]
      simp only [map_smul]; change a 0 • heckeU k 𝔫₀ (primeIdeal0 𝔭) (b 0) + _ = _
      rw [hU0, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [heckeU_on_basis_succ hgC (by omega) h𝔭𝔫₀ j]
    have h1 : (a 0 * c𝔭) • b 0 = ∑ m : Fin (r + 1), (if m = 0 then a 0 * c𝔭 else 0) • b m := by simp
    have h2 : (-(a 0 * δ)) • b₁ = ∑ m : Fin (r + 1), (if m.1 = 1 then -(a 0 * δ) else 0) • b m := by
      by_cases h1r : 1 ≤ r
      · simp only [b₁, h1r, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨1, by omega⟩ (fun x _ hx ↦ by simp [Fin.ext_iff] at hx; simp [hx]) (by simp)]; simp
      · simp [b₁, h1r, show ∀ x : Fin (r + 1), x.1 ≠ 1 from fun x ↦ by omega]
    have h3 : ∑ j : Fin r, a j.succ • b j.castSucc = ∑ m : Fin (r + 1), (if h : m.1 < r then a ⟨m.1 + 1, by omega⟩ else 0) • b m := by rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_smul, add_zero]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]; rfl
    have h4 : lam • v₀ = ∑ m : Fin (r + 1), (lam * a m) • b m := by conv_lhs => rw [hv₀_sum, Finset.smul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul]
    simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3, ← hUv₀, ← h4]
    change heckeU k 𝔫₀ (primeIdeal0 𝔭) v₀ - lam • v₀ = 0; rw [hv₀_U]; exact sub_self _
  have ha_tail : ∀ n (m : Fin (r + 1)), r - m.1 = n → (if 𝔭.asIdeal ∣ 𝔪.1 then 1 else 2) ≤ m.1 → a m = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hnm hm_ge
      have hmne : m ≠ 0 := Fin.ne_of_val_ne (by simp only [Fin.val_zero]; split_ifs at hm_ge <;> omega)
      have hcm := hcoeff m
      have hmid : (if m.1 = 1 then -(a 0 * δ) else 0) = 0 := by
        by_cases hd : 𝔭.asIdeal ∣ 𝔪.1 <;> simp [hd, δ] at hm_ge ⊢; simp [show m.1 ≠ 1 by omega]
      simp only [hmne, ↓reduceIte, hmid, zero_add] at hcm
      rcases Nat.lt_or_ge m.1 r with hm_lt | hm_ge'
      · simp only [hm_lt, ↓reduceDIte] at hcm
        rw [ih (r - (m.1 + 1)) (by omega) ⟨m.1 + 1, by omega⟩ rfl (by simp; split_ifs at hm_ge ⊢ <;> omega)] at hcm
        exact (mul_eq_zero.mp hcm.symm).resolve_left hlam
      · simp only [Nat.not_lt.mpr hm_ge', ↓reduceDIte] at hcm; exact (mul_eq_zero.mp hcm.symm).resolve_left hlam
  have hdvd_props : 𝔭.asIdeal ∣ 𝔪.1 → c𝔭 = lam ∧ ℓ₀ ⟨v₀, hv₀_mem⟩ ≠ 0 := fun h𝔭𝔪 ↦ by
    have ha_pos : ∀ m : Fin (r + 1), 0 < m.1 → a m = 0 := fun m hm ↦ ha_tail (r - m.1) m rfl (by simp [h𝔭𝔪]; omega)
    have ha0_ne : a 0 ≠ 0 := fun ha0 ↦ hv₀_ne (by
      rw [hv₀_sum]; exact Finset.sum_eq_zero fun m _ ↦ (eq_or_ne m.1 0).elim
        (fun hm0 ↦ by rw [show m = 0 from Fin.ext hm0, ha0, zero_smul])
        (fun hm0 ↦ by rw [ha_pos m (Nat.pos_of_ne_zero hm0), zero_smul]))
    have hv₀_val : v₀ = a 0 • b 0 := by rw [hv₀_sum, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ ↦ by rw [ha_pos j.succ (Nat.succ_pos _), zero_smul], add_zero]
    have hc_eq : c𝔭 = lam := by
      have hcm := hcoeff 0; have hzero : (0 : Fin (r + 1)).1 ≠ 1 := by simp
      simp only [↓reduceIte, hzero, add_zero] at hcm
      rcases Nat.lt_or_ge (0 : Fin (r + 1)).1 r with hr0 | hr0
      · simp only [hr0, ↓reduceDIte] at hcm; rw [ha_pos ⟨(0 : Fin (r + 1)).1 + 1, by omega⟩ (by simp), add_zero] at hcm; exact mul_left_cancel₀ ha0_ne (by linear_combination hcm)
      · simp only [Nat.not_lt.mpr hr0, ↓reduceDIte, add_zero] at hcm; exact mul_left_cancel₀ ha0_ne (by linear_combination hcm)
    refine ⟨hc_eq, ?_⟩; rw [show (⟨v₀, hv₀_mem⟩ : M_𝔭) = a 0 • b_sub 0 from Subtype.ext hv₀_val, map_smul, hℓ₀_b 0]; norm_num [φ, h𝔭𝔪]; exact ha0_ne
  have hndvd_props : ∀ h𝔭𝔪 : ¬ 𝔭.asIdeal ∣ 𝔪.1, have := hhr1 h𝔭𝔪;
      a 0 ≠ 0 ∧ a 0 * c𝔭 + a ⟨1, by omega⟩ = lam * a 0 ∧ -(a 0 * d𝔭) = lam * a ⟨1, by omega⟩ ∧
        c𝔭 * lam - d𝔭 = lam ^ 2 ∧ v₀ = a 0 • b 0 + a ⟨1, by omega⟩ • b ⟨1, by omega⟩ := fun h𝔭𝔪 ↦ by
    have h1r := hhr1 h𝔭𝔪; have ha_ge2 : ∀ m : Fin (r + 1), 2 ≤ m.1 → a m = 0 := fun m hm ↦ ha_tail (r - m.1) m rfl (by simp [h𝔭𝔪]; omega)
    have h1_eq : -(a 0 * d𝔭) = lam * a ⟨1, by omega⟩ := by
      have hcm := hcoeff ⟨1, by omega⟩; have hne0 : (⟨1, by omega⟩ : Fin (r + 1)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      simp only [hne0, ↓reduceIte, zero_add, δ, h𝔭𝔪] at hcm
      split_ifs at hcm with h1lt; · rw [ha_ge2 ⟨2, by omega⟩ (by norm_num), add_zero] at hcm; exact hcm
      · rw [add_zero] at hcm; exact hcm
    have h0_eq : a 0 * c𝔭 + a ⟨1, by omega⟩ = lam * a 0 := by
      have hcm := hcoeff 0; have hzero : (0 : Fin (r + 1)).1 ≠ 1 := by simp
      have h0r : (0 : Fin (r + 1)).1 < r := by simp; omega
      simp only [↓reduceIte, hzero, add_zero, h0r, ↓reduceDIte] at hcm; exact hcm
    have ha0_ne : a 0 ≠ 0 := fun ha0 ↦ by
      have ha1 : a ⟨1, by omega⟩ = 0 := by rw [ha0, zero_mul, neg_zero] at h1_eq; exact (mul_eq_zero.mp h1_eq.symm).resolve_left hlam
      refine hv₀_ne ?_; rw [hv₀_sum]; exact Finset.sum_eq_zero fun m _ ↦ by
        rcases lt_trichotomy m.1 1 with hm0 | hm1 | hm2
        · rw [show m = 0 from Fin.ext (by simpa using Nat.lt_one_iff.mp hm0), ha0, zero_smul]
        · rw [show m = ⟨1, by omega⟩ from Fin.ext hm1, ha1, zero_smul]
        · rw [ha_ge2 m hm2, zero_smul]
    have hv₀_eq : v₀ = a 0 • b 0 + a ⟨1, by omega⟩ • b ⟨1, by omega⟩ := by
      rw [hv₀_sum, Fin.sum_univ_succ]; congr 1
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ by simp [Fin.ext_iff] at hj; rw [ha_ge2 j.succ (by simp only [Fin.val_succ]; omega), zero_smul]) (by simp)]; rfl
    have h2 : -(a 0 * d𝔭) = lam * (lam * a 0 - a 0 * c𝔭) := by rw [← eq_sub_of_add_eq' h0_eq, h1_eq]
    exact ⟨ha0_ne, h0_eq, h1_eq, mul_left_cancel₀ ha0_ne (by linear_combination h2), hv₀_eq⟩
  have hU_M (j : Fin (r + 1)) : ∃ u : M_𝔭, u.1 = heckeU k 𝔫₀ (primeIdeal0 𝔭) (b j) ∧ ℓ₀ u = lam * φ j := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · by_cases h𝔭𝔪 : 𝔭.asIdeal ∣ 𝔪.1
      · refine ⟨c𝔭 • b_sub 0, by simpa [δ, h𝔭𝔪] using hU0.symm, by rw [map_smul, hℓ₀_b 0, smul_eq_mul, (hdvd_props h𝔭𝔪).1]⟩
      · have hr1 := hhr1 h𝔭𝔪; obtain ⟨-, -, -, hquad, -⟩ := hndvd_props h𝔭𝔪
        refine ⟨c𝔭 • b_sub 0 - d𝔭 • b_sub ⟨1, by omega⟩, by simpa [δ, b₁, h𝔭𝔪, hr1] using hU0.symm, ?_⟩
        rw [map_sub, map_smul, map_smul, hℓ₀_b 0, hℓ₀_b ⟨1, by omega⟩, smul_eq_mul, smul_eq_mul]; norm_num [φ, h𝔭𝔪]; linear_combination hquad
    · refine ⟨b_sub j'.castSucc, (heckeU_on_basis_succ hgC (by omega) h𝔭𝔫₀ j').symm, ?_⟩
      rw [hℓ₀_b j'.castSucc]; dsimp only [φ]; split_ifs
      · rw [show -((j'.castSucc : Fin (r + 1)) : ℤ) = 1 + -((j'.succ : Fin (r + 1)) : ℤ) by simp, zpow_add₀ hlam, zpow_one]
      · rw [show 1 - ((j'.castSucc : Fin (r + 1)) : ℤ) = 1 + (1 - ((j'.succ : Fin (r + 1)) : ℤ)) by simp only [Fin.val_castSucc, Fin.val_succ]; push_cast; ring, zpow_add₀ hlam, zpow_one]
  choose u hu_val hu_ℓ using hU_M
  have hℓ₀_U : ∀ w : M_𝔭, ∃ hmem : heckeU k 𝔫₀ (primeIdeal0 𝔭) w.1 ∈ M_𝔭, ℓ₀ ⟨heckeU k 𝔫₀ (primeIdeal0 𝔭) w.1, hmem⟩ = lam * ℓ₀ w := fun ⟨w, hw⟩ ↦ by
    have hw_sum : (⟨w, hw⟩ : M_𝔭) = ∑ j : Fin (r + 1), B.repr ⟨w, hw⟩ j • b_sub j := by simpa only [hB] using (B.sum_repr ⟨w, hw⟩).symm
    have hw_val : w = ∑ j : Fin (r + 1), B.repr ⟨w, hw⟩ j • b j := by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using congrArg Subtype.val hw_sum
    have heq : heckeU k 𝔫₀ (primeIdeal0 𝔭) w = (∑ j : Fin (r + 1), B.repr ⟨w, hw⟩ j • u j).1 := by
      (conv_lhs => rw [hw_val, map_sum]); rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Submodule.coe_smul_of_tower, hu_val]
    refine ⟨heq ▸ (∑ j : Fin (r + 1), B.repr ⟨w, hw⟩ j • u j).2, ?_⟩
    rw [show (⟨heckeU k 𝔫₀ (primeIdeal0 𝔭) w, _⟩ : M_𝔭) = ∑ j, B.repr ⟨w, hw⟩ j • u j from Subtype.ext heq, map_sum]
    (conv_rhs => rw [hw_sum, map_sum, Finset.mul_sum]); exact Finset.sum_congr rfl (fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, hu_ℓ, hℓ₀_b]; ring)
  let T_res := T.domRestrict M_𝔭; let e := LinearEquiv.ofInjective T_res hT_inj; obtain ⟨ℓ, hℓ⟩ := (ℓ₀.comp e.symm.toLinearMap).exists_extend
  have hℓ_T : ∀ (w : AdelicFn F) (hw : w ∈ M_𝔭), ℓ (T w) = ℓ₀ ⟨w, hw⟩ := fun w hw ↦ by
    have h2 : e.symm ⟨T w, ⟨w, hw⟩, rfl⟩ = ⟨w, hw⟩ := e.symm_apply_eq.mpr (Subtype.ext rfl)
    simpa [LinearMap.comp_apply, Submodule.subtype_apply, h2] using LinearMap.congr_fun hℓ ⟨T w, ⟨w, hw⟩, rfl⟩
  refine ⟨ℓ, fun v hv_sub hv_char ↦ ?_, ?_⟩
  · obtain ⟨w, hwM, rfl⟩ := hT_surj v hv_sub hv_char; obtain ⟨hwU, hℓU⟩ := hℓ₀_U ⟨w, hwM⟩; rw [← (hT_compat w hwM).2, hℓ_T _ hwU, hℓU, hℓ_T w hwM]
  · by_cases h0 : ℓ₀ ⟨v₀, hv₀_mem⟩ = 0
    · have h𝔭𝔪 : ¬ 𝔭.asIdeal ∣ 𝔪.1 := fun hd ↦ (hdvd_props hd).2 h0; have hr1 := hhr1 h𝔭𝔪; obtain ⟨ha0_ne, h0_eq, h1_eq, -, hv₀_eq_sum⟩ := hndvd_props h𝔭𝔪
      rw [show (⟨v₀, hv₀_mem⟩ : M_𝔭) = a 0 • b_sub 0 + a ⟨1, by omega⟩ • b_sub ⟨1, by omega⟩ from Subtype.ext hv₀_eq_sum, map_add, map_smul, map_smul, hℓ₀_b 0, hℓ₀_b ⟨1, by omega⟩] at h0
      norm_num [φ, h𝔭𝔪] at h0; have ha1_eq : a ⟨1, by omega⟩ = -(a 0 * lam) := eq_neg_of_add_eq_zero_right h0
      have hc𝔭_eq : c𝔭 = 2 * lam := by rw [ha1_eq] at h0_eq; exact mul_left_cancel₀ ha0_ne (by linear_combination h0_eq)
      have hd𝔭_eq : d𝔭 = lam ^ 2 := by rw [ha1_eq] at h1_eq; exact mul_left_cancel₀ ha0_ne (by linear_combination -h1_eq)
      have hv₀_eq : v₀ = a 0 • (g - lam • levelRaise k (primeIdeal0 𝔭) g) := by
        rw [hv₀_eq_sum, ha1_eq, hb0, show b ⟨1, by omega⟩ = levelRaise k (primeIdeal0 𝔭) g by simp [b], smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
      obtain ⟨n, γ, havg⟩ := gl2_avg_equal_roots hk h𝔭𝔪 hgC hlam hc𝔭_eq heig_g hd𝔭_eq hv₀_eq
      let c : ℂ := a 0 * ((Ideal.absNorm 𝔭.asIdeal : ℂ) - 1)
      have hc_ne : c ≠ 0 := mul_ne_zero ha0_ne (sub_ne_zero.mpr (by exact_mod_cast (New.FinPlace.one_lt_q 𝔭).ne'))
      have hTg_sub : T g ∈ localSubrep 𝔭 f := by
        have hsum_mem := (localSubrep 𝔭 f).sum_mem fun i (_ : i ∈ Finset.univ) ↦ Submodule.subset_span ⟨γ i, rfl⟩
        have hcTg : c • T g = ∑ i : Fin n, rightTranslate (singlePlaceGL 𝔭 (γ i)) f := (by rw [← map_smul, ← havg, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hT_eqv, hTv₀])
        rw [← hcTg] at hsum_mem; simpa [smul_smul, inv_mul_cancel₀ hc_ne] using (localSubrep 𝔭 f).smul_mem c⁻¹ hsum_mem
      have hgM' : g ∈ M_𝔭 := hb0 ▸ Submodule.subset_span ⟨0, rfl⟩; refine ⟨T g, hTg_sub, (hT_compat g hgM').1, ?_⟩; rw [hℓ_T g hgM', show (⟨g, hgM'⟩ : M_𝔭) = b_sub 0 from Subtype.ext hb0.symm, hℓ₀_b 0]; simpa [φ, h𝔭𝔪] using hlam
    · refine ⟨f, Submodule.subset_span ⟨1, by ext z x; simp [rightTranslate]⟩, hf, ?_⟩; rw [← hTv₀, hℓ_T v₀ hv₀_mem]; exact h0

end Lib.HilbertModularForms
