module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChoiceNormalize
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspChoice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.SplitCuspShift
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabTwoAdicAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspLift
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParamsBuild
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Split-Cusp Stabilizer Splitting and Lift Choice

Proves:
1. `isSplitPUnramCuspMat_orbitElem_inv_mul`: left-multiplication by `(orbitElem ... )⁻¹` preserves
   `IsSplitPUnramCuspMat`.
2. `split_upper_tri_mem_Gamma`: under `PrimeToPSquarefreeProp F p 𝔫` and `IsSplitPUnramCuspMat`,
   every `b ∈ BorelPlus F` with `g * b * g⁻¹ ∈ Gamma P 𝔫 c` splits into diagonal and unipotent
   factors in `g⁻¹ (Gamma P 𝔫 c) g`.
3. `mkSplitGeneralCuspLiftChoice` and `mkSplitGeneralCuspLiftChoice_isSplit`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section SplitGamma

variable {F : Type} [Field F] [NumberField F]

private lemma mem_completedIdeal_of_forall_valued_le {I : (Ideal (𝓞 F))⁰}
    {x : integralAdeles (𝓞 F) F}
    (hx : ∀ 𝔮 : HeightOneSpectrum (𝓞 F),
      Valued.v ((x : 𝔸ᶠ[𝓞 F, F]) 𝔮) ≤ WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ))) :
    x ∈ completedIdeal F I.1 := by
  have hI0 : I.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero I.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0 x]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro 𝔮
  rw [FiniteAdeleRing.mul_apply, mem_adicCompletionIntegers, map_mul, valued_coe_units_inv_apply]
  have hord : adicOrd t 𝔮 = ((narrowRayModulus I).exponent 𝔮 : ℤ) := by
    rw [← count_coe_toFractionalIdeal t 𝔮, ht, FractionalIdeal.coe_mk0, count_coeIdeal_eq_exponent]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) 𝔮) = WithZero.exp (-((narrowRayModulus I).exponent 𝔮 : ℤ)) := by
    rw [← hord, adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t 𝔮)]
  rw [htv, ← WithZero.exp_neg, neg_neg]
  exact (mul_le_mul_of_nonneg_left (hx 𝔮) zero_le).trans_eq
    (by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero])

private lemma mat_mul_int {A B : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]}
    (hA : ∀ i j, A i j ∈ integralAdeles (𝓞 F) F)
    (hB : ∀ i j, B i j ∈ integralAdeles (𝓞 F) F) (i j : Fin 2) :
    (A * B) i j ∈ integralAdeles (𝓞 F) F := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact add_mem (mul_mem (hA i 0) (hB 0 j)) (mul_mem (hA i 1) (hB 1 j))

/-- Left multiplication by `(orbitElem M₀ 𝔫 c₀ g₀ q₀)⁻¹` preserves `IsSplitPUnramCuspMat`. -/
theorem isSplitPUnramCuspMat_orbitElem_inv_mul [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M₀ : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (g₀ : OrbitG0 M₀ 𝔫 c₀) (q₀ : OrbitQ 𝔫) {γ : GL (Fin 2) F}
    (h : IsSplitPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ q₀) γ) :
    IsSplitPUnramCuspMat P p 𝔫 c₀ ((orbitElem M₀ 𝔫 c₀ g₀ q₀)⁻¹ * γ) := by
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, ⟨h10int, h10c⟩, hsp⟩ := h
  obtain ⟨u, s, hu, hdec⟩ := orbitElem_adelic_decomp M₀ 𝔫 c₀ g₀ q₀
  obtain ⟨huint, huinv, hu10c, -⟩ := mem_level1_iff.mp (Subgroup.inv_mem _ hu)
  have hudet : (u⁻¹).det ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]
    exact ⟨by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
              exact sub_mem (mul_mem (huint 0 0) (huint 1 1)) (mul_mem (huint 0 1) (huint 1 0)),
           by rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
              exact sub_mem (mul_mem (huinv 0 0) (huinv 1 1)) (mul_mem (huinv 0 1) (huinv 1 0))⟩
  have hinv_dec : diagEmb (orbitElem M₀ 𝔫 c₀ g₀ q₀)⁻¹ =
      componentRep P c₀ * u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹ * scalarGL s := by
    have h2 : (componentRep P c₀)⁻¹ * diagEmb (orbitElem M₀ 𝔫 c₀ g₀ q₀)⁻¹ =
        scalarGL s * u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹ := by
      simpa [mul_inv_rev, map_inv, inv_inv, mul_assoc] using congrArg Inv.inv hdec
    have h3 := congrArg (componentRep P c₀ * ·) h2
    rw [← mul_assoc, mul_inv_cancel, one_mul] at h3
    have hc : scalarGL s * (u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹) =
        (u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹) * scalarGL s :=
      (scalarGL_comm s _).symm
    rw [h3, mul_assoc (scalarGL s), hc]; group
  have hsc_diag : scalarGL s * diagGL x₁ x₂ = diagGL (s * x₁) (s * x₂) := by
    apply Units.ext; apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  have hfac' : diagEmb ((orbitElem M₀ 𝔫 c₀ g₀ q₀)⁻¹ * γ) =
      componentRep P c₀ * (u⁻¹ * M) * diagGL (s * x₁) (s * x₂) := by
    rw [map_mul, hinv_dec, hfac, ← hsc_diag]
    have hc : scalarGL s * (componentRep P (orbitClass 𝔫 c₀ q₀) * M) =
        (componentRep P (orbitClass 𝔫 c₀ q₀) * M) * scalarGL s := (scalarGL_comm s _).symm
    calc componentRep P c₀ * u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹ * scalarGL s *
          (componentRep P (orbitClass 𝔫 c₀ q₀) * M * diagGL x₁ x₂)
        = componentRep P c₀ * u⁻¹ * (componentRep P (orbitClass 𝔫 c₀ q₀))⁻¹ *
            (scalarGL s * (componentRep P (orbitClass 𝔫 c₀ q₀) * M)) * diagGL x₁ x₂ := by group
      _ = _ := by rw [hc]; group
  have huM_int (i j : Fin 2) :
      ((u⁻¹ * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := mat_mul_int huint hMint i j
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := by
    rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]; exact Ideal.mul_le_right
  refine ⟨mul_mem (inv_mem (orbitElem_mem_GL2Plus M₀ 𝔫 c₀ g₀ q₀)) hγ, u⁻¹ * M, s * x₁, s * x₂,
    hfac', huM_int, by rw [map_mul]; exact mul_mem hudet hMdet, ⟨huM_int 1 0, ?_⟩, ?_⟩
  · have heq : (⟨_, huM_int 1 0⟩ : integralAdeles (𝓞 F) F) =
        ⟨_, huint 1 0⟩ * ⟨_, hMint 0 0⟩ + ⟨_, huint 1 1⟩ * ⟨_, h10int⟩ :=
      Subtype.ext (by
        change ((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]).val 1 0 = _
        rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; rfl)
    rw [heq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (completedIdeal_mono F h𝔫_le_P hu10c))
      (Ideal.mul_mem_left _ _ h10c)
  · intro 𝔮 hm0 h𝔮p
    have hu10_lt : Valued.v (((u⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) < 1 :=
      lt_of_le_of_lt (valued_le_of_mem_completedIdeal hu10c 𝔮)
        (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
    have hrow (j : Fin 2) (hj : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j 𝔮) < 1) :
        Valued.v (((u⁻¹ * M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j 𝔮) < 1 := by
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, FiniteAdeleRing.add_apply,
        FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt
        (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hMint 0 j) 𝔮)) hu10_lt)
        (by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valued_le_one_of_int (huint 1 1) 𝔮)) hj))
    exact (hsp 𝔮 hm0 h𝔮p).imp (hrow 0) (hrow 1)

/-- Under `PrimeToPSquarefreeProp F p 𝔫` and `IsSplitPUnramCuspMat`, every upper-triangular element
`b ∈ BorelPlus F` with `g * b * g⁻¹ ∈ Gamma P 𝔫 c` splits into diagonal and unipotent factors in
`g⁻¹ (Gamma P 𝔫 c) g`. -/
theorem split_upper_tri_mem_Gamma [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {c : NarrowClassGroup F} {g b : GL (Fin 2) F}
    (hsp : IsSplitPUnramCuspMat P p 𝔫 c g) (hb : b ∈ BorelPlus F)
    (hgam : g * b * g⁻¹ ∈ Gamma P 𝔫 c) :
    ∃ a d : (𝓞 F)ˣ,
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F a ∧
      (b : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F d ∧
      g * diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom a)
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom d) * g⁻¹ ∈ Gamma P 𝔫 c ∧
      g * E12 ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) * g⁻¹ ∈
          Gamma P 𝔫 c := by
  obtain ⟨hb_pos, hb10⟩ := mem_BorelPlus_iff.mp hb
  obtain ⟨a, d, hb00, hb11⟩ :=
    upper_tri_diag_units hsp.toIsPUnramCuspMat (Gamma_le_GammaPrincipal_one P 𝔫 c hgam) hb10
  obtain ⟨hg_pos, M, x₁, x₂, hfac, hMint, hMdet, ⟨h10int, h10c⟩, hsplit⟩ := hsp
  have hMinv := inv_entries_mem_integralAdeles hMint hMdet
  have hgam' := hgam
  obtain ⟨-, w, hw, hw_eq⟩ := hgam'
  obtain ⟨hwint, -, hw10c, hw11c⟩ := mem_level1_iff.mp hw
  let aF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom a
  let dF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom d
  let Dad : GL (Fin 2) F := diagGLF aF dF
  let D := diagGL x₁ x₂
  let G := D * diagEmb b * D⁻¹
  have hG_eq : G = M⁻¹ * w * M := by
    have h1 : diagEmb g * diagEmb b * (diagEmb g)⁻¹ = componentRep P c * w * (componentRep P c)⁻¹ := by
      simpa [MulAut.conj_apply, map_mul, map_inv] using hw_eq.symm
    rw [hfac] at h1
    have h2 := congrArg (fun z ↦ M⁻¹ * (componentRep P c)⁻¹ * z * componentRep P c * M) h1
    dsimp only [G, D]; group at h2 ⊢; exact h2
  have hG_int (i j : Fin 2) : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hG_eq, Units.val_mul, Units.val_mul]; exact mat_mul_int (mat_mul_int hMinv hwint) hMint i j
  have hG00 : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 = algebraMap F 𝔸ᶠ[𝓞 F, F] (aF : F) := by
    dsimp only [G, D, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    exact congrArg (algebraMap F 𝔸ᶠ[𝓞 F, F]) hb00
  have hG10 : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = 0 := by
    dsimp only [G, D, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply]
    change _ * algebraMap F 𝔸ᶠ[𝓞 F, F] ((b : Matrix (Fin 2) (Fin 2) F) 1 0) * _ = 0
    rw [hb10, map_zero, mul_zero, zero_mul]
  have hG11 : (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = algebraMap F 𝔸ᶠ[𝓞 F, F] (dF : F) := by
    dsimp only [G, D, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply_self]
    exact congrArg (algebraMap F 𝔸ᶠ[𝓞 F, F]) hb11
  have hMG : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    have : M * G = w * M := by rw [hG_eq]; group
    simpa only [Units.val_mul] using congrArg Units.val this
  have h10_rel : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (algebraMap F 𝔸ᶠ[𝓞 F, F] (aF : F) - 1) =
      (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 +
      ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    have hm := congrFun (congrFun hMG 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hG00, hG10, mul_zero, add_zero] at hm
    linear_combination hm
  have h11_rel : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 * (algebraMap F 𝔸ᶠ[𝓞 F, F] (dF : F) - 1) =
      (w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 +
      ((w : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) * (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (G : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 := by
    have hm := congrFun (congrFun hMG 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hG11] at hm
    linear_combination hm
  have hunit_int (u : (𝓞 F)ˣ) : algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F u) ∈ integralAdeles (𝓞 F) F :=
    mem_integralAdeles.mpr fun 𝔮 ↦ by
      rw [mem_adicCompletionIntegers, valued_finiteAdele_algebraMap_apply]; exact 𝔮.valuation_le_one u
  let r₀ : integralAdeles (𝓞 F) F := ⟨_, mul_mem h10int (sub_mem (hunit_int a) (one_mem _))⟩
  let r₁ : integralAdeles (𝓞 F) F := ⟨_, mul_mem (hMint 1 1) (sub_mem (hunit_int d) (one_mem _))⟩
  have hr₀_c : r₀ ∈ completedIdeal F 𝔫.1 := by
    rw [show r₀ = ⟨_, hwint 1 0⟩ * ⟨_, hMint 0 0⟩ + (⟨_, hwint 1 1⟩ - 1) * ⟨_, h10int⟩ from
      Subtype.ext h10_rel]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hw10c) (Ideal.mul_mem_right _ _ hw11c)
  have hr₁_c : r₁ ∈ completedIdeal F 𝔫.1 := mem_completedIdeal_of_forall_valued_le fun 𝔮 ↦ by
    set m := (narrowRayModulus 𝔫).exponent 𝔮
    by_cases hm0 : m = 0
    · rw [hm0, Nat.cast_zero, neg_zero, WithZero.exp_zero]; exact valued_le_one_of_int r₁.2 𝔮
    · have hfrom_10 (h10v : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) ≤
          WithZero.exp (-(m : ℤ))) : Valued.v ((r₁ : 𝔸ᶠ[𝓞 F, F]) 𝔮) ≤ WithZero.exp (-(m : ℤ)) := by
        change Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
          (algebraMap F 𝔸ᶠ[𝓞 F, F] (dF : F) - 1)) 𝔮) ≤ _
        rw [h11_rel, FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply,
          FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply]
        refine Valued.v.map_sub_le (Valued.v.map_add_le ?_ ?_) ?_
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hMint 0 1) 𝔮)).trans
            (valued_le_of_mem_completedIdeal hw10c 𝔮)
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hMint 1 1) 𝔮)).trans
            (valued_le_of_mem_completedIdeal hw11c 𝔮)
        · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (valued_le_one_of_int (hG_int 0 1) 𝔮)).trans h10v
      by_cases h𝔮p : (p : 𝓞 F) ∈ 𝔮.asIdeal
      · exact hfrom_10 (by simpa only [count_pPartIdeal_of_mem 𝔫 h𝔮p, m] using
          valued_le_of_mem_completedIdeal h10c 𝔮)
      · have hm1 : m = 1 := le_antisymm (hsqf 𝔮 h𝔮p) (Nat.pos_of_ne_zero hm0)
        have hlt_le {v : WithZero (Multiplicative ℤ)} (hv : v < 1) : v ≤ WithZero.exp (-(m : ℤ)) := by
          rw [hm1, Nat.cast_one]
          simpa using withZero_le_exp_sub_one_of_lt (n := 0) (by rwa [WithZero.exp_zero])
        rcases hsplit 𝔮 hm0 h𝔮p with h10 | h11
        · exact hfrom_10 (hlt_le h10)
        · change Valued.v (((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 *
            (algebraMap F 𝔸ᶠ[𝓞 F, F] (dF : F) - 1)) 𝔮) ≤ _
          rw [FiniteAdeleRing.mul_apply, map_mul]
          exact (mul_le_of_le_one_right zero_le
            (valued_le_one_of_int (sub_mem (hunit_int d) (one_mem _)) 𝔮)).trans (hlt_le h11)
  let w' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := M * diagEmb Dad * M⁻¹
  have hDad_coe : (diagEmb Dad : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![algebraMap F 𝔸ᶠ[𝓞 F, F] (aF : F), 0; 0, algebraMap F 𝔸ᶠ[𝓞 F, F] (dF : F)] := by
    apply Matrix.ext; intro i j
    change algebraMap F 𝔸ᶠ[𝓞 F, F] ((Dad : Matrix (Fin 2) (Fin 2) F) i j) = _
    fin_cases i <;> fin_cases j <;> simp [Dad, diagGLF]
  have hDadi_coe : (diagEmb Dad⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (a⁻¹ : (𝓞 F)ˣ)), 0;
         0, algebraMap F 𝔸ᶠ[𝓞 F, F] (algebraMap (𝓞 F) F (d⁻¹ : (𝓞 F)ˣ))] := by
    have hinv : Dad⁻¹ = diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom a⁻¹)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom d⁻¹) := inv_eq_of_mul_eq_one_right (by
      apply Units.ext; apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j <;> simp [Dad, diagGLF, aF, dF])
    rw [hinv]; apply Matrix.ext; intro i j
    change algebraMap F 𝔸ᶠ[𝓞 F, F] _ = _
    fin_cases i <;> fin_cases j <;> simp [diagGLF]
  have hDad_int (i j : Fin 2) :
      (diagEmb Dad : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hDad_coe]; fin_cases i <;> fin_cases j
    · exact hunit_int a
    · exact ZeroMemClass.zero_mem _
    · exact ZeroMemClass.zero_mem _
    · exact hunit_int d
  have hDadi_int (i j : Fin 2) :
      (diagEmb Dad⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hDadi_coe]; fin_cases i <;> fin_cases j
    · exact hunit_int a⁻¹
    · exact ZeroMemClass.zero_mem _
    · exact ZeroMemClass.zero_mem _
    · exact hunit_int d⁻¹
  have hw'_int (i j : Fin 2) : (w' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    dsimp only [w']; rw [Units.val_mul, Units.val_mul]
    exact mat_mul_int (mat_mul_int hMint hDad_int) hMinv i j
  have hw'_inv (i j : Fin 2) :
      ((w'⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈
        integralAdeles (𝓞 F) F := by
    rw [show w'⁻¹ = M * diagEmb Dad⁻¹ * M⁻¹ by dsimp only [w']; rw [map_inv]; group,
      Units.val_mul, Units.val_mul]
    exact mat_mul_int (mat_mul_int hMint hDadi_int) hMinv i j
  have hw'_sub_row (j : Fin 2) :
      ((w' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) - 1) 1 j =
        (r₀ : 𝔸ᶠ[𝓞 F, F]) * ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 j +
        (r₁ : 𝔸ᶠ[𝓞 F, F]) * ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 j := by
    have hm : (w' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) - 1 =
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          ((diagEmb Dad : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) - 1) *
          ((M⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
      dsimp only [w']; rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, ← Units.val_mul M M⁻¹, mul_inv_cancel, Units.val_one]
    rw [hm, hDad_coe]; simp [Matrix.mul_apply, Fin.sum_univ_two, r₀, r₁, aF, dF]
  have hw'_K1 : w' ∈ K1 𝔫 := mem_level1_iff.mpr ⟨hw'_int, hw'_inv,
    by rw [show (⟨_, hw'_int 1 0⟩ : integralAdeles (𝓞 F) F) =
          r₀ * ⟨_, hMinv 0 0⟩ + r₁ * ⟨_, hMinv 1 0⟩ from Subtype.ext (by simpa using hw'_sub_row 0)]
       exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr₀_c) (Ideal.mul_mem_right _ _ hr₁_c),
    by rw [show (⟨_, hw'_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) =
          r₀ * ⟨_, hMinv 0 1⟩ + r₁ * ⟨_, hMinv 1 1⟩ from Subtype.ext (by simpa using hw'_sub_row 1)]
       exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hr₀_c) (Ideal.mul_mem_right _ _ hr₁_c)⟩
  have hD_comm : D * diagEmb Dad = diagEmb Dad * D := by
    apply Units.ext; apply Matrix.ext; intro i j
    simp only [Units.val_mul, hDad_coe, D, diagGL, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [mul_comm]
  have hDad_pos : Dad ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]
    have hdet : (Dad.det : F) = (b.det : F) := by
      rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.det_fin_two, Matrix.det_fin_two, hb00, hb10, hb11]
      simp [Dad, diagGLF, aF, dF]
    rw [hdet]; exact mem_GL2Plus_iff.mp hb_pos
  have hDad_gam : g * Dad * g⁻¹ ∈ Gamma P 𝔫 c := by
    refine ⟨(GL2Plus F).mul_mem ((GL2Plus F).mul_mem hg_pos hDad_pos) ((GL2Plus F).inv_mem hg_pos),
      w', hw'_K1, ?_⟩
    change componentRep P c * w' * (componentRep P c)⁻¹ = diagEmb (g * Dad * g⁻¹)
    rw [map_mul, map_mul, map_inv, hfac]
    have h1 : D * diagEmb Dad * D⁻¹ = diagEmb Dad := by rw [hD_comm]; group
    calc componentRep P c * (M * diagEmb Dad * M⁻¹) * (componentRep P c)⁻¹
        = componentRep P c * (M * (D * diagEmb Dad * D⁻¹) * M⁻¹) * (componentRep P c)⁻¹ := by rw [h1]
      _ = _ := by dsimp only [D]; group
  have hE12_eq : E12 ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) =
      b * Dad⁻¹ := by
    apply eq_mul_inv_of_mul_eq; apply Units.ext; ext i j
    rw [Units.val_mul, E12_coe]
    fin_cases i <;> fin_cases j <;>
      simp [Dad, diagGLF, Matrix.mul_apply, Fin.sum_univ_two, hb00, hb10, hb11, aF, dF,
        div_mul_cancel₀ _ (show algebraMap (𝓞 F) F d ≠ 0 from dF.ne_zero)]
  have hE12_gam : g * E12 ((b : Matrix (Fin 2) (Fin 2) F) 0 1 / (b : Matrix (Fin 2) (Fin 2) F) 1 1) * g⁻¹ ∈
      Gamma P 𝔫 c := by
    rw [hE12_eq, show g * (b * Dad⁻¹) * g⁻¹ = (g * b * g⁻¹) * (g * Dad * g⁻¹)⁻¹ by group]
    exact mul_mem hgam (inv_mem hDad_gam)
  exact ⟨a, d, hb00, hb11, hDad_gam, hE12_gam⟩

end SplitGamma

section SplitChoice

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Split-cusp `GeneralCuspLiftChoice U 𝔫 q` obtained by right-shifting `mkGeneralCuspLiftChoice`
by `E12 s` so that `g_q` satisfies `IsSplitPUnramCuspMat`. -/
def mkSplitGeneralCuspLiftChoice (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    GeneralCuspLiftChoice U 𝔫 q := by
  let ch₀ := mkGeneralCuspLiftChoice U 𝔫 hpr q
  let pkg := mkPrimeToPCuspPackage p 𝔫
  let o := orbIdx pkg q
  let c₀ := orbitBaseClass 𝔫 o
  let c_q := orbitClass 𝔫 c₀ (compQ pkg q)
  let hs := exists_split_pUnramCuspMat_shift ch₀.h𝒜_pu
  let s : F := hs.choose
  have hsp_P : IsSplitPUnramCuspMat P p 𝔫 c_q (ch₀.𝒜_P.mat * E12 s) := hs.choose_spec
  let 𝒜_P : CuspRep F := ⟨ch₀.𝒜_P.mat * E12 s, hsp_P.1, c_q⟩
  have h𝒜_cusp : 𝒜_P.toCusp P 𝔫 = (Quotient.out q).1 := by
    refine (mkAdelicCusp_eq_of_leftB_rightK1 (-s) (one_mem (K1 𝔫)) ?_).trans ch₀.h𝒜_cusp
    have hinv : (E12 s)⁻¹ = E12 (-s) := inv_eq_of_mul_eq_one_left (E12_neg_mul_E12 s)
    change diagEmb (ch₀.𝒜_P.mat * E12 s)⁻¹ * componentRep P c_q =
      diagEmb (E12 (-s)) * (diagEmb ch₀.𝒜_P.mat⁻¹ * componentRep P ch₀.𝒜_P.cl) * 1
    rw [mul_inv_rev, hinv, map_mul, mul_one, mul_assoc]; rfl
  let e₁ := orbitElem U.G 𝔫 c₀ 1 (compQ pkg q)
  let g_q := e₁⁻¹ * 𝒜_P.mat
  have hg_gl2 : g_q ∈ GL2Plus F :=
    (GL2Plus F).mul_mem ((GL2Plus F).inv_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ 1 (compQ pkg q))) hsp_P.1
  have hg_pu : ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
      IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem U.G 𝔫 c₀ k.1 k.2 * g_q) := fun k ↦ by
    have h := isPUnramCuspMat_orbitElem_mul U.G 𝔫 c₀ k (1, compQ pkg q) hsp_P.toIsPUnramCuspMat
    simpa [e₁, g_q, mul_assoc] using h
  exact
    { pkg := pkg, o := o, ho := rfl, c₀ := c₀, hc₀ := rfl, c_q := c_q, hc_q := rfl
      𝒜_P := 𝒜_P, h𝒜_cl := rfl, h𝒜_cusp := h𝒜_cusp, h𝒜_pu := hsp_P.toIsPUnramCuspMat
      g_q := g_q, hg_q := rfl, hg_q_gl2 := hg_gl2, hg_pu := hg_pu
      cp_q := (exists_orbitCuspParams U.G 𝔫 c₀ hg_pu).some
      td_q := (exists_orbitTwistedQExpData U.G 𝔫 c₀ hg_gl2
        (exists_orbitCuspParams U.G 𝔫 c₀ hg_pu).some hpr).some }

theorem mkSplitGeneralCuspLiftChoice_pkg (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q).pkg = mkPrimeToPCuspPackage p 𝔫 := rfl

theorem mkSplitGeneralCuspLiftChoice_isSplit (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    (q : Quotient (cuspDiaSetoid p 𝔫)) :
    IsSplitPUnramCuspMat P p 𝔫 (orbitBaseClass 𝔫 (orbIdx (mkPrimeToPCuspPackage p 𝔫) q))
      (mkSplitGeneralCuspLiftChoice U 𝔫 hpr q).g_q :=
  isSplitPUnramCuspMat_orbitElem_inv_mul U.G 𝔫 _ 1 _
    (exists_split_pUnramCuspMat_shift (mkGeneralCuspLiftChoice U 𝔫 hpr q).h𝒜_pu).choose_spec

end SplitChoice

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
