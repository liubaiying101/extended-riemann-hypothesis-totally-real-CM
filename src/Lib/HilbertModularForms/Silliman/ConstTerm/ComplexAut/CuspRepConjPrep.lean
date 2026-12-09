module

public import Lib.HilbertModularForms.Eisenstein.Analytic.NormConstTerm
public import Lib.HilbertModularForms.Geometry.Engine.ComplexAnalyticCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicFinMk
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.AdelicSqfCuspInv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut.CoprimeOddShiftChar
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QuadCMChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspDetOne
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Lib.HilbertModularForms.Silliman.Rationality.Descent.ShiftFormBdd

/-!
# Unimodular Cusp Representatives Adapted to `p`-Part, Auxiliary `c.𝔠`, and `S₀` (`CuspRepConjPrep`)

Given `g : GL₂(𝔸ᶠ)` in `CuspPUnram p 𝔫`, constructs a normalized cusp representative
`𝒜 : CuspRep F` (`𝒜.mat.det = 1`) in the same `K₁(𝔫)`-cusp class, lying in `CInftySet c.𝔠 c.𝔠`,
with `(pPartIdeal p 𝔫).1 ∣ cuspC P 𝒜`, `c.𝔠.1 ∣ cuspC P 𝒜`, and `a * d ∈ v.asIdeal` on `S0Set`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  Lib.HilbertModularForms.Silliman.Rationality.Descent
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section GoodCusp

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma E12_inv' (t : F) : (E12 t)⁻¹ = E12 (-t) :=
  inv_eq_of_mul_eq_one_right (Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [E12_coe])

omit [NumberField F] in
private lemma E12_det' (t : F) : (E12 t).det = 1 :=
  Units.ext <| by simp [E12_coe, Matrix.det_fin_two]

private lemma K1_anti {𝔪 𝔫 : (Ideal (𝓞 F))⁰} (hdvd : 𝔪.1 ∣ 𝔫.1) : K1 𝔫 ≤ K1 𝔪 := fun u hu ↦ by
  rw [mem_level1_iff] at hu ⊢
  have hle : completedIdeal F 𝔫.1 ≤ completedIdeal F 𝔪.1 := completedIdeal_mono F (Ideal.le_of_dvd hdvd)
  exact ⟨hu.1, hu.2.1, hle hu.2.2.1, hle hu.2.2.2⟩

private lemma E12_conj_componentRep_mem_K1 (P : PolarizationData F) (cl : NarrowClassGroup F)
    (𝔪 : (Ideal (𝓞 F))⁰) {t : F} (ht : t ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)) :
    (componentRep P cl)⁻¹ * diagEmb (E12 t) * componentRep P cl ∈ K1 𝔪 := by
  obtain ⟨x, hx, hxeq⟩ := (Subgroup.mem_inf.mp (E12_mem_gamma P 𝔪 cl ht)).2
  rwa [show (componentRep P cl)⁻¹ * diagEmb (E12 t) * componentRep P cl = x from by
    rw [← hxeq]
    change (componentRep P cl)⁻¹ * (componentRep P cl * x * (componentRep P cl)⁻¹) *
      componentRep P cl = x
    group]

private lemma cuspRep_det_one_toCusp (P : PolarizationData F) (𝔫' : (Ideal (𝓞 F))⁰)
    {𝒜₀ 𝒜' : CuspRep F} (hcl : 𝒜'.cl = 𝒜₀.cl) (ha : 𝒜'.a = 𝒜₀.a) (hc : 𝒜'.c = 𝒜₀.c)
    (hdet : 𝒜'.mat.det = 1) (gw : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (h𝒜₀ : 𝒜₀ = cuspRepOfGL P 𝔫' gw) :
    𝒜'.toCusp P 𝔫' = mkAdelicCusp 𝔫' gw := by
  have hdet' : 𝒜'.a * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 -
      (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * 𝒜'.c = 1 := by
    simpa [Matrix.det_fin_two, CuspRep.a, CuspRep.c] using congrArg Units.val hdet
  let M : Matrix (Fin 2) (Fin 2) F :=
    !![(𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1, -(𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1;
       -𝒜'.c, 𝒜'.a]
  have hM_mul : M * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) = 1 := by
    have hdet'' : (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1 * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := hdet'
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, CuspRep.a, CuspRep.c, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination hdet'' | ring
  have hinv' : (↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) = M := by
    calc (↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F)
        = 1 * (↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) := (one_mul _).symm
      _ = (M * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F)) * (↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) := by rw [hM_mul]
      _ = M * ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) * (↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F)) := mul_assoc _ _ _
      _ = M := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hb_borel : 𝒜'.mat⁻¹ * 𝒜₀.mat ∈ BorelPlus F := by
    refine ⟨?_, ?_⟩
    · rw [mem_GL2Plus_iff, map_mul, map_inv, hdet, inv_one, one_mul]
      exact mem_GL2Plus_iff.mp 𝒜₀.det_pos
    · change (((↑𝒜'.mat⁻¹ : Matrix (Fin 2) (Fin 2) F) * (𝒜₀.mat : Matrix (Fin 2) (Fin 2) F)) 1 0) = 0
      rw [hinv', Matrix.mul_apply, Fin.sum_univ_two]
      change (-𝒜'.c) * 𝒜₀.a + 𝒜'.a * 𝒜₀.c = 0; rw [← ha, ← hc]; ring
  rw [← cuspRepOfGL_toCusp P 𝔫' gw, ← h𝒜₀]
  refine Quotient.sound ⟨(𝒜'.mat⁻¹ * 𝒜₀.mat)⁻¹, inv_mem hb_borel, 1, one_mem _, ?_⟩
  simp only [cuspRepToGL, hcl, mul_one]
  rw [mul_inv_rev, inv_inv, map_mul, mul_assoc, ← mul_assoc (diagEmb 𝒜'.mat),
    ← map_mul, mul_inv_cancel, map_one, one_mul, map_inv]

section TotallyRealCusp

variable [NumberField.IsTotallyReal F]

/-- Prime-to-`p` divisors `v ∣ 𝔫` where `v ∤ cuspC P 𝒜`. -/
def S0Set (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (𝒜 : CuspRep F) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  (narrowRayModulus 𝔫).support.filter fun v ↦ ¬ (p : 𝓞 F) ∈ v.asIdeal ∧ ¬ v.asIdeal ∣ cuspC P 𝒜

/-- Normalized unimodular cusp representative adapted to `pPartIdeal p 𝔫`, `c.𝔠`, and `S0Set`. -/
structure GoodCuspRep (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : OddQuadShiftChar F) (𝒜 : CuspRep F) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Prop where
  det_one : 𝒜.mat.det = 1
  toCusp_𝔫 : 𝒜.toCusp P 𝔫 = mkAdelicCusp 𝔫 g
  toCusp_c : 𝒜.toCusp P c.𝔠 ∈ CInftySet c.𝔠 c.𝔠
  p_dvd_C : (pPartIdeal p 𝔫).1 ∣ cuspC P 𝒜
  c_dvd_C : c.𝔠.1 ∣ cuspC P 𝒜
  b_mem : ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
    ((periodIdeal P 𝒜.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  d_mem : ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
    (↑(cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
  ad_mem_S0 : ∀ v ∈ S0Set P p 𝔫 𝒜, ∃ r ∈ v.asIdeal,
    algebraMap (𝓞 F) F r = 𝒜.a * ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1)
  d_mem_S0 : ∀ v ∈ S0Set P p 𝔫 𝒜,
    ((𝒜.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * (↑(cuspB P 𝒜)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)

/-- For any `g ∈ CuspPUnram p 𝔫` and coprime `c : OddQuadShiftChar F`, construct `𝒜 : CuspRep F`
satisfying `GoodCuspRep P p 𝔫 c 𝒜 g`. -/
theorem exists_good_cuspRep_of_unram
    (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : OddQuadShiftChar F) (hcop : IsCoprime c.𝔠.1 𝔫.1)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫) :
    ∃ 𝒜 : CuspRep F, GoodCuspRep P p 𝔫 c 𝒜 g := by
  classical
  obtain ⟨w, hw, hgw⟩ := adjust_at_coprime_infty hcop g
  let 𝔫' : (Ideal (𝓞 F))⁰ := 𝔫 * c.𝔠
  let 𝒜₀ := cuspRepOfGL P 𝔫' (g * w)
  obtain ⟨𝒜', h𝒜'_cl, h𝒜'_a, h𝒜'_c, h𝒜'_det, hb', hd', _⟩ :=
    exists_cuspRep_det_one P 2 𝔫' 1 𝒜₀
  have h𝔤_one : (⟨(1 : (Ideal (𝓞 F))⁰).1 ⊔ cuspC P 𝒜₀, mem_nonZeroDivisors_of_ne_zero fun h ↦ by
      have hbot : (1 : Ideal (𝓞 F)) ⊔ cuspC P 𝒜₀ = ⊥ := by rwa [← Ideal.zero_eq_bot]
      exact top_ne_bot (le_antisymm (le_trans (by rw [← Ideal.one_eq_top]; exact le_sup_left) hbot.le) bot_le)⟩ :
        (Ideal (𝓞 F))⁰) = 1 := Subtype.ext (by simp [Ideal.one_eq_top])
  have hB'_eq : cuspB P 𝒜' = cuspB P 𝒜₀ := by simp [cuspB, h𝒜'_cl, h𝒜'_a, h𝒜'_c]
  have hb'_mem : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      ((periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [h𝒜'_cl, hB'_eq]; simpa [h𝔤_one] using hb'
  have hd'_mem : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (↑(cuspB P 𝒜')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hB'_eq]; simpa [h𝔤_one] using hd'
  have h𝒜'_c_to : 𝒜'.toCusp P 𝔫' = mkAdelicCusp 𝔫' (g * w) :=
    cuspRep_det_one_toCusp P 𝔫' h𝒜'_cl h𝒜'_a h𝒜'_c h𝒜'_det (g * w) rfl
  let S₀ := S0Set P p 𝔫 𝒜'
  let I₀ : Ideal (𝓞 F) := ∏ v ∈ S₀, v.asIdeal
  have hcop_I₀ : cuspC P 𝒜' ⊔ I₀ = 1 := by
    rw [Ideal.one_eq_top, ← Ideal.isCoprime_iff_sup_eq]
    refine IsCoprime.prod_right fun v hv ↦ ?_
    have hndvd : ¬ v.asIdeal ∣ cuspC P 𝒜' := (Finset.mem_filter.mp hv).2.2
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hndvd (Ideal.dvd_iff_le.mpr ((v.isMaximal.eq_of_le hne le_sup_right).symm ▸ le_sup_left))
  obtain ⟨u_c, hu_c, v₀, hv₀, huv⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 F) ∈ (cuspC P 𝒜' ⊔ I₀ : Ideal (𝓞 F)) by
      rw [hcop_I₀, Ideal.one_eq_top]; exact Submodule.mem_top)
  let B := cuspB P 𝒜'
  have hu_frac : algebraMap (𝓞 F) F u_c ∈
      (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c *
        ((periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) * (B : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
          FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← mul_assoc, ← cuspC_coe_eq]; exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨u_c, hu_c, rfl⟩
  have hfactor : ∃ y_c ∈ ((periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) * (B : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :
      FractionalIdeal (𝓞 F)⁰ F), 𝒜'.c * y_c = algebraMap (𝓞 F) F u_c := by
    by_cases hc0 : 𝒜'.c = 0
    · simp only [hc0, map_zero, zero_mul, FractionalIdeal.mem_zero_iff] at hu_frac
      exact ⟨0, Submodule.zero_mem _, by simp [hu_frac]⟩
    · refine ⟨𝒜'.c⁻¹ * algebraMap (𝓞 F) F u_c, ?_, mul_inv_cancel_left₀ hc0 _⟩
      have hz' := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜'.c⁻¹) hu_frac
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at hz'
  obtain ⟨y_c, hy_c_mem, hy_c_eq⟩ := hfactor
  let a' := 𝒜'.a; let b' := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
  let c' := 𝒜'.c; let d' := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  let t_L : F := a' * y_c; let s_R : F := -(d' * y_c)
  let A'' : GL (Fin 2) F := E12 (-t_L) * 𝒜'.mat * E12 s_R
  have hA''_det : A''.det = 1 := by simp [A'', h𝒜'_det, E12_det']
  let 𝒜'' : CuspRep F := ⟨A'', by rw [mem_GL2Plus_iff, hA''_det]; exact NumberField.isTotallyPositive_one, 𝒜'.cl⟩
  have hv₀_eq : (1 : F) - c' * y_c = algebraMap (𝓞 F) F v₀ := by
    rw [hy_c_eq, ← map_one (algebraMap (𝓞 F) F), ← map_sub]
    congr 1; exact sub_eq_of_eq_add' huv.symm
  have hA''_mat : (A'' : Matrix (Fin 2) (Fin 2) F) =
      !![a' * algebraMap (𝓞 F) F v₀, b' - t_L * d' - a' * d' * y_c * algebraMap (𝓞 F) F v₀;
         c', d' * algebraMap (𝓞 F) F v₀] := by
    ext i j
    change ((E12 (-t_L) : Matrix (Fin 2) (Fin 2) F) * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) *
      (E12 s_R : Matrix (Fin 2) (Fin 2) F)) i j = _
    rw [Matrix.mul_assoc]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, E12_coe] <;>
      (try rw [← hv₀_eq]) <;> dsimp only [t_L, s_R, a', b', c', d', CuspRep.a, CuspRep.c] <;> ring
  have ha''_eq : 𝒜''.a = a' * algebraMap (𝓞 F) F v₀ := by
    change ((A'' : Matrix (Fin 2) (Fin 2) F) 0 0) = _; rw [hA''_mat]; rfl
  have hc''_eq : 𝒜''.c = c' := by
    change ((A'' : Matrix (Fin 2) (Fin 2) F) 1 0) = c'; rw [hA''_mat]; rfl
  have ha'_mem_B : a' ∈ (B : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ a' ≤ (B : FractionalIdeal (𝓞 F)⁰ F))
      (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a')
  have ht_L_mem : t_L ∈ (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) := by
    have heq : ((periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) * (B : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (B : FractionalIdeal (𝓞 F)⁰ F)) = (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_assoc, inv_mul_cancel₀ (Units.ne_zero B), mul_one]
    have hmul := FractionalIdeal.mul_mem_mul hy_c_mem ha'_mem_B
    rw [mul_comm y_c a'] at hmul; rwa [heq] at hmul
  have hB''_eq : cuspB P 𝒜'' = B := by
    apply Units.ext
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜''.a ⊔
        FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜''.c * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ a' ⊔
        FractionalIdeal.spanSingleton (𝓞 F)⁰ c' * (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F)
    rw [hc''_eq]; refine le_antisymm (sup_le (le_sup_of_le_left ?_) le_sup_right) (sup_le ?_ le_sup_right)
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, ha''_eq, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ v₀ (FractionalIdeal.mem_spanSingleton_self _ a')
    · rw [FractionalIdeal.spanSingleton_le_iff_mem, show a' = 𝒜''.a + c' * t_L by
        rw [ha''_eq, ← hv₀_eq]; dsimp only [t_L]; ring]
      exact Submodule.add_mem _
        ((le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜''.a ≤ _)
          (FractionalIdeal.mem_spanSingleton_self _ 𝒜''.a))
        ((le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ c' * _ ≤ _)
          (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ c') ht_L_mem))
  have hC''_eq : cuspC P 𝒜'' = cuspC P 𝒜' := by simp only [cuspC, hc''_eq, hB''_eq]; rfl
  have h𝒜''_to_𝔫' : 𝒜''.toCusp P 𝔫' = mkAdelicCusp 𝔫' (g * w) := by
    rw [← h𝒜'_c_to]
    have hE_borel : E12 (-s_R) ∈ BorelPlus F :=
      ⟨by rw [mem_GL2Plus_iff, E12_det']; exact NumberField.isTotallyPositive_one, by simp [E12_coe]⟩
    refine Quotient.sound ⟨(E12 (-s_R))⁻¹, inv_mem hE_borel,
      ((componentRep P 𝒜'.cl)⁻¹ * diagEmb (E12 t_L) * componentRep P 𝒜'.cl)⁻¹,
      inv_mem (E12_conj_componentRep_mem_K1 P 𝒜'.cl 𝔫' ht_L_mem), ?_⟩
    have h𝒜''_inv : A''⁻¹ = E12 (-s_R) * 𝒜'.mat⁻¹ * E12 t_L := by
      simp only [A'', mul_inv_rev, E12_inv', neg_neg, mul_assoc]
    dsimp only [cuspRepToGL]
    rw [h𝒜''_inv, h𝒜'_cl, map_mul, map_mul, map_inv, mul_inv_rev, mul_inv_rev, inv_inv]
    simp [mul_assoc]
  have h𝒜''_to_𝔫 : 𝒜''.toCusp P 𝔫 = mkAdelicCusp 𝔫 g := by
    obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact h𝒜''_to_𝔫'
    exact Quotient.sound ⟨b, hb, u * w⁻¹, mul_mem (K1_anti (dvd_mul_right 𝔫.1 c.𝔠.1) hu) (inv_mem hw),
      by have h := congrArg (· * w⁻¹) hbu; simpa [mul_assoc] using h⟩
  have h𝒜''_to_c : 𝒜''.toCusp P c.𝔠 ∈ CInftySet c.𝔠 c.𝔠 := by
    obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact h𝒜''_to_𝔫'
    exact (cuspInftyPred_of_equiv ⟨b, hb, u, K1_anti (dvd_mul_left c.𝔠.1 𝔫.1) hu, hbu⟩).mpr hgw
  have hp_dvd : (pPartIdeal p 𝔫).1 ∣ cuspC P 𝒜'' := by
    have hdvd_p : (pPartIdeal p 𝔫).1 ∣ 𝔫.1 :=
      (Modulus.dvd_iff (𝔪 := narrowRayModulus (pPartIdeal p 𝔫)) (𝔫 := narrowRayModulus 𝔫)).mp
        (narrowRayModulus_pPartIdeal_dvd p 𝔫) |>.1
    obtain ⟨J, hJ⟩ := dvd_iff_exists_eq_mul_left.mp hdvd_p
    have hJ0 : J ≠ ⊥ := fun h0 ↦ nonZeroDivisors.ne_zero 𝔫.2 (by simp [hJ, h0])
    let 𝔍 : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩
    have hmem : 𝒜''.toCusp P (𝔍 * pPartIdeal p 𝔫) ∈ CInftySet (pPartIdeal p 𝔫) (𝔍 * pPartIdeal p 𝔫) := by
      rw [show 𝔍 * pPartIdeal p 𝔫 = 𝔫 from Subtype.ext hJ.symm, h𝒜''_to_𝔫]; exact hg
    exact (cInftySet_iff_dvd_cuspC P 𝔍 (pPartIdeal p 𝔫) 𝒜'').mp hmem
  have hc_dvd : c.𝔠.1 ∣ cuspC P 𝒜'' := by
    rw [hC''_eq, ← cInftySet_iff_dvd_cuspC P 𝔫 c.𝔠 𝒜', h𝒜'_c_to]
    intro v
    have hmin : min ((narrowRayModulus c.𝔠).exponent v) ((narrowRayModulus (𝔫 * c.𝔠)).exponent v) =
        min ((narrowRayModulus c.𝔠).exponent v) ((narrowRayModulus c.𝔠).exponent v) := by
      simp [min_eq_left (Modulus.exponent_mono (narrowRayModulus_dvd_mul_left 𝔫 c.𝔠) v)]
    simpa [hmin] using hgw v
  have ha'd'_one : a' * d' ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul := FractionalIdeal.mul_mem_mul ha'_mem_B hd'_mem
    rwa [← Units.val_mul, mul_inv_cancel, Units.val_one] at hmul
  have hb''_mem : ((𝒜''.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      ((periodIdeal P 𝒜''.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑(cuspB P 𝒜'')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((A'' : Matrix (Fin 2) (Fin 2) F) 0 1) ∈ _; rw [hA''_mat, hB''_eq]
    dsimp only [Matrix.of_apply]
    let PB : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P 𝒜'.cl : FractionalIdeal (𝓞 F)⁰ F) * ↑B⁻¹
    have hprod_v₀ : a' * d' * y_c * algebraMap (𝓞 F) F v₀ ∈ PB := by
      have hmul := FractionalIdeal.mul_mem_mul ha'd'_one hy_c_mem; rw [one_mul] at hmul
      rw [mul_comm _ (algebraMap (𝓞 F) F v₀), ← Algebra.smul_def]; exact Submodule.smul_mem _ v₀ hmul
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hb'_mem (FractionalIdeal.mul_mem_mul ht_L_mem hd'_mem)) hprod_v₀
  have hd''_mem : ((𝒜''.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (↑(cuspB P 𝒜'')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    change ((A'' : Matrix (Fin 2) (Fin 2) F) 1 1) ∈ _; rw [hA''_mat, hB''_eq]
    dsimp only [Matrix.of_apply]; rw [mul_comm d', ← Algebra.smul_def]; exact Submodule.smul_mem _ v₀ hd'_mem
  have had_mem : ∀ v ∈ S0Set P p 𝔫 𝒜'', ∃ r ∈ v.asIdeal,
      algebraMap (𝓞 F) F r = 𝒜''.a * ((𝒜''.mat : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    intro v hv
    have hvS₀ : v ∈ S₀ := by simpa [S₀, S0Set, hC''_eq] using hv
    have hv₀_v : v₀ ∈ v.asIdeal := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hvS₀) hv₀
    obtain ⟨m, hm⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha'd'_one
    have hm' : algebraMap (𝓞 F) F m = a' * d' := hm
    refine ⟨m * (v₀ * v₀), v.asIdeal.mul_mem_left _ (v.asIdeal.mul_mem_left _ hv₀_v), ?_⟩
    have hd'' : ((A'' : Matrix (Fin 2) (Fin 2) F) 1 1) = d' * algebraMap (𝓞 F) F v₀ := by
      rw [hA''_mat]; rfl
    change _ = 𝒜''.a * ((A'' : Matrix (Fin 2) (Fin 2) F) 1 1)
    rw [ha''_eq, hd'', map_mul, map_mul, hm']; ring
  have hd_mem_S0 : ∀ v ∈ S0Set P p 𝔫 𝒜'',
      ((𝒜''.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
        (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * (↑(cuspB P 𝒜'')⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
    intro v hv
    have hvS₀ : v ∈ S₀ := by simpa [S₀, S0Set, hC''_eq] using hv
    have hv₀_v : v₀ ∈ v.asIdeal := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hvS₀) hv₀
    change ((A'' : Matrix (Fin 2) (Fin 2) F) 1 1) ∈ _; rw [hA''_mat, hB''_eq]
    dsimp only [Matrix.of_apply]; rw [mul_comm d']
    exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨v₀, hv₀_v, rfl⟩) hd'_mem
  exact ⟨𝒜'', ⟨hA''_det, h𝒜''_to_𝔫, h𝒜''_to_c, hp_dvd, hc_dvd, hb''_mem, hd''_mem, had_mem, hd_mem_S0⟩⟩

end TotallyRealCusp

end GoodCusp

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
