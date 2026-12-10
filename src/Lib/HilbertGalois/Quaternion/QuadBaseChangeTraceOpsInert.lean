module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRam
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsLocConv
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceOpsRamT
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma

/-!
# Inert Shintani base test function and action on `CuspFormsChar`

Provides `inertBaseTestFn`, `isGL2TestFn_inertBaseTestFn`, and
`gl2ConvOp_inertBase_eq_of_cuspFormsChar`.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

section InertAction

variable (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Global inert Shintani base test function `(v.q)^(k-2) • pureTensor {v} (localInertBaseFn v)`. -/
def inertBaseTestFn (d k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (v : New.FinPlace F) :
    GL (Fin 2) (New.𝔸f F) → ℂ :=
  ((v.q : ℂ) ^ (k - 2)) •
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (singlePlaceFn v (localInertBaseFn v))

omit [NumberField.IsTotallyReal F] in
lemma isGL2TestFn_inertBaseTestFn {d k : ℕ} (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    {v : New.FinPlace F} (hv_nram : v ∉ quadRamSet F d) (hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1) :
    IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) (inertBaseTestFn F d k 𝔫 v) := by
  have hloc : localQuadRamSubgroup F d 𝔫 v = New.localIntGL (Fin 2) v := by
    simp [localQuadRamSubgroup, hv_nram, localK1_eq_localIntGL_of_not_dvd 𝔫 hv_ndvd]
  have hpt := isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
    {v} (f := singlePlaceFn v (localInertBaseFn v)) (fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu, singlePlaceFn_self, hloc]
      exact isLocalTestFn_localInertBaseFn v)
  exact ⟨fun u hu g ↦ by simp only [inertBaseTestFn, Pi.smul_apply, smul_eq_mul, hpt.1 u hu g],
    fun u hu g ↦ by simp only [inertBaseTestFn, Pi.smul_apply, smul_eq_mul, hpt.2.1 u hu g],
    hpt.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩

theorem gl2ConvOp_inertBase_eq_of_cuspFormsChar {d k : ℕ} (hk2 : 2 ≤ k)
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsplit_n : ∀ v : New.FinPlace F, v.asIdeal ∣ 𝔫.1 →
      ∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
        New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {v : New.FinPlace F} (hv_nram : v ∉ quadRamSet F d) (hv_ndvd : ¬ v.asIdeal ∣ 𝔫.1)
    {f : AdelicFn F} (hf : f ∈ CuspFormsChar (k : ℤ) 𝔫 χ) :
    gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (inertBaseTestFn F d k 𝔫 v) f =
      ((heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) -
        ((2 : ℂ) * charOnIdeal χ v.asIdeal * (v.q : ℂ) ^ (k - 1)) •
          (LinearMap.id : Module.End ℂ (AdelicFn F))) f := by
  let K_v := New.localIntGL (Fin 2) v
  let s_v : GL (Fin 2) (New.LocField v) :=
    Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer v)
  have hcent (x : GL (Fin 2) (New.LocField v)) : s_v * x = x * s_v := Units.ext <| Matrix.ext fun i j ↦ by
    simp [s_v, Matrix.GeneralLinearGroup.coe_scalar, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hloc : localQuadRamSubgroup F d 𝔫 v = K_v := by
    simp [K_v, localQuadRamSubgroup, hv_nram, localK1_eq_localIntGL_of_not_dvd 𝔫 hv_ndvd]
  have hf_K1 : f ∈ invariantSubmodule (K1 𝔫) := (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf).1.1.1.2
  have hf_ram : f ∈ invariantSubmodule (quadRamBaseSubgroup F d 𝔫) :=
    mem_invariantSubmodule_iff.mpr fun u hu ↦ mem_invariantSubmodule_iff.mp hf_K1 u hu.1
  let φ_T : GL (Fin 2) (New.𝔸f F) → ℂ :=
    heckeNormFactor (k : ℤ) (primeIdeal0 v) •
      pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)
  let φ_S : GL (Fin 2) (New.𝔸f F) → ℂ :=
    pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
      (singlePlaceFn v fun g ↦ if g ∈ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v then 1 else 0)
  have hφT_test : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_T := by
    have hpt := isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
      {v} (f := fun u ↦ localHeckeK1 𝔫 u) (fun u hu ↦ by
        rw [Finset.mem_singleton.mp hu, localQuadRamSubgroup,
          ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram]
        exact isLocalTestFn_localHeckeK1 𝔫 v)
    exact ⟨fun u hu g ↦ by simp only [φ_T, Pi.smul_apply, smul_eq_mul, hpt.1 u hu g],
      fun u hu g ↦ by simp only [φ_T, Pi.smul_apply, smul_eq_mul, hpt.2.1 u hu g],
      hpt.2.2.subset fun q hq ↦ right_ne_zero_of_mul hq⟩
  have hS_loc : IsLocalTestFn K_v (fun g ↦ if g ∈ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v then 1 else 0) := by
    have hinv : (fun g ↦ if g ∈ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v then (1 : ℂ) else 0) =
        fun g ↦ if g ∈ (fun u ↦ s_v * u) '' (K_v : Set _) then 1 else 0 := by
      ext g; congr 1; ext
      simp only [DoubleCoset.mem_doubleCoset, Set.mem_image, SetLike.mem_coe]
      exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a * b, K_v.mul_mem ha hb, by
          rw [h, ← hcent a, mul_assoc]⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨1, K_v.one_mem, u, hu, by simpa using h.symm⟩⟩
    rw [hinv]
    refine ⟨fun u hu g ↦ by
        refine if_congr ⟨fun ⟨a, ha, h⟩ ↦ ⟨u⁻¹ * a, K_v.mul_mem (K_v.inv_mem hu) ha, by
            dsimp only at h ⊢; rw [← mul_assoc, hcent, mul_assoc, h, inv_mul_cancel_left]⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨u * a, K_v.mul_mem hu ha, by
            dsimp only at h ⊢; rw [← mul_assoc, hcent, mul_assoc, h]⟩⟩ rfl rfl,
      fun u hu g ↦ by
        refine if_congr ⟨fun ⟨a, ha, h⟩ ↦ ⟨a * u⁻¹, K_v.mul_mem ha (K_v.inv_mem hu), by
            dsimp only at h ⊢; rw [← mul_assoc, h, mul_inv_cancel_right]⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨a * u, K_v.mul_mem ha hu, by dsimp only at h ⊢; rw [← mul_assoc, h]⟩⟩ rfl rfl,
      (Set.finite_singleton (QuotientGroup.mk (s := K_v) s_v)).subset fun q hq ↦ by
        obtain ⟨u, hu, heq⟩ := Classical.byContradiction fun hnot ↦
          hq (ite_eq_right_iff.mpr fun h ↦ absurd h hnot)
        rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' q, ← heq]
        exact QuotientGroup.eq.mpr (by simpa using hu)⟩
  have hφS_test : IsGL2TestFn (quadRamBaseSubgroup F d 𝔫) φ_S :=
    isGL2TestFn_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) {v}
      (f := singlePlaceFn v fun g ↦ if g ∈ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v then 1 else 0)
      (fun u hu ↦ by rw [Finset.mem_singleton.mp hu, singlePlaceFn_self, hloc]; exact hS_loc)
  have hdecomp : inertBaseTestFn F d k 𝔫 v =
      gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T -
        ((2 : ℂ) * (v.q : ℂ) ^ (k - 1)) • φ_S := by
    have hsmul : gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T =
        ((v.q : ℂ) ^ (k - 2)) •
          pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v}
            (fun u ↦ localConv u (localQuadRamSubgroup F d 𝔫 u) (localHeckeK1 𝔫 u) (localHeckeK1 𝔫 u)) := by
      have hc : (heckeNormFactor (k : ℤ) (primeIdeal0 v)) * (heckeNormFactor (k : ℤ) (primeIdeal0 v)) =
          (v.q : ℂ) ^ (k - 2) := by rw [← sq]; exact heckeNormFactor_sq_eq_pow hk2 v
      ext g
      calc gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T g
          = ((heckeNormFactor (k : ℤ) (primeIdeal0 v)) * (heckeNormFactor (k : ℤ) (primeIdeal0 v))) *
              gl2Conv (quadRamBaseSubgroup F d 𝔫)
                (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u))
                (pureTensorGL2 (localQuadRamSubgroup F d 𝔫) {v} (fun u ↦ localHeckeK1 𝔫 u)) g := by
              simp only [φ_T, gl2Conv, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
              exact tsum_congr fun q ↦ by ring
        _ = _ := by
              rw [hc, gl2Conv_pureTensorGL2 (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n)
                {v} (fun u hu ↦ by
                  rw [Finset.mem_singleton.mp hu, localQuadRamSubgroup,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram]
                  exact isLocalTestFn_localHeckeK1 𝔫 v)
                (fun u hu ↦ by
                  rw [Finset.mem_singleton.mp hu, localQuadRamSubgroup,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hv_nram]
                  exact isLocalTestFn_localHeckeK1 𝔫 v)]; rfl
    have hpow : (v.q : ℂ) ^ (k - 2) * (2 * (v.q : ℂ)) = 2 * (v.q : ℂ) ^ (k - 1) := by
      rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
    ext g
    rw [hsmul]
    simp only [inertBaseTestFn, φ_S, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pureTensorGL2,
      Finset.prod_singleton, singlePlaceFn_self, hloc, localHeckeK1_eq_localSphericalHeckeT 𝔫 hv_ndvd,
      localInertBaseFn, K_v]
    by_cases hg : ∀ u ∉ ({v} : Finset (New.FinPlace F)),
        Matrix.GeneralLinearGroup.map (adeleEvalRingHom u) g ∈ localQuadRamSubgroup F d 𝔫 u
    · simp_rw [ite_eq_left_iff.mpr fun h ↦ absurd hg h]; rw [mul_sub, ← mul_assoc, hpow]
    · simp_rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg]; ring
  have hS_act : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ_S f = charOnIdeal χ v.asIdeal • f := by
    let ϖ_val : New.𝔸f F := 1 + New.singleAdele v ((New.uniformizer v : New.LocField v) - 1)
    let ϖ_inv : New.𝔸f F := 1 + New.singleAdele v (((New.uniformizer v)⁻¹ : (New.LocField v)ˣ).val - 1)
    have hϖ_mul : ϖ_val * ϖ_inv = 1 := FiniteAdeleRing.ext F fun u ↦ by
      by_cases hu : u = v
      · subst hu; simp [ϖ_val, ϖ_inv]
      · simp [ϖ_val, ϖ_inv, hu]
    let ϖ : (New.𝔸f F)ˣ := ⟨ϖ_val, ϖ_inv, hϖ_mul, mul_comm ϖ_val ϖ_inv ▸ hϖ_mul⟩
    have hsingle_eq : singlePlaceGL v s_v = scalarGL ϖ :=
      Units.ext <| Matrix.ext fun i j ↦ FiniteAdeleRing.ext F fun u ↦ by
        by_cases hu : u = v
        · subst hu; rw [singlePlaceGL_apply_self]
          fin_cases i <;> fin_cases j <;> simp [s_v, scalarGL, ϖ, ϖ_val]
        · rw [singlePlaceGL_apply_ne v s_v i j hu]
          fin_cases i <;> fin_cases j <;> simp [scalarGL, ϖ, ϖ_val, hu]
    have hφS_eq : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ_S f = rightTranslate (scalarGL ϖ) f := by
      ext z g
      rw [gl2ConvOp_pureTensorGL2_single (mem_quadRamBaseSubgroup_iff_forall_evalAt F h2 hsplit_n) v
        (by rw [singlePlaceFn_self, hloc]; exact hS_loc) (mem_invariantSubmodule_iff.mp hf_ram),
        singlePlaceFn_self]
      let q₀ : GL (Fin 2) (New.LocField v) ⧸ localQuadRamSubgroup F d 𝔫 v := QuotientGroup.mk s_v
      obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (localQuadRamSubgroup F d 𝔫 v) s_v
      rw [tsum_eq_single q₀ fun q hq ↦ ?_]
      · have hmem : q₀.out ∈ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v :=
          DoubleCoset.mem_doubleCoset.mpr ⟨1, K_v.one_mem, k₀.1, hloc ▸ k₀.2, by simpa using hk₀⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, one_mul,
          show q₀.out = s_v * k₀.1 from hk₀, map_mul, ← mul_assoc,
          mem_invariantSubmodule_iff.mp hf_K1 (singlePlaceGL v k₀.1)
            ((mem_K1_iff_forall_evalAt 𝔫 _).mpr fun u ↦ by
              by_cases hu : u = v
              · subst hu
                rw [map_adeleEvalRingHom_singlePlaceGL_self, localK1_eq_localIntGL_of_not_dvd 𝔫 hv_ndvd]
                change k₀.1 ∈ K_v; rw [← hloc]; exact k₀.2
              · rw [map_adeleEvalRingHom_singlePlaceGL_ne hu]; exact (localK1 𝔫 u).one_mem), hsingle_eq]; rfl
      · have hnot : q.out ∉ DoubleCoset.doubleCoset s_v (K_v : Set _) K_v := fun h ↦ hq (by
          obtain ⟨a, ha, b, hb, heq⟩ := DoubleCoset.mem_doubleCoset.mp h
          rw [← QuotientGroup.out_eq' q, heq]; refine QuotientGroup.eq.mpr ?_
          rw [hloc, show (a * s_v * b)⁻¹ * s_v = (a * b)⁻¹ by
            rw [← hcent a, mul_assoc]; group]
          exact K_v.inv_mem (K_v.mul_mem ha hb))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_mul]
    have hv_mem : v.asIdeal ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      exact ⟨v.ne_bot, by by_contra hne; exact hv_ndvd (Ideal.dvd_iff_le.mpr
        (le_sup_right.trans (v.isMaximal.eq_of_le hne le_sup_left).ge))⟩
    let 𝔟 : idealsPrimeTo (narrowRayModulus 𝔫) :=
      TauCeti.NumberFieldArithmetic.integralIdealsAwayHom F (narrowRayModulus 𝔫).support ⟨v.asIdeal, hv_mem⟩
    have hϖ_frac : toFractionalIdeal ϖ = 𝔟.1 := by
      apply Units.ext
      rw [TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom]
      obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F (primeIdeal0 v))
      have hord (u : HeightOneSpectrum (𝓞 F)) : adicOrd t u = adicOrd ϖ u := by
        rw [← count_coe_toFractionalIdeal t u, ht, FractionalIdeal.coe_mk0]
        by_cases hu : u = v
        · subst hu; rw [show (primeIdeal0 u : Ideal (𝓞 F)) = u.asIdeal from rfl,
            FractionalIdeal.count_self, adicOrd_def,
            show Valued.v ((ϖ : New.𝔸f F) u) = WithZero.exp (-1) by simp [ϖ, ϖ_val],
            WithZero.log_exp, neg_neg]
        · rw [count_eq_zero_of_not_dvd (not_dvd_of_ne hu), adicOrd_def,
            show (ϖ : New.𝔸f F) u = 1 by simp [ϖ, ϖ_val, hu], map_one, WithZero.log_one, neg_zero]
      have h1 : toFractionalIdeal ϖ = toFractionalIdeal t := by
        rw [toFractionalIdeal_apply, toFractionalIdeal_apply]; simp_rw [← hord]
      rw [h1, ht]; rfl
    have hϖ_one : ∀ u : HeightOneSpectrum (𝓞 F), u.asIdeal ∣ 𝔫.1 → (ϖ : New.𝔸f F) u = 1 := fun u hu ↦ by
      have hne : u ≠ v := fun heq ↦ hv_ndvd (heq ▸ hu)
      simp [ϖ, ϖ_val, hne]
    have hdiam := diamond_eq_rightTranslate_scalarGL 𝔟 hϖ_frac hϖ_one
      (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 χ hf).1
    have hfa := (Submodule.mem_iInf _).mp hf.1.2 𝔟
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hfa
    rw [hφS_eq, hdiam, hfa]
    congr 1; simp only [charOnIdeal, hv_mem, ↓reduceDIte, idealClass_apply, 𝔟]
  have hT_act : gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T) f =
      (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) f := by
    rw [gl2ConvOp_gl2Conv_eq hφT_test hφT_test hf_ram,
      gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT F h2 (k : ℤ) 𝔫 hsplit_n hv_nram hf_K1,
      gl2ConvOp_pureTensorGL2_localHeckeK1_eq_heckeT F h2 (k : ℤ) 𝔫 hsplit_n hv_nram
        (heckeT_mem_CuspForms (CuspFormsChar_le_CuspForms _ _ _ hf)).1.1.1.2]
    rfl
  rw [hdecomp]
  ext z g
  have h1 : gl2ConvOp (quadRamBaseSubgroup F d 𝔫)
      (gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T - ((2 : ℂ) * (v.q : ℂ) ^ (k - 1)) • φ_S) f z g =
      gl2ConvOp (quadRamBaseSubgroup F d 𝔫) (gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T) f z g -
      ((2 : ℂ) * (v.q : ℂ) ^ (k - 1)) * gl2ConvOp (quadRamBaseSubgroup F d 𝔫) φ_S f z g := by
    let S := (isGL2TestFn_gl2Conv hφT_test hφT_test).2.2.toFinset ∪
      hφS_test.2.2.toFinset
    simp only [gl2ConvOp]
    rw [tsum_eq_sum (s := S) fun q hq ↦ by
        have h01 : gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T q.out = 0 :=
          Classical.byContradiction fun hne ↦ hq (Finset.mem_union_left _
            ((isGL2TestFn_gl2Conv hφT_test hφT_test).2.2.mem_toFinset.mpr hne))
        have h02 : φ_S q.out = 0 := Classical.byContradiction fun hne ↦
          hq (Finset.mem_union_right _ (hφS_test.2.2.mem_toFinset.mpr hne))
        simp [h01, h02],
      tsum_eq_sum (s := S) fun q hq ↦ by
        have h01 : gl2Conv (quadRamBaseSubgroup F d 𝔫) φ_T φ_T q.out = 0 :=
          Classical.byContradiction fun hne ↦ hq (Finset.mem_union_left _
            ((isGL2TestFn_gl2Conv hφT_test hφT_test).2.2.mem_toFinset.mpr hne))
        simp [h01],
      tsum_eq_sum (s := S) fun q hq ↦ by
        have h02 : φ_S q.out = 0 := Classical.byContradiction fun hne ↦
          hq (Finset.mem_union_right _ (hφS_test.2.2.mem_toFinset.mpr hne))
        simp [h02],
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [h1, hT_act, hS_act]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end InertAction

end Lib.HilbertGalois
