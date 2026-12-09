module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Silliman.ConstTerm.ConstTermTraceDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspStabilizerInvariants
public import Lib.HilbertModularForms.Silliman.DegreeOne.AnalyticBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSplit
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Silliman.DegreeOne.BaseChangeTwistSurj
import Lib.HilbertModularForms.Silliman.DegreeOne.LevelChoice

/-!
# Unconditional Odd-Weight Constant-Term Lifting for `F = ℚ` (`g = 1`, `#18`)

Assembles `exists_odd_surj_yMid_baseChange`, `hasCompletedStalkSplit_yMid_baseChange`,
`analytic_lift_of_isotypic_sec`, and `ConstTerm.exists_constTermLift_descent_of_extRing` to prove
`routeCppConstTermLift_rat` under `PrimeToPSquarefreeProp ℚ p 𝔫`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

attribute [local instance] trivMulActionFinTwo rLocAlgExt

/-- Unconditional odd-weight constant-term lifting over `F = ℚ` (all primes `p`, including `p = 2`)
for levels `𝔫` satisfying `PrimeToPSquarefreeProp ℚ p 𝔫`. -/
theorem routeCppConstTermLift_rat
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (hsqf : ConstTerm.PrimeToPSquarefreeProp ℚ p 𝔫)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ₀ : NarrowRayClassGroup (pPartIdeal p 𝔫) →* Rˣ) :
    ∃ K₀ : ℕ, ∀ (k : ℕ), K₀ ≤ k → k % 2 = 1 →
      IsAdmissibleWeight p k 𝔫 R →
      ∀ (v : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] → R),
        v ∈ C_pkChar p k 𝔫 R (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))) →
        ∃ G_k ∈ formsOverChar ratDefaultPolData k 𝔫 R
            (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))),
          ∀ (φ : R →+* ℂ) (f : AdelicFn ℚ),
            f ∈ ModularFormsChar k 𝔫
              ((Units.map φ.toMonoidHom).comp
                (ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)))) →
            qExp ratDefaultPolData k f = QExpansion.map φ G_k →
            constTermMap ratDefaultPolData p k 𝔫 f = φ ∘ v := by
  by_cases hnt : Nontrivial R
  · by_cases hpos : ∀ u : (𝓞 ℚ)ˣ, (u : 𝓞 ℚ) - 1 ∈ (pPartIdeal p 𝔫).1 →
        0 < Algebra.norm ℚ ((u : 𝓞 ℚ) : ℚ)
    · set N := Ideal.absNorm 𝔫.1
      have hN_ne : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (nonZeroDivisors.ne_zero 𝔫.2)
      let pe := levelPe p N
      let m := levelM p N
      have hN : Ideal.absNorm 𝔫.1 = pe * m := (levelPe_mul_levelM p N).symm
      have hpe_pow : ∃ e : ℕ, pe = p ^ e := ⟨N.factorization p, rfl⟩
      have : NeZero pe := neZero_levelPe p N
      have : NeZero m := neZero_levelM p hN_ne
      have hm : 0 < m := NeZero.pos m
      have hcop : Nat.Coprime m p := coprime_levelM hN_ne
      have hcop_pe : Nat.Coprime m pe := coprime_levelM_levelPe hN_ne
      have hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe) := hpe_of_hpos hN_ne ((rat_hpos_iff p 𝔫).mp hpos)
      obtain ⟨E⟩ := exists_unramifiedCyclotomicExt ℤ_[p] hm hcop
      let B := mkRLocCyclotomicBridge hm hcop E
      let C := mkCuspLocalLiftBridge B (dvd_mul_left m pe)
      let E₀ := ConstTerm.UnramifiedPadicExt.ofCyclotomic E
      let R' := ConstTerm.extRing E₀ R
      let ψ : NarrowRayClassGroup 𝔫 →* Rˣ :=
        ψ₀.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫))
      let ψ₀' : NarrowRayClassGroup (pPartIdeal p 𝔫) →* R'ˣ :=
        (Units.map (algebraMap R R').toMonoidHom).comp ψ₀
      let ψ' : NarrowRayClassGroup 𝔫 →* R'ˣ :=
        (Units.map (algebraMap R R').toMonoidHom).comp ψ
      have hψ'_eq : ψ₀'.comp (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)) = ψ' := rfl
      let ψZ : (ZMod (pe * m))ˣ →* R'ˣ := ψ'.comp (ratNarrowRayEquivZModOfEq 𝔫 hN).symm.toMonoidHom
      refine ConstTerm.exists_constTermLift_descent_of_extRing E₀ ratDefaultPolData 𝔫 R ψ ?_
      obtain ⟨K₀, hK₀⟩ := exists_odd_surj_yMid_baseChange C hcop_pe hpe R ψZ
        (fun r y ↦ hasCompletedStalkSplit_yMid_baseChange C hcop_pe hpe ⟨r.1 + 6, by ring⟩
          (by omega) (W_r B (Or.inl hpe) r) R y)
      refine ⟨max K₀ 1 + 12, fun w hw hw_odd _ v' hv' ↦ ?_⟩
      let k : ℕ := w - 12
      have hk_ge : k ≥ K₀ := by omega
      have hk_odd : k % 2 = 1 := by omega
      have hk_add : k + 12 = w := by omega
      have hw_oddZ : Odd (w : ℤ) := ⟨w / 2, by omega⟩
      let b' := (bLocTensorEquiv C hcop_pe k R').symm (fun z ↦ v' (sl2zToAdelicGL z.rep))
      have hb' : ∀ a : (ZMod (pe * m))ˣ,
          (resModLinearMap (baseTopHom B.RLoc (yMid B (dvd_mul_left m pe)))
            (ρB_loc C hcop_pe hpe k a)).baseChange R' b' = (ψZ a : R') • b' :=
        fun a ↦ bLocTensorEquiv_symm_isotypic C hcop_pe hpe hN hw_oddZ k R' ψ' hv' a
      obtain ⟨a', ha'_iso, ha'_res⟩ := hK₀ k hk_ge hk_odd b' hb'
      have hv'_sp : v' ∈ C_pkSpace p ((k + 12 : ℕ) : ℤ) 𝔫 R' := hk_add.symm ▸ hv'.1
      obtain ⟨hmem, hconst⟩ := analytic_lift_of_isotypic_sec C hpe_pow hcop_pe hpe hN hsqf
        hk_odd R' ψ₀' hv'_sp a' ha'_iso ha'_res
      rw [hk_add, hψ'_eq] at hmem hconst
      exact ⟨qExpExt C hcop_pe hpe k R' a', hmem, hconst⟩
    · exact ⟨0, fun k _ hkodd hadm ↦
        absurd (ConstTerm.norm_pos_of_isAdmissibleWeight_odd hkodd 𝔫 hadm) hpos⟩
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    refine ⟨0, fun k _ _ _ v _ ↦ ⟨0, (formsOverChar ratDefaultPolData k 𝔫 R _).zero_mem,
      fun φ _ _ _ ↦ ?_⟩⟩
    have h01 : (0 : ℂ) = 1 := by
      rw [← map_zero φ, ← map_one φ, Subsingleton.elim (0 : R) 1]
    exact absurd h01 zero_ne_one

end Lib.HilbertModularForms.Silliman.DegreeOne
