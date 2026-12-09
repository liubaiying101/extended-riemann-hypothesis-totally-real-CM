module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApprox
import Lib.HilbertModularForms.Silliman.CuspHelper
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Strong Approximation in `SL₂(F)` for `(𝓞 F / 𝔓)ˣ` (`MuTorsionApproxSL2`)

Constructs:
1. `exists_sl2_approx_principalLevel_public`: `SL₂(F)` strong approximation at arbitrary
   `principalLevel F (Fin 2) N` via `diagGL ![u_m, 1]` conjugation and `exists_sl2_approx_level1`.
2. `exists_gamma0_muTorsAct`: given `K_even` and `I_disj` disjoint from `(pPartIdeal p 𝔫).1`,
   produces `γ₀ ∈ SL₂(F)` with off-diagonals in `periodIdeal^±1 * K_even`, diagonals congruent to
   `1 mod I_disj`, and `γ₀ 0 0 ≡ crtRep p 𝔫 a mod (pPartIdeal p 𝔫).1`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsionApproxSL2

variable {F : Type} [Field F] [NumberField F]

/-- Strong approximation for `SL₂(F)` at `principalLevel F (Fin 2) N` for any nonzero ideal `N`. -/
lemma exists_sl2_approx_principalLevel_public {N : Ideal (𝓞 F)} (hN : N ≠ ⊥)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hdet : g.det = 1) :
    ∃ γ : GL (Fin 2) F, γ.det = 1 ∧ ∃ u ∈ principalLevel F (Fin 2) N, g = diagEmb γ * u := by
  let m : ℕ := Ideal.absNorm N
  have hm0 : m ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hN
  have hm2 : m * m ≠ 0 := mul_ne_zero hm0 hm0
  let u_m : Fˣ := Units.mk0 (m : F) (Nat.cast_ne_zero.mpr hm0)
  let T : GL (Fin 2) F := TauCeti.diagGL ![u_m, 1]
  let t : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagEmb T
  have hdet' : (t⁻¹ * g * t).det = 1 := by simp [hdet]
  obtain ⟨γ', hγ', u, hu, h_eq⟩ := exists_sl2_approx_level1 (natIdeal F hm2) hdet'
  have hm_mem : (m : 𝓞 F) ∈ N := Ideal.absNorm_mem N
  have hN2_le : (natIdeal F hm2).1 ≤ N := by
    dsimp [natIdeal]
    rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hm_mem
  have hN2_to_N : ∀ x ∈ completedIdeal F (natIdeal F hm2).1, x ∈ completedIdeal F N :=
    fun _ hx ↦ completedIdeal_mono F hN2_le hx
  obtain ⟨hu_int, -, hu10, hu11⟩ := mem_level1_iff.mp hu
  let u'' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := t * u * t⁻¹
  have hu_det1 : u.det = 1 := by
    have h := congrArg Matrix.GeneralLinearGroup.det h_eq
    rw [hdet', map_mul, diagEmb, Matrix.GeneralLinearGroup.map_det, hγ', map_one, one_mul] at h
    exact h.symm
  have hu''_det : u''.det = 1 := by simp [u'', hu_det1]
  let d : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![unitEmbedding (𝓞 F) F u_m, 1]
  have ht_val : t = TauCeti.diagGL d := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [t, T, d, diagEmb, unitEmbedding_apply]
  have hu''_eq (i j : Fin 2) : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
      ((d i : 𝔸ᶠ[𝓞 F, F]) * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j *
        (((d j)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) := by
    change ((t * u * t⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j = _
    rw [ht_val, TauCeti.diagGL_mul_mul_inv_apply]
  have hu''_00 : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 := by
    rw [hu''_eq 0 0, mul_assoc, mul_comm ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0),
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hu''_11 : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by
    rw [hu''_eq 1 1, mul_assoc, mul_comm ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1),
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hu''_01 : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
      algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m : 𝓞 F) * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 := by
    rw [hu''_eq 0 1]
    simp [d, u_m, unitEmbedding_apply, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  have hu''10_eq : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (((unitEmbedding (𝓞 F) F u_m)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    rw [hu''_eq 1 0]; simp [d, mul_comm]
  have hu10_fa : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈
      finiteAdelicIdeal (FractionalIdeal.mk0 F (natIdeal F hm2)) :=
    (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal
      (by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero (natIdeal F hm2).2)
      ⟨_, hu_int 1 0⟩).mpr hu10
  let t₂ : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F (u_m * u_m)
  have ht₂ : toFractionalIdeal t₂ = FractionalIdeal.mk0 F (natIdeal F hm2) := by
    rw [toFractionalIdeal_unitEmbedding]; ext z
    dsimp [u_m, natIdeal, m]
    simp [FractionalIdeal.coeIdeal_span_singleton]
  have hz10_int : (((t₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0) ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff t₂ ht₂).mp hu10_fa
  have hu''10_prod : (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m : 𝓞 F) *
        ((((t₂⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0)) := by
    rw [hu''10_eq, ← mul_assoc]; congr 1
    have ht₂_val : t₂ = unitEmbedding (𝓞 F) F u_m * unitEmbedding (𝓞 F) F u_m := by
      simp [t₂, map_mul]
    rw [show algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (m : 𝓞 F) =
        ((unitEmbedding (𝓞 F) F u_m : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) from by
      simp [u_m, unitEmbedding_apply, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]]
    rw [← Units.val_mul, ht₂_val, mul_inv_rev]; simp
  have hu''_int : ∀ i j, (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · simpa [hu''_00] using hu_int 0 0
    · rw [hu''_01]; exact mul_mem ((integralAdeles (𝓞 F) F).algebraMap_mem _) (hu_int 0 1)
    · rw [hu''10_prod]; exact mul_mem ((integralAdeles (𝓞 F) F).algebraMap_mem _) hz10_int
    · simpa [hu''_11] using hu_int 1 1
  refine ⟨T * γ' * T⁻¹, by simp [hγ'], u'', mem_principalLevel_iff.mpr ⟨hu''_int, ?_, ?_⟩, ?_⟩
  · intro i j
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, hu''_det]
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hu''_int]
  · intro i j; fin_cases i <;> fin_cases j <;> dsimp
    · change (⟨_, hu''_int 0 0⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F N
      have hu_det : (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 *
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 -
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = 1 := by
        rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]; simp [hu_det1]
      have heq : (⟨_, hu''_int 0 0⟩ - 1 : integralAdeles (𝓞 F) F) =
          -⟨_, hu_int 0 0⟩ * (⟨_, hu_int 1 1⟩ - 1) + ⟨_, hu_int 0 1⟩ * ⟨_, hu_int 1 0⟩ := by
        refine Subtype.ext ?_
        change (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 =
          -(u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 *
            ((u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) +
          (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 *
            (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0
        rw [hu''_00]; linear_combination hu_det
      rw [heq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hN2_to_N _ hu11))
        (Ideal.mul_mem_left _ _ (hN2_to_N _ hu10))
    · change (⟨_, hu''_int 0 1⟩ - 0 : integralAdeles (𝓞 F) F) ∈ completedIdeal F N
      have heq : (⟨_, hu''_int 0 1⟩ - 0 : integralAdeles (𝓞 F) F) =
          algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (m : 𝓞 F) * ⟨_, hu_int 0 1⟩ := by
        refine Subtype.ext ?_; change (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 - 0 = _
        simp [hu''_01]
      rw [heq]
      exact Ideal.mul_mem_right _ _ ((algebraMap_mem_completedIdeal_iff hN).mpr hm_mem)
    · change (⟨_, hu''_int 1 0⟩ - 0 : integralAdeles (𝓞 F) F) ∈ completedIdeal F N
      have heq : (⟨_, hu''_int 1 0⟩ - 0 : integralAdeles (𝓞 F) F) =
          algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (m : 𝓞 F) * ⟨_, hz10_int⟩ := by
        refine Subtype.ext ?_; change (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 - 0 = _
        simp [hu''10_prod]
      rw [heq]
      exact Ideal.mul_mem_right _ _ ((algebraMap_mem_completedIdeal_iff hN).mpr hm_mem)
    · change (⟨_, hu''_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F N
      have heq : (⟨_, hu''_int 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨_, hu_int 1 1⟩ - 1 := by
        refine Subtype.ext ?_; change (u'' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 = _
        simp [hu''_11]
      rw [heq]
      exact hN2_to_N _ hu11
  · calc g = t * (t⁻¹ * g * t) * t⁻¹ := by group
      _ = t * (diagEmb γ' * u) * t⁻¹ := by rw [h_eq]
      _ = diagEmb (T * γ' * T⁻¹) * u'' := by
        simp only [u'', t, map_mul, map_inv]; group

/-- Disjointness of `(natIdeal F hM_odd * primeToPPartIdeal p 𝔫)` from the support of
`(pPartIdeal p 𝔫)` when `Nat.Coprime M_odd p`. -/
lemma disjoint_natIdeal_mul_primeToPPart (p M_odd : ℕ) [Fact p.Prime] (hM_odd : M_odd ≠ 0)
    (hcop : Nat.Coprime M_odd p) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support,
      ¬ v.asIdeal ∣ (natIdeal F hM_odd * primeToPPartIdeal p 𝔫).1 := by
  intro v hv hdvd
  rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le] at hdvd
  rcases hdvd with hleM | hle_notp
  · exact nat_not_mem_prime_of_coprime p M_odd hcop
      (mem_primeIdeal_of_mem_support_pPart p 𝔫 hv) (Ideal.dvd_iff_le.mpr hleM)
  · have hmem : v ∈ (narrowRayModulus (primeToPPartIdeal p 𝔫)).support :=
      (Modulus.mem_support_iff (narrowRayModulus (primeToPPartIdeal p 𝔫)) v).mpr
        (Ideal.dvd_iff_le.mpr hle_notp)
    have h1 := (Modulus.mem_support_iff_exponent_ne_zero _ v).mp hmem
    have h2 := (Modulus.mem_support_iff_exponent_ne_zero _ v).mp hv
    rw [primeToPPartIdeal, narrowRayModulus_exponent_prod_pow] at h1
    rw [pPartIdeal, narrowRayModulus_exponent_prod_pow] at h2
    split_ifs at h1 h2 with c1 c2
    · exact (Finset.mem_filter.mp c1).2 (Finset.mem_filter.mp c2).2
    all_goals first | exact h1 rfl | exact h2 rfl

/-- Strong-approximation lift `γ₀ ∈ SL₂(F)` realizing the `(𝓞 F / 𝔓)ˣ`-action at `c` modulo
`K_even` and `I_disj` (works for all primes `p`, including `p = 2` with inert `2`). -/
theorem exists_gamma0_muTorsAct (P : PolarizationData F) (c : NarrowClassGroup F)
    (p : ℕ) [Fact p.Prime] (𝔫 K_even I_disj : (Ideal (𝓞 F))⁰)
    (hdisj : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support, ¬ v.asIdeal ∣ I_disj.1)
    (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    ∃ (γ₀ : GL (Fin 2) F) (α ε : 𝓞 F),
      γ₀.det = 1 ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) * (K_even.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (K_even.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      α - 1 ∈ I_disj.1 ∧ ε - 1 ∈ I_disj.1 ∧
      α - crtRep p 𝔫 a ∈ (pPartIdeal p 𝔫).1 := by
  let N₀ : (Ideal (𝓞 F))⁰ := K_even * pPartIdeal p 𝔫 * I_disj
  have hN₀ : N₀.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N₀.2
  obtain ⟨M₀, hM₀, hconj⟩ := exists_map_conj_principalLevel_le F (componentRep P c) hN₀
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := pPartUnitIdele p 𝔫 a
  let g₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL u u⁻¹
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := componentRep P c * g₁ * (componentRep P c)⁻¹
  have hdet : g.det = 1 := by
    have hg₁ : g₁.det = 1 := Units.ext <| by simp [g₁, diagGL, TauCeti.det_diagGL]
    simp [g, hg₁]
  obtain ⟨γ₀, hγ₀, k, hk, h_eq⟩ := exists_sl2_approx_principalLevel_public hM₀ hdet
  let k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * k⁻¹ * componentRep P c
  have hk' : k' ∈ principalLevel F (Fin 2) N₀.1 := by
    apply hconj
    refine ⟨k⁻¹, inv_mem hk, ?_⟩
    simp [k']
  let h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c)⁻¹ * diagEmb γ₀ * componentRep P c
  have hh_eq : h = g₁ * k' := by
    have h1 : diagEmb γ₀ = g * k⁻¹ := eq_mul_inv_of_mul_eq h_eq.symm
    calc h = (componentRep P c)⁻¹ * diagEmb γ₀ * componentRep P c := rfl
      _ = (componentRep P c)⁻¹ * ((componentRep P c * g₁ * (componentRep P c)⁻¹) * k⁻¹) *
            componentRep P c := by rw [h1]
      _ = g₁ * k' := by simp only [k']; group
  let d_c : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![(P.ϖ c)⁻¹, 1]
  have hcomp_inv : (componentRep P c)⁻¹ = TauCeti.diagGL d_c := by
    rw [componentRep, diagGL, ← map_inv]; congr 1; ext i; fin_cases i <;> simp [d_c]
  have hh_entry (i j : Fin 2) : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
      ((d_c i : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) i j) *
        (((d_c j)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) := by
    have hcomp_eq : componentRep P c = (TauCeti.diagGL d_c)⁻¹ := inv_eq_iff_eq_inv.mp hcomp_inv
    change (((componentRep P c)⁻¹ * diagEmb γ₀ * componentRep P c : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j = _
    rw [hcomp_inv, hcomp_eq, TauCeti.diagGL_mul_mul_inv_apply]; simp [diagEmb]
  have hh_00 : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
    rw [hh_entry 0 0]; simp [d_c, mul_comm]
  have hh_11 : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 1 1) := by
    rw [hh_entry 1 1]; simp [d_c]
  have hh_01 : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 =
      (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 0 1) := by
    rw [hh_entry 0 1]; simp [d_c]
  have hh_10 : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0) := by
    rw [hh_entry 1 0]; simp [d_c, mul_comm]
  obtain ⟨hk'_int, -, hk'_cong⟩ := mem_principalLevel_iff.mp hk'
  have hu_int : (u : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).1
  have huinv_int : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartUnitIdele_mem_integralUnits p 𝔫 a)).2
  have hg₁_mul : ∀ i j, (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
      (![(u : 𝔸ᶠ[𝓞 F, F]), ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])] i) *
        (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j := by
    intro i j
    rw [hh_eq, Units.val_mul]; dsimp only [g₁]
    rw [diagGL, TauCeti.diagGL_coe, Matrix.diagonal_mul]
    fin_cases i <;> rfl
  have h00_int : algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0) ∈
      integralAdeles (𝓞 F) F := by
    rw [← hh_00, hg₁_mul 0 0]; exact mul_mem hu_int (hk'_int 0 0)
  have h11_int : algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      integralAdeles (𝓞 F) F := by
    rw [← hh_11, hg₁_mul 1 1]; exact mul_mem huinv_int (hk'_int 1 1)
  obtain ⟨α, hα⟩ := (algebraMap_mem_integralAdeles_iff _).mp h00_int
  obtain ⟨ε, hε⟩ := (algebraMap_mem_integralAdeles_iff _).mp h11_int
  have hN_le_K : N₀.1 ≤ K_even.1 := by
    dsimp [N₀]; exact Ideal.mul_le_left.trans Ideal.mul_le_left
  have hN_le_P : N₀.1 ≤ (pPartIdeal p 𝔫).1 := by
    dsimp [N₀]; exact Ideal.mul_le_left.trans Ideal.mul_le_right
  have hN_le_I : N₀.1 ≤ I_disj.1 := by dsimp [N₀]; exact Ideal.mul_le_right
  have hK0 : K_even.1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero K_even.2
  have hP0 : (pPartIdeal p 𝔫).1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2
  have hI0 : I_disj.1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I_disj.2
  have hoff_mem : ∀ {x : F} {w : 𝔸ᶠ[𝓞 F, F]ˣ} {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ},
      toFractionalIdeal w = J →
      ∀ (hx_int : (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] x) ∈
        integralAdeles (𝓞 F) F),
      (⟨_, hx_int⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F K_even.1 →
      x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) * (K_even.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    intro x w J hw hx_int hx_c
    have hfa := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hK0 ⟨_, hx_int⟩).mpr hx_c
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F K_even)
    rw [mem_finiteAdelicIdeal_iff t ht, ← mul_assoc,
      show (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
        (((w * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) from by simp [mul_inv_rev],
      ← mem_finiteAdelicIdeal_iff (w * t) (by rw [map_mul, hw, ht]),
      algebraMap_mem_finiteAdelicIdeal_iff] at hfa
    simpa using hfa
  have hh01_int : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ integralAdeles (𝓞 F) F := by
    rw [hg₁_mul 0 1]; exact mul_mem hu_int (hk'_int 0 1)
  have hh10_int : (h : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ integralAdeles (𝓞 F) F := by
    rw [hg₁_mul 1 0]; exact mul_mem huinv_int (hk'_int 1 0)
  have h01_c : (⟨_, (hh_01 ▸ hh01_int)⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F K_even.1 := by
    have heq : (⟨_, (hh_01 ▸ hh01_int)⟩ : integralAdeles (𝓞 F) F) =
        ⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ * (⟨_, hk'_int 0 1⟩ - 0) := by
      refine Subtype.ext ?_
      change (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 0 1) =
        (u : 𝔸ᶠ[𝓞 F, F]) * ((k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 - 0)
      rw [← hh_01, hg₁_mul 0 1, sub_zero]; rfl
    rw [heq]
    exact Ideal.mul_mem_left _ _ (completedIdeal_mono F hN_le_K (hk'_cong 0 1))
  have h10_c : (⟨_, (hh_10 ▸ hh10_int)⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F K_even.1 := by
    have heq : (⟨_, (hh_10 ▸ hh10_int)⟩ : integralAdeles (𝓞 F) F) =
        ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ * (⟨_, hk'_int 1 0⟩ - 0) := by
      refine Subtype.ext ?_
      change (P.ϖ c : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0) =
        ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          ((k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 - 0)
      rw [← hh_10, hg₁_mul 1 0, sub_zero]; rfl
    rw [heq]
    exact Ideal.mul_mem_left _ _ (completedIdeal_mono F hN_le_K (hk'_cong 1 0))
  have hα_I : α - 1 ∈ I_disj.1 := by
    rw [← algebraMap_mem_completedIdeal_iff (K := F) hI0]
    have heq : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (α - 1) =
        ⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ * (⟨_, hk'_int 0 0⟩ - 1) +
          (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1) := by
      refine Subtype.ext ?_
      change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (α - 1) =
        (u : 𝔸ᶠ[𝓞 F, F]) * ((k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1) +
          ((u : 𝔸ᶠ[𝓞 F, F]) - 1)
      rw [map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], hα, ← hh_00,
        hg₁_mul 0 0]
      change (u : 𝔸ᶠ[𝓞 F, F]) * (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1 = _
      ring
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (completedIdeal_mono F hN_le_I (by simpa using hk'_cong 0 0)))
      (pPartUnitIdele_sub_one_mem_completed_of_disjoint p 𝔫 a hdisj)
  have hε_I : ε - 1 ∈ I_disj.1 := by
    rw [← algebraMap_mem_completedIdeal_iff (K := F) hI0]
    have huinv_1 : (⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ - 1 :
        integralAdeles (𝓞 F) F) ∈ completedIdeal F I_disj.1 := by
      have hmul : (⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ - 1 :
          integralAdeles (𝓞 F) F) =
          -⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ *
            (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ - 1) := by
        refine Subtype.ext ?_
        change ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) - 1 =
          -((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((u : 𝔸ᶠ[𝓞 F, F]) - 1)
        rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (pPartUnitIdele_sub_one_mem_completed_of_disjoint p 𝔫 a hdisj)
    have heq : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (ε - 1) =
        ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ * (⟨_, hk'_int 1 1⟩ - 1) +
          (⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩ - 1) := by
      refine Subtype.ext ?_
      change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (ε - 1) =
        ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          ((k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1) +
        (((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) - 1)
      rw [map_sub, map_one, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], hε, ← hh_11,
        hg₁_mul 1 1]
      change ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 - 1 = _
      ring
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (completedIdeal_mono F hN_le_I (by simpa using hk'_cong 1 1)))
      huinv_1
  have hα_P : α - crtRep p 𝔫 a ∈ (pPartIdeal p 𝔫).1 := by
    rw [← algebraMap_mem_completedIdeal_iff (K := F) hP0]
    have heq : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (α - crtRep p 𝔫 a) =
        ⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ * (⟨_, hk'_int 0 0⟩ - 1) +
          (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩ -
            algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (crtRep p 𝔫 a)) := by
      refine Subtype.ext ?_
      change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (α - crtRep p 𝔫 a) =
        (u : 𝔸ᶠ[𝓞 F, F]) * ((k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 - 1) +
          ((u : 𝔸ᶠ[𝓞 F, F]) - algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (crtRep p 𝔫 a))
      rw [map_sub, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F], hα, ← hh_00, hg₁_mul 0 0]
      change (u : 𝔸ᶠ[𝓞 F, F]) * (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0 -
          algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (crtRep p 𝔫 a) = _
      ring
    rw [heq]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (completedIdeal_mono F hN_le_P (by simpa using hk'_cong 0 0)))
      (pPartUnitIdele_sub_crtRep_mem_completed p 𝔫 a)
  refine ⟨γ₀, α, ε, hγ₀, hα.symm, hε.symm, ?_, ?_, hα_I, hε_I, hα_P⟩
  · exact hoff_mem (P.toFractionalIdeal_ϖ c) (hh_01 ▸ hh01_int) h01_c
  · have h10_int' : ((((P.ϖ c)⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0) ∈ integralAdeles (𝓞 F) F := by
      rw [inv_inv, ← hh_10]; exact hh10_int
    have h10_c' : (⟨_, h10_int'⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F K_even.1 := by
      convert h10_c using 2
    have h10_mem := hoff_mem (w := (P.ϖ c)⁻¹) (J := (periodIdeal P c)⁻¹)
      (by rw [map_inv, P.toFractionalIdeal_ϖ c]; rfl) h10_int' h10_c'
    rwa [Units.val_inv_eq_inv_val] at h10_mem

end MuTorsionApproxSL2

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
