module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Orbit Congruence Subgroups `yOrbGamma`, `yOrbThetaGamma`, and Adelic Helpers (`YOrbGamma`)

Defines `unitCongSubgroup`, `yOrbGamma`, `yOrbThetaGamma`, proves `IsPUnramCuspMat` propagation
under `orbitElem` (`forall_isPUnramCuspMat_orbitElem_mul_of_isPUnramCuspMat`), and establishes
the uniform modulus `yOrbThetaUnifMod` and determinant congruence extraction from
`principalLevel`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section YOrbGamma

variable {F : Type} [Field F] [NumberField F]

/-- Congruence unit subgroup `{u ∈ totPosUnits | u ≡ 1 (mod M)}` of `(𝓞 F)ˣ`. -/
def unitCongSubgroup [NumberField.IsTotallyReal F] (M : (Ideal (𝓞 F))⁰) : Subgroup (𝓞 F)ˣ where
  carrier := {u | u ∈ NumberField.totallyPositiveIntegerUnits (K := F) ∧ (u : 𝓞 F) - 1 ∈ M.1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    have hs : ((a * b : (𝓞 F)ˣ) : 𝓞 F) - 1 = (a : 𝓞 F) * ((b : 𝓞 F) - 1) + ((a : 𝓞 F) - 1) := by
      push_cast; ring
    rw [hs]; exact M.1.add_mem (M.1.mul_mem_left _ hb.2) ha.2⟩
  inv_mem' {a} ha := ⟨inv_mem ha.1, by
    have hs : ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((a : 𝓞 F) - 1) := by
      rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
    rw [hs]; exact M.1.mul_mem_left _ ha.2⟩

lemma gl2Plus_conj_iff [NumberField.IsTotallyReal F] {g γ : GL (Fin 2) F} :
    g * γ * g⁻¹ ∈ GL2Plus F ↔ γ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, mem_GL2Plus_iff, NumberField.isTotallyPositive_iff,
    NumberField.isTotallyPositive_iff]
  refine forall₂_congr fun w hw ↦ ?_
  have hg0 : (InfinitePlace.embedding_of_isReal hw) (g.det : F) ≠ 0 :=
    (map_ne_zero _).mpr g.det.ne_zero
  have heq : InfinitePlace.embedding_of_isReal hw ((g * γ * g⁻¹).det : F) =
      InfinitePlace.embedding_of_isReal hw (γ.det : F) := by
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
      map_mul, map_mul, map_inv₀]
    field_simp [hg0]
  rw [heq]

variable [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Orbit congruence subgroup `Γ_yOrb ⊆ GL₂⁺(F)` fixing `X.ηU`, torsion, and `C0_aug.point`. -/
def yOrbGamma (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  ⨅ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
    Subgroup.comap (MulAut.conj (orbitElem M 𝔫 c₀ k.1 k.2)).toMonoidHom
      (orbitPrincipalSubgroup M 𝔫 (orbitClass 𝔫 c₀ k.2))

/-- Strengthened orbit congruence subgroup fixing each theta coordinate `rmAugNullCoords` as well. -/
def yOrbThetaGamma (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Subgroup (GL (Fin 2) F) :=
  yOrbGamma M 𝔫 c₀ ⊓
    ⨅ k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
      Subgroup.comap (MulAut.conj (orbitElem M 𝔫 c₀ k.1 k.2)).toMonoidHom
        (rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2)) 1
          (M.r (orbitClass 𝔫 c₀ k.2)))

lemma yOrbThetaGamma_le_yOrbGamma (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : yOrbThetaGamma M 𝔫 c₀ ≤ yOrbGamma M 𝔫 c₀ := inf_le_left

lemma yOrbGamma_le_GL2Plus (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : yOrbGamma M 𝔫 c₀ ≤ GL2Plus F := fun γ hγ ↦ by
  let k₀ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := ⟨1, Quotient.mk'' 1⟩
  have hk := Subgroup.mem_iInf.mp hγ k₀
  change orbitElem M 𝔫 c₀ k₀.1 k₀.2 * γ * (orbitElem M 𝔫 c₀ k₀.1 k₀.2)⁻¹ ∈
    orbitPrincipalSubgroup M 𝔫 (orbitClass 𝔫 c₀ k₀.2) at hk
  exact gl2Plus_conj_iff.mp (orbitPrincipalSubgroup_le_Gamma M 𝔫 _ hk).1

lemma yOrbThetaGamma_le_GL2Plus (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : yOrbThetaGamma M 𝔫 c₀ ≤ GL2Plus F :=
  (yOrbThetaGamma_le_yOrbGamma M 𝔫 c₀).trans (yOrbGamma_le_GL2Plus M 𝔫 c₀)

lemma conj_orbitElem_mem_orbitPrincipal_of_mem (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {γ : GL (Fin 2) F}
    (hγ : γ ∈ yOrbThetaGamma M 𝔫 c₀) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitElem M 𝔫 c₀ k.1 k.2 * γ * (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹ ∈
      orbitPrincipalSubgroup M 𝔫 (orbitClass 𝔫 c₀ k.2) :=
  Subgroup.mem_iInf.mp hγ.1 k

lemma conj_orbitElem_mem_rmThetaCong_of_mem (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) {γ : GL (Fin 2) F}
    (hγ : γ ∈ yOrbThetaGamma M 𝔫 c₀) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitElem M 𝔫 c₀ k.1 k.2 * γ * (orbitElem M 𝔫 c₀ k.1 k.2)⁻¹ ∈
      rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2)) 1
        (M.r (orbitClass 𝔫 c₀ k.2)) :=
  Subgroup.mem_iInf.mp hγ.2 k

/-- Left multiplication by `orbitElem M 𝔫 c₀ k.1 k.2` preserves `IsPUnramCuspMat`. -/
theorem forall_isPUnramCuspMat_orbitElem_mul_of_isPUnramCuspMat
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g : GL (Fin 2) F} (hg : IsPUnramCuspMat P p 𝔫 c₀ g) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsPUnramCuspMat P p 𝔫 (orbitClass 𝔫 c₀ k.2) (orbitElem M 𝔫 c₀ k.1 k.2 * g) := by
  obtain ⟨hg_pos, Mg, x₁, x₂, hfac, hMg_int, hMg_det, hMg_10int, hMg_10c⟩ := hg
  obtain ⟨uk, sk, huk, hk_dec⟩ := orbitElem_adelic_decomp M 𝔫 c₀ k.1 k.2
  obtain ⟨hu_int, hu_inv, hu_10c, -⟩ := mem_level1_iff.mp huk
  have hu_det : uk.det ∈ integralUnits (𝓞 F) F := by
    rw [mem_integralUnits_iff_val_mem_and_inv_mem]; refine ⟨?_, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hu_int 0 0) (hu_int 1 1)) (mul_mem (hu_int 0 1) (hu_int 1 0))
    · rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      exact sub_mem (mul_mem (hu_inv 0 0) (hu_inv 1 1)) (mul_mem (hu_inv 0 1) (hu_inv 1 0))
  have hsc (z : 𝔸ᶠ[𝓞 F, F]ˣ) : scalarGL z = diagGL z z := Units.ext <| Matrix.ext fun r s ↦ by
    fin_cases r <;> fin_cases s <;> simp [scalarGL, diagGL]
  have hsc_comm (A : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (s : 𝔸ᶠ[𝓞 F, F]ˣ) : scalarGL s * A = A * scalarGL s := by
    apply Units.ext; apply Matrix.ext; intro r t
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, scalarGL]
    fin_cases r <;> fin_cases t <;> simp <;> ring
  have hfac_k : diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * g) =
      componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * Mg) * diagGL (sk⁻¹ * x₁) (sk⁻¹ * x₂) := by
    have hdm : scalarGL sk⁻¹ * diagGL x₁ x₂ = diagGL (sk⁻¹ * x₁) (sk⁻¹ * x₂) := by
      rw [hsc]; simp only [diagGL, ← map_mul]; congr 1; ext i; fin_cases i <;> simp
    calc diagEmb (orbitElem M 𝔫 c₀ k.1 k.2 * g)
        = (diagEmb (orbitElem M 𝔫 c₀ k.1 k.2) * componentRep P c₀) * Mg * diagGL x₁ x₂ := by
          rw [map_mul, hfac]; group
      _ = (componentRep P (orbitClass 𝔫 c₀ k.2) * uk * scalarGL sk⁻¹) * Mg * diagGL x₁ x₂ := by
          rw [hk_dec, ← map_inv scalarGL]
      _ = componentRep P (orbitClass 𝔫 c₀ k.2) * uk * (scalarGL sk⁻¹ * Mg) * diagGL x₁ x₂ := by
          group
      _ = componentRep P (orbitClass 𝔫 c₀ k.2) * (uk * Mg) * (scalarGL sk⁻¹ * diagGL x₁ x₂) := by
          rw [hsc_comm Mg]; group
      _ = _ := by rw [hdm]
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := by
    rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]; exact Ideal.mul_le_right
  have h10_int : ((uk * Mg : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈
      integralAdeles (𝓞 F) F := by
    change ((uk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (Mg : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int 1 0) (hMg_int 0 0)) (mul_mem (hu_int 1 1) hMg_10int)
  refine ⟨mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) hg_pos, uk * Mg, _, _, hfac_k,
    fun i j ↦ ?_, by rw [map_mul]; exact mul_mem hu_det hMg_det, h10_int, ?_⟩
  · change ((uk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (Mg : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) i j ∈ _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hu_int i 0) (hMg_int 0 j)) (mul_mem (hu_int i 1) (hMg_int 1 j))
  · have h10eq : (⟨_, h10_int⟩ : integralAdeles (𝓞 F) F) =
        ⟨_, hu_int 1 0⟩ * ⟨_, hMg_int 0 0⟩ + ⟨_, hu_int 1 1⟩ * ⟨_, hMg_10int⟩ := by
      apply Subtype.ext
      change ((uk : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) * (Mg : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) 1 0 = _
      rw [Matrix.mul_apply, Fin.sum_univ_two]; rfl
    rw [h10eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (completedIdeal_mono F h𝔫_le_P hu_10c))
      (Ideal.mul_mem_left _ _ hMg_10c)

def yOrbThetaUnifMod (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  ∏ c : NarrowClassGroup F, 4 * rmPrincipalMod P (M.e c) 1 (M.r c) (M.i c) 𝔫 c

lemma yOrbThetaUnifMod_ne_zero (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : yOrbThetaUnifMod M 𝔫 ≠ 0 := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  exact Finset.prod_ne_zero_iff.mpr fun c _ ↦
    mul_ne_zero (by norm_num) (rmPrincipalMod_ne_zero P (M.he c) odd_one (M.hr c) (M.i c) 𝔫)

lemma rmThetaMod_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    8 * (M.r c * M.r c * 1) * polDegree (P.t c) (M.e c) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (M.hr c).pos.ne'
    (M.hr c).pos.ne') one_ne_zero))
    (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'

lemma natIdeal_unif_le_mod (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    (natIdeal F (yOrbThetaUnifMod_ne_zero M 𝔫)).1 ≤
      (natIdeal F (rmPrincipalMod_ne_zero P (M.he c) odd_one (M.hr c) (M.i c) 𝔫)).1 ∧
    (natIdeal F (yOrbThetaUnifMod_ne_zero M 𝔫)).1 ≤
      (natIdeal F (rmThetaMod_ne_zero M c)).1 := by
  let _ : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hdvd : rmPrincipalMod P (M.e c) 1 (M.r c) (M.i c) 𝔫 c ∣ yOrbThetaUnifMod M 𝔫 :=
    (dvd_mul_left _ 4).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))
  have hdvd8 : 8 * (M.r c * M.r c * 1) * polDegree (P.t c) (M.e c) ∣ yOrbThetaUnifMod M 𝔫 := by
    have h1 : 8 * (M.r c * M.r c * 1) * polDegree (P.t c) (M.e c) ∣
        4 * rmPrincipalMod P (M.e c) 1 (M.r c) (M.i c) 𝔫 c := by
      refine ⟨M.r c ^ M.i c * Ideal.absNorm 𝔫.1, ?_⟩; dsimp only [rmPrincipalMod]; ring
    exact h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))
  constructor
  · rw [natIdeal, Ideal.span_singleton_le_iff_mem]
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [natIdeal, Ideal.span_singleton_le_iff_mem]
    obtain ⟨q, hq⟩ := hdvd8
    rw [hq, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

omit [NumberField.IsTotallyReal F] in
lemma det_sub_one_mem_of_principalLevel {M : (Ideal (𝓞 F))⁰} {γ : GL (Fin 2) F}
    (hγ : diagEmb γ ∈ principalLevel F (Fin 2) M.1) :
    ∃ u : (𝓞 F)ˣ, (γ.det : F) = (u : F) ∧ (u : 𝓞 F) - 1 ∈ M.1 := by
  have hM0 : M.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2
  have hdet_diag (α : GL (Fin 2) F) :
      ((diagEmb α).det : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (α.det : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl
  have hdet : (diagEmb γ).det ∈ (principalLevel F (Fin 2) M.1).map Matrix.GeneralLinearGroup.det :=
    Subgroup.mem_map_of_mem _ hγ
  rw [map_det_principalLevel] at hdet
  obtain ⟨uA, huA_ker, huA_eq⟩ := hdet
  have hint : algebraMap F 𝔸ᶠ[𝓞 F, F] (γ.det : F) ∈ integralAdeles (𝓞 F) F := by
    rw [← hdet_diag γ, ← huA_eq]; exact (uA : integralAdeles (𝓞 F) F).2
  have hinv_int : algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ⁻¹).det : F) ∈ integralAdeles (𝓞 F) F := by
    have h2 : diagEmb γ⁻¹ ∈ principalLevel F (Fin 2) M.1 := by rw [map_inv]; exact inv_mem hγ
    have hdet2 := Subgroup.mem_map_of_mem Matrix.GeneralLinearGroup.det h2
    rw [map_det_principalLevel] at hdet2
    obtain ⟨vA, _, hvA_eq⟩ := hdet2
    rw [← hdet_diag γ⁻¹, ← hvA_eq]; exact (vA : integralAdeles (𝓞 F) F).2
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    ((algebraMap_mem_finiteAdelicIdeal_iff 1 (γ.det : F)).mp (by simpa using hint))
  obtain ⟨v₀, hv₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    ((algebraMap_mem_finiteAdelicIdeal_iff 1 ((γ⁻¹).det : F)).mp (by simpa using hinv_int))
  have huv : u₀ * v₀ = 1 := FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
    rw [map_mul, hu₀, hv₀, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  let u : (𝓞 F)ˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  refine ⟨u, hu₀.symm, ?_⟩
  have huA_val : (uA : integralAdeles (𝓞 F) F) =
      ⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (u : 𝓞 F), (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ := by
    apply Subtype.ext
    change ((Units.map (integralAdeles (𝓞 F) F).val.toRingHom uA : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = _
    rw [huA_eq, hdet_diag γ, ← hu₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  have hsub_c : (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1),
      (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F M.1 := by
    have huA_one : (uA : integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M.1 := by
      have huA_ker' : uA ∈ (Units.map (Ideal.Quotient.mk (completedIdeal F M.1) :
          integralAdeles (𝓞 F) F →* integralAdeles (𝓞 F) F ⧸ completedIdeal F M.1)).ker := huA_ker
      rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
        Units.val_one] at huA_ker'
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by
        change Ideal.Quotient.mk (completedIdeal F M.1) ((uA : integralAdeles (𝓞 F) F) - 1) = 0
        rw [map_sub, map_one]; exact sub_eq_zero.mpr huA_ker')
    have h_eq : (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1),
        (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) =
        (uA : integralAdeles (𝓞 F) F) - 1 := Subtype.ext (by rw [huA_val]; simp)
    rwa [h_eq]
  exact (algebraMap_mem_finiteAdelicIdeal_mk0_iff hM0 ((u : 𝓞 F) - 1)).mp
    (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal hM0 hsub_c)

end YOrbGamma

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
