module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionLatticeInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApproxSL2
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Simultaneous Strong-Approximation Matrix `orbitScaleGamma0` (`K1ScaleApprox`)

Constructs `orbitScaleGamma0 M 𝔫 c₀ a ∈ SL₂(F)` whose conjugates `γ_j * γ₀ * γ_j⁻¹` simultaneously
satisfy all fiber-invariance and `μ`-line scaling congruences across all factors `j = (g, q)` and
for ALL primes `p` (including ramified `p = 2`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section ScaleApprox

variable {F : Type} [Field F] [NumberField F]

private lemma offDiag_mem_of_completed
    {I : (Ideal (𝓞 F))⁰} {x : F} {w : 𝔸ᶠ[𝓞 F, F]ˣ} {J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hw : toFractionalIdeal w = J)
    (hx_int : (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] x) ∈
      integralAdeles (𝓞 F) F)
    (hx_c : (⟨_, hx_int⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F I.1) :
    x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) * (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hI0 : I.1 ≠ ⊥ := by rw [← Ideal.zero_eq_bot]; exact nonZeroDivisors.ne_zero I.2
  have hfa := (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hI0 ⟨_, hx_int⟩).mpr hx_c
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F I)
  rw [mem_finiteAdelicIdeal_iff t ht, ← mul_assoc,
    show (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) =
      (((w * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) from by simp [mul_inv_rev],
    ← mem_finiteAdelicIdeal_iff (w * t) (by rw [map_mul, hw, ht]),
    algebraMap_mem_finiteAdelicIdeal_iff] at hfa
  simpa using hfa

/-- Simultaneous strong-approximation matrix `γ₀ ∈ SL₂(F)` whose conjugates `γ_j γ₀ γ_j⁻¹` satisfy
all invariance and `μ`-line scaling congruences at EVERY factor `j = (g, q)` and ALL primes `p`. -/
theorem exists_orbitScaleGamma0 [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    ∃ γ₀ : GL (Fin 2) F, γ₀.det = 1 ∧
      ∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        let c_q := orbitClass 𝔫 c₀ j.2
        let γ' := orbitElem M 𝔫 c₀ j.1 j.2 * γ₀ * (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹
        ∃ α' ε' : 𝓞 F,
          γ'.det = 1 ∧
          (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α' ∧
          (γ' : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε' ∧
          (γ' : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) ∧
          (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ∧
          (∃ β' : F, (γ' : Matrix (Fin 2) (Fin 2) F) 0 1 = 2 * β' ∧
            β' ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)) ∧
          (∃ δ' : F, (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 = 2 * δ' ∧
            δ' ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ∧
          α' - 1 ∈ Ideal.span {((orbitMOdd M c_q : ℕ) : 𝓞 F)} ∧
          ε' - 1 ∈ Ideal.span {((orbitMOdd M c_q : ℕ) : 𝓞 F)} ∧
          (∃ β₁ : F, (γ' : Matrix (Fin 2) (Fin 2) F) 0 1 = ((orbitMOdd M c_q : ℕ) : F) * β₁ ∧
            β₁ ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)) ∧
          (∃ δ₁ : F, (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 = ((orbitMOdd M c_q : ℕ) : F) * δ₁ ∧
            δ₁ ∈ (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹) ∧
          (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
            (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
          α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) ∈ 𝔫.1 := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  let M_all : ℕ := ∏ c : NarrowClassGroup F, orbitMOdd M c
  have hMall0 : M_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ ↦ orbitMOdd_ne_zero M c
  have hMall_cop : Nat.Coprime M_all p := Nat.Coprime.prod_left fun c _ ↦ orbitMOdd_coprime_p M c
  have h2Mall0 : 2 * M_all ≠ 0 := mul_ne_zero two_ne_zero hMall0
  let N₀ : (Ideal (𝓞 F))⁰ := natIdeal F h2Mall0 * 𝔫
  have hN₀ : N₀.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero N₀.2
  obtain ⟨M₀, hM₀, hconj⟩ := exists_map_conj_principalLevel_le F (componentRep P c₀) hN₀
  let u : 𝔸ᶠ[𝓞 F, F]ˣ := pPartZModIdele p 𝔫 a
  let g₁ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL u u⁻¹
  let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := componentRep P c₀ * g₁ * (componentRep P c₀)⁻¹
  have hdet : g.det = 1 := by
    have hg₁ : g₁.det = 1 := Units.ext <| by simp [g₁, diagGL, TauCeti.det_diagGL]
    simp [g, hg₁]
  obtain ⟨γ₀, hγ₀, k, hk, h_eq⟩ := exists_sl2_approx_principalLevel_public hM₀ hdet
  let k' : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := (componentRep P c₀)⁻¹ * k⁻¹ * componentRep P c₀
  have hk' : k' ∈ principalLevel F (Fin 2) N₀.1 := hconj ⟨k⁻¹, inv_mem hk, by simp [k']⟩
  have hh₀ : (componentRep P c₀)⁻¹ * diagEmb γ₀ * componentRep P c₀ = g₁ * k' := by
    have h1 : diagEmb γ₀ = g * k⁻¹ := eq_mul_inv_of_mul_eq h_eq.symm
    calc (componentRep P c₀)⁻¹ * diagEmb γ₀ * componentRep P c₀
        = (componentRep P c₀)⁻¹ * ((componentRep P c₀ * g₁ * (componentRep P c₀)⁻¹) * k⁻¹) *
            componentRep P c₀ := by rw [h1]
      _ = g₁ * k' := by simp only [k']; group
  have hu_int : (u : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).1
  have huinv_int : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F :=
    (mem_integralUnits_iff_val_mem_and_inv_mem.mp (pPartZModIdele_mem_integralUnits p 𝔫 a)).2
  let uO : integralAdeles (𝓞 F) F := ⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_int⟩
  let uinvO : integralAdeles (𝓞 F) F := ⟨((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]), huinv_int⟩
  have hN_le_2 : N₀.1 ≤ (natIdeal F two_ne_zero).1 := Ideal.mul_le_left.trans (by
    dsimp [natIdeal]; rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hN_le_M : N₀.1 ≤ (natIdeal F hMall0).1 := Ideal.mul_le_left.trans (by
    dsimp [natIdeal]; rw [Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _)))
  have hN_le_n : N₀.1 ≤ 𝔫.1 := Ideal.mul_le_right
  have h𝔫_fac : 𝔫.1 = (primeToPPartIdeal p 𝔫).1 * (pPartIdeal p 𝔫).1 :=
    congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1
  have h𝔫_le_P : 𝔫.1 ≤ (pPartIdeal p 𝔫).1 := h𝔫_fac ▸ Ideal.mul_le_right
  have h𝔫_le_notP : 𝔫.1 ≤ (primeToPPartIdeal p 𝔫).1 := h𝔫_fac ▸ Ideal.mul_le_left
  have hN_le_P : N₀.1 ≤ (pPartIdeal p 𝔫).1 := hN_le_n.trans h𝔫_le_P
  have hN_le_notP : N₀.1 ≤ (primeToPPartIdeal p 𝔫).1 := hN_le_n.trans h𝔫_le_notP
  refine ⟨γ₀, hγ₀, fun j ↦ ?_⟩
  set c_q := orbitClass 𝔫 c₀ j.2
  set γ_j := orbitElem M 𝔫 c₀ j.1 j.2
  set γ' := γ_j * γ₀ * γ_j⁻¹
  obtain ⟨u_j, s_j, hu_j, hdecomp⟩ := orbitElem_adelic_decomp M 𝔫 c₀ j.1 j.2
  have hh'_eq : (componentRep P c_q)⁻¹ * diagEmb γ' * componentRep P c_q =
      (u_j * g₁ * u_j⁻¹) * (u_j * k' * u_j⁻¹) := by
    have hL : (componentRep P c_q)⁻¹ * diagEmb γ_j =
        u_j * (scalarGL s_j)⁻¹ * (componentRep P c₀)⁻¹ := by
      calc (componentRep P c_q)⁻¹ * diagEmb γ_j
          = (componentRep P c_q)⁻¹ * (diagEmb γ_j * componentRep P c₀) * (componentRep P c₀)⁻¹ := by
            simp [mul_assoc]
        _ = (componentRep P c_q)⁻¹ * (componentRep P c_q * u_j * (scalarGL s_j)⁻¹) *
              (componentRep P c₀)⁻¹ := by rw [hdecomp]
        _ = u_j * (scalarGL s_j)⁻¹ * (componentRep P c₀)⁻¹ := by group
    have hR : diagEmb γ_j⁻¹ * componentRep P c_q =
        componentRep P c₀ * scalarGL s_j * u_j⁻¹ := by
      have h1 := congrArg Inv.inv hL
      simpa [mul_inv_rev, map_inv, mul_assoc] using h1
    calc (componentRep P c_q)⁻¹ * diagEmb γ' * componentRep P c_q
        = ((componentRep P c_q)⁻¹ * diagEmb γ_j) * diagEmb γ₀ * (diagEmb γ_j⁻¹ * componentRep P c_q) := by
          simp only [γ', map_mul, mul_assoc]
      _ = u_j * (scalarGL s_j)⁻¹ * ((componentRep P c₀)⁻¹ * diagEmb γ₀ * componentRep P c₀) *
            scalarGL s_j * u_j⁻¹ := by rw [hL, hR]; simp only [mul_assoc]
      _ = u_j * ((componentRep P c₀)⁻¹ * diagEmb γ₀ * componentRep P c₀) * u_j⁻¹ := by
          rw [mul_assoc (u_j * (scalarGL s_j)⁻¹), scalarGL_comm s_j]
          simp only [mul_assoc, inv_mul_cancel_left]
      _ = (u_j * g₁ * u_j⁻¹) * (u_j * k' * u_j⁻¹) := by rw [hh₀]; group
  obtain ⟨huj_int, huj_inv_int, huj10, -⟩ := mem_level1_iff.mp hu_j
  obtain ⟨hujinv_int, -, hujinv10, -⟩ := mem_level1_iff.mp ((K1 𝔫).inv_mem hu_j)
  obtain ⟨hk'_int, -, hk'_cong⟩ := mem_principalLevel_iff.mp hk'
  let A : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F) :=
    Matrix.of fun r s ↦ ⟨(u_j : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s, huj_int r s⟩
  let B : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F) :=
    Matrix.of fun r s ↦ ⟨((u_j⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s, huj_inv_int r s⟩
  let Kmat : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F) :=
    Matrix.of fun r s ↦ ⟨(k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s, hk'_int r s⟩
  let Dmat : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F) := Matrix.diagonal ![uO, uinvO]
  have hAB : A * B = 1 := Matrix.ext fun r s ↦ Subtype.ext <| by
    have h1 : (((A * B) r s : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) =
        ((u_j : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) *
          ((u_j⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F])) r s := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    fin_cases r <;> fin_cases s <;> simp
  let Gmat := A * Dmat * B
  let K'mat := A * Kmat * B
  let Hmat := Gmat * K'mat
  have hH_val (r s : Fin 2) :
      (((componentRep P c_q)⁻¹ * diagEmb γ' * componentRep P c_q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s = (Hmat r s : 𝔸ᶠ[𝓞 F, F]) := by
    rw [hh'_eq]
    let valHom : integralAdeles (𝓞 F) F →+* 𝔸ᶠ[𝓞 F, F] := (integralAdeles (𝓞 F) F).val.toRingHom
    have hD_val : (g₁ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = Dmat.map valHom := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [g₁, diagGL, Dmat, uO, uinvO, valHom]
    have hA_val : (u_j : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = A.map valHom := by ext i j; rfl
    have hB_val : ((u_j⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
        B.map valHom := by ext i j; rfl
    have hK_val : (k' : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = Kmat.map valHom := by ext i j; rfl
    have hmat : (((u_j * g₁ * u_j⁻¹) * (u_j * k' * u_j⁻¹) : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = Hmat.map valHom := by
      simp only [Units.val_mul, hA_val, hB_val, hD_val, hK_val, Hmat, Gmat, K'mat, Matrix.map_mul]
    rw [hmat]; rfl
  have hK'_cong (I : Ideal (𝓞 F)) (hNI : N₀.1 ≤ I) (r s : Fin 2) :
      K'mat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s ∈ completedIdeal F I := by
    have hsub : K'mat - 1 = A * (Kmat - 1) * B := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAB]
    change (K'mat - 1) r s ∈ completedIdeal F I
    rw [hsub, Matrix.mul_apply]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Ideal.sum_mem _ fun n _ ↦ ?_
    rw [mul_assoc, mul_comm ((Kmat - 1) n m)]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _
      (completedIdeal_mono F hNI (hk'_cong n m)))
  have hH_sub_G (I : Ideal (𝓞 F)) (hNI : N₀.1 ≤ I) (r s : Fin 2) :
      Hmat r s - Gmat r s ∈ completedIdeal F I := by
    have hsub : Hmat - Gmat = Gmat * (K'mat - 1) := by rw [Matrix.mul_sub, Matrix.mul_one]
    change (Hmat - Gmat) r s ∈ completedIdeal F I
    rw [hsub, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun m _ ↦ Ideal.mul_mem_left _ _ (hK'_cong I hNI m s)
  have hG_entry (r s : Fin 2) : Gmat r s = A r 0 * uO * B 0 s + A r 1 * uinvO * B 1 s := by
    simp [Gmat, Dmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hAB_entry (r s : Fin 2) :
      A r 0 * B 0 s + A r 1 * B 1 s = (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M r s) hAB
  have hG_sub_u (r s : Fin 2) :
      Gmat r s - uO * (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s =
        A r 1 * (uinvO - uO) * B 1 s := by rw [hG_entry, ← hAB_entry]; ring
  have hG_sub_uinv (r s : Fin 2) :
      Gmat r s - uinvO * (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s =
        A r 0 * (uO - uinvO) * B 0 s := by rw [hG_entry, ← hAB_entry]; ring
  have hG_sub_one_of_disj (I : (Ideal (𝓞 F))⁰)
      (hdisj : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support, ¬ v.asIdeal ∣ I.1)
      (r s : Fin 2) :
      Gmat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s ∈ completedIdeal F I.1 := by
    have hu1 : uO - 1 ∈ completedIdeal F I.1 := pPartZModIdele_sub_one_mem_completed_of_disjoint p 𝔫 a hdisj
    have huinv1 : uinvO - 1 ∈ completedIdeal F I.1 := by
      have heq : uinvO - 1 = -uinvO * (uO - 1) := Subtype.ext <| by
        change ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) - 1 =
          -((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((u : 𝔸ᶠ[𝓞 F, F]) - 1)
        rw [neg_mul, mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring
      rw [heq]; exact Ideal.mul_mem_left _ _ hu1
    have heq : Gmat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s =
        A r 0 * B 0 s * (uO - 1) + A r 1 * B 1 s * (uinvO - 1) := by rw [hG_entry, ← hAB_entry]; ring
    rw [heq]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hu1) (Ideal.mul_mem_left _ _ huinv1)
  have h_comp_entry :
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 0 0) = (Hmat 0 0 : 𝔸ᶠ[𝓞 F, F]) ∧
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 1 1) = (Hmat 1 1 : 𝔸ᶠ[𝓞 F, F]) ∧
      (((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 0 1) = (Hmat 0 1 : 𝔸ᶠ[𝓞 F, F]) ∧
      (P.ϖ c_q : 𝔸ᶠ[𝓞 F, F]) *
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) = (Hmat 1 0 : 𝔸ᶠ[𝓞 F, F]) := by
    let d_c : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![(P.ϖ c_q)⁻¹, 1]
    have hcomp_inv : (componentRep P c_q)⁻¹ = TauCeti.diagGL d_c := by
      rw [componentRep, diagGL, ← map_inv]; congr 1; ext i; fin_cases i <;> simp [d_c]
    have hentry (r s : Fin 2) :
        ((d_c r : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) r s) *
          (((d_c s)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) = (Hmat r s : 𝔸ᶠ[𝓞 F, F]) := by
      rw [← hH_val r s]
      have hcomp_eq : componentRep P c_q = (TauCeti.diagGL d_c)⁻¹ := inv_eq_iff_eq_inv.mp hcomp_inv
      change _ = (((componentRep P c_q)⁻¹ * diagEmb γ' * componentRep P c_q : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) r s
      rw [hcomp_inv, hcomp_eq, TauCeti.diagGL_mul_mul_inv_apply]; simp [diagEmb]
    exact ⟨by simpa [d_c, mul_comm] using hentry 0 0, by simpa [d_c] using hentry 1 1,
      by simpa [d_c] using hentry 0 1, by simpa [d_c, mul_comm] using hentry 1 0⟩
  obtain ⟨h00_eq, h11_eq, h01_eq, h10_eq⟩ := h_comp_entry
  obtain ⟨α', hα'⟩ := (algebraMap_mem_integralAdeles_iff _).mp (h00_eq.symm ▸ (Hmat 0 0).2)
  obtain ⟨ε', hε'⟩ := (algebraMap_mem_integralAdeles_iff _).mp (h11_eq.symm ▸ (Hmat 1 1).2)
  have hα'_val : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) α' = Hmat 0 0 :=
    Subtype.ext (by rw [← h00_eq, ← hα']; exact IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] α')
  have hε'_val : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ε' = Hmat 1 1 :=
    Subtype.ext (by rw [← h11_eq, ← hε']; exact IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] ε')
  have h01_int : (((P.ϖ c_q)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 0 1) ∈ integralAdeles (𝓞 F) F :=
    h01_eq.symm ▸ (Hmat 0 1).2
  have h10_int : ((((P.ϖ c_q)⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ' : Matrix (Fin 2) (Fin 2) F) 1 0) ∈ integralAdeles (𝓞 F) F := by
    rw [inv_inv]; exact h10_eq.symm ▸ (Hmat 1 0).2
  have h01_from (I : (Ideal (𝓞 F))⁰) (hI : Hmat 0 1 ∈ completedIdeal F I.1) :
      (γ' : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) * (I.1 : FractionalIdeal (𝓞 F)⁰ F) :=
    offDiag_mem_of_completed (P.toFractionalIdeal_ϖ c_q) h01_int (by convert hI)
  have h10_from (I : (Ideal (𝓞 F))⁰) (hI : Hmat 1 0 ∈ completedIdeal F I.1) :
      (γ' : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (I.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := offDiag_mem_of_completed (w := (P.ϖ c_q)⁻¹) (J := (periodIdeal P c_q)⁻¹)
      (by rw [map_inv, P.toFractionalIdeal_ϖ c_q]; rfl) h10_int (by convert hI)
    rwa [Units.val_inv_eq_inv_val] at h
  have h2_mem : Hmat 0 1 ∈ completedIdeal F (natIdeal F two_ne_zero).1 ∧
      Hmat 1 0 ∈ completedIdeal F (natIdeal F two_ne_zero).1 := by
    have hu2 := pPartZModIdele_sub_inv_mem_completed_two p 𝔫 a
    have hG01 : Gmat 0 1 ∈ completedIdeal F (natIdeal F two_ne_zero).1 := by
      have h := hG_sub_u 0 1; simp only [Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
        mul_zero, sub_zero] at h
      rw [h, show A 0 1 * (uinvO - uO) * B 1 1 = -(A 0 1 * B 1 1) * (uO - uinvO) by ring]
      exact Ideal.mul_mem_left _ _ hu2
    have hG10 : Gmat 1 0 ∈ completedIdeal F (natIdeal F two_ne_zero).1 := by
      have h := hG_sub_uinv 1 0; simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
        mul_zero, sub_zero] at h
      rw [h, show A 1 0 * (uO - uinvO) * B 0 0 = (A 1 0 * B 0 0) * (uO - uinvO) by ring]
      exact Ideal.mul_mem_left _ _ hu2
    exact ⟨by simpa using Ideal.add_mem _ (hH_sub_G _ hN_le_2 0 1) hG01,
           by simpa using Ideal.add_mem _ (hH_sub_G _ hN_le_2 1 0) hG10⟩
  have hdisjM : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support,
      ¬ v.asIdeal ∣ (natIdeal F hMall0).1 := fun v hv hdvd ↦
    nat_not_mem_prime_of_coprime p M_all hMall_cop (mem_primeIdeal_of_mem_support_pPart p 𝔫 hv) hdvd
  have hdisjNotP : ∀ v ∈ (narrowRayModulus (pPartIdeal p 𝔫)).support,
      ¬ v.asIdeal ∣ (primeToPPartIdeal p 𝔫).1 := fun v hv hdvd ↦
    disjoint_natIdeal_mul_primeToPPart p 1 one_ne_zero (Nat.coprime_one_left p) 𝔫 v hv
      (hdvd.trans (Ideal.dvd_iff_le.mpr (by rw [Submonoid.coe_mul]; exact Ideal.mul_le_right)))
  have hM_all_mem (r s : Fin 2) :
      Hmat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s ∈
        completedIdeal F (natIdeal F hMall0).1 := by
    have heq : Hmat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s =
        (Hmat r s - Gmat r s) + (Gmat r s - (1 : Matrix (Fin 2) (Fin 2) (integralAdeles (𝓞 F) F)) r s) := by ring
    rw [heq]; exact Ideal.add_mem _ (hH_sub_G _ hN_le_M r s) (hG_sub_one_of_disj _ hdisjM r s)
  have hMc_dvd : orbitMOdd M c_q ∣ M_all := Finset.dvd_prod_of_mem _ (Finset.mem_univ c_q)
  have hM_le_c : (natIdeal F hMall0).1 ≤ Ideal.span {((orbitMOdd M c_q : ℕ) : 𝓞 F)} := by
    obtain ⟨qM, hqM⟩ := hMc_dvd; dsimp [natIdeal]
    rw [Ideal.span_singleton_le_iff_mem, hqM, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hH10_n : Hmat 1 0 ∈ completedIdeal F 𝔫.1 := by
    have hG10 : Gmat 1 0 ∈ completedIdeal F 𝔫.1 := by
      have h := hG_sub_uinv 1 0; simp only [Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
        mul_zero, sub_zero] at h
      rw [h]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ huj10)
    simpa using Ideal.add_mem _ (hH_sub_G _ hN_le_n 1 0) hG10
  have hα'_n : α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) ∈ 𝔫.1 := by
    refine mem_ideal_of_mem_primeToP_of_mem_pPart p 𝔫 ?_ ?_
    · have h1 : α' - 1 ∈ (primeToPPartIdeal p 𝔫).1 := by
        have hI0 : (primeToPPartIdeal p 𝔫).1 ≠ ⊥ := by
          simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (primeToPPartIdeal p 𝔫).2
        rw [← algebraMap_mem_completedIdeal_iff (K := F) hI0, map_sub, map_one, hα'_val]
        have heq : Hmat 0 0 - 1 = (Hmat 0 0 - Gmat 0 0) + (Gmat 0 0 - 1) := by ring
        rw [heq]; exact Ideal.add_mem _ (hH_sub_G _ hN_le_notP 0 0)
          (by simpa using hG_sub_one_of_disj _ hdisjNotP 0 0)
      rw [show α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) =
          (α' - 1) - (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) - 1) by ring]
      exact (primeToPPartIdeal p 𝔫).1.sub_mem h1 (crtRep_sub_one_mem_primeToP p 𝔫 _)
    · have h1 : α' - (zmodRep p 𝔫 a : 𝓞 F) ∈ (pPartIdeal p 𝔫).1 := by
        have hP0 : (pPartIdeal p 𝔫).1 ≠ ⊥ := by
          simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (pPartIdeal p 𝔫).2
        rw [← algebraMap_mem_completedIdeal_iff (K := F) hP0, map_sub, hα'_val]
        have hG00 : Gmat 0 0 - uO ∈ completedIdeal F (pPartIdeal p 𝔫).1 := by
          have h := hG_sub_u 0 0; simp only [Matrix.one_apply_eq, mul_one] at h
          rw [h]; exact Ideal.mul_mem_left _ _ (completedIdeal_mono F h𝔫_le_P hujinv10)
        have heq : Hmat 0 0 - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (zmodRep p 𝔫 a : 𝓞 F) =
            (Hmat 0 0 - Gmat 0 0) + (Gmat 0 0 - uO) +
              (uO - algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (zmodRep p 𝔫 a : 𝓞 F)) := by ring
        rw [heq]
        exact Ideal.add_mem _ (Ideal.add_mem _ (hH_sub_G _ hN_le_P 0 0) hG00)
          (pPartZModIdele_sub_rep_mem_completed p 𝔫 a)
      rw [show α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a) =
          (α' - (zmodRep p 𝔫 a : 𝓞 F)) +
            ((zmodRep p 𝔫 a : 𝓞 F) - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) by ring]
      exact (pPartIdeal p 𝔫).1.add_mem h1 (zmodRep_sub_crtRep_mem_pPart p 𝔫 a)
  have hMall_ne_bot : (natIdeal F hMall0).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hMall0).2
  have h01_M := mem_mul_span_factor hMc_dvd hMall0
    (h01_from (natIdeal F hMall0) (by simpa using hM_all_mem 0 1))
  have h10_M := mem_mul_span_factor hMc_dvd hMall0
    (h10_from (natIdeal F hMall0) (by simpa using hM_all_mem 1 0))
  have h01_2 := mem_mul_span_factor (dvd_refl 2) two_ne_zero (h01_from (natIdeal F two_ne_zero) h2_mem.1)
  have h10_2 := mem_mul_span_factor (dvd_refl 2) two_ne_zero (h10_from (natIdeal F two_ne_zero) h2_mem.2)
  refine ⟨α', ε', by simp [γ', hγ₀], hα'.symm, hε'.symm,
    (by obtain ⟨β', hβ, hm⟩ := h01_2; rw [hβ]; simpa [Algebra.smul_def, map_ofNat] using
        Submodule.smul_mem ((periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (2 : 𝓞 F) hm),
    (by obtain ⟨δ', hδ, hm⟩ := h10_2; rw [hδ]; simpa [Algebra.smul_def, map_ofNat] using
        Submodule.smul_mem (((periodIdeal P c_q : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (2 : 𝓞 F) hm),
    (by obtain ⟨β', hβ, hm⟩ := h01_2; exact ⟨β', by simpa using hβ, hm⟩),
    (by obtain ⟨δ', hδ, hm⟩ := h10_2; exact ⟨δ', by simpa using hδ, hm⟩),
    hM_le_c ((algebraMap_mem_completedIdeal_iff (K := F) hMall_ne_bot).mp
      (by rw [map_sub, map_one, hα'_val]; simpa using hM_all_mem 0 0)),
    hM_le_c ((algebraMap_mem_completedIdeal_iff (K := F) hMall_ne_bot).mp
      (by rw [map_sub, map_one, hε'_val]; simpa using hM_all_mem 1 1)),
    h01_M, h10_M, h10_from 𝔫 hH10_n, hα'_n⟩

/-- Chosen strong-approximation lift `γ₀ ∈ SL₂(F)` realizing the `(ZMod (pPartNorm p 𝔫))ˣ`-scaling
action on `U'_{c₀, muLine}` simultaneously across all factors `j = (g, q)`. -/
def orbitScaleGamma0 [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (a : (ZMod (pPartNorm p 𝔫))ˣ) : GL (Fin 2) F :=
  (exists_orbitScaleGamma0 M 𝔫 c₀ a).choose

end ScaleApprox

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
