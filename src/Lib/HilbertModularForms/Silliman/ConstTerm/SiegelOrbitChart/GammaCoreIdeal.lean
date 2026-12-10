module

public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SplitCuspShift
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ThetaRatioForms
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChevalleyUnitCong
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.AugSchemeSide
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Core Congruence Subgroup Level for Orbit Theta Ratios (`GammaCoreIdeal`)

Constructs the core principal congruence subgroup `Γ_core = GammaPrincipal P M_core c_star`
satisfying:
1. `det_sub_one_of_gammaPrincipal`: any `γ ∈ GammaPrincipal P M c` has `(γ.det : F) = u` with
   `u : (𝓞 F)ˣ` and `u - 1 ∈ M.1`.
2. `exists_principalLevel_le_gammaPrincipal`: every `GammaPrincipal P M c` contains `Γ(M_cong)`
   for some `M_cong : (Ideal (𝓞 F))⁰`.
3. `exists_gammaCore_ideal`: for any cusp tuple `γ' k ∈ GL₂⁺(F)` and extra level `M_extra`,
   there exists `M_core : (Ideal (𝓞 F))⁰` with `M_core.1 ≤ M_extra.1` such that every
   `δ ∈ GammaPrincipal P M_core c_star` conjugates under every `γ' k` into
   `rmThetaCongSubgroup (P.t c_k) (U.G.e c_k) 1 (rmThetaRatioMod U.G 𝔫 c_k)`.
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

section GammaCoreIdeal

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private lemma nzIdeal_ne_bot (M : (Ideal (𝓞 F))⁰) : M.1 ≠ ⊥ := by
  simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M.2

omit [NumberField F] in
private lemma nzIdeal_inf (M₁ M₂ : (Ideal (𝓞 F))⁰) : (M₁.1 ⊓ M₂.1) ∈ (Ideal (𝓞 F))⁰ :=
  mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hmul : M₁.1 * M₂.1 ≤ M₁.1 ⊓ M₂.1 := Ideal.mul_le_inf
    rw [Ideal.zero_eq_bot] at h0; rw [h0, le_bot_iff] at hmul
    exact (Ideal.mul_eq_bot.mp hmul).elim (nzIdeal_ne_bot M₁) (nzIdeal_ne_bot M₂)

lemma gammaPrincipal_conj_le_iff {P : PolarizationData F} {M : (Ideal (𝓞 F))⁰}
    {c : NarrowClassGroup F} {γ : GL (Fin 2) F} :
    γ ∈ GammaPrincipal P M c ↔
      γ ∈ GL2Plus F ∧ ∃ k ∈ principalLevel F (Fin 2) M.1,
        componentRep P c * k * (componentRep P c)⁻¹ = diagEmb γ :=
  Iff.rfl

/-- Every `γ ∈ GammaPrincipal P M c` has determinant unit `u ≡ 1 (mod M)`. -/
lemma det_sub_one_of_gammaPrincipal (P : PolarizationData F) (M : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GammaPrincipal P M c) :
    ∃ u : (𝓞 F)ˣ, (γ.det : F) = (u : F) ∧ (u : 𝓞 F) - 1 ∈ M.1 := by
  have hM0 := nzIdeal_ne_bot M
  obtain ⟨-, k, hk, hk_eq⟩ := hγ
  have hdet_diag (α : GL (Fin 2) F) :
      ((diagEmb α).det : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (α.det : F) := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_two, Matrix.det_fin_two, map_sub, map_mul, map_mul]; rfl
  have hdet_conj (α : GL (Fin 2) F) (k₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (h : componentRep P c * k₀ * (componentRep P c)⁻¹ = diagEmb α) :
      (diagEmb α).det = k₀.det := by
    rw [← h, map_mul, map_mul, map_inv, mul_comm (componentRep P c).det k₀.det, mul_assoc,
      mul_inv_cancel, mul_one]
  have hdet1 : (diagEmb γ).det ∈ (principalLevel F (Fin 2) M.1).map Matrix.GeneralLinearGroup.det := by
    rw [hdet_conj γ k hk_eq]; exact Subgroup.mem_map_of_mem _ hk
  have hdet2 : (diagEmb γ⁻¹).det ∈
      (principalLevel F (Fin 2) M.1).map Matrix.GeneralLinearGroup.det := by
    have hk_eq_inv : componentRep P c * k⁻¹ * (componentRep P c)⁻¹ = diagEmb γ⁻¹ := by
      have h := congrArg Inv.inv hk_eq
      rw [← map_inv (MulAut.conj (componentRep P c)).toMonoidHom, ← map_inv (diagEmb (F := F))] at h
      exact h
    rw [hdet_conj γ⁻¹ k⁻¹ hk_eq_inv]; exact Subgroup.mem_map_of_mem _ (inv_mem hk)
  rw [map_det_principalLevel] at hdet1 hdet2
  obtain ⟨uA, huA_ker, huA_eq⟩ := hdet1
  obtain ⟨vA, _, hvA_eq⟩ := hdet2
  have hint : algebraMap F 𝔸ᶠ[𝓞 F, F] (γ.det : F) ∈ integralAdeles (𝓞 F) F := by
    rw [← hdet_diag γ, ← huA_eq]; exact (uA : integralAdeles (𝓞 F) F).2
  have hinv_int : algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ⁻¹).det : F) ∈ integralAdeles (𝓞 F) F := by
    rw [← hdet_diag γ⁻¹, ← hvA_eq]; exact (vA : integralAdeles (𝓞 F) F).2
  obtain ⟨u₀, hu₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    ((algebraMap_mem_finiteAdelicIdeal_iff 1 (γ.det : F)).mp (by simpa using hint))
  obtain ⟨v₀, hv₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    ((algebraMap_mem_finiteAdelicIdeal_iff 1 ((γ⁻¹).det : F)).mp (by simpa using hinv_int))
  have huv : u₀ * v₀ = 1 := FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
    rw [map_mul, hu₀, hv₀, map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  let u : (𝓞 F)ˣ := ⟨u₀, v₀, huv, mul_comm u₀ v₀ ▸ huv⟩
  refine ⟨u, hu₀.symm, ?_⟩
  have huA_val : ((uA : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) =
      algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] (u : 𝓞 F) := by
    change ((Units.map (integralAdeles (𝓞 F) F).val.toRingHom uA : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = _
    rw [congrArg Units.val huA_eq, hdet_diag γ, ← hu₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]
  have huA_one : (uA : integralAdeles (𝓞 F) F) - 1 ∈ completedIdeal F M.1 := by
    have huA_ker' : uA ∈ (Units.map (Ideal.Quotient.mk (completedIdeal F M.1) :
        integralAdeles (𝓞 F) F →* integralAdeles (𝓞 F) F ⧸ completedIdeal F M.1)).ker := huA_ker
    rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_one] at huA_ker'
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk (completedIdeal F M.1) ((uA : integralAdeles (𝓞 F) F) - 1) = 0
      rw [map_sub, map_one]; exact sub_eq_zero.mpr huA_ker')
  have hsub_c : (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1),
      (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F M.1 := by
    have h_eq : (⟨algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1),
        (integralAdeles (𝓞 F) F).algebraMap_mem _⟩ : integralAdeles (𝓞 F) F) =
        (uA : integralAdeles (𝓞 F) F) - 1 := Subtype.ext (by
      change algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] ((u : 𝓞 F) - 1) =
        ((uA : integralAdeles (𝓞 F) F) : 𝔸ᶠ[𝓞 F, F]) - 1
      rw [huA_val, map_sub, map_one])
    rwa [h_eq]
  exact (algebraMap_mem_finiteAdelicIdeal_mk0_iff hM0 ((u : 𝓞 F) - 1)).mp
    (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal hM0 hsub_c)

/-- Any `GammaPrincipal P M c` contains `Γ(M_cong)` for some nonzero ideal `M_cong`. -/
lemma exists_principalLevel_le_gammaPrincipal (P : PolarizationData F) (M : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) :
    ∃ M_cong : (Ideal (𝓞 F))⁰, ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ GammaPrincipal P M c := by
  obtain ⟨M_cong, hM_ne, hM⟩ :=
    exists_map_conj_principalLevel_le F (componentRep P c) (nzIdeal_ne_bot M)
  refine ⟨⟨M_cong, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM_ne)⟩,
    fun γ hγ_pos hγ_lev ↦ ⟨hγ_pos, _, hM ⟨diagEmb γ, hγ_lev, rfl⟩, ?_⟩⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  change componentRep P c * ((componentRep P c)⁻¹ * diagEmb γ * ((componentRep P c)⁻¹)⁻¹) *
    (componentRep P c)⁻¹ = diagEmb γ
  group

variable [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma rmThetaRatioMod_level_ne_zero (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c_k : NarrowClassGroup F) :
    8 * (rmThetaRatioMod U 𝔫 c_k * rmThetaRatioMod U 𝔫 c_k * 1) *
      polDegree (P.t c_k) (U.G.e c_k) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero
    (mul_ne_zero (rmThetaRatioMod_ne_zero U 𝔫 c_k) (rmThetaRatioMod_ne_zero U 𝔫 c_k))
    one_ne_zero)) (odd_polDegree_of_isOddPolChoice (U.G.he c_k)).pos.ne'

/-- Constructs the core principal level ideal `M_core` (subsuming `M_extra`) whose
`GammaPrincipal P M_core c_star` conjugates under every cusp `γ' k` into `rmThetaCongSubgroup`. -/
theorem exists_gammaCore_ideal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ c_star : NarrowClassGroup F)
    (γ' : (OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) → GL (Fin 2) F)
    (hγ'_pos : ∀ k, γ' k ∈ GL2Plus F) (M_extra : (Ideal (𝓞 F))⁰) :
    ∃ M_core : (Ideal (𝓞 F))⁰, M_core.1 ≤ M_extra.1 ∧
      ∀ δ ∈ GammaPrincipal P M_core c_star, ∀ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
        γ' k * δ * (γ' k)⁻¹ ∈
          rmThetaCongSubgroup (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2)) 1
            (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2)) := by
  let _ : Fintype (OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let Mk (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) : ℕ :=
    8 * (rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2) * rmThetaRatioMod U 𝔫 (orbitClass 𝔫 c₀ k.2) * 1) *
      polDegree (P.t (orbitClass 𝔫 c₀ k.2)) (U.G.e (orbitClass 𝔫 c₀ k.2))
  have hMk_ne (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) : Mk k ≠ 0 :=
    rmThetaRatioMod_level_ne_zero U 𝔫 (orbitClass 𝔫 c₀ k.2)
  let Mprod_nat : ℕ := ∏ k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫, Mk k
  have hMprod_ne : Mprod_nat ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hMk_ne k
  let Mprod : (Ideal (𝓞 F))⁰ := natIdeal F hMprod_ne
  let M_θ : (Ideal (𝓞 F))⁰ := ⟨Mprod.1 ⊓ M_extra.1, nzIdeal_inf Mprod M_extra⟩
  have hM_θ0 : M_θ.1 ≠ ⊥ := nzIdeal_ne_bot M_θ
  obtain ⟨M_u, hM_u⟩ := exists_congruence_unit_sq_congr (F := F) M_θ
  obtain ⟨M_conj, hM_conj_ne, hM_conj⟩ := exists_forall_map_conj_principalLevel_le F
    (fun k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫 ↦
      ((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (γ' k) * componentRep P c_star)⁻¹)
    (fun _ ↦ hM_θ0)
  let M_conj' : (Ideal (𝓞 F))⁰ :=
    ⟨M_conj, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hM_conj_ne)⟩
  let M_core : (Ideal (𝓞 F))⁰ := ⟨(M_θ.1 ⊓ M_conj'.1) ⊓ M_u.1,
    nzIdeal_inf ⟨M_θ.1 ⊓ M_conj'.1, nzIdeal_inf M_θ M_conj'⟩ M_u⟩
  have hle_extra : M_core.1 ≤ M_extra.1 := (inf_le_left.trans inf_le_left).trans inf_le_right
  have hle_prod (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) :
      M_θ.1 ≤ (natIdeal F (hMk_ne k)).1 := by
    refine inf_le_left.trans ?_
    change Ideal.span {(Mprod_nat : 𝓞 F)} ≤ Ideal.span {(Mk k : 𝓞 F)}
    rw [Ideal.span_singleton_le_iff_mem]
    have hdvd : Mk k ∣ Mprod_nat := Finset.dvd_prod_of_mem Mk (Finset.mem_univ k)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, Nat.cast_mul (Mk k) q]
    change (Mk k : 𝓞 F) * (q : 𝓞 F) ∈ Ideal.span {(Mk k : 𝓞 F)}
    exact Ideal.mul_mem_right (q : 𝓞 F) _ (Ideal.subset_span (Set.mem_singleton (Mk k : 𝓞 F)))
  refine ⟨M_core, hle_extra, fun δ hδ k ↦ ?_⟩
  have hδ_conj : δ ∈ GammaPrincipal P M_conj' c_star :=
    gammaPrincipal_mono P (inf_le_left.trans inf_le_right) c_star hδ
  have hδ_u : δ ∈ GammaPrincipal P M_u c_star := gammaPrincipal_mono P inf_le_right c_star hδ
  obtain ⟨u, hu_det, hu_cong⟩ := det_sub_one_of_gammaPrincipal P M_u c_star hδ_u
  have hu_tp : u ∈ NumberField.totallyPositiveIntegerUnits (K := F) := by
    rw [NumberField.mem_totallyPositiveIntegerUnits, ← hu_det]
    exact (mem_GL2Plus_iff.mp hδ.1)
  obtain ⟨v, hv_sq, hv_cong⟩ := hM_u ⟨u, hu_tp⟩ hu_cong
  obtain ⟨-, w, hw, hw_eq⟩ := hδ_conj
  have hγ'_inv (k : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) : (γ' k)⁻¹ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, map_inv, Units.val_inv_eq_inv_val]
    exact NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
      rw [map_inv₀]
      exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp (hγ'_pos k)) w hw)
  have hk_conj : γ' k * δ * (γ' k)⁻¹ ∈ GammaPrincipal P M_θ (orbitClass 𝔫 c₀ k.2) := by
    refine ⟨mul_mem (mul_mem (hγ'_pos k) hδ.1) (hγ'_inv k), _,
      hM_conj k ⟨w, hw, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at hw_eq ⊢
    change componentRep P (orbitClass 𝔫 c₀ k.2) *
        (((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (γ' k) * componentRep P c_star) * w *
          ((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (γ' k) * componentRep P c_star)⁻¹) *
        (componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ = diagEmb (γ' k * δ * (γ' k)⁻¹)
    have h1 : componentRep P (orbitClass 𝔫 c₀ k.2) *
        (((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (γ' k) * componentRep P c_star) * w *
          ((componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ * diagEmb (γ' k) * componentRep P c_star)⁻¹) *
        (componentRep P (orbitClass 𝔫 c₀ k.2))⁻¹ =
        diagEmb (γ' k) * (componentRep P c_star * w * (componentRep P c_star)⁻¹) * (diagEmb (γ' k))⁻¹ := by
      group
    rw [h1, hw_eq, map_mul, map_mul, map_inv]
  have hk_nat := gammaPrincipal_mono P (hle_prod k) (orbitClass 𝔫 c₀ k.2) hk_conj
  have hdet_v : ((γ' k * δ * (γ' k)⁻¹).det : F) = algebraMap (𝓞 F) F v ^ 2 := by
    have hd : (γ' k * δ * (γ' k)⁻¹).det = δ.det := by
      rw [map_mul, map_mul, map_inv, mul_comm (γ' k).det δ.det, mul_assoc, mul_inv_cancel, mul_one]
    rw [hd, hu_det, show u = v ^ 2 from hv_sq, Units.val_pow_eq_pow_val, map_pow]
  exact mem_rmThetaCongSubgroup_of_gammaPrincipal_det_sq P (U.G.e _) 1 (rmThetaRatioMod U 𝔫 _)
    (orbitClass 𝔫 c₀ k.2) (hMk_ne k) hk_nat hdet_v (hle_prod k hv_cong)

end GammaCoreIdeal

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
