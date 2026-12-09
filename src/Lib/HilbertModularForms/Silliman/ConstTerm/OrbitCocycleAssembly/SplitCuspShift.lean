module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabTwoAdicAux
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Split `p`-Unramified Cusp Matrices via CRT Unipotent Shift

Defines `IsSplitPUnramCuspMat` and proves `exists_split_pUnramCuspMat_shift`: every
`IsPUnramCuspMat P p 𝔫 c γ` can be right-multiplied by `E12 s` (`s : F`) so that at every
prime-to-`p` divisor `𝔮 ∣ 𝔫`, either `M 1 0 𝔮` or `M 1 1 𝔮` has valuation `< 1`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section SplitShift

variable {F : Type} [Field F] [NumberField F]

/-- `IsPUnramCuspMat` strengthened so that at every prime-to-`p` prime `𝔮 ∣ 𝔫`, either
`M 1 0 𝔮` or `M 1 1 𝔮` lies in the maximal ideal of `𝓞_𝔮`. -/
def IsSplitPUnramCuspMat (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (γ : GL (Fin 2) F) : Prop :=
  γ ∈ GL2Plus F ∧
  ∃ (M : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (x₁ x₂ : 𝔸ᶠ[𝓞 F, F]ˣ),
    diagEmb γ = componentRep P c * M * diagGL x₁ x₂ ∧
    (∀ i j, (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F) ∧
    M.det ∈ integralUnits (𝓞 F) F ∧
    (∃ h10 : (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ integralAdeles (𝓞 F) F,
      (⟨_, h10⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F (pPartIdeal p 𝔫).1) ∧
    (∀ 𝔮 : HeightOneSpectrum (𝓞 F), (narrowRayModulus 𝔫).exponent 𝔮 ≠ 0 →
      (p : 𝓞 F) ∉ 𝔮.asIdeal →
      Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) < 1 ∨
      Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮) < 1)

lemma IsSplitPUnramCuspMat.toIsPUnramCuspMat {P : PolarizationData F} {p : ℕ}
    {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F} {γ : GL (Fin 2) F}
    (h : IsSplitPUnramCuspMat P p 𝔫 c γ) : IsPUnramCuspMat P p 𝔫 c γ := by
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10, -⟩ := h
  exact ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10⟩

omit [Field F] [NumberField F] in
lemma withZero_le_exp_sub_one_of_lt {v : WithZero (Multiplicative ℤ)} {n : ℤ}
    (hv : v < WithZero.exp n) : v ≤ WithZero.exp (n - 1) := by
  cases v with
  | zero => exact zero_le
  | coe a =>
    rw [← WithZero.exp_log (WithZero.coe_ne_zero (a := a))] at hv ⊢
    rw [WithZero.exp_lt_exp] at hv; rw [WithZero.exp_le_exp]; omega

private lemma finite_exponent_ne_zero (𝔫 : (Ideal (𝓞 F))⁰) :
    { 𝔮 : HeightOneSpectrum (𝓞 F) | (narrowRayModulus 𝔫).exponent 𝔮 ≠ 0 }.Finite := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  have hfin : { 𝔮 : HeightOneSpectrum (𝓞 F) |
      ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔮 ∉ 𝔮.adicCompletionIntegers F }.Finite :=
    Filter.eventually_cofinite.mp ((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]).2
  refine hfin.subset fun 𝔮 h𝔮 hmem ↦ ?_
  rw [mem_adicCompletionIntegers, valued_coe_units_inv_apply] at hmem
  have hord : adicOrd t 𝔮 = ((narrowRayModulus 𝔫).exponent 𝔮 : ℤ) := by
    rw [← count_coe_toFractionalIdeal t 𝔮, ht, FractionalIdeal.coe_mk0, count_coeIdeal_eq_exponent]
  have htv : Valued.v ((t : 𝔸ᶠ[𝓞 F, F]) 𝔮) = WithZero.exp (-((narrowRayModulus 𝔫).exponent 𝔮 : ℤ)) := by
    rw [← hord, adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero t 𝔮)]
  rw [htv, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
  have hne : (narrowRayModulus 𝔫).exponent 𝔮 ≠ 0 := h𝔮
  omega

private lemma exists_mem_fracIdeal_valuation_eq (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (𝔮 : HeightOneSpectrum (𝓞 F)) :
    ∃ e ∈ (J : FractionalIdeal (𝓞 F)⁰ F),
      𝔮.valuation F e = WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 J)) := by
  classical
  have h𝔮0 : (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_ne_zero.mpr 𝔮.ne_bot
  let 𝔮U : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) h𝔮0
  have hnot_le : ¬ (J : FractionalIdeal (𝓞 F)⁰ F) ≤ ((𝔮U * J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
      FractionalIdeal (𝓞 F)⁰ F) := by
    intro hle
    have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
      calc (1 : FractionalIdeal (𝓞 F)⁰ F)
          = (J : FractionalIdeal (𝓞 F)⁰ F) * (J : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
            (mul_inv_cancel₀ J.ne_zero).symm
        _ ≤ ((𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * J) * (J : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
            gcongr; exact hle
        _ = (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := mul_inv_cancel_right₀ J.ne_zero _
    obtain ⟨a, ha, ha1⟩ := (mem_coeIdeal _).mp (h1 (one_mem_one _))
    have ha_eq : a = 1 := IsFractionRing.injective (𝓞 F) F (by simpa using ha1)
    exact 𝔮.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (ha_eq ▸ ha) isUnit_one)
  obtain ⟨e, heJ, he_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  refine ⟨e, heJ, le_antisymm ((mem_fracIdeal_iff_forall_valuation_le.mp heJ) 𝔮) ?_⟩
  by_contra hlt; push Not at hlt
  apply he_not
  rw [mem_fracIdeal_iff_forall_valuation_le]
  intro 𝔮'
  change 𝔮'.valuation F e ≤ WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮'
    ((𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * J)))
  rw [FractionalIdeal.count_mul F 𝔮' h𝔮0 J.ne_zero]
  by_cases hqq : 𝔮' = 𝔮
  · subst hqq
    rw [FractionalIdeal.count_self F 𝔮',
      show -(1 + FractionalIdeal.count (K := F) 𝔮' J) =
        -(FractionalIdeal.count (K := F) 𝔮' J) - 1 by ring]
    exact withZero_le_exp_sub_one_of_lt hlt
  · have hndvd : ¬ 𝔮'.asIdeal ∣ 𝔮.asIdeal := fun hd ↦
      hqq (HeightOneSpectrum.ext
        ((𝔮.isMaximal.eq_of_le 𝔮'.isPrime.ne_top (Ideal.dvd_iff_le.mp hd)).symm))
    rw [(FractionalIdeal.count_coeIdeal_eq_zero_iff 𝔮.ne_bot).mpr hndvd, zero_add]
    exact (mem_fracIdeal_iff_forall_valuation_le.mp heJ) 𝔮'

private lemma exists_ringOfIntegers_approx_adic (𝔮 : HeightOneSpectrum (𝓞 F))
    (z : 𝔮.adicCompletion F) (hz : Valued.v z ≤ 1) :
    ∃ a : 𝓞 F, Valued.v (z - algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1 := by
  let B : Set (𝔮.adicCompletion F) := { w | Valued.v (w - z) < 1 }
  have hopen : IsOpen B := isOpen_iff_mem_nhds.mpr fun w hw ↦
    Valued.mem_nhds.mpr ⟨1, fun u hu ↦ by
      show Valued.v (u - z) < 1
      have hu' : Valued.v (u - w) < 1 := by
        simpa [Valuation.restrict_lt_iff] using hu
      rw [show u - z = (u - w) + (w - z) by ring]
      exact lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hu' hw)⟩
  have hne : B.Nonempty := ⟨z, by show Valued.v (z - z) < 1; simp⟩
  obtain ⟨y, hw⟩ := (𝔮.denseRange_algebraMap F).exists_mem_open hopen hne
  change Valued.v (algebraMap F (𝔮.adicCompletion F) y - z) < 1 at hw
  have hval (x : F) : Valued.v (algebraMap F (𝔮.adicCompletion F) x) = 𝔮.valuation F x :=
    𝔮.valuedAdicCompletion_eq_valuation' x
  have hvy : 𝔮.valuation F y ≤ 1 := by
    rw [← hval y,
      show algebraMap F (𝔮.adicCompletion F) y =
        (algebraMap F (𝔮.adicCompletion F) y - z) + z by ring]
    exact (Valued.v.map_add _ _).trans (max_le hw.le hz)
  let S : FractionalIdeal (𝓞 F)⁰ F := spanSingleton (𝓞 F)⁰ y + 1
  have h1S : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ S := le_sup_right
  have hyS : spanSingleton (𝓞 F)⁰ y ≤ S := le_sup_left
  have hS0 : S ≠ 0 := fun h0 ↦ one_ne_zero (le_antisymm (h0 ▸ h1S) bot_le)
  have hJ1 : S⁻¹ ≤ 1 := by
    calc S⁻¹ = S⁻¹ * 1 := (mul_one _).symm
      _ ≤ S⁻¹ * S := by gcongr
      _ = 1 := inv_mul_cancel₀ hS0
  have hJy : S⁻¹ * spanSingleton (𝓞 F)⁰ y ≤ 1 := by
    calc S⁻¹ * spanSingleton (𝓞 F)⁰ y ≤ S⁻¹ * S := by gcongr
      _ = 1 := inv_mul_cancel₀ hS0
  have hS_val : ∀ x ∈ S, 𝔮.valuation F x ≤ 1 := by
    intro x hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp (show x ∈ (S : Submodule (𝓞 F) F) from hx)
    obtain ⟨r₁, rfl⟩ := (mem_spanSingleton (𝓞 F)⁰).mp hx₁
    obtain ⟨r₂, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp hx₂
    rw [Algebra.smul_def]
    exact (𝔮.valuation F).map_add_le
      (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le (𝔮.valuation_le_one r₁)).trans hvy)
      (𝔮.valuation_le_one r₂)
  let mSub : Submodule (𝓞 F) F :=
    { carrier := { x : F | 𝔮.valuation F x < 1 }
      add_mem' := fun hx hy ↦ lt_of_le_of_lt ((𝔮.valuation F).map_add _ _) (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun r x hx ↦ by
        show 𝔮.valuation F (r • x) < 1; rw [Algebra.smul_def, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (𝔮.valuation_le_one r)) hx }
  have hnot_le : ¬ S⁻¹ ≤ (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) := by
    intro hle
    have hmul : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) * S :=
      (inv_mul_cancel₀ hS0).symm.le.trans (by gcongr)
    have hmul_le : ((𝔮.asIdeal : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) * (S : Submodule (𝓞 F) F) ≤ mSub := by
      rw [Submodule.mul_le]; intro u hu v hv
      obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal _).mp hu
      show 𝔮.valuation F (algebraMap (𝓞 F) F r * v) < 1; rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hS_val v hv))
        ((𝔮.valuation_lt_one_iff_mem r).mpr hr)
    have h1_lt : 𝔮.valuation F 1 < 1 :=
      hmul_le (by rw [← coeToSubmodule_mul]; exact hmul (one_mem_one _))
    rw [map_one] at h1_lt; exact lt_irrefl 1 h1_lt
  obtain ⟨b, hbJ, hb_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  obtain ⟨b₀, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp (hJ1 hbJ)
  obtain ⟨a₀, ha₀⟩ := (mem_one_iff (𝓞 F)⁰).mp
    (hJy (FractionalIdeal.mul_mem_mul hbJ (mem_spanSingleton_self _ y)))
  have hb₀_not : b₀ ∉ 𝔮.asIdeal := fun h ↦ hb_not ((mem_coeIdeal _).mpr ⟨b₀, h, rfl⟩)
  have htop : Ideal.span {b₀} ⊔ 𝔮.asIdeal = ⊤ := by
    by_contra hne
    have heq := 𝔮.isMaximal.eq_of_le hne le_sup_right
    exact hb₀_not (heq ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self b₀))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 F) ∈ Ideal.span {b₀} ⊔ 𝔮.asIdeal by rw [htop]; exact Submodule.mem_top)
  obtain ⟨c₀, rfl⟩ := Ideal.mem_span_singleton.mp hu
  have h1cb : 1 - c₀ * b₀ ∈ 𝔮.asIdeal := by
    have : 1 - c₀ * b₀ = v := by linear_combination -huv
    exact this ▸ hv
  refine ⟨c₀ * a₀, ?_⟩
  have hya : 𝔮.valuation F (y - algebraMap (𝓞 F) F (c₀ * a₀)) < 1 := by
    rw [show y - algebraMap (𝓞 F) F (c₀ * a₀) = y * algebraMap (𝓞 F) F (1 - c₀ * b₀) by
      rw [map_mul, ha₀, map_sub, map_one, map_mul]; ring, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hvy)
      ((𝔮.valuation_lt_one_iff_mem _).mpr h1cb)
  rw [show z - algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F (c₀ * a₀)) =
    -(algebraMap F (𝔮.adicCompletion F) y - z) +
      algebraMap F (𝔮.adicCompletion F) (y - algebraMap (𝓞 F) F (c₀ * a₀)) by rw [map_sub]; ring]
  exact lt_of_le_of_lt (Valued.v.map_add _ _)
    (max_lt (by rwa [Valued.v.map_neg]) (by rwa [hval]))

/-- Any `IsPUnramCuspMat` becomes `IsSplitPUnramCuspMat` after right multiplication by `E12 s`
for a suitable CRT-chosen `s : F`. -/
theorem exists_split_pUnramCuspMat_shift [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {γ : GL (Fin 2) F} (h : IsPUnramCuspMat P p 𝔫 c γ) :
    ∃ s : F, IsSplitPUnramCuspMat P p 𝔫 c (γ * E12 s) := by
  classical
  obtain ⟨hγ, M, x₁, x₂, hfac, hMint, hMdet, h10int, h10c⟩ := h
  let w : 𝔸ᶠ[𝓞 F, F]ˣ := x₂ * x₁⁻¹
  let J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := toFractionalIdeal w
  have hw_val (𝔮 : HeightOneSpectrum (𝓞 F)) :
      Valued.v ((w : 𝔸ᶠ[𝓞 F, F]) 𝔮) = WithZero.exp (-(FractionalIdeal.count (K := F) 𝔮 J)) := by
    have hlog : WithZero.log (Valued.v ((w : 𝔸ᶠ[𝓞 F, F]) 𝔮)) =
        -(FractionalIdeal.count (K := F) 𝔮 J) := by
      rw [← neg_eq_iff_eq_neg, ← adicOrd_def, ← count_coe_toFractionalIdeal w 𝔮]
    rw [← hlog, WithZero.exp_log (valued_coe_units_apply_ne_zero w 𝔮)]
  let S : Finset (HeightOneSpectrum (𝓞 F)) :=
    (finite_exponent_ne_zero 𝔫).toFinset.filter fun 𝔮 ↦
      (p : 𝓞 F) ∉ 𝔮.asIdeal ∧ Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) = 1
  have he_ex (𝔮 : HeightOneSpectrum (𝓞 F)) := exists_mem_fracIdeal_valuation_eq J 𝔮
  let e (𝔮 : HeightOneSpectrum (𝓞 F)) : F := (he_ex 𝔮).choose
  have heJ (𝔮 : HeightOneSpectrum (𝓞 F)) : e 𝔮 ∈ (J : FractionalIdeal (𝓞 F)⁰ F) :=
    (he_ex 𝔮).choose_spec.1
  have he_int (𝔮 : HeightOneSpectrum (𝓞 F)) :
      (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) ∈
        integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff w rfl).mp ((algebraMap_mem_finiteAdelicIdeal_iff J _).mpr (heJ 𝔮))
  have he_v1 (𝔮 : HeightOneSpectrum (𝓞 F)) :
      Valued.v ((((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮) = 1 := by
    rw [FiniteAdeleRing.mul_apply, map_mul, valued_coe_units_inv_apply, hw_val 𝔮,
      valued_finiteAdele_algebraMap_apply, (he_ex 𝔮).choose_spec.2,
      inv_mul_cancel₀ WithZero.exp_ne_zero]
  have ha_ex (𝔮 : HeightOneSpectrum (𝓞 F)) (h𝔮 : 𝔮 ∈ S) :
      ∃ a : 𝓞 F,
        Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮 *
          (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮 *
          algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F a) +
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮) < 1 := by
    have hM10_1 : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) = 1 :=
      (Finset.mem_filter.mp h𝔮).2.2
    let u_q : 𝔮.adicCompletion F := (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮 *
      (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮
    have hu_v : Valued.v u_q = 1 := by rw [map_mul, hM10_1, he_v1 𝔮, one_mul]
    have hu_ne : u_q ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hu_v; exact zero_ne_one hu_v
    let z_q : 𝔮.adicCompletion F := -((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮) * u_q⁻¹
    have hz_v : Valued.v z_q ≤ 1 := by
      rw [map_mul, Valued.v.map_neg, map_inv₀, hu_v, inv_one, mul_one]
      exact valued_le_one_of_int (hMint 1 1) 𝔮
    obtain ⟨a, ha⟩ := exists_ringOfIntegers_approx_adic 𝔮 z_q hz_v
    refine ⟨a, ?_⟩
    rw [show u_q * algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F a) +
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮 =
        -u_q * (z_q - algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F a)) by
      dsimp only [z_q]; field_simp [hu_ne]; ring, map_mul, Valued.v.map_neg, hu_v, one_mul]
    exact ha
  let a (𝔮 : HeightOneSpectrum (𝓞 F)) : 𝓞 F := if h𝔮 : 𝔮 ∈ S then (ha_ex 𝔮 h𝔮).choose else 0
  have hcopS : Pairwise (Function.onFun IsCoprime fun q : S ↦ q.1.asIdeal) := fun q₁ q₂ hne ↦ by
    rw [Function.onFun, Ideal.isCoprime_iff_sup_eq]
    by_contra hnt
    have h1 := q₁.1.isMaximal.eq_of_le hnt le_sup_left
    have h2 := q₂.1.isMaximal.eq_of_le hnt le_sup_right
    exact hne (Subtype.ext (HeightOneSpectrum.ext (h1.trans h2.symm)))
  have hb_ex (𝔮 : HeightOneSpectrum (𝓞 F)) :
      ∃ b : 𝓞 F, ∀ q' : S, b - (if q'.1 = 𝔮 then a 𝔮 else 0) ∈ q'.1.asIdeal :=
    Ideal.exists_forall_sub_mem_ideal (I := fun q : S ↦ q.1.asIdeal) hcopS
      (fun q' ↦ if q'.1 = 𝔮 then a 𝔮 else 0)
  let b (𝔮 : HeightOneSpectrum (𝓞 F)) : 𝓞 F := (hb_ex 𝔮).choose
  let s : F := ∑ 𝔮 ∈ S, algebraMap (𝓞 F) F (b 𝔮) * e 𝔮
  have hsJ : s ∈ (J : FractionalIdeal (𝓞 F)⁰ F) :=
    ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sum_mem fun 𝔮 _ ↦ by
      rw [← Algebra.smul_def]
      exact ((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (b 𝔮) (heJ 𝔮)
  let tA : 𝔸ᶠ[𝓞 F, F] := ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] s
  have htA_int : tA ∈ integralAdeles (𝓞 F) F :=
    (mem_finiteAdelicIdeal_iff w rfl).mp ((algebraMap_mem_finiteAdelicIdeal_iff J s).mpr hsJ)
  let Us : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := diagGL x₁ x₂ * diagEmb (E12 s) * (diagGL x₁ x₂)⁻¹
  have hUs_mat : (Us : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) = !![1, tA; 0, 1] := by
    apply Matrix.ext; intro i j
    dsimp only [Us, diagGL]; rw [TauCeti.diagGL_mul_mul_inv_apply]
    have hde : (diagEmb (E12 s) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j =
        algebraMap F 𝔸ᶠ[𝓞 F, F] ((E12 s : Matrix (Fin 2) (Fin 2) F) i j) := rfl
    rw [hde, E12_coe]
    fin_cases i <;> fin_cases j <;> simp [tA, w, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
  have hUs_int (i j : Fin 2) :
      (Us : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := by
    rw [hUs_mat]; fin_cases i <;> fin_cases j
    · exact one_mem _
    · exact htA_int
    · exact ZeroMemClass.zero_mem _
    · exact one_mem _
  have hUs_det : Us.det = 1 :=
    Units.ext <| by rw [Matrix.GeneralLinearGroup.val_det_apply, hUs_mat]; simp
  have h10_eq : ((M * Us : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hUs_mat]; simp
  have h11_eq : ((M * Us : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
      (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * tA +
        (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hUs_mat]; simp
  refine ⟨s, mul_mem hγ (E12_mem_GL2Plus s), M * Us, x₁, x₂, ?_, ?_, ?_, ?_, ?_⟩
  · rw [map_mul, hfac]; dsimp only [Us]; group
  · intro i j; rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact add_mem (mul_mem (hMint i 0) (hUs_int 0 j)) (mul_mem (hMint i 1) (hUs_int 1 j))
  · rw [map_mul, hUs_det, mul_one]; exact hMdet
  · exact ⟨h10_eq.symm ▸ h10int, by
      have : (⟨_, h10_eq.symm ▸ h10int⟩ : integralAdeles (𝓞 F) F) = ⟨_, h10int⟩ := Subtype.ext h10_eq
      rwa [this]⟩
  · intro 𝔮 hm0 h𝔮p; rw [h10_eq, h11_eq]
    by_cases hlt : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) < 1
    · exact Or.inl hlt
    · right
      have hM10_1 : Valued.v ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮) = 1 :=
        le_antisymm (valued_le_one_of_int h10int 𝔮) (not_lt.mp hlt)
      have h𝔮S : 𝔮 ∈ S := Finset.mem_filter.mpr
        ⟨(finite_exponent_ne_zero 𝔫).mem_toFinset.mpr hm0, h𝔮p, hM10_1⟩
      have htA_sub :
          Valued.v (tA 𝔮 - (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
            algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮 *
            algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F (a 𝔮))) < 1 := by
        have hdiff_s : s - algebraMap (𝓞 F) F (a 𝔮) * e 𝔮 =
            ∑ 𝔮' ∈ S, algebraMap (𝓞 F) F (b 𝔮' - (if 𝔮 = 𝔮' then a 𝔮' else 0)) * e 𝔮' := by
          dsimp only [s]; simp only [map_sub, sub_mul, Finset.sum_sub_distrib]; congr 1
          rw [Finset.sum_eq_single 𝔮 (fun 𝔮' _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd h𝔮S h)]
          simp
        have hrew : tA 𝔮 - (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
              algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮 *
              algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F (a 𝔮)) =
            ∑ 𝔮' ∈ S, (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
              algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮')) 𝔮 *
              algebraMap F (𝔮.adicCompletion F)
                (algebraMap (𝓞 F) F (b 𝔮' - (if 𝔮 = 𝔮' then a 𝔮' else 0))) := by
          let wi := ((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) 𝔮
          let fF := algebraMap F (𝔮.adicCompletion F)
          have h1 : tA 𝔮 - (wi * fF (e 𝔮)) * fF (algebraMap (𝓞 F) F (a 𝔮)) =
              wi * fF (s - algebraMap (𝓞 F) F (a 𝔮) * e 𝔮) := by
            change wi * fF s - (wi * fF (e 𝔮)) * fF (algebraMap (𝓞 F) F (a 𝔮)) = _
            rw [map_sub, map_mul]; ring
          refine h1.trans ?_
          rw [hdiff_s, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun 𝔮' _ ↦ ?_
          rw [map_mul]
          change wi * (fF _ * fF (e 𝔮')) = (wi * fF (e 𝔮')) * fF _
          ring
        rw [hrew]
        refine Valued.v.map_sum_lt one_ne_zero fun 𝔮' _ ↦ ?_
        have hval : Valued.v (algebraMap F (𝔮.adicCompletion F)
            (algebraMap (𝓞 F) F (b 𝔮' - if 𝔮 = 𝔮' then a 𝔮' else 0))) =
            𝔮.valuation F (algebraMap (𝓞 F) F (b 𝔮' - if 𝔮 = 𝔮' then a 𝔮' else 0)) :=
          𝔮.valuedAdicCompletion_eq_valuation' _
        rw [map_mul, hval]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valued_le_one_of_int (he_int 𝔮') 𝔮))
          ((𝔮.valuation_lt_one_iff_mem _).mpr ((hb_ex 𝔮').choose_spec ⟨𝔮, h𝔮S⟩))
      have hmain := (ha_ex 𝔮 h𝔮S).choose_spec
      have ha_eq : a 𝔮 = (ha_ex 𝔮 h𝔮S).choose := dite_eq_left h𝔮S
      rw [← ha_eq] at hmain
      rw [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
        show (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮 * tA 𝔮 +
            (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮 =
          (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮 *
            (tA 𝔮 - (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮 *
              algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F (a 𝔮))) +
          ((M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 𝔮 *
            (((w⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] (e 𝔮)) 𝔮 *
            algebraMap F (𝔮.adicCompletion F) (algebraMap (𝓞 F) F (a 𝔮)) +
            (M : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 𝔮) by ring]
      exact lt_of_le_of_lt (Valued.v.map_add _ _)
        (max_lt (by rw [map_mul, hM10_1, one_mul]; exact htA_sub) hmain)

end SplitShift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
