module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspSlashLattice
public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspT0GaussMul
import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsChar
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsConstHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Lib.HilbertModularForms.Eisenstein.Analytic.DepletionHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharHelpers
import Lib.HilbertModularForms.Eisenstein.Analytic.FracQuotCharSums
import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharAlgebra
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! Inner `v₀` character-sum evaluation in `cuspSlashedT0` at `k = 1` (`DK21` L955–977). -/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

section Basic
variable {F : Type} [Field F]

private def supRight0 (A : Ideal (𝓞 F)) (B : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  ⟨A ⊔ B.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero B.2 (le_antisymm (le_sup_right.trans (by simpa [Ideal.zero_eq_bot] using h0 : A ⊔ B.1 = ⊥).le) bot_le)⟩
private lemma mem_unit_mul_of_le_one {A B C D : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (h : A * B = C * D) (hD : (D : FractionalIdeal (𝓞 F)⁰ F) ≤ 1)
    {x y : F} (hx : x ∈ (A : FractionalIdeal (𝓞 F)⁰ F)) (hy : y ∈ (B : FractionalIdeal (𝓞 F)⁰ F)) : x * y ∈ (C : FractionalIdeal (𝓞 F)⁰ F) := by
  have hm : x * y ∈ ((C * D : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [← h, Units.val_mul]; exact FractionalIdeal.mul_mem_mul hx hy
  rw [Units.val_mul] at hm; exact (mul_le_of_le_one_right (FractionalIdeal.zero_le _) hD) hm
private def fracQuotMulHom {I J K L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : F)
    (hcI : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (K : FractionalIdeal (𝓞 F)⁰ F)) (hcJ : ∀ x ∈ (J : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) : fracQuot I J →+ fracQuot K L :=
  let f : ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) →ₗ[𝓞 F] ((K : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    { toFun := fun x ↦ ⟨c * x.1, hcI x.1 x.2⟩, map_add' := fun _ _ ↦ Subtype.ext (by simp [mul_add]), map_smul' := fun _ _ ↦ Subtype.ext (by simp [Algebra.smul_def]; ring) }
  (Submodule.mapQ (((J : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap _) (((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap _) f
    fun _ hx ↦ Submodule.mem_comap.mpr (Submodule.mem_comap.mpr (hcJ _ (Submodule.mem_comap.mp hx)))).toAddMonoidHom
private lemma fracQuotMulHom_apply {I J K L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : F)
    (hcI : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (K : FractionalIdeal (𝓞 F)⁰ F)) (hcJ : ∀ x ∈ (J : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F))
    (q : fracQuot I J) : fracQuotMulHom c hcI hcJ q = Submodule.Quotient.mk (⟨c * fracQuotRep q, hcI _ (Quotient.out q).2⟩ : ((K : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) := by
  (conv_lhs => rw [← Quotient.out_eq q]); rfl
private lemma fracQuotMulHom_surjective {I J K L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : F)
    (hcI : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (K : FractionalIdeal (𝓞 F)⁰ F)) (hcJ : ∀ x ∈ (J : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F))
    (hsurj : ∀ y ∈ (K : FractionalIdeal (𝓞 F)⁰ F), ∃ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), y - c * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) : Function.Surjective (fracQuotMulHom c hcI hcJ) := fun q ↦ by
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q; obtain ⟨x, hx, hsub⟩ := hsurj y hy; refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, ?_⟩
  change Submodule.Quotient.mk (⟨c * x, hcI x hx⟩ : ((K : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) = _
  rw [Submodule.Quotient.eq]; change c * x - y ∈ (L : FractionalIdeal (𝓞 F)⁰ F); rw [← neg_sub]; exact Submodule.neg_mem _ hsub
private lemma finsum_comp_surj_hom {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (φ : G →+ H) (hsurj : Function.Surjective φ) (g : H → ℂ) : (∑ᶠ x : G, g (φ x)) = (Nat.card φ.ker : ℂ) * ∑ᶠ y : H, g y := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; simp only [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ) (fun _ _ ↦ Finset.mem_univ _) (fun x ↦ g (φ x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_congr rfl fun x hx ↦ congrArg g (Finset.mem_filter.mp hx).2, Finset.sum_const, nsmul_eq_mul]
  congr 2; obtain ⟨x₀, hx₀⟩ := hsurj y; rw [Nat.card_eq_fintype_card]; symm
  exact Finset.card_bij (fun k _ ↦ k.1 + x₀) (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, AddMonoidHom.mem_ker.mp k.2, hx₀, zero_add]⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h)) (fun x hx ↦ ⟨⟨x - x₀, by simp [AddMonoidHom.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx₀]⟩, Finset.mem_univ _, sub_add_cancel x x₀⟩)
private lemma card_ker_mul_of_surj {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H] (φ : G →+ H) (hsurj : Function.Surjective φ) : Nat.card φ.ker * Nat.card H = Nat.card G := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, ← AddSubgroup.index_eq_card]; exact AddSubgroup.card_mul_index φ.ker
end Basic
section NF
variable {F : Type} [Field F] [NumberField F]
private lemma coeIdeal_le_of_dvd {A B : Ideal (𝓞 F)} (h : B ∣ A) : (A : FractionalIdeal (𝓞 F)⁰ F) ≤ (B : FractionalIdeal (𝓞 F)⁰ F) :=
  fun _ hx ↦ by rw [FractionalIdeal.mem_coeIdeal] at hx ⊢; obtain ⟨r, hr, rfl⟩ := hx; exact ⟨r, Ideal.dvd_iff_le.mp h hr, rfl⟩
private lemma fracQuot_mul_le_of_dvd (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {𝔟 𝔫 : (Ideal (𝓞 F))⁰} (h : 𝔟.1 ∣ 𝔫.1) :
    ((I * FractionalIdeal.mk0 F 𝔫 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ ((I * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, Units.val_mul, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]; exact mul_le_mul_of_nonneg_left (coeIdeal_le_of_dvd h) (FractionalIdeal.zero_le _)
private lemma fracQuot_mul_le_self (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (𝔟 : (Ideal (𝓞 F))⁰) :
    ((I * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [Units.val_mul, FractionalIdeal.coe_mk0]; exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one
private lemma cInftySet_iff_dvd_cuspC_of_dvd (P : PolarizationData F) {𝔟 𝔫 : (Ideal (𝓞 F))⁰} (h : 𝔟.1 ∣ 𝔫.1) (𝒜 : CuspRep F) : 𝒜.toCusp P 𝔫 ∈ CInftySet 𝔟 𝔫 ↔ 𝔟.1 ∣ cuspC P 𝒜 := by
  have hm : idealDiv 𝔫 𝔟 * 𝔟 = 𝔫 := by rw [mul_comm]; exact (idealDiv_spec h).symm
  (conv_lhs => rw [← hm]); exact cInftySet_iff_dvd_cuspC P (idealDiv 𝔫 𝔟) 𝔟 𝒜

private lemma fracQuotMulHom_sup_surjective {I M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A : Ideal (𝓞 F)} {B : (Ideal (𝓞 F))⁰} {c : F}
    (hprod : FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (I : FractionalIdeal (𝓞 F)⁰ F) = (M : FractionalIdeal (𝓞 F)⁰ F) * (A : FractionalIdeal (𝓞 F)⁰ F))
    (hc_B : ∀ x ∈ ((I * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ ((M * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ hc_b : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ ((M * FractionalIdeal.mk0 F (supRight0 A B) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), Function.Surjective (fracQuotMulHom c hc_b hc_B) := by
  have hc_b : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ ((M * FractionalIdeal.mk0 F (supRight0 A B) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ c) hx; rw [hprod] at hm; rw [Units.val_mul, FractionalIdeal.coe_mk0]
    exact mul_le_mul_of_nonneg_left (coeIdeal_le_of_dvd (Ideal.dvd_iff_le.mpr le_sup_left)) (FractionalIdeal.zero_le _) hm
  refine ⟨hc_b, fracQuotMulHom_surjective c hc_b hc_B fun y hy ↦ ?_⟩; rw [Units.val_mul, FractionalIdeal.coe_mk0] at hy
  have hy' : y ∈ ((M : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) * ((((supRight0 A B).1 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by rwa [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule]
  have hsplit : ∃ x₁ ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ c * (I : FractionalIdeal (𝓞 F)⁰ F), ∃ x₂ ∈ ((M * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), y = x₁ + x₂ := by
    refine Submodule.mul_induction_on hy' (fun m hm r hr ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · obtain ⟨s, hs, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hr; obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hs; rw [map_add, mul_add]
      exact ⟨_, by rw [hprod]; exact FractionalIdeal.mul_mem_mul hm ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a, ha, rfl⟩), _, by rw [Units.val_mul, FractionalIdeal.coe_mk0]; exact FractionalIdeal.mul_mem_mul hm ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b, hb, rfl⟩), rfl⟩
    · obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx; obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy; exact ⟨x₁ + y₁, Submodule.add_mem _ hx₁ hy₁, x₂ + y₂, Submodule.add_mem _ hx₂ hy₂, by ring⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hsplit
  have hx₁' : x₁ ∈ ((I : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) * ((FractionalIdeal.spanSingleton (𝓞 F)⁰ c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) := by rw [mul_comm] at hx₁; rwa [← FractionalIdeal.coeToSubmodule_mul, FractionalIdeal.mem_coeToSubmodule]
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), x₁ = c * x := by
    refine Submodule.mul_induction_on hx₁' (fun a ha b hb ↦ ?_) (fun _ _ ha hb ↦ ?_)
    · obtain ⟨s, hs⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hb; exact ⟨s • a, Submodule.smul_mem _ s ha, by rw [← hs, Algebra.smul_def, Algebra.smul_def]; ring⟩
    · obtain ⟨a, ha, rfl⟩ := ha; obtain ⟨b, hb, rfl⟩ := hb; exact ⟨a + b, Submodule.add_mem _ ha hb, by ring⟩
  exact ⟨x, hx, by simpa using hx₂⟩

private lemma exists_ideal_of_mem {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F} (hy0 : y ≠ 0) (hy : y ∈ (r : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ (I : FractionalIdeal (𝓞 F)⁰ F) = ((toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  let A := toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp (show (A : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 from by
    rw [Units.val_mul, coe_toPrincipalIdeal, Units.val_mk0, Units.val_inv_eq_inv_val]; exact (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hy) (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]))
  exact ⟨I, fun h ↦ Units.ne_zero A (by rw [← hI, h, FractionalIdeal.coeIdeal_bot]), hI⟩
private lemma mem_mul_primeIdeal0_iff {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F} (hy0 : y ≠ 0) (hy : y ∈ (r : FractionalIdeal (𝓞 F)⁰ F)) (v : HeightOneSpectrum (𝓞 F)) :
    y ∈ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ↔ FractionalIdeal.count F v ((toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
  obtain ⟨I, hI0, hI⟩ := exists_ideal_of_mem hy0 hy; rw [← hI, ne_eq, FractionalIdeal.count_coeIdeal_eq_zero_iff hI0, not_not, Ideal.dvd_iff_le]
  have hle_iff : ((toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F (primeIdeal0 v) : FractionalIdeal (𝓞 F)⁰ F) ↔ I ≤ v.asIdeal := by
    rw [← hI, FractionalIdeal.coe_mk0, primeIdeal0_val]; exact ⟨fun h x hx ↦ let ⟨s, hs, hsx⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp (h ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨x, hx, rfl⟩)); IsFractionRing.injective (𝓞 F) F hsx ▸ hs, fun h ↦ coeIdeal_le_of_dvd (Ideal.dvd_iff_le.mpr h)⟩
  rw [← hle_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hm := mul_le_mul_of_nonneg_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr h) (FractionalIdeal.zero_le ((r⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    rwa [Units.val_mul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_comm, ← Units.val_mk0 (a := y) hy0, ← coe_toPrincipalIdeal, ← Units.val_mul] at hm
  · have hm := mul_le_mul_of_nonneg_left h (FractionalIdeal.zero_le (r : FractionalIdeal (𝓞 F)⁰ F)); rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one, coe_toPrincipalIdeal, Units.val_mk0, ← Units.val_mul] at hm; exact FractionalIdeal.spanSingleton_le_iff_mem.mp hm
private lemma mem_idealsPrimeTo_iff_forall_not_mem {𝔪 : (Ideal (𝓞 F))⁰} {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F} (hy0 : y ≠ 0) (hy : y ∈ (r : FractionalIdeal (𝓞 F)⁰ F)) :
    toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪) ↔ ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔪.1 → y ∉ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]
  exact ⟨fun h v hv hm ↦ (mem_mul_primeIdeal0_iff hy0 hy v).mp hm (h v ((Modulus.mem_support_iff _ v).mpr hv)), fun h v hv ↦ by_contra fun hne ↦ h v ((Modulus.mem_support_iff _ v).mp hv) ((mem_mul_primeIdeal0_iff hy0 hy v).mpr hne)⟩
private lemma mem_mul_prodIdeal_iff {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {T : Finset (HeightOneSpectrum (𝓞 F))} {y : F} (hy : y ∈ (r : FractionalIdeal (𝓞 F)⁰ F)) :
    y ∈ ((r * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ↔ ∀ v ∈ T, y ∈ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  refine ⟨fun hyT v hv ↦ fracQuot_mul_le_of_dvd r (prime_dvd_prodIdeal_iff.mpr hv) hyT, fun hall ↦ ?_⟩; by_cases hy0 : y = 0; · subst hy0; exact FractionalIdeal.zero_mem _
  obtain ⟨I, hI0, hI⟩ := exists_ideal_of_mem hy0 hy; have hdvd : (prodIdeal T).1 ∣ I := prodIdeal_dvd_iff.mpr fun v hv ↦ by have hc := (mem_mul_primeIdeal0_iff hy0 hy v).mp (hall v hv); rwa [← hI, ne_eq, FractionalIdeal.count_coeIdeal_eq_zero_iff hI0, not_not] at hc
  have hm := mul_le_mul_of_nonneg_left (show ((toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ (FractionalIdeal.mk0 F (prodIdeal T) : FractionalIdeal (𝓞 F)⁰ F) from by rw [← hI, FractionalIdeal.coe_mk0]; exact coeIdeal_le_of_dvd hdvd) (FractionalIdeal.zero_le (r : FractionalIdeal (𝓞 F)⁰ F))
  rw [← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one, coe_toPrincipalIdeal, Units.val_mk0, ← Units.val_mul] at hm; exact FractionalIdeal.spanSingleton_le_iff_mem.mp hm
private lemma charOnFracIdeal_inducedAuxChar {𝔫₁ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) {𝔪 : (Ideal (𝓞 F))⁰}
    (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hJ1 : J ∈ idealsPrimeTo (narrowRayModulus 𝔫₁)) (hJm : J ∈ idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁ * 𝔪))) : charOnFracIdeal χ₁ J = charOnFracIdeal (inducedAuxChar χ₁ 𝔪) J := by
  have hJ0 : J ∈ idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁)) := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hJm v ((Modulus.mem_support_iff _ v).mpr (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ v).mp hv) _))
  simp only [charOnFracIdeal, hJ1, hJm, ↓reduceDIte, inducedAuxChar, MonoidHom.comp_apply, classMap_rayClassMk]
  rw [congrArg (fun f : NarrowRayClassGroup 𝔫₁ →* ℂˣ ↦ (f (rayClassMk (narrowRayModulus 𝔫₁) ⟨J, hJ1⟩) : ℂ)) (rayCharPrimFin_comp_classMap χ₁).symm, MonoidHom.comp_apply, classMap_rayClassMk]
  exact congrArg (fun z : idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁)) ↦ ((rayCharPrimFin χ₁) (rayClassMk (narrowRayModulus (finiteConductor0 χ₁)) z) : ℂ))
    (Subtype.ext ((TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion (Modulus.support_mono (narrowRayModulus_dvd_finiteConductor0 χ₁)) ⟨J, hJ1⟩).trans (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion (Modulus.support_mono (narrowRayModulus_dvd_mul (finiteConductor0 χ₁) 𝔪)) (⟨J, hJm⟩ : idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁ * 𝔪)))).symm))
end NF
section TR
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma finsum_evalSignedChar_mul_shift {I M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {𝔟 B : (Ideal (𝓞 F))⁰} (hbn : 𝔟.1 ∣ B.1) (c : F)
    (hc_b : ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ ((M * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (hc_B : ∀ x ∈ ((I * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), c * x ∈ ((M * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (hsurj : Function.Surjective (fracQuotMulHom c hc_b hc_B)) (χ : NarrowRayClassGroup B →* ℂˣ) {x₀ : F} (hx₀ : x₀ ∈ (M : FractionalIdeal (𝓞 F)⁰ F)) :
    (∑ᶠ q : fracQuot I (I * FractionalIdeal.mk0 F B), evalSignedChar χ (x₀ + c * fracQuotRep q) M⁻¹) =
      (Nat.card (fracQuotMulHom c hc_b hc_B).ker : ℂ) * ∑ᶠ h : fracQuot (M * FractionalIdeal.mk0 F 𝔟) (M * FractionalIdeal.mk0 F B), evalSignedChar χ (x₀ + fracQuotRep h) M⁻¹ := by
  have _ := finite_fracQuot (fracQuot_mul_le_self I B); have _ := finite_fracQuot (fracQuot_mul_le_of_dvd M hbn)
  rw [← finsum_comp_surj_hom (fracQuotMulHom c hc_b hc_B) hsurj (fun h ↦ evalSignedChar χ (x₀ + fracQuotRep h) M⁻¹)]; refine finsum_congr fun q ↦ ?_; rw [fracQuotMulHom_apply]
  let q' : fracQuot (M * FractionalIdeal.mk0 F 𝔟) (M * FractionalIdeal.mk0 F B) := Submodule.Quotient.mk ⟨c * fracQuotRep q, hc_b _ (Quotient.out q).2⟩
  have hs : Submodule.Quotient.mk (Quotient.out q') = q' := Quotient.out_eq q'; rw [Submodule.Quotient.eq, Submodule.mem_comap] at hs; have hs' : fracQuotRep q' - c * fracQuotRep q ∈ ((M * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := hs
  have hdiff : (x₀ + fracQuotRep q') - (x₀ + c * fracQuotRep q) ∈ ((M * FractionalIdeal.mk0 F B : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by convert hs' using 1; ring
  have hmem : x₀ + c * fracQuotRep q ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := Submodule.add_mem _ hx₀ (fracQuot_mul_le_self M 𝔟 (hc_b _ (Quotient.out q).2))
  rw [← add_sub_cancel (x₀ + c * fracQuotRep q) (x₀ + fracQuotRep q')]; exact (evalSignedChar_add_mem χ hmem hdiff).symm

open Classical in
private lemma evalSignedChar_eq_if_jSet (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (𝒜' : CuspRep F) {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {y : F} (hy : y ∈ (r : FractionalIdeal (𝓞 F)⁰ F)) :
    let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔞₁ := imprimitivePart χ₁; evalSignedChar χ₁ y r⁻¹ = if ∀ v ∈ JSet P 𝔫 𝔞₁ 𝒜', y ∉ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then evalSignedChar (inducedAuxChar χ₁ (prodIdeal (JSetCompl P 𝔫 𝔞₁ 𝒜'))) y r⁻¹ else 0 := by
  dsimp only; let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁; let J := JSet P 𝔫 𝔞₁ 𝒜'; let J_c := JSetCompl P 𝔫 𝔞₁ 𝒜'
  have ha01 : 𝔞₀ * 𝔞₁ = 𝔫₁ := (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1).symm
  have hpart : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫₁.1 ↔ v.asIdeal ∣ (𝔞₀ * prodIdeal J_c).1 ∨ v ∈ J := fun v ↦ by
    have hvn1 : v.asIdeal ∣ 𝔫₁.1 ↔ v.asIdeal ∣ 𝔞₀.1 ∨ v.asIdeal ∣ 𝔞₁.1 := by rw [← ha01, Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le]
    have hv_a1 : v.asIdeal ∣ 𝔞₁.1 → (v ∈ J ↔ v ∉ J_c) := fun hva1 ↦ by
      have hvn : v.asIdeal ∣ 𝔫.1 := dvd_mul_of_dvd_left (hva1.trans (by rw [← ha01]; exact dvd_mul_left _ _)) _
      simp only [J, J_c, JSet, JSetCompl, Finset.mem_filter, Modulus.mem_support_iff, narrowRayModulus_finitePart, hva1, true_and]; exact (cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜').not_left.symm
    have hvm : v.asIdeal ∣ (𝔞₀ * prodIdeal J_c).1 ↔ v.asIdeal ∣ 𝔞₀.1 ∨ v ∈ J_c := by rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, prime_dvd_prodIdeal_iff]
    rw [hvn1, hvm]; exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun h ↦ by by_cases hvJ : v ∈ J; exact Or.inr hvJ; exact Or.inl (Or.inr ((hv_a1 h).not_left.mp hvJ)),
      fun h ↦ h.elim (fun h ↦ h.elim Or.inl fun h ↦ Or.inr ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp h).1)) fun h ↦ Or.inr ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp h).1)⟩
  by_cases hJ_cond : ∀ v ∈ J, y ∉ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
  · rw [ite_eq_left hJ_cond]; by_cases hy0 : y = 0
    · subst hy0; have hJ_empty : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hJ_cond v hv (FractionalIdeal.zero_mem _)
      have h1 : 𝔫₁ = 1 ↔ 𝔞₀ * prodIdeal J_c = 1 := by
        refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ Subtype.ext ?_⟩
        · have hfa : 𝔞₀.1 ∣ 𝔫₁.1 := ⟨𝔞₁.1, by rw [← Submonoid.coe_mul, ha01]⟩; have hJcm : (prodIdeal J_c).1 ∣ 𝔫₁.1 := (prodIdeal_dvd_iff.mpr fun v hv ↦ by simpa [narrowRayModulus_finitePart] using (Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1).trans ⟨𝔞₀.1, by rw [mul_comm, ← Submonoid.coe_mul, ha01]⟩
          rw [h, OneMemClass.coe_one, Ideal.one_eq_top] at hfa hJcm; rw [Submonoid.coe_mul, top_le_iff.mp (Ideal.le_of_dvd hfa), top_le_iff.mp (Ideal.le_of_dvd hJcm), Ideal.mul_top, OneMemClass.coe_one, Ideal.one_eq_top]
        · by_contra hne; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (fun ht ↦ hne (ht.trans Ideal.one_eq_top.symm)); let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔫₁.2 (bot_unique (hb ▸ hle))⟩
          rcases (hpart v).mp (Ideal.dvd_iff_le.mpr hle) with hvd | hvJ; · rw [h, OneMemClass.coe_one, Ideal.one_eq_top] at hvd; exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd hvd))
          · rw [hJ_empty] at hvJ; exact Finset.notMem_empty v hvJ
      by_cases hn1 : 𝔫₁ = 1; · rw [evalSignedChar, dite_eq_left rfl, ite_eq_left hn1, evalSignedChar, dite_eq_left rfl, ite_eq_left (h1.mp hn1)]; exact charOnFracIdeal_inducedAuxChar χ₁ r⁻¹ (mem_idealsPrimeTo_one hn1 r⁻¹) (mem_idealsPrimeTo_one (h1.mp hn1) r⁻¹)
      · rw [evalSignedChar, dite_eq_left rfl, ite_eq_right hn1, evalSignedChar, dite_eq_left rfl, ite_eq_right (mt h1.mpr hn1)]
    · have hm_iff : toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫₁) ↔ toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus (𝔞₀ * prodIdeal J_c)) := by
        rw [mem_idealsPrimeTo_iff_forall_not_mem hy0 hy, mem_idealsPrimeTo_iff_forall_not_mem hy0 hy]; exact ⟨fun h v hv ↦ h v ((hpart v).mpr (Or.inl hv)), fun h v hv ↦ ((hpart v).mp hv).elim (h v) (hJ_cond v)⟩
      by_cases hA : toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫₁)
      · rw [evalSignedChar, dite_eq_right hy0, evalSignedChar, dite_eq_right hy0, charOnFracIdeal_inducedAuxChar χ₁ _ hA (hm_iff.mp hA)]; congr 1; exact Finset.prod_congr rfl fun w _ ↦ by rw [inducedAuxChar, charSign_comp_classMap, charSign_rayCharPrimFin]
      · rw [evalSignedChar, dite_eq_right hy0, evalSignedChar, dite_eq_right hy0, charOnFracIdeal, dite_eq_right hA, charOnFracIdeal, dite_eq_right (mt hm_iff.mpr hA), mul_zero, mul_zero]
  · rw [ite_eq_right hJ_cond]; push Not at hJ_cond; obtain ⟨v, hvJ, hvy⟩ := hJ_cond; have hv_n1 : v.asIdeal ∣ 𝔫₁.1 := (hpart v).mpr (Or.inr hvJ); have hn1_ne : 𝔫₁ ≠ 1 := fun h ↦ v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa [h, Ideal.one_eq_top] using hv_n1)))
    by_cases hy0 : y = 0; · rw [evalSignedChar, dite_eq_left hy0, ite_eq_right hn1_ne]
    · have hA : toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∉ idealsPrimeTo (narrowRayModulus 𝔫₁) := fun hm ↦ (mem_idealsPrimeTo_iff_forall_not_mem hy0 hy).mp hm v hv_n1 hvy; rw [evalSignedChar, dite_eq_right hy0, charOnFracIdeal, dite_eq_right hA, mul_zero]

private lemma evalSignedChar_inducedAuxChar_add_mem {𝔫₁ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (J_c : Finset (HeightOneSpectrum (𝓞 F))) {𝔟 : (Ideal (𝓞 F))⁰}
    (hₐ₀ : (finiteConductor0 χ₁).1 ∣ 𝔟.1) (hJc : ∀ v ∈ J_c, v.asIdeal ∣ 𝔟.1) {r : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x₀ z : F} (hx₀ : x₀ ∈ (r : FractionalIdeal (𝓞 F)⁰ F))
    (hz : z ∈ ((r * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) : evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) (x₀ + z) r⁻¹ = evalSignedChar (inducedAuxChar χ₁ (prodIdeal J_c)) x₀ r⁻¹ := by
  classical
  let 𝔪 := finiteConductor0 χ₁ * prodIdeal J_c; let χs := inducedAuxChar χ₁ (prodIdeal J_c); have hxz_r : x₀ + z ∈ (r : FractionalIdeal (𝓞 F)⁰ F) := Submodule.add_mem _ hx₀ (fracQuot_mul_le_self r 𝔟 hz)
  have hzv : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔪.1 → z ∈ ((r * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun v hv ↦ by
    rw [Submonoid.coe_mul, Ideal.dvd_iff_le, v.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, prime_dvd_prodIdeal_iff] at hv; exact fracQuot_mul_le_of_dvd r (by simpa [primeIdeal0_val] using hv.elim (·.trans hₐ₀) (hJc v)) hz
  by_cases hm1 : 𝔪 = 1; · rw [evalSignedChar_one_eq hm1 χs _ hxz_r, evalSignedChar_one_eq hm1 χs _ hx₀]
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (fun ht ↦ hm1 (Subtype.ext (ht.trans Ideal.one_eq_top.symm))); let v₀ : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔪.2 (bot_unique (hb ▸ hle))⟩; have hv₀ : v₀.asIdeal ∣ 𝔪.1 := Ideal.dvd_iff_le.mpr hle
  by_cases hx₀0 : x₀ = 0
  · subst hx₀0; by_cases hz0 : z = 0; · simp [hz0]
    have hnot : toPrincipalIdeal (𝓞 F) F (Units.mk0 (0 + z) (by simpa using hz0)) * r⁻¹ ∉ idealsPrimeTo (narrowRayModulus 𝔪) := fun hm ↦ (mem_idealsPrimeTo_iff_forall_not_mem (by simpa using hz0) hxz_r).mp hm v₀ hv₀ (by simpa using hzv v₀ hv₀)
    rw [evalSignedChar, dite_eq_right (by simpa using hz0), charOnFracIdeal, dite_eq_right hnot, mul_zero, evalSignedChar, dite_eq_left rfl, ite_eq_right hm1]
  by_cases hxz0 : x₀ + z = 0
  · have hnot : toPrincipalIdeal (𝓞 F) F (Units.mk0 x₀ hx₀0) * r⁻¹ ∉ idealsPrimeTo (narrowRayModulus 𝔪) := fun hm ↦ (mem_idealsPrimeTo_iff_forall_not_mem hx₀0 hx₀).mp hm v₀ hv₀ (by rw [eq_neg_of_add_eq_zero_left hxz0]; exact Submodule.neg_mem _ (hzv v₀ hv₀))
    rw [evalSignedChar, dite_eq_left hxz0, ite_eq_right hm1, evalSignedChar, dite_eq_right hx₀0, charOnFracIdeal, dite_eq_right hnot, mul_zero]
  have hiff : toPrincipalIdeal (𝓞 F) F (Units.mk0 (x₀ + z) hxz0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪) ↔ toPrincipalIdeal (𝓞 F) F (Units.mk0 x₀ hx₀0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪) := by
    rw [mem_idealsPrimeTo_iff_forall_not_mem hxz0 hxz_r, mem_idealsPrimeTo_iff_forall_not_mem hx₀0 hx₀]; exact forall₂_congr fun v hv ↦ not_congr ⟨fun h ↦ by have h1 := Submodule.sub_mem _ h (hzv v hv); rw [add_sub_cancel_right] at h1; exact h1, fun h ↦ Submodule.add_mem _ h (hzv v hv)⟩
  by_cases hx_mem : toPrincipalIdeal (𝓞 F) F (Units.mk0 x₀ hx₀0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪)
  · have h_prim : ∀ {y : F} (hy0 : y ≠ 0), toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔪) → evalSignedChar χs y r⁻¹ = evalSignedChar (rayCharPrimFin χ₁) y r⁻¹ := fun {y} hy0 hym ↦ by
      have hy0' : toPrincipalIdeal (𝓞 F) F (Units.mk0 y hy0) * r⁻¹ ∈ idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁)) := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mpr fun v hv ↦ TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hym v ((Modulus.mem_support_iff _ v).mpr (dvd_mul_of_dvd_left ((Modulus.mem_support_iff _ v).mp hv) _))
      simp only [evalSignedChar, hy0, ↓reduceDIte, charOnFracIdeal, hy0', ↓reduceDIte, χs, inducedAuxChar, MonoidHom.comp_apply, classMap_rayClassMk]; rw [dite_eq_left hym]; congr 1
      · exact Finset.prod_congr rfl fun w _ ↦ by rw [charSign_comp_classMap]
      · exact congrArg (fun z : idealsPrimeTo (narrowRayModulus (finiteConductor0 χ₁)) ↦ ((rayCharPrimFin χ₁) (rayClassMk (narrowRayModulus (finiteConductor0 χ₁)) z) : ℂ)) (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
    rw [h_prim hxz0 (hiff.mpr hx_mem), h_prim hx₀0 hx_mem]; exact evalSignedChar_add_mem (rayCharPrimFin χ₁) hx₀ (fracQuot_mul_le_of_dvd r hₐ₀ hz)
  · rw [evalSignedChar, dite_eq_right hxz0, evalSignedChar, dite_eq_right hx₀0, charOnFracIdeal, dite_eq_right (mt hiff.mp hx_mem), charOnFracIdeal, dite_eq_right hx_mem, mul_zero, mul_zero]

private lemma cuspT0_v0_sum_n1 (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ) (𝒜' : CuspRep F) (hg : cuspG P 𝔫₂ 𝒜' = 1) (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {x₀ : F} (hx₀ : x₀ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F)) :
    let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔞₀ := finiteConductor0 χ₁; let 𝔞₁ := imprimitivePart χ₁; let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹
    (∑ᶠ q₁ : fracQuot M₂' (M₂' * FractionalIdeal.mk0 F 𝔫₁), evalSignedChar χ₁ (x₀ - fracQuotRep q₁ * (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0) 𝔯⁻¹) =
      deltaCInfty P 𝔞₀ 𝔫 𝒜' * (Ideal.absNorm 𝔫₁.1 : ℂ) * (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * evalSignedChar (inducedAuxChar χ₁ (prodIdeal (JSetCompl P 𝔫 𝔞₁ 𝒜'))) x₀ 𝔯⁻¹ := by
  classical
  dsimp only; set 𝔫 := 𝔫₁ * 𝔫₂; set 𝔞₀ := finiteConductor0 χ₁; set 𝔞₁ := imprimitivePart χ₁; set M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹; set γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0
  have hmc_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ (-γ) * (M₂' : FractionalIdeal (𝓞 F)⁰ F) = (𝔯 : FractionalIdeal (𝓞 F)⁰ F) * (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show M₂' = 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ by simp [M₂', hg], spanSingleton_neg_eq, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, cuspC_coe_eq]; change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * _ = _; ring
  have hc_n1 : ∀ x ∈ ((M₂' * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), -γ * x ∈ ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
    have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ (-γ)) hx; rw [Units.val_mul, ← mul_assoc (FractionalIdeal.spanSingleton (𝓞 F)⁰ (-γ)), hmc_eq, mul_assoc, mul_comm (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F), ← mul_assoc, ← Units.val_mul] at hm
    exact mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one hm
  obtain ⟨hc_b, hφ_surj⟩ := fracQuotMulHom_sup_surjective (A := cuspC P 𝒜') (B := 𝔫₁) hmc_eq hc_n1; let 𝔟 := supRight0 (cuspC P 𝒜') 𝔫₁; have hbn1 : 𝔟.1 ∣ 𝔫₁.1 := Ideal.dvd_iff_le.mpr le_sup_right
  have _ := finite_fracQuot (fracQuot_mul_le_self M₂' 𝔫₁); have _ := finite_fracQuot (fracQuot_mul_le_of_dvd 𝔯 hbn1)
  have hsum_φ := finsum_evalSignedChar_mul_shift hbn1 (-γ) hc_b hc_n1 hφ_surj χ₁ hx₀; simp_rw [neg_mul, ← sub_eq_add_neg, mul_comm γ] at hsum_φ
  have ha0_n : 𝔞₀.1 ∣ 𝔫.1 := dvd_mul_of_dvd_left (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1 _
  by_cases hinf : 𝒜'.toCusp P 𝔫 ∈ CInftySet 𝔞₀ 𝔫
  · rw [show deltaCInfty P 𝔞₀ 𝔫 𝒜' = 1 by simp [deltaCInfty, hinf], one_mul, hsum_φ]
    have ha01 : 𝔞₀ * 𝔞₁ = 𝔫₁ := (idealDiv_spec (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1).symm; have ha1_n1 : 𝔞₁.1 ∣ 𝔫₁.1 := ⟨𝔞₀.1, by rw [mul_comm, ← Submonoid.coe_mul, ha01]⟩
    have ha0_b : 𝔞₀.1 ∣ 𝔟.1 := Ideal.dvd_iff_le.mpr (sup_le (Ideal.le_of_dvd ((cInftySet_iff_dvd_cuspC_of_dvd P ha0_n 𝒜').mp hinf)) (Ideal.le_of_dvd (Modulus.dvd_iff.mp (RayClassCharacter.conductor_dvd χ₁)).1))
    let 𝔠 := idealDiv 𝔫₁ 𝔟; have hbc_eq : 𝔟 * 𝔠 = 𝔫₁ := (idealDiv_spec hbn1).symm
    have hcard_H : Nat.card (fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁)) = Ideal.absNorm 𝔠.1 := by rw [show 𝔯 * FractionalIdeal.mk0 F 𝔫₁ = (𝔯 * FractionalIdeal.mk0 F 𝔟) * FractionalIdeal.mk0 F 𝔠 from by rw [← hbc_eq]; exact Units.ext (by simp [Units.val_mul, mul_assoc])]; exact card_fracQuot_mul (𝔯 * FractionalIdeal.mk0 F 𝔟) 𝔠
    have hcard_ker : (Nat.card (fracQuotMulHom (-γ) hc_b hc_n1).ker : ℂ) = (Ideal.absNorm 𝔟.1 : ℂ) := by
      have hcg := card_ker_mul_of_surj (fracQuotMulHom (-γ) hc_b hc_n1) hφ_surj; rw [card_fracQuot_mul, hcard_H] at hcg; exact congrArg Nat.cast (mul_right_cancel₀ (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr 𝔠.2) (by rw [hcg, ← hbc_eq, Submonoid.coe_mul, map_mul]))
    let J := JSet P 𝔫 𝔞₁ 𝒜'; let J_c := JSetCompl P 𝔫 𝔞₁ 𝒜'; let χs := inducedAuxChar χ₁ (prodIdeal J_c)
    have hJc_b : ∀ v ∈ J_c, v.asIdeal ∣ 𝔟.1 := fun v hv ↦ by have hvn1 : v.asIdeal ∣ 𝔫₁.1 := ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1).trans ha1_n1; exact Ideal.dvd_iff_le.mpr (sup_le (Ideal.le_of_dvd ((cInftySet_iff_dvd_cuspC_of_dvd P (dvd_mul_of_dvd_left hvn1 _) 𝒜').mp (Finset.mem_filter.mp hv).2)) (Ideal.le_of_dvd hvn1))
    have hJ_not_b : ∀ v ∈ J, ¬ v.asIdeal ∣ 𝔟.1 := fun v hv hvb ↦ by have hvn : v.asIdeal ∣ 𝔫.1 := dvd_mul_of_dvd_left (((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1).trans ha1_n1) _; exact (cInftySet_iff_not_c0Set_primeIdeal0 P hvn 𝒜').mp ((cInftySet_iff_dvd_cuspC_of_dvd P hvn 𝒜').mpr (hvb.trans (Ideal.dvd_iff_le.mpr le_sup_left))) (Finset.mem_filter.mp hv).2
    have hJ_n1 : (prodIdeal J).1 ∣ 𝔫₁.1 := prodIdeal_dvd_iff.mpr fun v hv ↦ ((Modulus.mem_support_iff _ v).mp (Finset.mem_filter.mp hv).1).trans ha1_n1
    have hT_term : ∀ T ∈ J.powerset, (∑ᶠ h : fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁), if x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then (-1 : ℂ) ^ T.card * evalSignedChar χs (x₀ + fracQuotRep h) 𝔯⁻¹ else 0) =
        (-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹ * ((Ideal.absNorm 𝔠.1 : ℂ) * (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹) := fun T hT ↦ by
      have hT_sub : T ⊆ J := Finset.mem_powerset.mp hT; have hc1 : ∀ x ∈ ((𝔯 * FractionalIdeal.mk0 F 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), (1 : F) * x ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by simpa using fracQuot_mul_le_self 𝔯 𝔟 hx
      have hc2 : ∀ x ∈ ((𝔯 * FractionalIdeal.mk0 F 𝔫₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), (1 : F) * x ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by simpa using fracQuot_mul_le_of_dvd 𝔯 ((prodIdeal_dvd_prodIdeal hT_sub).trans hJ_n1) hx
      let πT := fracQuotMulHom (1 : F) hc1 hc2
      have hπT_surj : Function.Surjective πT := fracQuotMulHom_surjective (1 : F) hc1 hc2 fun y hy ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp (isCoprime_prodIdeal fun v hv ↦ hJ_not_b v (hT_sub hv)); have hab' : (a : F) + (b : F) = 1 := by exact_mod_cast hab
        have hy_eq : (a : F) * y + (b : F) * y = y := by linear_combination y * hab'
        exact ⟨(a : F) * y, (by rw [Units.val_mul, FractionalIdeal.coe_mk0, mul_comm (a : F) y]; exact FractionalIdeal.mul_mem_mul hy ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a, ha, rfl⟩)), (by rw [one_mul, show y - (a : F) * y = (b : F) * y by linear_combination -hy_eq, Units.val_mul, FractionalIdeal.coe_mk0, mul_comm (b : F) y]; exact FractionalIdeal.mul_mem_mul hy ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨b, hb, rfl⟩))⟩
      have _ := finite_fracQuot (fracQuot_mul_le_self 𝔯 (prodIdeal T)); let q₀ : fracQuot 𝔯 (𝔯 * FractionalIdeal.mk0 F (prodIdeal T)) := Submodule.Quotient.mk ⟨-x₀, Submodule.neg_mem _ hx₀⟩
      have hterm_eq : ∀ h : fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁), (if x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then (-1 : ℂ) ^ T.card * evalSignedChar χs (x₀ + fracQuotRep h) 𝔯⁻¹ else 0) = (if πT h = q₀ then (1 : ℂ) else 0) * ((-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹) := fun h ↦ by
        have hmem_iff : x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ↔ πT h = q₀ := by rw [fracQuotMulHom_apply]; dsimp only [q₀]; rw [Submodule.Quotient.eq, Submodule.mem_comap]; change _ ↔ (1 : F) * fracQuotRep h - (-x₀) ∈ _; rw [one_mul, sub_neg_eq_add, add_comm]; exact Iff.rfl
        rw [hmem_iff]; split_ifs with heq
        · rw [one_mul]; exact congrArg ((-1 : ℂ) ^ T.card * ·) (evalSignedChar_inducedAuxChar_add_mem χ₁ J_c ha0_b hJc_b hx₀ (Quotient.out h).2)
        · rw [zero_mul]
      let _ := Fintype.ofFinite (fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁)); let _ := Fintype.ofFinite (fracQuot 𝔯 (𝔯 * FractionalIdeal.mk0 F (prodIdeal T)))
      rw [finsum_congr hterm_eq, finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, finsum_comp_surj_hom πT hπT_surj (fun y ↦ if y = q₀ then (1 : ℂ) else 0), finsum_eq_sum_of_fintype, Finset.sum_ite_eq' Finset.univ q₀ (fun _ ↦ (1 : ℂ))]
      simp only [Finset.mem_univ, ↓reduceIte, mul_one]; have hcg := card_ker_mul_of_surj πT hπT_surj; rw [hcard_H, card_fracQuot_mul] at hcg; have hT_ne : (Ideal.absNorm (prodIdeal T).1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (prodIdeal T).2)
      have hker_eq : (Nat.card πT.ker : ℂ) = (Ideal.absNorm 𝔠.1 : ℂ) * (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hT_ne).mpr (by exact_mod_cast hcg); rw [hker_eq]; ring
    have hsieve : ∀ h : fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁), evalSignedChar χ₁ (x₀ + fracQuotRep h) 𝔯⁻¹ = ∑ T ∈ J.powerset, if x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then (-1 : ℂ) ^ T.card * evalSignedChar χs (x₀ + fracQuotRep h) 𝔯⁻¹ else 0 := fun h ↦ by
      have hy_r : x₀ + fracQuotRep h ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.add_mem _ hx₀ (fracQuot_mul_le_self 𝔯 𝔟 (Quotient.out h).2); rw [evalSignedChar_eq_if_jSet P (𝔫₂ := 𝔫₂) χ₁ 𝒜' hy_r]
      let J_y := J.filter fun v ↦ x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)
      have hfilt : J.powerset.filter (fun T ↦ x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) = J_y.powerset := by ext T; simp only [Finset.mem_filter, Finset.mem_powerset, mem_mul_prodIdeal_iff hy_r, J_y, Finset.subset_iff]; exact ⟨fun ⟨h1, h2⟩ v hv ↦ ⟨h1 hv, h2 v hv⟩, fun h' ↦ ⟨fun v hv ↦ (h' hv).1, fun v hv ↦ (h' hv).2⟩⟩
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, sum_powerset_neg_one_pow]
      have hJ_empty : J_y = ∅ ↔ ∀ v ∈ J, x₀ + fracQuotRep h ∉ ((𝔯 * FractionalIdeal.mk0 F (primeIdeal0 v) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by simp only [J_y, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, not_and]
      simp only [hJ_empty]; split_ifs
      · rw [one_mul]
      · simp
    let _ := Fintype.ofFinite (fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁))
    have hT_sum : ∀ T ∈ J.powerset, (∑ h : fracQuot (𝔯 * FractionalIdeal.mk0 F 𝔟) (𝔯 * FractionalIdeal.mk0 F 𝔫₁), if x₀ + fracQuotRep h ∈ ((𝔯 * FractionalIdeal.mk0 F (prodIdeal T) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) then (-1 : ℂ) ^ T.card * evalSignedChar χs (x₀ + fracQuotRep h) 𝔯⁻¹ else 0) = (-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹ * ((Ideal.absNorm 𝔠.1 : ℂ) * (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹) := fun T hT ↦ (finsum_eq_sum_of_fintype _).symm.trans (hT_term T hT)
    rw [hcard_ker, finsum_congr hsieve, finsum_eq_sum_of_fintype, Finset.sum_comm, Finset.sum_congr rfl hT_sum]
    have hprod_norm : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹ = ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℂ)⁻¹ := fun T ↦ by induction T using Finset.induction_on with | empty => simp [prodIdeal] | @insert a s ha ih => rw [prodIdeal_insert ha, Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_inv, Finset.prod_insert ha, ih]; rfl
    have hJ_prod : (∑ T ∈ J.powerset, (-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹ * ((Ideal.absNorm 𝔠.1 : ℂ) * (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹)) = (Ideal.absNorm 𝔠.1 : ℂ) * evalSignedChar χs x₀ 𝔯⁻¹ * ∏ v ∈ J, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹) := by
      have h1 : ∀ T : Finset (HeightOneSpectrum (𝓞 F)), (-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹ * ((Ideal.absNorm 𝔠.1 : ℂ) * (Ideal.absNorm (prodIdeal T).1 : ℂ)⁻¹) = (Ideal.absNorm 𝔠.1 : ℂ) * evalSignedChar χs x₀ 𝔯⁻¹ * ∏ v ∈ T, (-(Ideal.absNorm v.asIdeal : ℂ)⁻¹) := fun T ↦ by
        rw [hprod_norm, show (-1 : ℂ) ^ T.card * evalSignedChar χs x₀ 𝔯⁻¹ * ((Ideal.absNorm 𝔠.1 : ℂ) * ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℂ)⁻¹) = (Ideal.absNorm 𝔠.1 : ℂ) * evalSignedChar χs x₀ 𝔯⁻¹ * ((-1 : ℂ) ^ T.card * ∏ v ∈ T, (Ideal.absNorm v.asIdeal : ℂ)⁻¹) by ring, ← Finset.prod_const, ← Finset.prod_mul_distrib]; simp only [neg_mul, one_mul]
      simp_rw [h1, ← Finset.mul_sum, ← Finset.prod_one_add, ← sub_eq_add_neg]
    have hbc_norm : (Ideal.absNorm 𝔟.1 : ℂ) * (Ideal.absNorm 𝔠.1 : ℂ) = (Ideal.absNorm 𝔫₁.1 : ℂ) := by exact_mod_cast (by rw [← map_mul, ← Submonoid.coe_mul, hbc_eq] : Ideal.absNorm 𝔟.1 * Ideal.absNorm 𝔠.1 = Ideal.absNorm 𝔫₁.1)
    rw [hJ_prod, show (Ideal.absNorm 𝔟.1 : ℂ) * ((Ideal.absNorm 𝔠.1 : ℂ) * evalSignedChar χs x₀ 𝔯⁻¹ * ∏ v ∈ J, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) = ((Ideal.absNorm 𝔟.1 : ℂ) * (Ideal.absNorm 𝔠.1 : ℂ)) * (∏ v ∈ J, ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) * evalSignedChar χs x₀ 𝔯⁻¹ by ring, hbc_norm]
  · rw [show deltaCInfty P 𝔞₀ 𝔫 𝒜' = 0 by simp [deltaCInfty, hinf], zero_mul, zero_mul, zero_mul, hsum_φ, finsum_evalSignedChar_coset_eq_zero hbn1 χ₁ (fun hd ↦ hinf ((cInftySet_iff_dvd_cuspC_of_dvd P ha0_n 𝒜').mpr (hd.trans (Ideal.dvd_iff_le.mpr le_sup_left)))) 𝔯 hx₀, mul_zero]

/-- Exact evaluation of the inner `v₀` character sum in `cuspSlashedT0` at `k = 1`
(`DK21` L955–977). -/
theorem cuspT0_v0_sum_eval (P : PolarizationData F)
    {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰} (χ₁ : NarrowRayClassGroup 𝔫₁ →* ℂˣ)
    (χ₂ : NarrowRayClassGroup 𝔫₂ →* ℂˣ) (hprim : IsFinitePrimitive χ₂)
    (hcop : IsCoprime 𝔫₁.1 𝔫₂.1) (𝒜' : CuspRep F) (hdet : 𝒜'.mat.det = 1)
    (hβ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1) ∈
      (periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (hδ : ((𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1) ∈
      (FractionalIdeal.mk0 F 𝔫₂ * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜'))⁻¹ :
        FractionalIdeal (𝓞 F)⁰ F))
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {u₀ : F}
    (hu₀ : u₀ ∈ (𝔯 * cuspB P 𝒜' * FractionalIdeal.mk0 F (cuspG P 𝔫₂ 𝒜') *
      (FractionalIdeal.mk0 F 𝔫₂)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) :
    let 𝔫 := 𝔫₁ * 𝔫₂
    let 𝔞₀ := finiteConductor0 χ₁
    let 𝔞₁ := imprimitivePart χ₁
    let 𝔤 := cuspG P 𝔫₂ 𝒜'
    let M₂' := 𝔯 * periodIdeal P 𝒜'.cl * (cuspB P 𝒜')⁻¹ * (FractionalIdeal.mk0 F 𝔤)⁻¹
    let L₂' := M₂' * FractionalIdeal.mk0 F 𝔫
    let α : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0
    let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1
    let γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0
    let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
    (∑ᶠ q₂ : fracQuot M₂' L₂',
      evalSignedChar χ₁ (u₀ * δ - fracQuotRep q₂ * γ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (u₀ * β - fracQuotRep q₂ * α)
          (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹)) =
      deltaCInfty P 𝔞₀ 𝔫 𝒜' * deltaC0 P 𝔫₂ 𝔫 𝒜' *
        (Ideal.absNorm 𝔫₁.1 : ℂ) * (Ideal.absNorm 𝔫₂.1 : ℂ) *
        (∏ v ∈ JSet P 𝔫 𝔞₁ 𝒜', ((1 : ℂ) - (Ideal.absNorm v.asIdeal : ℂ)⁻¹)) *
        evalSignedChar (inducedAuxChar χ₁ (prodIdeal (JSetCompl P 𝔫 𝔞₁ 𝒜'))) (u₀ * δ) 𝔯⁻¹ *
        evalSignedChar χ₂⁻¹ (u₀ * β)
          (FractionalIdeal.mk0 F 𝔫₂ * (periodIdeal P 𝒜'.cl)⁻¹ * 𝔯⁻¹) := by
  classical
  dsimp only; let _ := hdet; let 𝔫 := 𝔫₁ * 𝔫₂; let 𝔤 := cuspG P 𝔫₂ 𝒜'; let Per := periodIdeal P 𝒜'.cl; let B := cuspB P 𝒜'; let G := FractionalIdeal.mk0 F 𝔤; let N₁ := FractionalIdeal.mk0 F 𝔫₁; let N₂ := FractionalIdeal.mk0 F 𝔫₂
  let M₁' := 𝔯 * B * G * N₂⁻¹; let M₂' := 𝔯 * Per * B⁻¹ * G⁻¹; let I₂ := 𝔯 * Per * N₂⁻¹; let α : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 0; let β : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 0 1; let γ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 0; let δ : F := (𝒜'.mat : Matrix (Fin 2) (Fin 2) F) 1 1
  have hI₂_inv : N₂ * Per⁻¹ * 𝔯⁻¹ = I₂⁻¹ := (by simp [I₂]; ac_rfl); have hN₂G_le1 : ((N₂ * G⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by rw [Units.val_mul]; exact (mul_le_mul_of_nonneg_right (show (N₂ : FractionalIdeal (𝓞 F)⁰ F) ≤ (G : FractionalIdeal (𝓞 F)⁰ F) from by dsimp only [N₂, G]; rw [FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0]; exact coeIdeal_le_of_dvd (Ideal.dvd_iff_le.mpr le_sup_left)) (FractionalIdeal.zero_le _)).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hα : α ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a ≤ (B : FractionalIdeal (𝓞 F)⁰ F)) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ 𝒜'.a); have hCG : (cuspC P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) ≤ (G : FractionalIdeal (𝓞 F)⁰ F) := by dsimp only [G]; rw [FractionalIdeal.coe_mk0]; exact coeIdeal_le_of_dvd (Ideal.dvd_iff_le.mpr le_sup_right)
  have hγ : γ ∈ ((G * B * Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 := mul_le_mul_of_nonneg_right hCG (FractionalIdeal.zero_le ((B * Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)); rw [cuspC_coe_eq] at h1
    refine FractionalIdeal.spanSingleton_le_iff_mem.mp (le_trans (le_of_eq ?_) (h1.trans_eq (by simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring)))
    have hPB : ((Per : FractionalIdeal (𝓞 F)⁰ F) * (Per⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)) * (((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) * B) = 1 := by rw [← Units.val_mul, mul_inv_cancel, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c = _; (conv_lhs => rw [← mul_one (FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c), ← hPB]); dsimp only [Per, B]; simp only [Units.val_mul, Units.val_inv_eq_inv_val]; ring
  have eM₁δ : M₁' * (N₂ * B⁻¹ * G⁻¹) = 𝔯 * 1 := (by rw [show M₁' * (N₂ * B⁻¹ * G⁻¹) = 𝔯 * (B * B⁻¹) * (G * G⁻¹) * (N₂⁻¹ * N₂) by dsimp [M₁']; ac_rfl]; simp)
  have eM₂γ : M₂' * (G * B * Per⁻¹) = 𝔯 * 1 := (by rw [show M₂' * (G * B * Per⁻¹) = 𝔯 * (Per * Per⁻¹) * (B⁻¹ * B) * (G⁻¹ * G) by dsimp [M₂']; ac_rfl]; simp)
  have eM₁β : M₁' * (Per * B⁻¹ * G⁻¹) = I₂ * 1 := (by rw [show M₁' * (Per * B⁻¹ * G⁻¹) = I₂ * (B * B⁻¹) * (G * G⁻¹) by dsimp [M₁', I₂]; ac_rfl]; simp); have eM₂α : M₂' * B = I₂ * (N₂ * G⁻¹) := by rw [show M₂' * B = 𝔯 * Per * G⁻¹ * (B⁻¹ * B) by dsimp [M₂']; ac_rfl, show I₂ * (N₂ * G⁻¹) = 𝔯 * Per * G⁻¹ * (N₂⁻¹ * N₂) by dsimp [I₂]; ac_rfl, inv_mul_cancel, inv_mul_cancel]
  have huδ : u₀ * δ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := mem_unit_mul_of_le_one eM₁δ le_rfl hu₀ hδ; have huβ : u₀ * β ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := mem_unit_mul_of_le_one eM₁β le_rfl hu₀ hβ
  have hvγ_mem : ∀ {K : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {v : F}, v ∈ ((M₂' * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → v * γ ∈ ((𝔯 * K : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun {K v} hv ↦ mem_unit_mul_of_le_one (by rw [mul_right_comm, eM₂γ, mul_one, mul_one]) le_rfl hv hγ
  have hvα_mem : ∀ {v : F}, v ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) → v * α ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := fun hv ↦ mem_unit_mul_of_le_one eM₂α hN₂G_le1 hv hα
  have hmk_n : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = N₁ * N₂ := Units.ext (by simp [N₁, N₂, FractionalIdeal.coe_mk0])
  have hf_inv : ∀ x y : F, x ∈ (M₂' : FractionalIdeal (𝓞 F)⁰ F) → y ∈ ((M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) →
      evalSignedChar χ₁ (u₀ * δ - (x + y) * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (u₀ * β - (x + y) * α) (N₂ * Per⁻¹ * 𝔯⁻¹) = evalSignedChar χ₁ (u₀ * δ - x * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (u₀ * β - x * α) (N₂ * Per⁻¹ * 𝔯⁻¹) := fun x y hx hy ↦ by
    have hy_n1 : -y * γ ∈ ((𝔯 * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by have hsub := Submodule.neg_mem _ (hvγ_mem hy); rw [← neg_mul] at hsub; exact fracQuot_mul_le_of_dvd 𝔯 (by simp) hsub
    have hy_n2 : -y * α ∈ ((I₂ * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      have hy' : y ∈ ((M₂' * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hmk_n, mul_comm N₁ N₂, ← mul_assoc] at hy; exact fracQuot_mul_le_self (M₂' * N₂) 𝔫₁ hy
      have hsub := Submodule.neg_mem _ (mem_unit_mul_of_le_one (C := I₂ * N₂) (by rw [mul_right_comm, eM₂α]; ac_rfl) hN₂G_le1 hy' hα); rwa [← neg_mul] at hsub
    rw [show u₀ * δ - (x + y) * γ = (u₀ * δ - x * γ) + (-y * γ) by ring, evalSignedChar_add_mem χ₁ (Submodule.sub_mem _ huδ (by simpa using hvγ_mem (K := 1) (by simpa using hx))) hy_n1, hI₂_inv, show u₀ * β - (x + y) * α = (u₀ * β - x * α) + (-y * α) by ring, evalSignedChar_add_mem χ₂⁻¹ (Submodule.sub_mem _ huβ (hvα_mem hx)) hy_n2]
  rw [finsum_fracQuot_mul_eq_double M₂' 𝔫₁ 𝔫₂ (fun v₀ ↦ evalSignedChar χ₁ (u₀ * δ - v₀ * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (u₀ * β - v₀ * α) (N₂ * Per⁻¹ * 𝔯⁻¹)) hf_inv]
  have houter_pull : ∀ q₁ : fracQuot M₂' (M₂' * N₁), (∑ᶠ q₂ : fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ₁ (u₀ * δ - (fracQuotRep q₁ + fracQuotRep q₂) * γ) 𝔯⁻¹ * evalSignedChar χ₂⁻¹ (u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α) (N₂ * Per⁻¹ * 𝔯⁻¹)) =
      evalSignedChar χ₁ (u₀ * δ - fracQuotRep q₁ * γ) 𝔯⁻¹ * ∑ᶠ q₂ : fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ₂⁻¹ (u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α) (N₂ * Per⁻¹ * 𝔯⁻¹) := fun q₁ ↦ by
    have _ := finite_fracQuot (by rw [hmk_n, ← mul_assoc]; exact fracQuot_mul_le_self (M₂' * N₁) 𝔫₂ : ((M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ ((M₂' * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)); let _ := Fintype.ofFinite (fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)))
    have hq₁ : u₀ * δ - fracQuotRep q₁ * γ ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) := Submodule.sub_mem _ huδ (by simpa using hvγ_mem (K := 1) (show fracQuotRep q₁ ∈ ((M₂' * 1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) from by rw [mul_one]; exact (Quotient.out q₁).2))
    have hcon : ∀ q₂ : fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ₁ (u₀ * δ - (fracQuotRep q₁ + fracQuotRep q₂) * γ) 𝔯⁻¹ = evalSignedChar χ₁ (u₀ * δ - fracQuotRep q₁ * γ) 𝔯⁻¹ := fun q₂ ↦ by
      have hq₂ : -fracQuotRep q₂ * γ ∈ ((𝔯 * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by have hsub := Submodule.neg_mem _ (hvγ_mem (Quotient.out q₂).2); rwa [← neg_mul] at hsub
      rw [show u₀ * δ - (fracQuotRep q₁ + fracQuotRep q₂) * γ = (u₀ * δ - fracQuotRep q₁ * γ) + (-fracQuotRep q₂ * γ) by ring]; exact evalSignedChar_add_mem χ₁ hq₁ hq₂
    simp_rw [hcon, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  rw [finsum_congr houter_pull]; by_cases hc0 : 𝒜'.toCusp P 𝔫 ∈ C0Set 𝔫₂ 𝔫
  · have hg1 : 𝔤 = 1 := by
      refine Subtype.ext ?_; rw [OneMemClass.coe_one, Ideal.one_eq_top, eq_top_iff]; by_contra hnt; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ (by simpa [top_le_iff] using hnt)
      let v : HeightOneSpectrum (𝓞 F) := ⟨M, hM.isPrime, fun hb ↦ nonZeroDivisors.ne_zero 𝔤.2 (bot_unique (hb ▸ hle))⟩; have hvg : v.asIdeal ∣ 𝔤.1 := Ideal.dvd_iff_le.mpr hle; have hvn2 : v.asIdeal ∣ 𝔫₂.1 := hvg.trans (Ideal.dvd_iff_le.mpr le_sup_left); have hle_v := hc0 v hvn2 (dvd_mul_of_dvd_right hvn2 _)
      by_cases hc0_a : 𝒜'.c = 0
      · have h10 : invCol (cuspRepToGL P 𝒜') 1 v = 0 := by rw [(invCol_cuspRepToGL P 𝒜' v).2, hc0_a, map_zero]
        exact (invCol_ne_zero_pair (cuspRepToGL P 𝒜') v).elim (· (Valued.v.zero_iff.mp (le_antisymm (by simpa [h10] using hle_v) zero_le))) (· h10)
      · exact not_le_of_gt ((cuspC_dvd_iff_val_lt P 𝒜' hc0_a v).mp (hvg.trans (Ideal.dvd_iff_le.mpr le_sup_right))) hle_v
    have hinner : ∀ q₁ : fracQuot M₂' (M₂' * N₁), (∑ᶠ q₂ : fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ₂⁻¹ (u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α) (N₂ * Per⁻¹ * 𝔯⁻¹)) = (Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂⁻¹ (u₀ * β) (N₂ * Per⁻¹ * 𝔯⁻¹) := fun q₁ ↦ by
      have hI₂N₂ : M₂' * B = I₂ * N₂ := by rw [eM₂α, show G = 1 by simp [G, hg1], inv_one, mul_one]
      have _ := finite_fracQuot (by rw [hmk_n, ← mul_assoc]; exact fracQuot_mul_le_self (M₂' * N₁) 𝔫₂ : ((M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ ((M₂' * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)); let _ := Fintype.ofFinite (fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)))
      have hcon : ∀ q₂ : fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)), evalSignedChar χ₂⁻¹ (u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α) (N₂ * Per⁻¹ * 𝔯⁻¹) = evalSignedChar χ₂⁻¹ (u₀ * β) (N₂ * Per⁻¹ * 𝔯⁻¹) := fun q₂ ↦ by
        have hsum_mem : -(fracQuotRep q₁ + fracQuotRep q₂) * α ∈ ((I₂ * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by have hm := Submodule.neg_mem _ (mem_unit_mul_of_le_one (C := I₂ * N₂) (D := 1) (by simpa using hI₂N₂) le_rfl (Submodule.add_mem _ (Quotient.out q₁).2 (fracQuot_mul_le_self M₂' 𝔫₁ (Quotient.out q₂).2)) hα); rwa [← neg_mul] at hm
        rw [hI₂_inv, show u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α = u₀ * β + -(fracQuotRep q₁ + fracQuotRep q₂) * α by ring]; exact evalSignedChar_add_mem χ₂⁻¹ huβ hsum_mem
      have hcard : Fintype.card (fracQuot (M₂' * N₁) (M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂))) = Ideal.absNorm 𝔫₂.1 := by rw [← Nat.card_eq_fintype_card, show M₂' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = (M₂' * N₁) * N₂ by rw [hmk_n]; ac_rfl]; exact card_fracQuot_mul (M₂' * N₁) 𝔫₂
      simp_rw [hcon]; rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    simp_rw [hinner]; have _ := finite_fracQuot (fracQuot_mul_le_self M₂' 𝔫₁); let _ := Fintype.ofFinite (fracQuot M₂' (M₂' * N₁))
    have hpull_n2 : (∑ᶠ q₁ : fracQuot M₂' (M₂' * N₁), evalSignedChar χ₁ (u₀ * δ - fracQuotRep q₁ * γ) 𝔯⁻¹ * ((Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂⁻¹ (u₀ * β) (N₂ * Per⁻¹ * 𝔯⁻¹))) = (∑ᶠ q₁ : fracQuot M₂' (M₂' * N₁), evalSignedChar χ₁ (u₀ * δ - fracQuotRep q₁ * γ) 𝔯⁻¹) * ((Ideal.absNorm 𝔫₂.1 : ℂ) * evalSignedChar χ₂⁻¹ (u₀ * β) (N₂ * Per⁻¹ * 𝔯⁻¹)) := by simp_rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul]
    rw [hpull_n2, cuspT0_v0_sum_n1 P χ₁ 𝒜' hg1 𝔯 huδ, show deltaC0 P 𝔫₂ 𝔫 𝒜' = 1 by simp [deltaC0, hc0]]; ring
  · rw [show deltaC0 P 𝔫₂ (𝔫₁ * 𝔫₂) 𝒜' = 0 by simpa [deltaC0] using hc0]; simp only [mul_zero, zero_mul]
    have hex_v : ∃ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫₂.1 ∧ v.asIdeal ∣ cuspC P 𝒜' := by
      change ¬ cuspZeroPred 𝔫₂ 𝔫 (cuspRepToGL P 𝒜') at hc0; unfold cuspZeroPred at hc0; push Not at hc0; obtain ⟨v, hvn2, _, hlt⟩ := hc0; refine ⟨v, hvn2, ?_⟩
      by_cases hc_a : 𝒜'.c = 0
      · have hcb : cuspC P 𝒜' = ⊥ := by rw [← FractionalIdeal.coeIdeal_eq_zero (R := 𝓞 F) (K := F), cuspC_coe_eq, hc_a]; simp
        rw [hcb]; exact dvd_zero _
      · exact (cuspC_dvd_iff_val_lt P 𝒜' hc_a v).mpr hlt
    obtain ⟨v₀, hv₀_n2, hv₀_c⟩ := hex_v; have hv₀_g : v₀.asIdeal ∣ 𝔤.1 := Ideal.dvd_iff_le.mpr (sup_le (Ideal.le_of_dvd hv₀_n2) (Ideal.le_of_dvd hv₀_c))
    obtain ⟨𝔞α, h𝔞α⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp ((mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hα) (FractionalIdeal.zero_le ((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))).trans_eq (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]))
    have h𝔞α_cop : 𝔞α ⊔ cuspC P 𝒜' = ⊤ := by rw [← FractionalIdeal.coeIdeal_inj (R := 𝓞 F) (K := F), FractionalIdeal.coeIdeal_sup, FractionalIdeal.coeIdeal_top, h𝔞α, cuspC_coe_eq]; change FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.a * ((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) + FractionalIdeal.spanSingleton (𝓞 F)⁰ 𝒜'.c * (Per : FractionalIdeal (𝓞 F)⁰ F) * ((B⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1; rw [← add_mul]; change (cuspB P 𝒜' : FractionalIdeal (𝓞 F)⁰ F) * _ = 1; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hv₀_n_a : ¬ v₀.asIdeal ∣ 𝔞α := fun hd ↦ by have hle_v := sup_le (Ideal.le_of_dvd hd) (Ideal.le_of_dvd hv₀_c); rw [h𝔞α_cop] at hle_v; exact v₀.isPrime.ne_top (top_le_iff.mp hle_v)
    let 𝔟₂ := idealDiv 𝔫₂ 𝔤; have hgb2 : 𝔤 * 𝔟₂ = 𝔫₂ := (idealDiv_spec (Ideal.dvd_iff_le.mpr le_sup_left)).symm
    have hN₂G : FractionalIdeal.mk0 F 𝔟₂ = N₂ * G⁻¹ := by dsimp only [N₂, G]; rw [← hgb2, show FractionalIdeal.mk0 F (𝔤 * 𝔟₂) = FractionalIdeal.mk0 F 𝔤 * FractionalIdeal.mk0 F 𝔟₂ from Units.ext (by simp [FractionalIdeal.coe_mk0]), mul_comm (FractionalIdeal.mk0 F 𝔤) _, mul_assoc, mul_inv_cancel, mul_one]
    have hM₂N₁ : M₂' * N₁ = I₂ * FractionalIdeal.mk0 F 𝔟₂ * N₁ * B⁻¹ := by have hNG : (Per * N₂⁻¹) * (N₂ * G⁻¹) = Per * G⁻¹ := (by rw [mul_assoc, ← mul_assoc N₂⁻¹, inv_mul_cancel, one_mul]); rw [hN₂G]; dsimp only [M₂', I₂]; rw [mul_assoc 𝔯 Per N₂⁻¹, mul_assoc 𝔯 (Per * N₂⁻¹) (N₂ * G⁻¹), hNG]; ac_rfl
    have hprod_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ (-α) * ((M₂' * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = (I₂ : FractionalIdeal (𝓞 F)⁰ F) * ((𝔟₂.1 * 𝔫₁.1 * 𝔞α : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by rw [spanSingleton_neg_eq, hM₂N₁, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← FractionalIdeal.coe_mk0 F 𝔟₂, ← FractionalIdeal.coe_mk0 F 𝔫₁, h𝔞α]; simp only [N₁, Units.val_mul, Units.val_inv_eq_inv_val]; ring
    have hc_n2 : ∀ x ∈ ((M₂' * N₁ * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F), -α * x ∈ ((I₂ * N₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun x hx ↦ by
      have hK : (M₂' * N₁ * N₂) * B = (I₂ * N₂) * (N₂ * G⁻¹ * N₁) := by rw [show (M₂' * N₁ * N₂) * B = (M₂' * B) * N₁ * N₂ by ac_rfl, eM₂α]; ac_rfl
      have hD : ((N₂ * G⁻¹ * N₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by rw [Units.val_mul, FractionalIdeal.coe_mk0]; exact (mul_le_of_le_one_right (FractionalIdeal.zero_le _) FractionalIdeal.coeIdeal_le_one).trans hN₂G_le1
      have hm := Submodule.neg_mem _ (mem_unit_mul_of_le_one (C := I₂ * N₂) hK hD hx hα); rwa [mul_comm x α, ← neg_mul] at hm
    obtain ⟨hc_b2, hφ₂_surj⟩ := fracQuotMulHom_sup_surjective (A := 𝔟₂.1 * 𝔫₁.1 * 𝔞α) (B := 𝔫₂) hprod_eq hc_n2; let 𝔟 := supRight0 (𝔟₂.1 * 𝔫₁.1 * 𝔞α) 𝔫₂; have hbn2 : 𝔟.1 ∣ 𝔫₂.1 := Ideal.dvd_iff_le.mpr le_sup_right
    have hndvd_b : ¬ (finiteConductor0 χ₂⁻¹).1 ∣ 𝔟.1 := fun hd ↦ by
      rw [finCond_inv, show (finiteConductor0 χ₂).1 = 𝔫₂.1 from hprim] at hd; have hn2_mul : 𝔫₂.1 ∣ 𝔟₂.1 * 𝔫₁.1 * 𝔞α := hd.trans (Ideal.dvd_iff_le.mpr le_sup_left); rw [← hgb2, Submonoid.coe_mul, mul_comm 𝔤.1 𝔟₂.1, mul_assoc 𝔟₂.1] at hn2_mul
      have hdvd := hv₀_g.trans ((mul_dvd_mul_iff_left (nonZeroDivisors.ne_zero 𝔟₂.2)).mp hn2_mul); rw [Ideal.dvd_iff_le, v₀.isPrime.mul_le, ← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le] at hdvd
      exact hdvd.elim (fun hvn1 ↦ v₀.isPrime.ne_top (top_le_iff.mp ((Ideal.isCoprime_iff_sup_eq.mp hcop).symm.trans_le (sup_le (Ideal.le_of_dvd hvn1) (Ideal.le_of_dvd hv₀_n2))))) (fun hva ↦ hv₀_n_a hva)
    refine finsum_eq_zero_of_forall_eq_zero fun q₁ ↦ mul_eq_zero_of_right _ ?_; let a₀ := u₀ * β - fracQuotRep q₁ * α; have ha₀ : a₀ ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F) := Submodule.sub_mem _ huβ (hvα_mem (Quotient.out q₁).2)
    have hshift := finsum_evalSignedChar_mul_shift hbn2 (-α) hc_b2 hc_n2 hφ₂_surj χ₂⁻¹ ha₀; rw [finsum_evalSignedChar_coset_eq_zero hbn2 χ₂⁻¹ hndvd_b I₂ ha₀, mul_zero] at hshift
    have aux : ∀ {K : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hK : K = M₂' * N₁ * N₂), (∑ᶠ q₂ : fracQuot (M₂' * N₁) K, evalSignedChar χ₂⁻¹ (u₀ * β - (fracQuotRep q₁ + fracQuotRep q₂) * α) (N₂ * Per⁻¹ * 𝔯⁻¹)) = ∑ᶠ q₂ : fracQuot (M₂' * N₁) (M₂' * N₁ * N₂), evalSignedChar χ₂⁻¹ (a₀ + (-α) * fracQuotRep q₂) I₂⁻¹ := fun hK ↦ by subst hK; exact finsum_congr fun q₂ ↦ by rw [hI₂_inv]; congr 1; dsimp only [a₀]; ring
    rw [aux (by dsimp only [M₂']; rw [hmk_n]; ac_rfl), hshift]
end TR
end Lib.HilbertModularForms
