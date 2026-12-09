module

public import Lib.HilbertModularForms.Interface.EisensteinConstTerms
import Lib.HilbertModularForms.Eisenstein.Analytic.DK23PropsCuspVal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Adelic/matrix entry, denominator-change, and lattice-bijection helpers for `HeckeEisDiamondMatrix`

Defines `idealSupOne` and `diamondMulR`, proves `evalSignedChar_change_denom`,
`charOnFracIdeal_primeTo_mul_inv`, `diamond_hdecomp_entries`, and `diamond_mulR_bijection`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The nonzero fractional ideal `I ⊔ 1` as a unit in `(FractionalIdeal (𝓞 F)⁰ F)ˣ`. -/
def idealSupOne (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 ((I : FractionalIdeal (𝓞 F)⁰ F) ⊔ 1) fun h ↦
    one_ne_zero (le_antisymm (le_sup_right.trans h.le) (FractionalIdeal.zero_le _))

/-- Right row action of `GL₂(F)` on `F × F`. -/
def diamondMulR (g : GL (Fin 2) F) (p : F × F) : F × F :=
  (p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 0,
   p.1 * (g : Matrix (Fin 2) (Fin 2) F) 0 1 + p.2 * (g : Matrix (Fin 2) (Fin 2) F) 1 1)

omit [NumberField.IsTotallyReal F] in
private lemma charOnFracIdeal_mul_primeTo {𝔫 : (Ideal (𝓞 F))⁰} (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (A : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hN : N ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnFracIdeal χ (A * N) = charOnFracIdeal χ N * charOnFracIdeal χ A := by
  classical
  by_cases hA : A ∈ idealsPrimeTo (narrowRayModulus 𝔫)
  · have hAN : A * N ∈ idealsPrimeTo (narrowRayModulus 𝔫) := mul_mem hA hN
    simp only [charOnFracIdeal, hA, hN, hAN, ↓reduceDIte]
    have hmk : rayClassMk (narrowRayModulus 𝔫) ⟨A * N, hAN⟩ =
        rayClassMk (narrowRayModulus 𝔫) ⟨N, hN⟩ * rayClassMk (narrowRayModulus 𝔫) ⟨A, hA⟩ := by
      rw [← map_mul]; exact congrArg (rayClassMk (narrowRayModulus 𝔫)) (Subtype.ext (mul_comm A N))
    rw [hmk, map_mul, Units.val_mul]
  · exact (by simp [charOnFracIdeal, hA, show A * N ∉ idealsPrimeTo (narrowRayModulus 𝔫) from
      fun h ↦ hA (by simpa using mul_mem h (inv_mem hN))])

/-- Changing the reference fractional ideal by a fractional ideal `M` prime to `𝔫` pulls out
`charOnFracIdeal χ M⁻¹`. -/
theorem evalSignedChar_change_denom {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (I M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (hM : M ∈ idealsPrimeTo (narrowRayModulus 𝔫)) (x : F) :
    evalSignedChar χ x (I * M)⁻¹ = charOnFracIdeal χ M⁻¹ * evalSignedChar χ x I⁻¹ := by
  classical
  have hMinv : M⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := inv_mem hM
  by_cases hx : x = 0
  · subst hx; simp only [evalSignedChar, ↓reduceDIte]
    split_ifs
    · rw [mul_inv]; exact charOnFracIdeal_mul_primeTo χ I⁻¹ hMinv
    · simp
  · simp only [evalSignedChar, hx, ↓reduceDIte]
    rw [show toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * (I * M)⁻¹ =
        (toPrincipalIdeal (𝓞 F) F (Units.mk0 x hx) * I⁻¹) * M⁻¹ by rw [mul_inv, mul_assoc],
      charOnFracIdeal_mul_primeTo χ _ hMinv]; ring

/-- For `M` prime to `𝔫`, `charOnFracIdeal χ M * charOnFracIdeal χ M⁻¹ = 1` and
`charOnFracIdeal χ⁻¹ M = charOnFracIdeal χ M⁻¹`. -/
theorem charOnFracIdeal_primeTo_mul_inv {𝔫 : (Ideal (𝓞 F))⁰}
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hM : M ∈ idealsPrimeTo (narrowRayModulus 𝔫)) :
    charOnFracIdeal χ M * charOnFracIdeal χ M⁻¹ = 1 ∧
      charOnFracIdeal χ⁻¹ M = charOnFracIdeal χ M⁻¹ := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hMinv : M⁻¹ ∈ idealsPrimeTo (narrowRayModulus 𝔫) := inv_mem hM
  simp only [charOnFracIdeal, hM, hMinv, ↓reduceDIte]
  have hinv : (⟨M⁻¹, hMinv⟩ : idealsPrimeTo (narrowRayModulus 𝔫)) =
      (⟨M, hM⟩ : idealsPrimeTo (narrowRayModulus 𝔫))⁻¹ := rfl
  rw [hinv, map_inv, map_inv]
  exact ⟨by rw [← Units.val_mul, mul_inv_cancel, Units.val_one], rfl⟩

section Helpers

open IsDedekindDomain.FiniteAdeleRing

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma matrix_diag_conj {R : Type*} [CommRing R] (a₁ b₁ a₂ b₂ a₃ b₃ : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix.diagonal ![a₁, b₁] * M * Matrix.diagonal ![a₂, b₂] * Matrix.diagonal ![a₃, b₃] =
      !![a₁ * M 0 0 * a₂ * a₃, a₁ * M 0 1 * b₂ * b₃; b₁ * M 1 0 * a₂ * a₃, b₁ * M 1 1 * b₂ * b₃] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

omit [NumberField.IsTotallyReal F] in
private lemma finiteAdelicIdeal_mono {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F))
    {z : FiniteAdeleRing (𝓞 F) F} (hz : z ∈ finiteAdelicIdeal I) : z ∈ finiteAdelicIdeal J := by
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective J
  obtain ⟨s, hs⟩ := toFractionalIdeal_surjective I
  rw [mem_finiteAdelicIdeal_iff t ht]; rw [mem_finiteAdelicIdeal_iff s hs] at hz
  have hts : ((t⁻¹ * s : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) ∈ integralAdeles (𝓞 F) F := by
    rw [← toFractionalIdeal_le_one_iff, map_mul, map_inv, ht, hs, Units.val_mul, Units.val_inv_eq_inv_val]
    exact (mul_le_mul_of_nonneg_left hIJ (FractionalIdeal.zero_le _)).trans_eq
      (by rw [← Units.val_inv_eq_inv_val, ← Units.val_mul, inv_mul_cancel, Units.val_one])
  convert mul_mem hts hz using 1
  simp only [Units.val_mul, mul_assoc, ← mul_assoc (s : FiniteAdeleRing (𝓞 F) F), Units.mul_inv, one_mul]

omit [NumberField.IsTotallyReal F] in
private lemma finiteAdelicIdeal_sub_one_mem {𝔫 : (Ideal (𝓞 F))⁰} {y : (FiniteAdeleRing (𝓞 F) F)ˣ}
    (hy : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (y : FiniteAdeleRing (𝓞 F) F) v = 1) :
    (y : FiniteAdeleRing (𝓞 F) F) - 1 ∈
      finiteAdelicIdeal (idealSupOne (toFractionalIdeal y) * FractionalIdeal.mk0 F 𝔫) := by
  classical
  set K := idealSupOne (toFractionalIdeal y) * FractionalIdeal.mk0 F 𝔫
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective K
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]; intro v
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, IsDedekindDomain.FiniteAdeleRing.mul_apply,
    map_mul, valued_coe_units_inv_apply, IsDedekindDomain.FiniteAdeleRing.sub_apply,
    IsDedekindDomain.FiniteAdeleRing.one_apply, inv_mul_le_one₀ (pos_iff_ne_zero.mpr (valued_coe_units_apply_ne_zero t v))]
  by_cases hvd : v.asIdeal ∣ 𝔫.1
  · rw [hy v hvd, sub_self, map_zero]; exact zero_le
  · have hc𝔫 : FractionalIdeal.count F v (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) = 0 := by
      rw [show (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) = (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) from rfl,
        FractionalIdeal.count_coeIdeal F v (nonZeroDivisors.ne_zero 𝔫.2), ← narrowRayModulus_finitePart 𝔫,
        ← Modulus.exponent_def, not_not.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp
          fun h ↦ hvd ((Modulus.mem_support_iff (narrowRayModulus 𝔫) v).mp h))]; rfl
    have hval_u : ∀ u : (FiniteAdeleRing (𝓞 F) F)ˣ, Valued.v ((u : FiniteAdeleRing (𝓞 F) F) v) =
        WithZero.exp (-FractionalIdeal.count F v (toFractionalIdeal u : FractionalIdeal (𝓞 F)⁰ F)) := fun u ↦ by
      rw [count_coe_toFractionalIdeal, adicOrd_def, neg_neg, WithZero.exp_log (valued_coe_units_apply_ne_zero u v)]
    have hcount_K : FractionalIdeal.count F v (K : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.count F v (idealSupOne (toFractionalIdeal y) : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Units.val_mul, FractionalIdeal.count_mul F v (Units.ne_zero _) (Units.ne_zero _), hc𝔫, add_zero]
    have hsup : (idealSupOne (toFractionalIdeal y) : FractionalIdeal (𝓞 F)⁰ F) = (toFractionalIdeal y : FractionalIdeal (𝓞 F)⁰ F) ⊔ 1 := Units.val_mk0 _
    have hle_y : FractionalIdeal.count F v (idealSupOne (toFractionalIdeal y) : FractionalIdeal (𝓞 F)⁰ F) ≤
        FractionalIdeal.count F v (toFractionalIdeal y : FractionalIdeal (𝓞 F)⁰ F) := by rw [hsup]; exact FractionalIdeal.count_mono F v (Units.ne_zero _) le_sup_left
    have hle_one : FractionalIdeal.count F v (idealSupOne (toFractionalIdeal y) : FractionalIdeal (𝓞 F)⁰ F) ≤ 0 := by
      rw [hsup, ← FractionalIdeal.count_one (R := 𝓞 F) (K := F) v]; exact FractionalIdeal.count_mono F v one_ne_zero le_sup_right
    rw [hval_u t, ht, hcount_K]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rw [hval_u y, WithZero.exp_le_exp]; omega) (by rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega))

omit [NumberField.IsTotallyReal F] in
private lemma idealSupOne_mem_idealsPrimeTo {𝔫 : (Ideal (𝓞 F))⁰} {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hI : I ∈ idealsPrimeTo (narrowRayModulus 𝔫)) : idealSupOne I ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
  rw [TauCeti.NumberFieldArithmetic.mem_idealsAway_iff]; intro v hv
  have hcI := TauCeti.NumberFieldArithmetic.mem_idealsAway_iff.mp hI v hv
  set B := idealSupOne I
  have hleI : FractionalIdeal.count F v (B : FractionalIdeal (𝓞 F)⁰ F) ≤ 0 := by rw [← hcI]; exact FractionalIdeal.count_mono F v (Units.ne_zero I) le_sup_left
  by_contra hne
  have hsum1 : (I : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ⊔ (1 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    change (I : FractionalIdeal (𝓞 F)⁰ F) * _ + (1 : FractionalIdeal (𝓞 F)⁰ F) * _ = 1
    rw [← add_mul]; change (B : FractionalIdeal (𝓞 F)⁰ F) * _ = 1; exact mul_inv_cancel₀ (Units.ne_zero _)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (show (1 : F) ∈
      ((I : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ⊔ (1 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F) :
        FractionalIdeal (𝓞 F)⁰ F) by rw [hsum1]; exact FractionalIdeal.one_mem_one _)
  have hlt1 : ∀ {J : FractionalIdeal (𝓞 F)⁰ F}, J ≠ 0 → 0 < FractionalIdeal.count F v J → ∀ z ∈ J, v.valuation F z < 1 := fun hJ hcJ z hz ↦ by
    by_cases hz0 : z = 0; · simp [hz0]
    have hc := hcJ.trans_le (FractionalIdeal.count_mono F v (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hz0) (FractionalIdeal.spanSingleton_le_iff_mem.mpr hz))
    rw [valuation_eq_exp_neg_count v hz0, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hc1 : 0 < FractionalIdeal.count F v ((I : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
    rw [FractionalIdeal.count_mul F v (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)), FractionalIdeal.count_inv, hcI]; omega
  have hc2 : 0 < FractionalIdeal.count F v ((1 : FractionalIdeal (𝓞 F)⁰ F) * (B⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
    rw [one_mul, FractionalIdeal.count_inv]; omega
  have h1lt := (Valuation.map_add _ a b).trans_lt (max_lt
    (hlt1 (mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _))) hc1 a ha)
    (hlt1 (mul_ne_zero one_ne_zero (inv_ne_zero (Units.ne_zero _))) hc2 b hb))
  rw [hab, map_one] at h1lt; exact lt_irrefl _ h1lt

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma diamondMulR_mem {A₁ A₂ B₁ B₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {g : GL (Fin 2) F}
    (h00 : (g : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((A₁⁻¹ * B₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h01 : (g : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((A₁⁻¹ * B₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h10 : (g : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((A₂⁻¹ * B₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    (h11 : (g : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((A₂⁻¹ * B₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F))
    {p : F × F} (hp : p.1 ∈ (A₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2 ∈ (A₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    (diamondMulR g p).1 ∈ (B₁ : FractionalIdeal (𝓞 F)⁰ F) ∧ (diamondMulR g p).2 ∈ (B₂ : FractionalIdeal (𝓞 F)⁰ F) := by
  have hm : ∀ {X Y : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {a b : F}, a ∈ (X : FractionalIdeal (𝓞 F)⁰ F) →
      b ∈ ((X⁻¹ * Y : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) → a * b ∈ (Y : FractionalIdeal (𝓞 F)⁰ F) := fun {X Y a b} ha hb ↦ by
    have h := FractionalIdeal.mul_mem_mul ha hb; rwa [← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul] at h
  exact ⟨Submodule.add_mem _ (hm hp.1 h00) (hm hp.2 h10), Submodule.add_mem _ (hm hp.1 h01) (hm hp.2 h11)⟩

/-- Entrywise fractional-ideal memberships and level congruences of `γ` and `γ⁻¹` extracted from
`componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞) = diagEmb γ * componentRep P cl' * u`. -/
theorem diamond_hdecomp_entries (P : PolarizationData F) {𝔫 : (Ideal (𝓞 F))⁰}
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} {u : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hu : u ∈ K1 𝔫)
    (hdecomp : componentRep P cl * scalarGL (primeToIdele 𝔫 𝔞) =
      diagEmb γ * componentRep P cl' * u) :
    toPrincipalIdeal (𝓞 F) F γ.det = periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1 ^ 2 ∧
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈
        (periodIdeal P cl' * (periodIdeal P cl)⁻¹ * 𝔞.1⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P cl' * 𝔞.1⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        ((periodIdeal P cl)⁻¹ * 𝔞.1⁻¹ * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (𝔞.1⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
        (𝔞.1 * (periodIdeal P cl')⁻¹ * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈
        (idealSupOne 𝔞.1 * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈
        (idealSupOne 𝔞.1⁻¹ * FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F) ∧
      idealSupOne 𝔞.1 ∈ idealsPrimeTo (narrowRayModulus 𝔫) := by
  let _ := ‹NumberField.IsTotallyReal F›
  set x := primeToIdele 𝔫 𝔞
  have hx_id : toFractionalIdeal x = 𝔞.1 := toFractionalIdeal_primeToIdele 𝔫 𝔞
  have hx_one : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ 𝔫.1 → (x : FiniteAdeleRing (𝓞 F) F) v = 1 := fun v hv ↦ primeToIdele_apply_eq_one 𝔫 𝔞 hv
  have hdet_eq : toPrincipalIdeal (𝓞 F) F γ.det = periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1 ^ 2 := by
    have hudet : toFractionalIdeal u.det = 1 := (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge (det_K1 𝔫 ▸ Subgroup.mem_map_of_mem _ hu)
    have hdet_mat := congrArg (fun M ↦ toFractionalIdeal (Matrix.GeneralLinearGroup.det M)) hdecomp
    have hL : toFractionalIdeal (componentRep P cl * scalarGL x).det = periodIdeal P cl * 𝔞.1 ^ 2 := by
      rw [map_mul, show (componentRep P cl).det = P.ϖ cl from by simp [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two],
        show (scalarGL x).det = x ^ 2 from by simp [scalarGL, sq], map_mul, map_pow, P.toFractionalIdeal_ϖ cl, hx_id]; rfl
    have hR : toFractionalIdeal (diagEmb γ * componentRep P cl' * u).det = toPrincipalIdeal (𝓞 F) F γ.det * periodIdeal P cl' := by
      rw [map_mul, map_mul, map_mul, map_mul, show (diagEmb γ).det = unitEmbedding (𝓞 F) F γ.det from by rw [diagEmb, Matrix.GeneralLinearGroup.map_det]; rfl,
        show (componentRep P cl').det = P.ϖ cl' from by simp [componentRep, diagGL, TauCeti.det_diagGL, Fin.prod_univ_two],
        toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ cl', hudet, mul_one]; rfl
    rw [hL, hR] at hdet_mat; simpa [mul_assoc, mul_comm, mul_left_comm] using (congrArg (· * (periodIdeal P cl')⁻¹) hdet_mat).symm
  have hcomp_inv : ∀ c, (componentRep P c)⁻¹ = diagGL (P.ϖ c)⁻¹ 1 := fun c ↦ by
    apply inv_eq_of_mul_eq_one_right; rw [componentRep, diagGL, diagGL, ← map_mul]
    convert map_one (TauCeti.diagGL (k := FiniteAdeleRing (𝓞 F) F) (ι := Fin 2)); ext k; fin_cases k <;> simp
  have hsc_inv : scalarGL x⁻¹ = diagGL x⁻¹ x⁻¹ := Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [-map_inv, scalarGL, diagGL]
  have hcoe_diag : ∀ a b : (FiniteAdeleRing (𝓞 F) F)ˣ, (diagGL a b : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 F) F)) =
      Matrix.diagonal ![(a : FiniteAdeleRing (𝓞 F) F), (b : FiniteAdeleRing (𝓞 F) F)] := fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL]
  have hinv_mat : Matrix.map ((γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) (algebraMap F (FiniteAdeleRing (𝓞 F) F)) =
      Matrix.diagonal ![(P.ϖ cl' : FiniteAdeleRing (𝓞 F) F), 1] * (u : Matrix (Fin 2) (Fin 2) _) *
        Matrix.diagonal ![((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F), ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)] *
        Matrix.diagonal ![(((P.ϖ cl)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F), 1] := by
    have hγinv : diagEmb γ⁻¹ = componentRep P cl' * u * diagGL x⁻¹ x⁻¹ * diagGL (P.ϖ cl)⁻¹ 1 := by
      rw [map_inv, ← hsc_inv, ← hcomp_inv]; apply inv_eq_of_mul_eq_one_right
      calc diagEmb γ * (componentRep P cl' * u * scalarGL x⁻¹ * (componentRep P cl)⁻¹)
          = (diagEmb γ * componentRep P cl' * u) * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹ := by rw [map_inv]; simp [mul_assoc]
        _ = (componentRep P cl * scalarGL x) * (scalarGL x)⁻¹ * (componentRep P cl)⁻¹ := by rw [hdecomp]
        _ = 1 := by simp [mul_assoc]
    have h := congrArg Units.val hγinv
    change Matrix.map ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) (algebraMap F (FiniteAdeleRing (𝓞 F) F)) = _ at h
    rwa [Matrix.coe_units_inv, Units.val_mul, Units.val_mul, Units.val_mul, componentRep, hcoe_diag, hcoe_diag, hcoe_diag, Units.val_one] at h
  rw [matrix_diag_conj] at hinv_mat
  have hfwd_mat : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) =
      ((x : FiniteAdeleRing (𝓞 F) F) * (((P.ϖ cl')⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) _) 1 0 ∧
      algebraMap F (FiniteAdeleRing (𝓞 F) F) ((γ : Matrix (Fin 2) (Fin 2) F) 1 1) = (x : FiniteAdeleRing (𝓞 F) F) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) _) 1 1 := by
    have hγ : diagEmb γ = componentRep P cl * diagGL x x * u⁻¹ * diagGL (P.ϖ cl')⁻¹ 1 := by
      rw [← hcomp_inv, show diagGL x x = scalarGL x from Units.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [scalarGL, diagGL]]
      calc diagEmb γ = (diagEmb γ * componentRep P cl' * u) * u⁻¹ * (componentRep P cl')⁻¹ := by simp [mul_assoc]
        _ = componentRep P cl * scalarGL x * u⁻¹ * (componentRep P cl')⁻¹ := by rw [← hdecomp]
    have h := congrArg Units.val hγ
    change Matrix.map (γ : Matrix (Fin 2) (Fin 2) F) (algebraMap F (FiniteAdeleRing (𝓞 F) F)) = _ at h
    rw [Units.val_mul, Units.val_mul, Units.val_mul, componentRep, hcoe_diag, hcoe_diag, hcoe_diag, Units.val_one] at h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 1 0) h; have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 1 1) h
    simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add] at h10 h11
    exact ⟨by rw [h10]; ring, h11⟩
  have hmem_int : ∀ {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {a b : FiniteAdeleRing (𝓞 F) F}, a ∈ integralAdeles (𝓞 F) F →
      b ∈ finiteAdelicIdeal I → a * b ∈ finiteAdelicIdeal I := fun ha hb ↦ by
    simpa only [one_mul] using mul_mem_finiteAdelicIdeal (mem_finiteAdelicIdeal_one.mpr ha) hb
  have hϖ : ∀ c, (P.ϖ c : FiniteAdeleRing (𝓞 F) F) ∈ finiteAdelicIdeal (periodIdeal P c) := fun c ↦ by
    change _ ∈ finiteAdelicIdeal (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t c)); rw [← P.toFractionalIdeal_ϖ c]; exact coe_mem_finiteAdelicIdeal _
  have hϖi : ∀ c, (((P.ϖ c)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) ∈ finiteAdelicIdeal (periodIdeal P c)⁻¹ := fun c ↦ by
    change _ ∈ finiteAdelicIdeal (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t c))⁻¹
    rw [← P.toFractionalIdeal_ϖ c, ← map_inv toFractionalIdeal]; exact coe_mem_finiteAdelicIdeal _
  have hx : (x : FiniteAdeleRing (𝓞 F) F) ∈ finiteAdelicIdeal 𝔞.1 := by rw [← hx_id]; exact coe_mem_finiteAdelicIdeal _
  have hxi : ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) ∈ finiteAdelicIdeal 𝔞.1⁻¹ := by
    rw [← hx_id, ← map_inv toFractionalIdeal]; exact coe_mem_finiteAdelicIdeal _
  obtain ⟨hu_int, _, hu10, hu11⟩ := mem_level1_iff.mp hu
  obtain ⟨_, _, huinv10, huinv11⟩ := mem_level1_iff.mp (inv_mem hu)
  have hcm : ∀ {z : integralAdeles (𝓞 F) F}, z ∈ completedIdeal F 𝔫.1 → (z : FiniteAdeleRing (𝓞 F) F) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) :=
    coe_mem_finiteAdelicIdeal_of_mem_completedIdeal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  have h11e : algebraMap F (FiniteAdeleRing (𝓞 F) F) ((γ⁻¹ : Matrix (Fin 2) (Fin 2) F) 1 1) =
      (u : Matrix (Fin 2) (Fin 2) _) 1 1 * ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) := by
    simpa [Matrix.map_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 1 1) hinv_mat
  refine ⟨hdet_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, idealSupOne_mem_idealsPrimeTo 𝔞.2⟩
  · rw [← Units.val_mul, ← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 0 0) hinv_mat
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero] at h00
    rw [h00, show (P.ϖ cl' : FiniteAdeleRing (𝓞 F) F) * (u : Matrix (Fin 2) (Fin 2) _) 0 0 * _ * _ = (u : Matrix (Fin 2) (Fin 2) _) 0 0 *
      ((P.ϖ cl' : FiniteAdeleRing (𝓞 F) F) * (((P.ϖ cl)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) * ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)) by ring]
    exact hmem_int (hu_int 0 0) (mul_mem_finiteAdelicIdeal (mul_mem_finiteAdelicIdeal (hϖ cl') (hϖi cl)) hxi)
  · rw [← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff]
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 0 1) hinv_mat
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h01
    rw [h01, show (P.ϖ cl' : FiniteAdeleRing (𝓞 F) F) * (u : Matrix (Fin 2) (Fin 2) _) 0 1 * _ =
      (u : Matrix (Fin 2) (Fin 2) _) 0 1 * ((P.ϖ cl' : FiniteAdeleRing (𝓞 F) F) * ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)) by ring]
    exact hmem_int (hu_int 0 1) (mul_mem_finiteAdelicIdeal (hϖ cl') hxi)
  · rw [← Units.val_mul, ← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff]
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) _ ↦ M 1 0) hinv_mat
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul] at h10
    rw [h10, show (u : Matrix (Fin 2) (Fin 2) _) 1 0 * _ * _ = ((((P.ϖ cl)⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) *
      ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)) * ((u : Matrix (Fin 2) (Fin 2) _) 1 0) by ring]
    exact mul_mem_finiteAdelicIdeal (mul_mem_finiteAdelicIdeal (hϖi cl) hxi) (hcm hu10)
  · rw [← Units.val_inv_eq_inv_val, ← algebraMap_mem_finiteAdelicIdeal_iff, h11e]; exact hmem_int (hu_int 1 1) hxi
  · rw [← Units.val_mul, ← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff, hfwd_mat.1]
    exact mul_mem_finiteAdelicIdeal (mul_mem_finiteAdelicIdeal hx (hϖi cl')) (hcm huinv10)
  · rw [← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff, map_sub, map_one, hfwd_mat.2,
      show (x : FiniteAdeleRing (𝓞 F) F) * (↑u⁻¹ : Matrix (Fin 2) (Fin 2) _) 1 1 - 1 =
        (x : FiniteAdeleRing (𝓞 F) F) * ((↑u⁻¹ : Matrix (Fin 2) (Fin 2) _) 1 1 - 1) + ((x : FiniteAdeleRing (𝓞 F) F) - 1) by ring]
    refine Submodule.add_mem _ (finiteAdelicIdeal_mono ?_ (mul_mem_finiteAdelicIdeal hx (hcm huinv11)))
      (by simpa only [hx_id] using finiteAdelicIdeal_sub_one_mem hx_one)
    rw [Units.val_mul, Units.val_mul]; exact mul_le_mul_of_nonneg_right le_sup_left (FractionalIdeal.zero_le _)
  · rw [← Units.val_mul, ← algebraMap_mem_finiteAdelicIdeal_iff, map_sub, map_one, h11e,
      show (u : Matrix (Fin 2) (Fin 2) _) 1 1 * ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) - 1 =
        ((u : Matrix (Fin 2) (Fin 2) _) 1 1 - 1) * ((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) +
          (((x⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) - 1) by ring]
    refine Submodule.add_mem _ (finiteAdelicIdeal_mono ?_ (mul_mem_finiteAdelicIdeal (hcm hu11) hxi)) ?_
    · rw [Units.val_mul, Units.val_mul, mul_comm (FractionalIdeal.mk0 F 𝔫 : FractionalIdeal (𝓞 F)⁰ F)]
      exact mul_le_mul_of_nonneg_right le_sup_left (FractionalIdeal.zero_le _)
    · simpa only [map_inv, hx_id] using finiteAdelicIdeal_sub_one_mem (y := x⁻¹) fun v hv ↦ by
        rw [coe_units_inv_apply, hx_one v hv, inv_one]

end Helpers

/-- Lattice bijectivity of `diamondMulR γ⁻¹` mapping `(𝔯', I₂')` onto `(𝔯, I₂)` and `(J₁', J₂')`
onto `(J₁, J₂)`. -/
theorem diamond_mulR_bijection (P : PolarizationData F) {𝔫₁ 𝔫₂ : (Ideal (𝓞 F))⁰}
    (cl : NarrowClassGroup F) (𝔞 : idealsPrimeTo (narrowRayModulus (𝔫₁ * 𝔫₂)))
    {cl' : NarrowClassGroup F} {γ : GL (Fin 2) F} {u : GL (Fin 2) (FiniteAdeleRing (𝓞 F) F)}
    (hu : u ∈ K1 (𝔫₁ * 𝔫₂))
    (hdecomp : componentRep P cl * scalarGL (primeToIdele (𝔫₁ * 𝔫₂) 𝔞) =
      diagEmb γ * componentRep P cl' * u)
    (𝔯 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    let 𝔯' := 𝔯 * periodIdeal P cl * (periodIdeal P cl')⁻¹ * 𝔞.1
    let J₁ := 𝔯 * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    let I₂ := periodIdeal P cl * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯
    let J₂ := periodIdeal P cl * FractionalIdeal.mk0 F 𝔫₁ * 𝔯
    let J₁' := 𝔯' * FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂)
    let I₂' := periodIdeal P cl' * (FractionalIdeal.mk0 F 𝔫₂)⁻¹ * 𝔯'
    let J₂' := periodIdeal P cl' * FractionalIdeal.mk0 F 𝔫₁ * 𝔯'
    (∀ p : F × F,
      (p.1 ∈ (𝔯' : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2 ∈ (I₂' : FractionalIdeal (𝓞 F)⁰ F)) ↔
      ((diamondMulR γ⁻¹ p).1 ∈ (𝔯 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (diamondMulR γ⁻¹ p).2 ∈ (I₂ : FractionalIdeal (𝓞 F)⁰ F))) ∧
    (∀ p : F × F,
      (p.1 ∈ (J₁' : FractionalIdeal (𝓞 F)⁰ F) ∧ p.2 ∈ (J₂' : FractionalIdeal (𝓞 F)⁰ F)) ↔
      ((diamondMulR γ⁻¹ p).1 ∈ (J₁ : FractionalIdeal (𝓞 F)⁰ F) ∧
        (diamondMulR γ⁻¹ p).2 ∈ (J₂ : FractionalIdeal (𝓞 F)⁰ F))) := by
  obtain ⟨hdet, h00, h01, h10, h11, -⟩ := diamond_hdecomp_entries P cl 𝔞 hu hdecomp
  set P₀ := periodIdeal P cl; set P' := periodIdeal P cl'
  set N₁ := FractionalIdeal.mk0 F 𝔫₁; set N₂ := FractionalIdeal.mk0 F 𝔫₂
  have hN12 : FractionalIdeal.mk0 F (𝔫₁ * 𝔫₂) = N₁ * N₂ := Units.ext (by simp [N₁, N₂])
  have hle_one : ∀ 𝔪 : (Ideal (𝓞 F))⁰, (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := fun _ ↦ FractionalIdeal.coeIdeal_le_one
  have hone_le_inv : ∀ 𝔪 : (Ideal (𝓞 F))⁰, (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔪)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := fun 𝔪 ↦
    calc (1 : FractionalIdeal (𝓞 F)⁰ F) = (FractionalIdeal.mk0 F 𝔪 : FractionalIdeal (𝓞 F)⁰ F) *
          ((FractionalIdeal.mk0 F 𝔪)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ ≤ 1 * ((FractionalIdeal.mk0 F 𝔪)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) := mul_le_mul_of_nonneg_right (hle_one 𝔪) (FractionalIdeal.zero_le _)
      _ = _ := one_mul _
  have hdet_mem : (γ.det : F) ∈ ((P₀ * P'⁻¹ * 𝔞.1 ^ 2 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hdet, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hγ_adj : (γ : Matrix (Fin 2) (Fin 2) F) =
      (γ.det : F) • !![((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1, -((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1;
        -((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0, ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0] := by
    have h1 : (((γ⁻¹)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = (γ.det : F) • ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Ring.inverse_unit, inv_inv]
    rw [inv_inv] at h1; rw [h1]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have h00' : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((P' * P₀⁻¹ * 𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [Matrix.coe_units_inv]; simpa only [Units.val_mul] using h00
  have h01' : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((P' * 𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [Matrix.coe_units_inv]; simpa only [Units.val_mul] using h01
  have h10' : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((P₀⁻¹ * 𝔞.1⁻¹ * (N₁ * N₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [Matrix.coe_units_inv]; simpa only [hN12, Units.val_mul] using h10
  have h11' : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((𝔞.1⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [Matrix.coe_units_inv]; simpa only [Units.val_inv_eq_inv_val] using h11
  have hadj : ∀ {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F}, e ∈ (A : FractionalIdeal (𝓞 F)⁰ F) →
      P₀ * P'⁻¹ * 𝔞.1 ^ 2 * A = B → (γ.det : F) * e ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := fun he hB ↦ by
    rw [← hB, Units.val_mul]; exact FractionalIdeal.mul_mem_mul hdet_mem he
  have hg00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ ((P₀ * P'⁻¹ * 𝔞.1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hγ_adj]; exact hadj h11' (by apply Additive.ofMul.injective; simp only [pow_two, ofMul_mul, ofMul_inv]; abel)
  have hg01 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ ((P₀ * 𝔞.1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hγ_adj]; change (γ.det : F) * -(((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) ∈ _; rw [mul_neg]; exact Submodule.neg_mem _ (hadj h01' (by apply Additive.ofMul.injective; simp only [pow_two, ofMul_mul, ofMul_inv]; abel))
  have hg10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ ((P'⁻¹ * 𝔞.1 * (N₁ * N₂) : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hγ_adj]; change (γ.det : F) * -(((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0) ∈ _; rw [mul_neg]; exact Submodule.neg_mem _ (hadj h10' (by apply Additive.ofMul.injective; simp only [pow_two, ofMul_mul, ofMul_inv]; abel))
  have hg11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ ((𝔞.1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by rw [hγ_adj]; exact hadj h00' (by apply Additive.ofMul.injective; simp only [pow_two, ofMul_mul, ofMul_inv]; abel)
  have hmul_inv_self : ∀ p : F × F, diamondMulR γ (diamondMulR γ⁻¹ p) = p := fun p ↦ by
    have hmul : ∀ g₁ g₂ : GL (Fin 2) F, diamondMulR g₂ (diamondMulR g₁ p) = diamondMulR (g₁ * g₂) p := fun g₁ g₂ ↦ by
      ext <;> simp only [diamondMulR, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [hmul, inv_mul_cancel]; ext <;> simp [diamondMulR]
  have hcg : ∀ {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {z : F}, z ∈ (A : FractionalIdeal (𝓞 F)⁰ F) → A = B → z ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := fun hz h ↦ h ▸ hz
  have hmono : ∀ {A B C : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {z : F}, z ∈ (A : FractionalIdeal (𝓞 F)⁰ F) → (C : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 →
      B * C = A → z ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := fun {A B C z} hz hC hBC ↦ by
    rw [← hBC, Units.val_mul] at hz; exact ((mul_le_mul_of_nonneg_left hC (FractionalIdeal.zero_le (B : FractionalIdeal (𝓞 F)⁰ F))).trans_eq (mul_one _)) hz
  have hmono_inv : ∀ {A B : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {z : F} (𝔪 : (Ideal (𝓞 F))⁰), z ∈ (A : FractionalIdeal (𝓞 F)⁰ F) →
      A * (FractionalIdeal.mk0 F 𝔪)⁻¹ = B → z ∈ (B : FractionalIdeal (𝓞 F)⁰ F) := fun {A B z} 𝔪 hz hAB ↦ by
    rw [← hAB, Units.val_mul]
    exact (le_trans (mul_one (A : FractionalIdeal (𝓞 F)⁰ F)).ge (mul_le_mul_of_nonneg_left (hone_le_inv 𝔪) (FractionalIdeal.zero_le (A : FractionalIdeal (𝓞 F)⁰ F)))) hz
  intro 𝔯' J₁ I₂ J₂ J₁' I₂' J₂'
  refine ⟨fun p ↦ ⟨diamondMulR_mem ?_ ?_ ?_ ?_, fun hp ↦ hmul_inv_self p ▸ diamondMulR_mem ?_ ?_ ?_ ?_ hp⟩,
    fun p ↦ ⟨diamondMulR_mem ?_ ?_ ?_ ?_, fun hp ↦ hmul_inv_self p ▸ diamondMulR_mem ?_ ?_ ?_ ?_ hp⟩⟩
  · exact hcg h00' (by apply Additive.ofMul.injective; simp only [𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hmono_inv 𝔫₂ h01' (by apply Additive.ofMul.injective; simp only [𝔯', I₂, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hmono h10' (hle_one 𝔫₁) (by apply Additive.ofMul.injective; simp only [I₂', 𝔯', N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hcg h11' (by apply Additive.ofMul.injective; simp only [I₂', I₂, 𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hcg hg00 (by apply Additive.ofMul.injective; simp only [𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hmono_inv 𝔫₂ hg01 (by apply Additive.ofMul.injective; simp only [I₂', 𝔯', N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hmono hg10 (hle_one 𝔫₁) (by apply Additive.ofMul.injective; simp only [I₂, 𝔯', N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hcg hg11 (by apply Additive.ofMul.injective; simp only [I₂, I₂', 𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hcg h00' (by apply Additive.ofMul.injective; simp only [J₁', J₁, 𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hmono_inv 𝔫₂ h01' (by apply Additive.ofMul.injective; simp only [J₁', J₂, 𝔯', hN12, N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hmono h10' (hle_one 𝔫₁) (by apply Additive.ofMul.injective; simp only [J₂', J₁, 𝔯', hN12, N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hcg h11' (by apply Additive.ofMul.injective; simp only [J₂', J₂, 𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hcg hg00 (by apply Additive.ofMul.injective; simp only [J₁, J₁', 𝔯', ofMul_mul, ofMul_inv]; abel)
  · exact hmono_inv 𝔫₂ hg01 (by apply Additive.ofMul.injective; simp only [J₁, J₂', 𝔯', hN12, N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hmono hg10 (hle_one 𝔫₁) (by apply Additive.ofMul.injective; simp only [J₂, J₁', 𝔯', hN12, N₁, N₂, ofMul_mul, ofMul_inv]; abel)
  · exact hcg hg11 (by apply Additive.ofMul.injective; simp only [J₂, J₂', 𝔯', ofMul_mul, ofMul_inv]; abel)

end Lib.HilbertModularForms
