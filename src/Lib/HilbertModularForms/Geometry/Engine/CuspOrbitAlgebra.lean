module

public import Lib.HilbertModularForms.Interface.CuspLabels
import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Structure of `C_pkSpace`, `borelSign`, `diamondCusp`, and Cusp-Level Pullbacks

Establishes the multiplicative, diamond-equivariant, level-pullback, and finiteness properties of
`borelSign`, `diamondCusp`, `C_pkSpace`, and `C_pkMod` (arbitrary `R`-module coefficients),
feeding `AlgHMFData.constAlg` and `Sil24Prop82Geom.eB_cusp`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F]

/-- Module-valued `p`-unramified constant-term submodule `C_{p,k}(𝔫, B)` for an arbitrary
`R`-module `B` (agreeing with `C_pkSpace p k 𝔫 R` when `B = R`). -/
def C_pkMod (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (R : Type*) [CommRing R]
    (B : Type*) [AddCommGroup B] [Module R B] :
    Submodule R (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) where
  carrier := {φ | (∀ g, mkAdelicCusp 𝔫 g ∉ CuspPUnram p 𝔫 → φ g = 0) ∧
    (∀ g, ∀ u ∈ K1 𝔫, φ (g * u) = φ g) ∧
    (∀ g, ∀ b ∈ BorelPlus F, φ (diagEmb b * g) = borelSign k ℤ b • φ g)}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  add_mem' {φ₁ φ₂} h₁ h₂ :=
    ⟨fun g hg ↦ by simp [h₁.1 g hg, h₂.1 g hg],
     fun g u hu ↦ by simp [h₁.2.1 g u hu, h₂.2.1 g u hu],
     fun g b hb ↦ by simp [h₁.2.2 g b hb, h₂.2.2 g b hb, smul_add]⟩
  smul_mem' r {φ} h :=
    ⟨fun g hg ↦ by simp [h.1 g hg],
     fun g u hu ↦ by simp [h.2.1 g u hu],
     fun g b hb ↦ by simp [h.2.2 g b hb, smul_comm r]⟩

/-- Level-`1` to level-`𝔫` cusp pullback indicator map on `GL₂(𝔸ᶠ) → B`, zero outside
`CuspPUnram p 𝔫`. -/
def cuspPullbackMap (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) {R B : Type*} [CommRing R]
    [AddCommGroup B] [Module R B] :
    (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) →ₗ[R] (GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → B) where
  toFun φ g := open Classical in if mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then φ g else 0
  map_add' _ _ := by
    classical ext g; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    classical ext g; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private theorem invCol_mul_scalarGL (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (i : Fin 2) (v : HeightOneSpectrum (𝓞 F)) :
    invCol (g * scalarGL z) i v = ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v * invCol g i v := by
  have hm : (↑(g * scalarGL z)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      (Matrix.diagonal fun _ : Fin 2 ↦ ((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) := by
    rw [mul_inv_rev, ← map_inv]; rfl
  change (((↑(g * scalarGL z)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i 0) v) = _
  rw [hm, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> simp [invCol]

private theorem scalarGL_mul_comm (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    g * scalarGL z = scalarGL z * g := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem borelSign_one (k : ℤ) (B : Type*) [Ring B] : borelSign k B (1 : GL (Fin 2) F) = 1 := by
  simp [borelSign]

theorem borelSign_sq (k : ℤ) (B : Type*) [Ring B] (b : GL (Fin 2) F) :
    borelSign k B b ^ 2 = 1 := by
  unfold borelSign
  split_ifs <;> simp

theorem borelSign_mul (k : ℤ) (B : Type*) [CommRing B] {b₁ b₂ : GL (Fin 2) F}
    (hb₁ : b₁ ∈ BorelPlus F) (hb₂ : b₂ ∈ BorelPlus F) :
    borelSign k B (b₁ * b₂) = borelSign k B b₁ * borelSign k B b₂ := by
  have h11 : ((b₁ * b₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
      (b₁ : Matrix (Fin 2) (Fin 2) F) 1 1 * (b₂ : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb₁.2]
  have hn₁ : Algebra.norm ℚ ((b₁ : Matrix (Fin 2) (Fin 2) F) 1 1) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (borel_diag_entries_ne_zero hb₁).2
  have hn₂ : Algebra.norm ℚ ((b₂ : Matrix (Fin 2) (Fin 2) F) 1 1) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr (borel_diag_entries_ne_zero hb₂).2
  unfold borelSign
  rw [h11, map_mul (Algebra.norm ℚ)]
  by_cases hk : Even k
  · simp [hk]
  · by_cases h₁ : 0 < Algebra.norm ℚ ((b₁ : Matrix (Fin 2) (Fin 2) F) 1 1) <;>
      by_cases h₂ : 0 < Algebra.norm ℚ ((b₂ : Matrix (Fin 2) (Fin 2) F) 1 1)
    · simp [hk, h₁, h₂, mul_pos h₁ h₂]
    · have h₂' : Algebra.norm ℚ ((b₂ : Matrix (Fin 2) (Fin 2) F) 1 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp h₂) hn₂
      simp [hk, h₁, h₂, (mul_neg_of_pos_of_neg h₁ h₂').not_gt]
    · have h₁' : Algebra.norm ℚ ((b₁ : Matrix (Fin 2) (Fin 2) F) 1 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp h₁) hn₁
      simp [hk, h₁, h₂, (mul_neg_of_neg_of_pos h₁' h₂).not_gt]
    · have h₁' : Algebra.norm ℚ ((b₁ : Matrix (Fin 2) (Fin 2) F) 1 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp h₁) hn₁
      have h₂' : Algebra.norm ℚ ((b₂ : Matrix (Fin 2) (Fin 2) F) 1 1) < 0 :=
        lt_of_le_of_ne (not_lt.mp h₂) hn₂
      simp [hk, h₁, h₂, mul_pos_of_neg_of_neg h₁' h₂']

theorem borelSign_add (k₁ k₂ : ℤ) (B : Type*) [Ring B] (b : GL (Fin 2) F) :
    borelSign (k₁ + k₂) B b = borelSign k₁ B b * borelSign k₂ B b := by
  unfold borelSign
  by_cases hk₁ : Even k₁ <;> by_cases hk₂ : Even k₂ <;>
    by_cases hn : 0 < Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) <;>
    simp [Int.even_add, hk₁, hk₂, hn]

theorem C_pkMod_eq_C_pkSpace (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (A : Type*) [CommRing A] :
    C_pkMod p k 𝔫 A A = C_pkSpace p k 𝔫 A := by
  ext φ
  simp only [C_pkMod, C_pkSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun g b ↦ ?_
  unfold borelSign
  split_ifs <;> simp

theorem C_pkSpace_mul_mem {p : ℕ} {k₁ k₂ : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {A : Type*} [CommRing A]
    {φ₁ φ₂ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → A}
    (h₁ : φ₁ ∈ C_pkSpace p k₁ 𝔫 A) (h₂ : φ₂ ∈ C_pkSpace p k₂ 𝔫 A) :
    (fun g ↦ φ₁ g * φ₂ g) ∈ C_pkSpace p (k₁ + k₂) 𝔫 A :=
  ⟨fun g hg ↦ by simp [h₁.1 g hg],
   fun g u hu ↦ by simp [h₁.2.1 g u hu, h₂.2.1 g u hu],
   fun g b hb ↦ by dsimp only; rw [h₁.2.2 g b hb, h₂.2.2 g b hb, borelSign_add]; ring⟩

theorem cuspPullbackMap_mem_C_pkSpace {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {A : Type*} [CommRing A]
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → A} (hφ : φ ∈ C_pkSpace p k 1 A) :
    cuspPullbackMap p 𝔫 (R := A) φ ∈ C_pkSpace p k 𝔫 A := by
  classical
  refine ⟨fun g hg ↦ by simp [cuspPullbackMap, hg], fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
  · have hmk : mkAdelicCusp 𝔫 (g * u) = mkAdelicCusp 𝔫 g :=
      Quotient.sound ⟨1, one_mem _, u⁻¹, inv_mem hu, by simp [mul_assoc]⟩
    have hu1 : u ∈ K1 (1 : (Ideal (𝓞 F))⁰) :=
      level1_mono F (by simp [Ideal.one_eq_top] : 𝔫.1 ≤ (1 : (Ideal (𝓞 F))⁰).1) hu
    simp only [cuspPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, hmk]
    split_ifs
    · exact hφ.2.1 g u hu1
    · rfl
  · have hmk : mkAdelicCusp 𝔫 (diagEmb b * g) = mkAdelicCusp 𝔫 g :=
      Quotient.sound ⟨b⁻¹, inv_mem hb, 1, one_mem _, by simp [← mul_assoc]⟩
    simp only [cuspPullbackMap, LinearMap.coe_mk, AddHom.coe_mk, hmk]
    split_ifs
    · exact hφ.2.2 g b hb
    · simp

theorem mem_CuspPUnram_mul_scalarGL_iff (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (z : 𝔸ᶠ[𝓞 F, F]ˣ) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    mkAdelicCusp 𝔫 (g * scalarGL z) ∈ CuspPUnram p 𝔫 ↔ mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 := by
  change cuspInftyPred (pPartIdeal p 𝔫) 𝔫 (g * scalarGL z) ↔ cuspInftyPred (pPartIdeal p 𝔫) 𝔫 g
  refine forall_congr' fun v ↦ ?_
  set s := Valued.v (((z⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) v)
  have hs : 0 < s := (Valued.v).pos_iff.mpr (coe_units_apply_ne_zero z⁻¹ v)
  have hmax : max (Valued.v (invCol (g * scalarGL z) 0 v)) (Valued.v (invCol (g * scalarGL z) 1 v)) =
      s * max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) := by
    rw [invCol_mul_scalarGL z g 0 v, invCol_mul_scalarGL z g 1 v, map_mul, map_mul]
    rcases le_total (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v)) with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_left h zero_le)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_left h zero_le)]
  rw [hmax, invCol_mul_scalarGL z g 1 v, map_mul]
  change s * Valued.v (invCol g 1 v) ≤ _ * (s * max (Valued.v (invCol g 0 v)) (Valued.v (invCol g 1 v))) ↔ _
  rw [← mul_assoc, mul_comm _ s, mul_assoc]
  exact mul_le_mul_iff_right₀ hs

theorem diamondCusp_mem_C_pkSpace {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) {A : Type*} [CommRing A]
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → A} (hφ : φ ∈ C_pkSpace p k 𝔫 A) :
    diamondCusp 𝔫 𝔞 A φ ∈ C_pkSpace p k 𝔫 A := by
  refine ⟨fun g hg ↦ hφ.1 _ ((mem_CuspPUnram_mul_scalarGL_iff p 𝔫 _ g).not.mpr hg),
    fun g u hu ↦ ?_, fun g b hb ↦ ?_⟩
  · change φ (g * u * scalarGL (primeToIdele 𝔫 𝔞)) = φ (g * scalarGL (primeToIdele 𝔫 𝔞))
    rw [mul_assoc, scalarGL_mul_comm, ← mul_assoc]
    exact hφ.2.1 _ u hu
  · change φ (diagEmb b * g * scalarGL (primeToIdele 𝔫 𝔞)) =
      borelSign k A b * φ (g * scalarGL (primeToIdele 𝔫 𝔞))
    rw [mul_assoc]
    exact hφ.2.2 _ b hb

theorem const_one_mem_C_pkSpace_levelOne {p : ℕ} {k : ℤ} (hk : Even k) (A : Type*) [CommRing A] :
    (fun _ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ↦ (1 : A)) ∈ C_pkSpace p k 1 A := by
  refine ⟨fun g hg ↦ absurd (fun v ↦ ?_) hg, fun _ _ _ ↦ rfl, fun _ b _ ↦ by simp [borelSign, hk]⟩
  have hexp : (narrowRayModulus (1 : (Ideal (𝓞 F))⁰)).exponent v = 0 := by
    by_contra hne
    have hdvd := (Modulus.mem_support_iff _ v).mp
      ((Modulus.mem_support_iff_exponent_ne_zero _ v).mpr hne)
    exact v.isPrime.ne_top (top_le_iff.mp (Ideal.le_of_dvd (by simpa using hdvd)))
  simp [hexp]

theorem moduleFinite_C_pkSpace [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (p : ℕ) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (A : Type*) [CommRing A] [IsNoetherianRing A] :
    Module.Finite A (C_pkSpace p k 𝔫 A) := by
  have : Finite (AdelicCusp F 𝔫) := finite_adelicCusp P 𝔫
  let eval : C_pkSpace p k 𝔫 A →ₗ[A] (AdelicCusp F 𝔫 → A) :=
    { toFun := fun φ C ↦ φ.1 C.out
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Module.Finite.of_injective eval fun φ₁ φ₂ h ↦ Subtype.ext <| funext fun g ↦ ?_
  obtain ⟨b, hb, u, hu, hg⟩ := Quotient.exact (Quotient.out_eq (mkAdelicCusp 𝔫 g))
  have hout : φ₁.1 (mkAdelicCusp 𝔫 g).out = φ₂.1 (mkAdelicCusp 𝔫 g).out :=
    congrFun h (mkAdelicCusp 𝔫 g)
  rw [hg, φ₁.2.2.1 _ u hu, φ₂.2.2.1 _ u hu, φ₁.2.2.2 _ b hb, φ₂.2.2.2 _ b hb, hout]

end Lib.HilbertModularForms.Geometry.Engine
