module

public import Lib.HilbertModularForms.Analytic.QExpansion
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.TypeStar

/-!
# Hecke operators and level raising on `q`-expansions

This file defines:
* `Lib.HilbertModularForms.heckeQ`: explicit DK eq. (97) Hecke action on `QExpansion F A` for a
  nonzero (prime) ideal `𝔮` and nebentypus `ψ : G_𝔫^+ →* Aˣ`. When `𝔮 ∣ 𝔫`, `charOnIdeal ψ 𝔮 = 0`,
  recovering `U_𝔮`.
* `Lib.HilbertModularForms.levelRaiseQ`: formal level raising `c ↦ c | 𝔮` (DK eq. (92)).
* `Lib.HilbertModularForms.levelRaise`: analytic level raising `f ↦ (N 𝔮)^{-k/2} R(diag(ϖ_𝔮⁻¹, 1)) f`.
* `Lib.HilbertModularForms.qExp_levelRaise`: convention-pinning compatibility `qExp (levelRaise f) =
  levelRaiseQ (qExp f)` (Risk R1).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F]

/-- Exact quotient `𝔪 / 𝔮` in `(Ideal (𝓞 F))⁰` when `𝔮 ∣ 𝔪` (junk otherwise). -/
def idealDiv (𝔪 𝔮 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 F))⁰ :=
  Classical.epsilon fun 𝔯 : (Ideal (𝓞 F))⁰ ↦ 𝔪 = 𝔮 * 𝔯

/-- Explicit Hecke operator `T_𝔮` (or `U_𝔮` when `𝔮 ∣ 𝔫`) on formal `q`-expansions over any
commutative ring `A` (DK eq. (97), valid for `k ≥ 1`). -/
def heckeQ {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔮 : (Ideal (𝓞 F))⁰) :
    QExpansion F A →ₗ[A] QExpansion F A where
  toFun c :=
    open Classical in
    (fun 𝔪 ↦
        c.coeff (𝔪 * 𝔮) +
          if 𝔮.1 ∣ 𝔪.1 then
            charOnIdeal ψ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat *
              c.coeff (idealDiv 𝔪 𝔮)
          else
            0,
     fun cl ↦
        c.const (cl * (NarrowClassGroup.mk0 𝔮)⁻¹) +
          charOnIdeal ψ 𝔮.1 * (Ideal.absNorm 𝔮.1 : A) ^ (k - 1).toNat *
            c.const (cl * NarrowClassGroup.mk0 𝔮))
  map_add' c₁ c₂ := by
    classical
    ext 𝔪
    · simp only [QExpansion.coeff, Prod.fst_add, Pi.add_apply]
      split_ifs <;> ring
    · simp only [QExpansion.const, Prod.snd_add, Pi.add_apply]
      ring
  map_smul' a c := by
    classical
    ext 𝔪
    · simp only [QExpansion.coeff, RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [QExpansion.const, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      ring

/-- Formal level raising `c ↦ c | 𝔮` on `QExpansion F A` (DK eq. (92)). -/
def levelRaiseQ {A : Type*} [CommRing A] (𝔮 : (Ideal (𝓞 F))⁰) :
    QExpansion F A →ₗ[A] QExpansion F A where
  toFun c :=
    open Classical in
    (fun 𝔞 ↦ if 𝔮.1 ∣ 𝔞.1 then c.coeff (idealDiv 𝔞 𝔮) else 0,
     fun cl ↦ c.const (cl * NarrowClassGroup.mk0 𝔮))
  map_add' c₁ c₂ := by
    classical
    ext 𝔞
    · simp only [QExpansion.coeff, Prod.fst_add, Pi.add_apply]
      split_ifs <;> ring
    · simp only [QExpansion.const, Prod.snd_add, Pi.add_apply]
  map_smul' a c := by
    classical
    ext 𝔞
    · simp only [QExpansion.coeff, RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    · simp only [QExpansion.const, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]

/-- Analytic level raising `f ↦ f | 𝔮` at weight `k`: right translation by `diag(ϖ_𝔮⁻¹, 1)`
scaled by `(N 𝔮)^{-k/2}` (pinned against DK eq. (92) by `qExp_levelRaise`). -/
def levelRaise (k : ℤ) (𝔮 : (Ideal (𝓞 F))⁰) : AdelicFn F →ₗ[ℂ] AdelicFn F :=
  (((Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
    rightTranslate (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1)

/-! ### Main theorems -/

theorem idealDiv_spec {𝔪 𝔮 : (Ideal (𝓞 F))⁰} (h : 𝔮.1 ∣ 𝔪.1) : 𝔪 = 𝔮 * idealDiv 𝔪 𝔮 := by
  let _ := ‹NumberField F›
  obtain ⟨r, hr⟩ := h
  exact Classical.epsilon_spec (p := fun 𝔯 : (Ideal (𝓞 F))⁰ ↦ 𝔪 = 𝔮 * 𝔯)
    ⟨⟨r, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ nonZeroDivisors.ne_zero 𝔪.2 (by simp [hr, h0])⟩, Subtype.ext hr⟩

theorem heckeQ_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) (𝔮 : (Ideal (𝓞 F))⁰) (c : QExpansion F A) :
    QExpansion.map φ (heckeQ k 𝔫 ψ 𝔮 c) = heckeQ k 𝔫 ((Units.map φ.toMonoidHom).comp ψ) 𝔮 (QExpansion.map φ c) := by
  classical
  ext 𝔪
  · simp only [QExpansion.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, map_add]; congr 1; by_cases h : 𝔮.1 ∣ 𝔪.1 <;> simp [h, charOnIdeal_map]
  · simp [QExpansion.map, heckeQ, QExpansion.const, charOnIdeal_map]

theorem levelRaiseQ_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (𝔮 : (Ideal (𝓞 F))⁰) (c : QExpansion F A) :
    QExpansion.map φ (levelRaiseQ 𝔮 c) = levelRaiseQ 𝔮 (QExpansion.map φ c) := by
  classical
  ext 𝔞 <;> [simp only [QExpansion.map, AddMonoidHom.coe_mk, ZeroHom.coe_mk, levelRaiseQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff]; rfl]
  by_cases h : 𝔮.1 ∣ 𝔞.1 <;> simp [h]

theorem heckeQ_comm {A : Type*} [CommRing A] (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Aˣ)
    {𝔮₁ 𝔮₂ : (Ideal (𝓞 F))⁰} (h𝔮₁ : 𝔮₁.1.IsPrime) (h𝔮₂ : 𝔮₂.1.IsPrime) (c : QExpansion F A) :
    heckeQ k 𝔫 ψ 𝔮₁ (heckeQ k 𝔫 ψ 𝔮₂ c) = heckeQ k 𝔫 ψ 𝔮₂ (heckeQ k 𝔫 ψ 𝔮₁ c) := by
  classical
  by_cases h12 : 𝔮₁ = 𝔮₂; · subst h12; rfl
  have nd : ∀ {𝔭 𝔮 : (Ideal (𝓞 F))⁰}, 𝔭 ≠ 𝔮 → 𝔭.1.IsPrime → 𝔮.1.IsPrime → ¬ 𝔮.1 ∣ 𝔭.1 := fun {𝔭 _} hne hp hq hd ↦ hne (Subtype.ext ((hp.isMaximal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔭.2)).eq_of_le hq.ne_top (Ideal.le_of_dvd hd)))
  have mc : ∀ {𝔮 a b : (Ideal (𝓞 F))⁰}, 𝔮 * a = 𝔮 * b → a = b := fun {𝔮 _ _} h ↦ Subtype.ext (mul_left_cancel₀ (nonZeroDivisors.ne_zero 𝔮.2) (congrArg Subtype.val h))
  have pd : ∀ {𝔮 : Ideal (𝓞 F)}, 𝔮.IsPrime → ∀ {a b : Ideal (𝓞 F)}, 𝔮 ∣ a * b ↔ 𝔮 ∣ a ∨ 𝔮 ∣ b := fun hq ↦ by simp only [Ideal.dvd_iff_le]; exact hq.mul_le
  ext 𝔪
  · have hd12 := nd h12 h𝔮₁ h𝔮₂; have hd21 := nd (Ne.symm h12) h𝔮₂ h𝔮₁
    have hm2 : 𝔮₂.1 ∣ (𝔪 * 𝔮₁).1 ↔ 𝔮₂.1 ∣ 𝔪.1 := by simpa [hd12] using pd h𝔮₂ (a := 𝔪.1) (b := 𝔮₁.1)
    have hm1 : 𝔮₁.1 ∣ (𝔪 * 𝔮₂).1 ↔ 𝔮₁.1 ∣ 𝔪.1 := by simpa [hd21] using pd h𝔮₁ (a := 𝔪.1) (b := 𝔮₂.1)
    have h1m : ∀ h2 : 𝔮₂.1 ∣ 𝔪.1, 𝔮₁.1 ∣ (idealDiv 𝔪 𝔮₂).1 ↔ 𝔮₁.1 ∣ 𝔪.1 := fun h2 ↦ by rw [congrArg Subtype.val (idealDiv_spec h2), Submonoid.coe_mul, pd h𝔮₁]; simp [hd21]
    have h2m : ∀ h1 : 𝔮₁.1 ∣ 𝔪.1, 𝔮₂.1 ∣ (idealDiv 𝔪 𝔮₁).1 ↔ 𝔮₂.1 ∣ 𝔪.1 := fun h1 ↦ by rw [congrArg Subtype.val (idealDiv_spec h1), Submonoid.coe_mul, pd h𝔮₂]; simp [hd12]
    have ha : ∀ h2 : 𝔮₂.1 ∣ 𝔪.1, idealDiv (𝔪 * 𝔮₁) 𝔮₂ = idealDiv 𝔪 𝔮₂ * 𝔮₁ := fun h2 ↦ mc (by rw [← idealDiv_spec (hm2.mpr h2), ← mul_assoc, ← idealDiv_spec h2])
    have hb : ∀ h1 : 𝔮₁.1 ∣ 𝔪.1, idealDiv (𝔪 * 𝔮₂) 𝔮₁ = idealDiv 𝔪 𝔮₁ * 𝔮₂ := fun h1 ↦ mc (by rw [← idealDiv_spec (hm1.mpr h1), ← mul_assoc, ← idealDiv_spec h1])
    simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.coeff, hm2, hm1]; have heq12 := mul_right_comm 𝔪 𝔮₁ 𝔮₂
    by_cases h1 : 𝔮₁.1 ∣ 𝔪.1 <;> by_cases h2 : 𝔮₂.1 ∣ 𝔪.1
    · have hc : idealDiv (idealDiv 𝔪 𝔮₁) 𝔮₂ = idealDiv (idealDiv 𝔪 𝔮₂) 𝔮₁ := mc (𝔮 := 𝔮₁ * 𝔮₂) <| by rw [mul_assoc, ← idealDiv_spec ((h2m h1).mpr h2), ← idealDiv_spec h1, mul_comm 𝔮₁ 𝔮₂, mul_assoc, ← idealDiv_spec ((h1m h2).mpr h1), ← idealDiv_spec h2]
      simp only [h1, h2, (h1m h2).mpr h1, (h2m h1).mpr h2, ↓reduceIte, heq12, ha h2, hb h1, hc]; ring
    · simp only [h1, h2, (h2m h1).not.mpr h2, ↓reduceIte, heq12, hb h1]; ring
    · simp only [h1, h2, (h1m h2).not.mpr h1, ↓reduceIte, heq12, ha h2]; ring
    · simp only [h1, h2, ↓reduceIte, heq12]
  · simp only [heckeQ, LinearMap.coe_mk, AddHom.coe_mk, QExpansion.const, mul_right_comm _ (NarrowClassGroup.mk0 𝔮₁)⁻¹, mul_right_comm _ (NarrowClassGroup.mk0 𝔮₁)]; ring

section TotallyReal
variable [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
private theorem diagGL_one_mul (a b : 𝔸ᶠ[𝓞 F, F]ˣ) : diagGL a 1 * diagGL b 1 = diagGL (a * b) 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply]

omit [IsTotallyReal F] in
private theorem diagGL_one_inv (a : 𝔸ᶠ[𝓞 F, F]ˣ) : (diagGL a 1)⁻¹ = diagGL a⁻¹ 1 := inv_eq_of_mul_eq_one_right (by rw [diagGL_one_mul, mul_inv_cancel]; ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL])

omit [IsTotallyReal F] in
private theorem conj_mem_K1_of_mem_K1_mul {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 (𝔫 * 𝔮)) :
    let ϖ := idealIdele (FractionalIdeal.mk0 F 𝔮); diagGL ϖ 1 * u * (diagGL ϖ 1)⁻¹ ∈ K1 𝔫 := by
  intro ϖ; have hϖ_id : toFractionalIdeal ϖ = FractionalIdeal.mk0 F 𝔮 := toFractionalIdeal_idealIdele _
  have hϖ_int : (ϖ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff ϖ).mp (by rw [hϖ_id, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  obtain ⟨tₙ, htₙ⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔫)
  have htₙ_int : (tₙ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff tₙ).mp (by rw [htₙ, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  have h10_fa : ∀ {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, v ∈ K1 (𝔫 * 𝔮) → (v : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (↑ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔫) := fun {v} hv ↦ by
    obtain ⟨_, _, hv10, _⟩ := (mem_level1_iff (N := (𝔫 * 𝔮).1)).mp hv; rw [mem_finiteAdelicIdeal_iff tₙ htₙ]
    convert (mem_finiteAdelicIdeal_iff (tₙ * ϖ) (by rw [map_mul, htₙ, hϖ_id]; ext x; simp)).mp (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (𝔫 * 𝔮).2) hv10) using 1; simp only [mul_inv_rev, Units.val_mul]; ring
  have hconj (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i j : Fin 2) := TauCeti.diagGL_mul_mul_inv_apply ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)] v i j
  have hconj_int : ∀ {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, v ∈ K1 (𝔫 * 𝔮) → ∀ i j, ((diagGL ϖ 1 * v * (diagGL ϖ 1)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun {v} hv i j ↦ by
    obtain ⟨hv_int, _, _, _⟩ := (mem_level1_iff (N := (𝔫 * 𝔮).1)).mp hv
    change ((TauCeti.diagGL ![ϖ, 1] * v * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ _; rw [hconj v i j]; fin_cases i <;> fin_cases j <;> dsimp
    · rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]; exact hv_int 0 0
    · rw [inv_one, Units.val_one, mul_one]; exact mul_mem hϖ_int (hv_int 0 1)
    · rw [one_mul]; simpa only [← mul_assoc, Units.mul_inv, one_mul] using mul_mem htₙ_int ((mem_finiteAdelicIdeal_iff tₙ htₙ).mp (h10_fa hv))
    · rw [inv_one, Units.val_one, one_mul, mul_one]; exact hv_int 1 1
  rw [mem_level1_iff]; refine ⟨hconj_int hu, fun i j ↦ by rw [show (diagGL ϖ 1 * u * (diagGL ϖ 1)⁻¹)⁻¹ = diagGL ϖ 1 * u⁻¹ * (diagGL ϖ 1)⁻¹ by group]; exact hconj_int ((K1 (𝔫 * 𝔮)).inv_mem hu) i j, ?_, ?_⟩
  · rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)]; change ((TauCeti.diagGL ![ϖ, 1] * u * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ _; rw [hconj u 1 0]; simpa using h10_fa hu
  · obtain ⟨_, _, _, hu11⟩ := (mem_level1_iff (N := (𝔫 * 𝔮).1)).mp hu; exact (show (⟨_, hconj_int hu 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨_, (mem_level1_iff.mp hu).1 1 1⟩ - 1 from Subtype.ext (by simp [show ((diagGL ϖ 1 * u * (diagGL ϖ 1)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 from by change ((TauCeti.diagGL ![ϖ, 1] * u * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = _; rw [hconj u 1 1]; simp])) ▸ completedIdeal_mono F (Ideal.mul_le_left : (𝔫 * 𝔮).1 ≤ 𝔫.1) hu11

theorem levelRaise_mem {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k 𝔮 f ∈ ModularForms k (K1 (𝔫 * 𝔮)) := by
  let h := diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1
  refine Submodule.smul_mem _ _ ⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by simpa [rightTranslate, mul_assoc] using (mem_automorphicSubmodule_iff.mp hf.1.1.1) γ hγ (g * h),
    mem_invariantSubmodule_iff.mpr fun u hu z g ↦ ?_⟩, fun g ↦ hf.1.2 (g * h)⟩, fun g ↦ hf.2 (g * h)⟩
  rw [show rightTranslate h f z (g * u) = f z ((g * h) * (h⁻¹ * u * h)) by simp [rightTranslate, mul_assoc]]
  exact (mem_invariantSubmodule_iff.mp hf.1.1.2) _ (by rw [show h⁻¹ = diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1 from diagGL_one_inv _, show h = (diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮)) 1)⁻¹ from (diagGL_one_inv _).symm]; exact conj_mem_K1_of_mem_K1_mul hu) z (g * h)

theorem levelRaise_mem_CuspForms {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ CuspForms k (K1 𝔫)) :
    levelRaise k 𝔮 f ∈ CuspForms k (K1 (𝔫 * 𝔮)) := ⟨levelRaise_mem hf.1, Submodule.smul_mem _ _ fun g ↦ hf.2 (g * _)⟩

theorem levelRaise_mem_char {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F}
    (hf : f ∈ ModularFormsChar k 𝔫 χ) : levelRaise k 𝔮 f ∈ ModularFormsChar k (𝔫 * 𝔮) (χ.comp (classMap (narrowRayModulus_dvd_mul 𝔫 𝔮))) := by
  simp only [ModularFormsChar, Submodule.mem_inf, Submodule.mem_iInf] at hf ⊢; refine ⟨levelRaise_mem hf.1, fun 𝔞 ↦ ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  let x := primeToIdele (𝔫 * 𝔮) 𝔞; let 𝔞' : idealsPrimeTo (narrowRayModulus 𝔫) := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono (narrowRayModulus_dvd_mul 𝔫 𝔮)) 𝔞
  have hcomm : diamond (𝔫 * 𝔮) 𝔞 (levelRaise k 𝔮 f) = levelRaise k 𝔮 (rightTranslate (scalarGL x) f) := by
    ext z g; simp [diamond, levelRaise, rightTranslate, x, mul_assoc, show scalarGL x * diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1 = diagGL (idealIdele (FractionalIdeal.mk0 F 𝔮))⁻¹ 1 * scalarGL x by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]]
  have hfd := hf.2 𝔞'; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfd
  rw [hcomm, diamond_eq_rightTranslate_scalarGL 𝔞' (by rw [toFractionalIdeal_primeToIdele (𝔫 * 𝔮) 𝔞]; simp [𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion]) (fun v hv ↦ primeToIdele_apply_eq_one (𝔫 * 𝔮) 𝔞 (dvd_mul_of_dvd_left hv 𝔮.1)) hf.1, hfd, map_smul]; simp [classMap_rayClassMk]; rfl

private theorem eF_addReal (b x : F) (z : HilbertHalfSpace F) :
    eF b (addReal x z) = Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (b * x) : ℂ)) * eF b z := by
  let e : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) := ⟨fun w ↦ (InfinitePlace.embedding w).toRatAlgHom, fun φ ↦ InfinitePlace.mk φ.toRingHom,
    fun w ↦ InfinitePlace.mk_embedding w, fun φ ↦ AlgHom.toRingHom_injective (InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ.toRingHom))⟩
  have htr : ∑ w : InfinitePlace F, (realEmb w (b * x) : ℂ) = (Algebra.trace ℚ F (b * x) : ℂ) := by
    rw [show (Algebra.trace ℚ F (b * x) : ℂ) = algebraMap ℚ ℂ (Algebra.trace ℚ F (b * x)) from rfl, trace_eq_sum_embeddings ℂ]
    exact Fintype.sum_equiv e (fun w ↦ (realEmb w (b * x) : ℂ)) (fun φ ↦ φ (b * x)) fun w ↦ InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) (b * x)
  unfold eF addReal; rw [← Complex.exp_add, ← mul_add]; congr 2; simp_rw [UpperHalfPlane.coe_vadd, mul_add, Finset.sum_add_distrib, ← htr]
  congr 1; exact Finset.sum_congr rfl fun w _ ↦ by rw [← Complex.ofReal_mul, ← map_mul]

private noncomputable def liftUnitCube {κ : Type*} (x : κ → UnitAddCircle) : κ → ℝ := fun j ↦ (AddCircle.measurableEquivIoc 1 0 (x j) : ℝ)

private theorem liftUnitCube_periodic_eq {κ : Type*} {g : (κ → ℝ) → ℂ} (hg : ∀ (n : κ → ℤ) (t : κ → ℝ), g (t + fun j ↦ (n j : ℝ)) = g t) (t : κ → ℝ) :
    g (liftUnitCube (fun j ↦ (t j : UnitAddCircle))) = g t := by
  have hdiff : ∀ j, ∃ n : ℤ, liftUnitCube (fun k ↦ (t k : UnitAddCircle)) j - t j = n := fun j ↦ by
    have hcoe : ((liftUnitCube (fun k ↦ (t k : UnitAddCircle)) j : ℝ) : UnitAddCircle) = (t j : UnitAddCircle) := (AddCircle.equivIoc 1 0).symm_apply_apply _
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hcoe); exact ⟨n, by simpa using hn.symm⟩
  choose n hn using hdiff; rw [show liftUnitCube (fun j ↦ (t j : UnitAddCircle)) = t + fun j ↦ (n j : ℝ) from funext fun j ↦ by simp [← hn j], hg]

private theorem integral_unitCube_torus {κ : Type*} [Fintype κ] (f : (κ → UnitAddCircle) → ℂ) (hm : Measurable f) :
    ∫ t in Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1, f (fun j ↦ (t j : UnitAddCircle)) = ∫ x, f x := by
  have hmp : MeasureTheory.MeasurePreserving (fun (t : κ → ℝ) j ↦ (t j : UnitAddCircle)) (MeasureTheory.volume.restrict (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1)) MeasureTheory.volume := by
    change MeasureTheory.MeasurePreserving _ ((MeasureTheory.Measure.pi fun _ : κ ↦ MeasureTheory.volume).restrict _) _
    rw [← MeasureTheory.Measure.restrict_congr_set (MeasureTheory.Measure.ae_eq_set_pi fun _ _ ↦ MeasureTheory.Ioc_ae_eq_Icc), MeasureTheory.Measure.restrict_pi_pi]
    refine ⟨measurable_pi_iff.mpr fun j ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply j), (MeasureTheory.Measure.pi_map_pi (μ := fun _ : κ ↦ MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))
      (f := fun (_ : κ) (r : ℝ) ↦ (r : UnitAddCircle)) fun _ ↦ AddCircle.measurable_mk'.aemeasurable).trans (by change MeasureTheory.Measure.pi _ = _; congr 1; funext _; simpa [zero_add] using (UnitAddCircle.measurePreserving_mk 0).map_eq)⟩
  rw [← hmp.map_eq, MeasureTheory.integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hm.aestronglyMeasurable)]

private theorem integral_unitCube_shift {κ : Type*} [Fintype κ] {g : (κ → ℝ) → ℂ} (hc : Continuous g)
    (hg : ∀ (n : κ → ℤ) (t : κ → ℝ), g (t + fun j ↦ (n j : ℝ)) = g t) (y : κ → ℝ) :
    ∫ t in Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1, g (t + y) = ∫ t in Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1, g t := by
  let gbar := g ∘ liftUnitCube; have hm : Measurable gbar := hc.measurable.comp (measurable_pi_iff.mpr fun j ↦ measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply j)))
  rw [show (fun t : κ → ℝ ↦ g (t + y)) = fun t ↦ gbar ((fun j ↦ (t j : UnitAddCircle)) + fun j ↦ (y j : UnitAddCircle)) from funext fun t ↦ (liftUnitCube_periodic_eq hg (t + y)).symm,
    integral_unitCube_torus (fun x ↦ gbar (x + _)) (hm.comp (measurable_id.add_const _)), MeasureTheory.integral_add_right_eq_self gbar _, ← integral_unitCube_torus gbar hm]
  conv_rhs => rw [show g = fun t ↦ gbar (fun j ↦ (t j : UnitAddCircle)) from funext fun t ↦ (liftUnitCube_periodic_eq hg t).symm]

private theorem integral_unitCube_linear {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] (A : κ₂ → κ₁ → ℤ) (T : (κ₁ → ℝ) →+ (κ₂ → ℝ))
    (hT : ∀ t i, T t i = ∑ j, (A i j : ℝ) * t j) (hsurj : Function.Surjective T) {g : (κ₂ → ℝ) → ℂ} (hc : Continuous g)
    (hg : ∀ (n : κ₂ → ℤ) (s : κ₂ → ℝ), g (s + fun i ↦ (n i : ℝ)) = g s) :
    ∫ t in Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1, g (T t) = ∫ s in Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1, g s := by
  have : MeasureTheory.IsProbabilityMeasure (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let gbar := g ∘ liftUnitCube; have hm : Measurable gbar := hc.measurable.comp (measurable_pi_iff.mpr fun j ↦ measurable_subtypeVal.comp ((AddCircle.measurableEquivIoc 1 0).measurable.comp (measurable_pi_apply j)))
  let Tbar : (κ₁ → UnitAddCircle) →+ (κ₂ → UnitAddCircle) := ⟨⟨fun x i ↦ ∑ j, A i j • x j, by ext i; simp⟩, fun _ _ ↦ by ext i; simp [smul_add, Finset.sum_add_distrib]⟩
  have hTbar : ∀ t : κ₁ → ℝ, Tbar (fun j ↦ (t j : UnitAddCircle)) = fun i ↦ (T t i : UnitAddCircle) := fun t ↦ by ext i; simp [Tbar, hT, ← zsmul_eq_mul, QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul]
  have hcont : Continuous Tbar := by unfold Tbar; dsimp; fun_prop
  have hmp : MeasureTheory.MeasurePreserving Tbar MeasureTheory.volume MeasureTheory.volume := AddMonoidHom.measurePreserving hcont
    (fun y ↦ by choose s hs using fun i ↦ QuotientAddGroup.mk_surjective (y i); obtain ⟨t, ht⟩ := hsurj s; exact ⟨fun j ↦ (t j : UnitAddCircle), by rw [hTbar, ht]; exact funext hs⟩) (by simp)
  have hi : ∫ y, gbar y = ∫ x, gbar (Tbar x) := by rw [← hmp.map_eq, MeasureTheory.integral_map hcont.measurable.aemeasurable hm.aestronglyMeasurable]
  rw [show (fun t ↦ g (T t)) = fun t ↦ (gbar ∘ Tbar) (fun j ↦ (t j : UnitAddCircle)) from funext fun t ↦ by simp only [gbar, Function.comp_apply, hTbar]; exact (liftUnitCube_periodic_eq hg (T t)).symm,
    integral_unitCube_torus (gbar ∘ Tbar) (hm.comp hcont.measurable), show (gbar ∘ Tbar) = fun x ↦ gbar (Tbar x) from rfl, ← hi, ← integral_unitCube_torus gbar hm]
  conv_rhs => rw [show g = fun s ↦ gbar (fun i ↦ (s i : UnitAddCircle)) from funext fun s ↦ (liftUnitCube_periodic_eq hg s).symm]

private theorem fourierCoeff_eq_of_le {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hIJ : (I : FractionalIdeal (𝓞 F)⁰ F) ≤ (J : FractionalIdeal (𝓞 F)⁰ F))
    {ψ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic ψ) (hper : IsPeriodic J ψ) (b : F) :
    (b ∉ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) → fourierCoeff I ψ b = 0) ∧
    (b ∈ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) → fourierCoeff I ψ b = fourierCoeff J ψ b) := by
  have hperI : IsPeriodic I ψ := fun β hβ z ↦ hper β (hIJ hβ) z
  have hper_g : ∀ {K : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (hK : IsPeriodic K ψ) (hbK : b ∈ FractionalIdeal.dual ℤ ℚ (K : FractionalIdeal (𝓞 F)⁰ F)),
      Continuous (fun t ↦ ψ (realLinComb K t) * (eF b (realLinComb K t))⁻¹) ∧ ∀ (n : Module.Free.ChooseBasisIndex ℤ (K : FractionalIdeal (𝓞 F)⁰ F) → ℤ) (t),
        (fun t ↦ ψ (realLinComb K t) * (eF b (realLinComb K t))⁻¹) (t + fun j ↦ (n j : ℝ)) = ψ (realLinComb K t) * (eF b (realLinComb K t))⁻¹ := fun {K} hK hbK ↦ by
    refine ⟨(continuous_comp_realLinComb hhol).mul (Continuous.inv₀ (by unfold eF realLinComb; simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_sum, Complex.ofReal_mul]; fun_prop) fun _ ↦ Complex.exp_ne_zero _), fun n t ↦ ?_⟩
    let β : F := ∑ j, n j • basisOfFractionalIdeal F K j
    have hβK : β ∈ (K : FractionalIdeal (𝓞 F)⁰ F) := by change β ∈ (K : Set F); rw [← mem_span_basisOfFractionalIdeal]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (n j) (Submodule.subset_span (Set.mem_range_self j))
    obtain ⟨m, hm⟩ := by simpa [Algebra.traceForm_apply] using (FractionalIdeal.mem_dual (Units.ne_zero K)).mp hbK β hβK
    have hrl : realLinComb K (t + fun j ↦ (n j : ℝ)) = addReal β (realLinComb K t) := by ext w; simp only [realLinComb, addReal, UpperHalfPlane.coe_vadd, β, map_sum, zsmul_eq_mul, map_mul, map_intCast, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast, add_mul, Finset.sum_add_distrib]; ring
    dsimp only; rw [hrl, hK β hβK, eF_addReal, show Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (b * β) : ℂ)) = 1 from by rw [← hm]; simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I m, one_mul]
  constructor
  · intro hbJ; by_cases hbI : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
    · obtain ⟨hc, hper_I⟩ := hper_g hperI hbI; obtain ⟨β, hβJ, hβtr⟩ : ∃ β ∈ (J : FractionalIdeal (𝓞 F)⁰ F), Algebra.trace ℚ F (b * β) ∉ Set.range (Int.cast : ℤ → ℚ) := by by_contra! h; exact hbJ ((FractionalIdeal.mem_dual (Units.ne_zero J)).mpr fun a ha ↦ by simpa using h a ha)
      let c := (basisOfFractionalIdeal F I).repr β
      have hrl : ∀ t, realLinComb I (t + fun j ↦ (c j : ℝ)) = addReal β (realLinComb I t) := fun t ↦ by
        ext w; simp only [realLinComb, addReal, UpperHalfPlane.coe_vadd]; conv_rhs => rw [((basisOfFractionalIdeal F I).sum_repr β).symm]
        simp only [map_sum, Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast, add_mul, Finset.sum_add_distrib]; ring
      have hexp_ne : Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (b * β) : ℂ)) ≠ 1 := fun h1 ↦ by
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1; have hq : (Algebra.trace ℚ F (b * β) : ℂ) = (m : ℂ) := mul_left_cancel₀ (a := 2 * Real.pi * Complex.I) (by simp [Real.pi_ne_zero]) (by rw [hm]; ring); exact hβtr ⟨m, by exact_mod_cast hq.symm⟩
      have hshift : fourierCoeff I ψ b = (Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (b * β) : ℂ)))⁻¹ * fourierCoeff I ψ b := by
        rw [fourierCoeff_of_mem_dual _ hbI]; unfold unitCube; exact (integral_unitCube_shift hc hper_I (fun j ↦ (c j : ℝ))).symm.trans (by simp_rw [hrl, hper β hβJ, eF_addReal, mul_inv, mul_left_comm (ψ _)]; exact MeasureTheory.integral_const_mul _ _)
      exact (mul_eq_zero.mp (by linear_combination hshift : (1 - (Complex.exp (2 * Real.pi * Complex.I * (Algebra.trace ℚ F (b * β) : ℂ)))⁻¹) * fourierCoeff I ψ b = 0)).resolve_left (sub_ne_zero.mpr fun h ↦ hexp_ne (inv_eq_one.mp h.symm))
    · exact fourierCoeff_eq_zero_of_not_mem_dual hhol hperI hbI
  · intro hbJ; obtain ⟨hcJ, hper_J⟩ := hper_g hper hbJ; let bI := basisOfFractionalIdeal F I; let bJ := basisOfFractionalIdeal F J
    have hA_int : ∀ j i, ∃ z : ℤ, bJ.repr (bI j) i = (z : ℚ) := fun j i ↦ by
      have hj : bI j ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := hIJ ((mem_span_basisOfFractionalIdeal (I := I)).mp (Submodule.subset_span (Set.mem_range_self j)))
      change bI j ∈ (J : Set F) at hj; rw [← mem_span_basisOfFractionalIdeal (I := J)] at hj; obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj
      exact ⟨c i, by rw [← hc, Finsupp.sum, map_sum]; simp [← Int.cast_smul_eq_zsmul ℚ, map_smul, show basisOfFractionalIdeal F J = bJ from rfl, bJ.repr_self, Finsupp.single_apply]; intro h; simp [h]⟩
    choose A hA using hA_int; let T : (Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) →+ (Module.Free.ChooseBasisIndex ℤ (J : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :=
      ⟨⟨fun t i ↦ ∑ j, (A j i : ℝ) * t j, by ext i; simp⟩, fun _ _ ↦ by ext i; simp [mul_add, Finset.sum_add_distrib]⟩
    have hT_surj : Function.Surjective T := fun s ↦ ⟨fun j ↦ ∑ i, (bI.repr (bJ i) j : ℝ) * s i, funext fun i ↦ by
      simp only [T, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]; rw [Finset.sum_comm]
      have hcoord : ∀ i', ∑ j, (A j i : ℝ) * (bI.repr (bJ i') j : ℝ) = if i' = i then 1 else 0 := fun i' ↦ by
        have h := congrArg (fun x : F ↦ Finsupp.lapply (R := ℚ) i (bJ.repr x)) (bI.sum_repr (bJ i')); simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, bJ.repr_self, Finsupp.single_apply] at h
        rw [show (∑ j, (A j i : ℝ) * (bI.repr (bJ i') j : ℝ)) = ((∑ j, bJ.repr (bI j) i * bI.repr (bJ i') j : ℚ) : ℝ) from by rw [Rat.cast_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [hA j i], show ∑ j, bJ.repr (bI j) i * bI.repr (bJ i') j = if i' = i then (1 : ℚ) else 0 from by simpa [mul_comm] using h]; split_ifs <;> simp
      simp_rw [← mul_assoc, ← Finset.sum_mul, hcoord]; simp⟩
    have hrl_T : ∀ t, realLinComb J (T t) = realLinComb I t := fun t ↦ by
      ext w; simp only [realLinComb, T, AddMonoidHom.coe_mk, ZeroHom.coe_mk, UpperHalfPlane.coe_vadd, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [mul_left_comm _ (t j), ← Finset.mul_sum]; congr 1
      conv_rhs => rw [show bI j = ∑ i, (A j i : ℚ) • bJ i from by conv_lhs => rw [← bJ.sum_repr (bI j)]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hA j i]]; simp [map_sum, Algebra.smul_def]
    have hbI : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_dual (Units.ne_zero I)).mpr fun a ha ↦ (FractionalIdeal.mem_dual (Units.ne_zero J)).mp hbJ a (hIJ ha)
    rw [fourierCoeff_of_mem_dual _ hbI, fourierCoeff_of_mem_dual _ hbJ]; unfold unitCube; rw [show (fun t ↦ ψ (realLinComb I t) * (eF b (realLinComb I t))⁻¹) = fun t ↦ (fun s ↦ ψ (realLinComb J s) * (eF b (realLinComb J s))⁻¹) (T t) from funext fun t ↦ by dsimp only; rw [hrl_T]]
    exact integral_unitCube_linear (fun i j ↦ A j i) T (fun _ _ ↦ rfl) hT_surj hcJ hper_J

omit [IsTotallyReal F] in
private theorem diagGLF_mem_GL2Plus {a : Fˣ} (ha : NumberField.IsTotallyPositive (a : F)) : diagGLF a 1 ∈ GL2Plus F := by rw [mem_GL2Plus_iff]; simpa [diagGLF, TauCeti.diagGL_coe, Matrix.det_diagonal] using ha

private theorem automorphyFactor_diagGLF_one (k : ℤ) (a : Fˣ) (z : HilbertHalfSpace F) :
    automorphyFactor k (diagGLF a 1) z = ((|Algebra.norm ℚ (a : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
  simp [automorphyFactor, detNormFactor, show (diagGLF a 1).det = a from Units.ext (by simp [diagGLF]), show ∀ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w (diagGLF a 1)) (z w) = 1 from fun w ↦ by simp [UpperHalfPlane.denom, toGLReal, diagGLF, TauCeti.diagGL_apply]]

private theorem diagGLF_smul_addReal (a : Fˣ) (β : F) (z : HilbertHalfSpace F) :
    diagGLF a 1 • addReal β z = addReal ((a : F) * β) (diagGLF a 1 • z) := by
  ext w; simp only [smul_apply, addReal, UpperHalfPlane.coe_smul, UpperHalfPlane.coe_vadd, UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, diagGLF, Matrix.GeneralLinearGroup.map_apply, TauCeti.diagGL_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; rw [UpperHalfPlane.σ]; split_ifs <;> simp [mul_add]

omit [IsTotallyReal F] in
private theorem posUnit_of_spanSingleton_eq {x y : F} (hx : NumberField.IsTotallyPositive x) (hy : NumberField.IsTotallyPositive y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (heq : FractionalIdeal.spanSingleton (𝓞 F)⁰ x = FractionalIdeal.spanSingleton (𝓞 F)⁰ y) :
    ∃ ε ∈ NumberField.totallyPositiveIntegerUnits (K := F), ((ε : 𝓞 F) : F) * y = x := by
  have hu : FractionalIdeal.spanSingleton (𝓞 F)⁰ (x / y) ≤ 1 := by rw [div_eq_mul_inv, map_mul, ← FractionalIdeal.spanSingleton_inv, heq, mul_inv_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hy0)]
  have hi : FractionalIdeal.spanSingleton (𝓞 F)⁰ (y / x) ≤ 1 := by rw [div_eq_mul_inv, map_mul, ← FractionalIdeal.spanSingleton_inv, ← heq, mul_inv_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx0)]
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hu (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (x / y)))
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hi (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (y / x)))
  have hab : a * b = 1 := IsFractionRing.injective (𝓞 F) F (by rw [map_mul, map_one, ha, hb, div_mul_div_cancel₀ hy0, div_self hx0])
  refine ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ?_, by change algebraMap (𝓞 F) F a * y = x; rw [ha, div_mul_cancel₀ _ hy0]⟩
  rw [NumberField.mem_totallyPositiveIntegerUnits]; change NumberField.IsTotallyPositive (algebraMap (𝓞 F) F a); rw [ha, div_eq_mul_inv]; exact hx.mul hy.inv

/-- Convention-pinning theorem (Risk R1, DK eq. (92)): analytic level raising agrees with
`levelRaiseQ` on `q`-expansions. -/
theorem qExp_levelRaise (P : PolarizationData F) {k : ℤ} {𝔫 𝔮 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    qExp P k (levelRaise k 𝔮 f) = levelRaiseQ 𝔮 (qExp P k f) := by
  let ϖ := idealIdele (FractionalIdeal.mk0 F 𝔮); have hq0 : (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by rw [← FractionalIdeal.coe_mk0 (K := F) 𝔮]; exact Units.ne_zero _
  have hper_comp : ∀ cl : NarrowClassGroup F, IsPeriodic (periodIdeal P cl) (component P cl f) := fun cl β hβ z ↦ by
    have hs := congrFun (component_slash_eq P hf ((unipotentAdd_mem_Gamma_iff P 𝔫 cl β).mpr hβ)) z; dsimp [unipotentAdd] at hs; erw [slash_upperRightHom] at hs; exact hs
  have hcomp_rel : ∀ cl : NarrowClassGroup F, ∃ (α : Fˣ) (_ : NumberField.IsTotallyPositive (α : F)),
      let cl' := cl * NarrowClassGroup.mk0 𝔮; let J' := (FractionalIdeal.mk0 F 𝔮)⁻¹ * periodIdeal P cl
      (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * 𝔮.1) ∧
      FractionalIdeal.dual ℤ ℚ (J' : FractionalIdeal (𝓞 F)⁰ F) = (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * 𝔮.1 ∧
      ∀ b : F, (b ∈ FractionalIdeal.dual ℤ ℚ (J' : FractionalIdeal (𝓞 F)⁰ F) →
        fourierCoeff (periodIdeal P cl) (component P cl (levelRaise k 𝔮 f)) b * normFactor P k cl = fourierCoeff (periodIdeal P cl') (component P cl' f) ((α : F) * b) * normFactor P k cl') ∧
        (b ∉ FractionalIdeal.dual ℤ ℚ (J' : FractionalIdeal (𝓞 F)⁰ F) → fourierCoeff (periodIdeal P cl) (component P cl (levelRaise k 𝔮 f)) b * normFactor P k cl = 0) := by
    intro cl; let cl' := cl * NarrowClassGroup.mk0 𝔮
    obtain ⟨z, hz, hzeq⟩ := NarrowClassGroup.mk_eq_mk_iff.mp (by rw [map_mul, P.mk_t, P.mk_t, NarrowClassGroup.mk_mk0] : NarrowClassGroup.mk (P.t cl * FractionalIdeal.mk0 F 𝔮) = NarrowClassGroup.mk (P.t cl'))
    obtain ⟨α, hα, rfl⟩ := mem_narrowPrincipalSubgroup.mp hz; let α_𝔸 := unitEmbedding (𝓞 F) F α; let u := (α_𝔸 * P.ϖ cl')⁻¹ * (P.ϖ cl * ϖ⁻¹)
    have hα_eq : (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * ((P.t cl : FractionalIdeal (𝓞 F)⁰ F) * 𝔮.1) := by rw [← hzeq, Units.val_mul, Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0]; ring
    have hu_id : toFractionalIdeal u = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, toFractionalIdeal_unitEmbedding, P.toFractionalIdeal_ϖ, P.toFractionalIdeal_ϖ, toFractionalIdeal_idealIdele]; apply Units.ext
      have hα0 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr α.ne_zero
      have hdual0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := right_ne_zero_of_mul (by rw [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal (P.t 1)]; exact Units.ne_zero (periodIdeal P 1))
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, Units.val_one, hα_eq, mul_inv, inv_inv, mul_assoc, inv_mul_cancel_left₀ hα0]
      rw [show (↑(P.t cl) : FractionalIdeal (𝓞 F)⁰ F) * (↑↑𝔮 * ((FractionalIdeal.dual ℤ ℚ 1)⁻¹ * ((↑(P.t cl))⁻¹ * (FractionalIdeal.dual ℤ ℚ 1 * (↑↑𝔮)⁻¹)))) =
        ((↑(P.t cl) : FractionalIdeal (𝓞 F)⁰ F) * (↑(P.t cl))⁻¹) * ((↑↑𝔮 : FractionalIdeal (𝓞 F)⁰ F) * (↑↑𝔮)⁻¹) * ((FractionalIdeal.dual ℤ ℚ 1)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) by ring, mul_inv_cancel₀ (Units.ne_zero _), mul_inv_cancel₀ hq0, inv_mul_cancel₀ hdual0, mul_one, one_mul]
    have hrep : componentRep P cl * diagGL ϖ⁻¹ 1 = diagEmb (diagGLF α 1) * componentRep P cl' * diagGL u 1 := by
      rw [show diagEmb (diagGLF α 1) = diagGL α_𝔸 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, diagGLF, diagGL, TauCeti.diagGL_apply, unitEmbedding_apply, α_𝔸], componentRep, componentRep, diagGL_one_mul, diagGL_one_mul, diagGL_one_mul]; congr 1; exact (mul_inv_cancel_left (α_𝔸 * P.ϖ cl') (P.ϖ cl * ϖ⁻¹)).symm
    let φ := component P cl' f; let ψ := fun z ↦ φ (diagGLF α⁻¹ 1 • z)
    have hdiag_inv : diagGLF α⁻¹ 1 = (diagGLF α 1)⁻¹ := eq_inv_of_mul_eq_one_left (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF])
    have hcomp_eq : ∀ z, component P cl (levelRaise k 𝔮 f) z = (((Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * slash k (diagGLF α⁻¹ 1) φ z := fun z ↦ by
      change (((Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * f z (componentRep P cl * diagGL ϖ⁻¹ 1) = _
      rw [apply_eq_slash_inv_component P hf (diagGLF_mem_GL2Plus hα) (diagGL_mem_K1_of_mem_integralUnits 𝔫 ((ker_toFractionalIdeal (R := 𝓞 F) (K := F)) ▸ hu_id)) hrep z, ← hdiag_inv]
    have hnorm : (((Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ) * normFactor P k cl = normFactor P k cl' := by
      simp only [normFactor, ← Complex.ofReal_mul]; congr 1
      have hnq : (0 : ℝ) < Ideal.absNorm 𝔮.1 := by exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔮.2))
      have hna : (0 : ℝ) < |Algebra.norm ℚ (α : F)| := Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr α.ne_zero))
      have hnt : (0 : ℝ) < (FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
      have habs : (FractionalIdeal.absNorm (P.t cl' : FractionalIdeal (𝓞 F)⁰ F) : ℝ) = |Algebra.norm ℚ (α : F)| * ((FractionalIdeal.absNorm (P.t cl : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * Ideal.absNorm 𝔮.1) := by simpa [FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm, mul_assoc] using congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (FractionalIdeal.absNorm I : ℝ)) hα_eq
      rw [habs, show Algebra.norm ℚ ((α⁻¹ : Fˣ) : F) = (Algebra.norm ℚ (α : F))⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]), abs_inv, Rat.cast_inv, Real.inv_rpow hna.le, ← Real.rpow_neg hna.le, Real.mul_rpow hna.le (mul_nonneg hnt.le hnq.le), Real.mul_rpow hnt.le hnq.le, neg_div]; ring
    have hα_inv : NumberField.IsTotallyPositive ((α⁻¹ : Fˣ) : F) := by rw [Units.val_inv_eq_inv_val]; exact hα.inv
    have hhol_ψ : IsHolomorphic ψ := by
      rw [show ψ = ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ)⁻¹ • slash k (diagGLF α⁻¹ 1) φ from by ext z; simp only [Pi.smul_apply, smul_eq_mul, ψ, slash, automorphyFactor_diagGLF_one, ← mul_assoc]; rw [inv_mul_cancel₀ (by exact_mod_cast (Real.rpow_pos_of_pos (Rat.cast_pos.mpr (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr α⁻¹.ne_zero))) _).ne'), one_mul]]
      exact ((component_isHolomorphic P cl' hf).slash k (diagGLF_mem_GL2Plus hα_inv)).smul _
    let J' := (FractionalIdeal.mk0 F 𝔮)⁻¹ * periodIdeal P cl
    have h1 : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ ((FractionalIdeal.mk0 F 𝔮)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by simpa only [FractionalIdeal.coe_mk0, inv_mul_cancel₀ hq0, mul_one] using mul_le_mul_right (FractionalIdeal.coeIdeal_le_one (S := (𝓞 F)⁰) (P := F) (I := 𝔮.1)) (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
    have hIJ' : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) ≤ (J' : FractionalIdeal (𝓞 F)⁰ F) := by simpa [J'] using mul_le_mul_left h1 (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)
    have hJ'_eq : (periodIdeal P cl' : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((α⁻¹ : Fˣ) : F) * (J' : FractionalIdeal (𝓞 F)⁰ F) := by simp only [periodIdeal, TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, J', Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0]; rw [hα_eq, mul_inv, mul_inv, FractionalIdeal.spanSingleton_inv]; ring
    have hper_ψ : IsPeriodic J' ψ := fun β hβ z ↦ by simp only [ψ, diagGLF_smul_addReal]; exact hper_comp cl' _ (hJ'_eq ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hβ) _
    have hdual_J' : FractionalIdeal.dual ℤ ℚ (J' : FractionalIdeal (𝓞 F)⁰ F) = (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * 𝔮.1 := by rw [FractionalIdeal.dual_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, FractionalIdeal.coe_mk0, mul_inv, inv_inv, mul_left_comm, ← FractionalIdeal.dual_eq_mul_inv, dual_periodIdeal, mul_comm]
    refine ⟨α, hα, hα_eq, hdual_J', fun b ↦ ?_⟩
    have hfc : fourierCoeff (periodIdeal P cl) (component P cl (levelRaise k 𝔮 f)) b * normFactor P k cl = fourierCoeff (periodIdeal P cl) ψ b * normFactor P k cl' := by
      rw [show component P cl (levelRaise k 𝔮 f) = ((((Ideal.absNorm 𝔮.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) * ((|Algebra.norm ℚ ((α⁻¹ : Fˣ) : F)| ^ ((k : ℝ) / 2) : ℝ) : ℂ)) • ψ from by ext z; rw [hcomp_eq z]; simp [ψ, slash, automorphyFactor_diagGLF_one, mul_assoc], fourierCoeff_smul, mul_assoc, ← hnorm]; ring
    rw [hfc]; exact ⟨fun hb ↦ by rw [(fourierCoeff_eq_of_le hIJ' hhol_ψ hper_ψ b).2 hb, fourierCoeff_scale_pos hα_inv hJ'_eq (component_isHolomorphic P cl' hf) (hper_comp cl')]; simp [cl'], fun hb ↦ by rw [(fourierCoeff_eq_of_le hIJ' hhol_ψ hper_ψ b).1 hb, zero_mul]⟩
  ext 𝔪
  · obtain ⟨α, hα, hα_eq, hdual_J', hfc⟩ := hcomp_rel (posGeneratorClass 𝔪); let cl := posGeneratorClass 𝔪; let cl' := cl * NarrowClassGroup.mk0 𝔮
    change fourierCoeff (periodIdeal P cl) (component P cl (levelRaise k 𝔮 f)) (posGenerator P 𝔪) * normFactor P k cl = _; obtain ⟨hb_pos, hb_span⟩ := posGenerator_spec P 𝔪
    by_cases hq : 𝔮.1 ∣ 𝔪.1
    · let 𝔞 := idealDiv 𝔪 𝔮; have hm_eq : 𝔪 = 𝔮 * 𝔞 := idealDiv_spec hq
      have hcl' : cl' = posGeneratorClass 𝔞 := by simp only [cl', cl, posGeneratorClass, hm_eq, map_mul, mul_inv]; rw [mul_comm (NarrowClassGroup.mk0 𝔮)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      have hb_mem : posGenerator P 𝔪 ∈ FractionalIdeal.dual ℤ ℚ (((FractionalIdeal.mk0 F 𝔮)⁻¹ * periodIdeal P cl : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [hdual_J', ← FractionalIdeal.spanSingleton_le_iff_mem, hb_span]; conv_lhs => arg 1; rw [hm_eq]; simp only [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]
        calc (𝔮.1 : FractionalIdeal (𝓞 F)⁰ F) * 𝔞.1 * P.t cl ≤ 𝔮.1 * 1 * P.t cl := by gcongr; exact FractionalIdeal.coeIdeal_le_one
          _ = P.t cl * 𝔮.1 := by ring
      rw [(hfc (posGenerator P 𝔪)).1 hb_mem]; obtain ⟨ha_pos, ha_span⟩ := posGenerator_spec P 𝔞
      have hnz : ∀ 𝔟 : (Ideal (𝓞 F))⁰, posGenerator P 𝔟 ≠ 0 := fun 𝔟 ↦ FractionalIdeal.spanSingleton_ne_zero_iff.mp (by rw [(posGenerator_spec P 𝔟).2, ← FractionalIdeal.coe_mk0 (K := F) 𝔟]; exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
      obtain ⟨ε, hε, hε_eq⟩ := posUnit_of_spanSingleton_eq (hα.mul hb_pos) ha_pos (mul_ne_zero α.ne_zero (hnz 𝔪)) (hnz 𝔞) (by rw [map_mul, hb_span, ha_span, ← hcl', hα_eq, hm_eq]; simp only [Submonoid.coe_mul, FractionalIdeal.coeIdeal_mul]; ring)
      change fourierCoeff (periodIdeal P cl') (component P cl' f) ((α : F) * posGenerator P 𝔪) * normFactor P k cl' = _
      rw [← hε_eq, fourierCoeff_unit_mul (component_isHolomorphic P cl' hf) (hper_comp cl') hε (fun z ↦ by simpa [slash, automorphyFactor_diagGLF_one] using congrFun (component_slash_eq P hf (diag_unit_mem_Gamma P 𝔫 cl' hε)) z), hcl']; simp [levelRaiseQ, QExpansion.coeff, qExp, hq, 𝔞]
    · have hb_nmem : posGenerator P 𝔪 ∉ FractionalIdeal.dual ℤ ℚ (((FractionalIdeal.mk0 F 𝔮)⁻¹ * periodIdeal P cl : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := fun hmem ↦ by
        rw [hdual_J', ← FractionalIdeal.spanSingleton_le_iff_mem, hb_span] at hmem; have h := mul_le_mul_right hmem ((P.t cl)⁻¹ : FractionalIdeal (𝓞 F)⁰ F)
        simp only [cl] at h; rw [mul_left_comm, inv_mul_cancel₀ (Units.ne_zero _), mul_one, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul] at h; exact hq (Ideal.dvd_iff_le.mpr ((FractionalIdeal.coeIdeal_le_coeIdeal F).mp h))
      rw [(hfc (posGenerator P 𝔪)).2 hb_nmem]; simp [levelRaiseQ, QExpansion.coeff, hq]
  · obtain ⟨α, _, _, _, hfc⟩ := hcomp_rel 𝔪; change fourierCoeff (periodIdeal P 𝔪) (component P 𝔪 (levelRaise k 𝔮 f)) 0 * normFactor P k 𝔪 = _; rw [(hfc 0).1 (FractionalIdeal.zero_mem _), mul_zero]; simp [levelRaiseQ, QExpansion.const, qExp]

end TotallyReal

end Lib.HilbertModularForms
