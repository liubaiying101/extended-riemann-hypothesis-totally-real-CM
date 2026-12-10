module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField NumberField.InfinitePlace Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.RMModuli TauCeti TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section Level2NSubgroups
variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in private lemma fi_smul {I : FractionalIdeal (𝓞 F)⁰ F} (a : 𝓞 F) {x : F} (hx : x ∈ I) : algebraMap (𝓞 F) F a * x ∈ I := Algebra.smul_def a x ▸ (I : Submodule (𝓞 F) F).smul_mem a hx
omit [NumberField F] in private lemma fi_add {I : FractionalIdeal (𝓞 F)⁰ F} {x y : F} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I := (I : Submodule (𝓞 F) F).add_mem hx hy
omit [NumberField F] in private lemma fi_neg {I : FractionalIdeal (𝓞 F)⁰ F} {x : F} (hx : x ∈ I) : -x ∈ I := (I : Submodule (𝓞 F) F).neg_mem hx

/-- The square-determinant theta congruence subgroup `{γ ∈ GL₂(F) | IsThetaCongruence P e n r γ}`. -/
def rmThetaCongSubgroup (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : Subgroup (GL (Fin 2) F) where
  carrier := {γ | IsThetaCongruence P e n r γ}
  one_mem' := ⟨1, by simp, ⟨0, 0, by simp, by simp⟩, by simpa using FractionalIdeal.zero_mem _, by simpa using FractionalIdeal.zero_mem _⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    set M : ℕ := 8 * (r * r * n) * polDegree P e
    rcases h₁ with ⟨v₁, hdet₁, ⟨a₁, d₁, ha₁, hd₁⟩, hb₁, hc₁⟩; rcases h₂ with ⟨v₂, hdet₂, ⟨a₂, d₂, ha₂, hd₂⟩, hb₂, hc₂⟩
    have hprod_le : FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) * (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((M : F) * (M : F)) := by
      calc _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F)) * (((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F)) * (FractionalIdeal.dual ℤ ℚ 1 * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) := by ring
        _ = _ := by rw [← map_mul, inv_mul_cancel₀ P.ne_zero, mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)]; simp
    have hbc (x y : F) (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1)) (hy : y ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) * ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹)) : ∃ t : 𝓞 F, x * y = (M : F) * algebraMap (𝓞 F) F t := by
      have hxy := hprod_le ▸ FractionalIdeal.mul_mem_mul hx hy; rw [FractionalIdeal.mem_spanSingleton] at hxy; obtain ⟨s, hs⟩ := hxy; exact ⟨(M : 𝓞 F) * s, by rw [← hs, Algebra.smul_def, map_mul, map_natCast]; ring⟩
    obtain ⟨t₁, ht₁⟩ := hbc _ _ hb₁ hc₂; obtain ⟨t₂, ht₂⟩ := hbc _ _ hb₂ hc₁
    have hmul (i j : Fin 2) : ((γ₁ * γ₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j = (γ₁ : Matrix (Fin 2) (Fin 2) F) i 0 * (γ₂ : Matrix (Fin 2) (Fin 2) F) 0 j + (γ₁ : Matrix (Fin 2) (Fin 2) F) i 1 * (γ₂ : Matrix (Fin 2) (Fin 2) F) 1 j := by simp [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨v₁ * v₂, by simp [map_mul, hdet₁, hdet₂, mul_pow], ⟨(v₁ : 𝓞 F) * a₂ + (v₂ : 𝓞 F) * a₁ + (M : 𝓞 F) * a₁ * a₂ + t₁, (v₁ : 𝓞 F) * d₂ + (v₂ : 𝓞 F) * d₁ + (M : 𝓞 F) * d₁ * d₂ + t₂,
        by rw [hmul, ha₁, ha₂, ht₁]; simp only [map_add, map_mul, map_natCast, Units.val_mul]; ring,
        by rw [hmul, mul_comm ((γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0), ht₂, hd₁, hd₂]; simp only [map_add, map_mul, map_natCast, Units.val_mul]; ring⟩,
      by rw [hmul, ha₁, hd₂]; exact fi_add (by simpa only [map_add, map_mul, map_natCast] using fi_smul ((v₁ : 𝓞 F) + (M : 𝓞 F) * a₁) hb₂) (by rw [mul_comm ((γ₁ : Matrix (Fin 2) (Fin 2) F) 0 1)]; simpa only [map_add, map_mul, map_natCast] using fi_smul ((v₂ : 𝓞 F) + (M : 𝓞 F) * d₂) hb₁),
      by rw [hmul, ha₂, hd₁]; exact fi_add (by rw [mul_comm ((γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0)]; simpa only [map_add, map_mul, map_natCast] using fi_smul ((v₂ : 𝓞 F) + (M : 𝓞 F) * a₂) hc₁) (by simpa only [map_add, map_mul, map_natCast] using fi_smul ((v₁ : 𝓞 F) + (M : 𝓞 F) * d₁) hc₂)⟩
  inv_mem' {γ} hγ := by
    rcases hγ with ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb, hc⟩
    have hvv : algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F v = 1 := by exact_mod_cast Units.inv_mul v
    have hinv_v : (algebraMap (𝓞 F) F v)⁻¹ = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) := inv_eq_of_mul_eq_one_left hvv
    have hinv_mat : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) ^ 2 • (γ : Matrix (Fin 2) (Fin 2) F).adjugate := by
      rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit, Units.val_inv_eq_inv_val, hdet, ← inv_pow, hinv_v]
    refine ⟨v⁻¹, by rw [map_inv, Units.val_inv_eq_inv_val, hdet, ← inv_pow, hinv_v], ⟨(v⁻¹ : (𝓞 F)ˣ) ^ 2 * d₀, (v⁻¹ : (𝓞 F)ˣ) ^ 2 * a₀,
        by rw [hinv_mat]; simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul, hd₀, map_mul, map_pow]; linear_combination algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * hvv,
        by rw [hinv_mat]; simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, ha₀, map_mul, map_pow]; linear_combination algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * hvv⟩,
      by rw [hinv_mat]; simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_neg]; exact fi_neg (by rw [← map_pow]; exact fi_smul (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2) hb),
      by rw [hinv_mat]; simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, mul_neg]; exact fi_neg (by rw [← map_pow]; exact fi_smul (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) ^ 2) hc)⟩

private lemma coe_periodIdeal_eq (P : PolarizationData F) (cl : NarrowClassGroup F) :
    (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) = (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 ∧ ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))⁻¹ = (P.t cl : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹ := by
  have h1 : (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) = (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by rw [periodIdeal, coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv, inv_one, mul_one]
  exact ⟨h1, by rw [h1, mul_inv, inv_inv]⟩

/-- Entrywise characterization of `GammaPrincipal P 𝔪 cl = GL₂⁺(F) ∩ g_cl K(𝔪) g_cl⁻¹`. -/
theorem mem_GammaPrincipal_iff (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} :
    γ ∈ GammaPrincipal P 𝔪 cl ↔
      γ ∈ GL2Plus F ∧ (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ (γ : Matrix (Fin 2) (Fin 2) F) 0 0 - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ∧ (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
        (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) ∧ (γ : Matrix (Fin 2) (Fin 2) F) 1 1 - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) ∧ γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
  have h𝔪0 : 𝔪.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2
  let I𝔪 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := FractionalIdeal.mk0 F 𝔪
  have hI𝔪 (x : 𝔸ᶠ[𝓞 F, F]) : x ∈ finiteAdelicIdeal I𝔪 ↔ ∃ hx : x ∈ integralAdeles (𝓞 F) F, (⟨x, hx⟩ : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 :=
    ⟨fun hx ↦ by obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔪
                 have ht_int : (t : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by rw [← toFractionalIdeal_le_one_iff, ht]; exact FractionalIdeal.coeIdeal_le_one
                 have hx_int : x ∈ integralAdeles (𝓞 F) F := by simpa [← mul_assoc] using mul_mem ht_int ((mem_finiteAdelicIdeal_iff t ht).mp hx)
                 exact ⟨hx_int, (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔪0 ⟨x, hx_int⟩).mp hx⟩, fun ⟨hx, hxc⟩ ↦ (coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔪0 ⟨x, hx⟩).mpr hxc⟩
  let d : Fin 2 → 𝔸ᶠ[𝓞 F, F]ˣ := ![(P.ϖ cl)⁻¹, 1]; let g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := TauCeti.diagGL d * diagEmb γ * (TauCeti.diagGL d)⁻¹
  have hcomp_inv : (componentRep P cl)⁻¹ = TauCeti.diagGL d := inv_eq_of_mul_eq_one_right <| by change diagGL (P.ϖ cl) 1 * TauCeti.diagGL d = 1; rw [diagGL, ← map_mul]; convert map_one (TauCeti.diagGL (k := 𝔸ᶠ[𝓞 F, F]) (ι := Fin 2)); ext i; fin_cases i <;> simp [d]
  have hg_conj : diagEmb γ ∈ (KPrincipal 𝔪).map (MulAut.conj (componentRep P cl)).toMonoidHom ↔ g ∈ KPrincipal 𝔪 := by
    rw [show g = (componentRep P cl)⁻¹ * diagEmb γ * componentRep P cl by simp [g, ← hcomp_inv]]; exact ⟨fun ⟨k, hk, h⟩ ↦ by simpa [← h, mul_assoc] using hk, fun h ↦ ⟨_, h, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
  have hg_diag (i : Fin 2) : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i i = algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) i i) := by rw [TauCeti.diagGL_mul_mul_inv_apply_self]; rfl
  have hoff (u : 𝔸ᶠ[𝓞 F, F]ˣ) (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hu : toFractionalIdeal u = J) (x : F) : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] x ∈ finiteAdelicIdeal I𝔪 ↔ x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) * (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨t, ht⟩ := toFractionalIdeal_surjective I𝔪
    rw [mem_finiteAdelicIdeal_iff t ht, ← mul_assoc, show (((t⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F])) = (((u * t)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) by simp [mul_inv_rev], ← mem_finiteAdelicIdeal_iff (u * t) (by rw [map_mul, hu, ht]), algebraMap_mem_finiteAdelicIdeal_iff]; simp [I𝔪]
  have hdiag_sub (x : F) (hx_int : algebraMap F 𝔸ᶠ[𝓞 F, F] x ∈ integralAdeles (𝓞 F) F) : (⟨algebraMap F 𝔸ᶠ[𝓞 F, F] x, hx_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 ↔ x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨a, ha⟩ := (algebraMap_mem_integralAdeles_iff x).mp hx_int
    rw [show (⟨algebraMap F 𝔸ᶠ[𝓞 F, F] x, hx_int⟩ - 1 : integralAdeles (𝓞 F) F) = algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (a - 1) from Subtype.ext (by simp [← ha, ← IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]]; rfl), algebraMap_mem_completedIdeal_iff h𝔪0, FractionalIdeal.mem_coeIdeal]
    exact ⟨fun h ↦ ⟨a - 1, h, by simp [ha]⟩, fun ⟨r, hr, hrx⟩ ↦ by rwa [show a - 1 = r from IsFractionRing.injective (𝓞 F) F (by simpa [ha] using hrx.symm)]⟩
  have hdet_iff : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F ↔ γ.det ∈ (Units.map (algebraMap (𝓞 F) F).toMonoidHom).range := by
    have hg_det : Matrix.GeneralLinearGroup.det g = Units.map (algebraMap F 𝔸ᶠ[𝓞 F, F]).toMonoidHom γ.det := by simp only [g, map_mul, map_inv, diagEmb, Matrix.GeneralLinearGroup.map_det]; rw [mul_right_comm, mul_inv_cancel, one_mul]; rfl
    rw [hg_det, mem_integralUnits_iff_val_mem_and_inv_mem]; simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, ← map_inv, algebraMap_mem_integralAdeles_iff]
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨⟨u, by simp [← hu]⟩, ⟨(u⁻¹ : (𝓞 F)ˣ), by simp [← hu]⟩⟩⟩
    have hab : a * b = 1 := IsFractionRing.injective (𝓞 F) F (by rw [map_mul, ha, hb, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one])
    exact ⟨Units.mk a b hab (mul_comm a b ▸ hab), Units.ext ha⟩
  have hd_int (i : Fin 2) : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i i ∈ integralAdeles (𝓞 F) F ↔ (γ : Matrix (Fin 2) (Fin 2) F) i i ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [hg_diag, algebraMap_mem_integralAdeles_iff, FractionalIdeal.mem_one_iff, RingHom.mem_range]
  have h01_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 ∈ finiteAdelicIdeal I𝔪 ↔ (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) * (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 = ((P.ϖ cl)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 0 1) by rw [TauCeti.diagGL_mul_mul_inv_apply]; simp [d, diagEmb]]; exact hoff (P.ϖ cl) (periodIdeal P cl) (P.toFractionalIdeal_ϖ cl) _
  have h10_iff : (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ finiteAdelicIdeal I𝔪 ↔ (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [show (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 = (P.ϖ cl : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] ((γ : Matrix (Fin 2) (Fin 2) F) 1 0) by rw [TauCeti.diagGL_mul_mul_inv_apply]; simp [d, diagEmb, mul_comm], Units.val_inv_eq_inv_val] using hoff (P.ϖ cl)⁻¹ (periodIdeal P cl)⁻¹ (by rw [map_inv, P.toFractionalIdeal_ϖ cl]; rfl) _
  rw [GammaPrincipal, Subgroup.mem_inf, Subgroup.mem_comap, hg_conj, KPrincipal, mem_principalLevel_iff]
  constructor
  · rintro ⟨hGL, hg, hginv, hcong⟩
    have hdet : Matrix.GeneralLinearGroup.det g ∈ integralUnits (𝓞 F) F := mem_integralUnits_iff_val_mem_and_inv_mem.mpr
      ⟨by rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; exact sub_mem (mul_mem (hg 0 0) (hg 1 1)) (mul_mem (hg 0 1) (hg 1 0)),
       by rw [show ((Matrix.GeneralLinearGroup.det g)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) = Matrix.GeneralLinearGroup.det g⁻¹ from (map_inv _ _).symm, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; exact sub_mem (mul_mem (hginv 0 0) (hginv 1 1)) (mul_mem (hginv 0 1) (hginv 1 0))⟩
    exact ⟨hGL, (hd_int 0).mp (hg 0 0), (hdiag_sub _ (hg_diag 0 ▸ hg 0 0)).mp (by simpa [hg_diag 0] using hcong 0 0), h01_iff.mp ((hI𝔪 _).mpr ⟨hg 0 1, by simpa using hcong 0 1⟩), h10_iff.mp ((hI𝔪 _).mpr ⟨hg 1 0, by simpa using hcong 1 0⟩), (hd_int 1).mp (hg 1 1), (hdiag_sub _ (hg_diag 1 ▸ hg 1 1)).mp (by simpa [hg_diag 1] using hcong 1 1), hdet_iff.mp hdet⟩
  · rintro ⟨hGL, h00, h00s, h01, h10, h11, h11s, hdet⟩
    have hg00_int := (hd_int 0).mpr h00; have hg11_int := (hd_int 1).mpr h11
    obtain ⟨hg01_int, hb⟩ := (hI𝔪 _).mp (h01_iff.mpr h01); obtain ⟨hg10_int, hc⟩ := (hI𝔪 _).mp (h10_iff.mpr h10)
    have hg_int : ∀ i j, (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption
    refine ⟨hGL, hg_int, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, Ring.inverse_unit, Matrix.smul_apply, smul_eq_mul]
      refine mul_mem (mem_integralUnits_iff_val_mem_and_inv_mem.mp (hdet_iff.mpr hdet)).2 ?_; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, hg_int]
    · fin_cases i <;> fin_cases j
      · simpa [hg_diag 0] using (hdiag_sub _ (hg_diag 0 ▸ hg00_int)).mpr h00s
      · simpa using hb
      · simpa using hc
      · simpa [hg_diag 1] using (hdiag_sub _ (hg_diag 1 ▸ hg11_int)).mpr h11s

/-- Every matrix in `rmThetaCongSubgroup (P.t cl) e n r` lies in `GammaPrincipal P (natIdeal F hM) cl` after scaling by `v⁻¹`. -/
theorem exists_scalar_mul_mem_GammaPrincipal (P : PolarizationData F) (e : F) (n r : ℕ) (cl : NarrowClassGroup F) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup (P.t cl) e n r) :
    ∃ v : (𝓞 F)ˣ, Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹) * γ ∈ GammaPrincipal P (natIdeal F hM) cl := by
  set M : ℕ := 8 * (r * r * n) * polDegree (P.t cl) e; rcases hγ with ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb, hc⟩
  let u : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹; let s : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) u; have hu_val : (u : F) = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) := rfl
  have hs_val (i j : Fin 2) : ((s * γ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * (γ : Matrix (Fin 2) (Fin 2) F) i j := by rw [Units.val_mul]; simp [s, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, Matrix.diagonal_mul, hu_val]
  have hvv : algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) * algebraMap (𝓞 F) F v = 1 := by exact_mod_cast Units.inv_mul v
  have hdet1 : ((s * γ).det : F) = 1 := by have hsdet : (s.det : F) = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ) ^ 2 := (by rw [Matrix.GeneralLinearGroup.val_det_apply]; simp [s, Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hu_val, sq]); rw [map_mul, Units.val_mul, hsdet, hdet, ← mul_pow, hvv, one_pow]
  have hM_eq : ((natIdeal F hM).1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (M : F) := by rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  obtain ⟨hper, hper_inv⟩ := coe_periodIdeal_eq P cl
  refine ⟨v, (mem_GammaPrincipal_iff P (natIdeal F hM) cl).mpr ⟨by rw [mem_GL2Plus_iff, hdet1]; exact NumberField.isTotallyPositive_one,
    by rw [hs_val, ha₀, mul_add, hvv, FractionalIdeal.mem_one_iff]; exact ⟨1 + (M : 𝓞 F) * ((v⁻¹ : (𝓞 F)ˣ) * a₀), by simp only [map_add, map_one, map_mul, map_natCast]; ring⟩,
    by rw [hs_val, ha₀, mul_add, hvv, add_sub_cancel_left, hM_eq, FractionalIdeal.mem_spanSingleton]; exact ⟨(v⁻¹ : (𝓞 F)ˣ) * a₀, by rw [Algebra.smul_def, map_mul]; ring⟩,
    by rw [hs_val, hper, hM_eq, mul_comm]; exact fi_smul ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hb, by rw [hs_val, hper_inv, hM_eq, mul_comm]; exact fi_smul ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hc,
    by rw [hs_val, hd₀, mul_add, hvv, FractionalIdeal.mem_one_iff]; exact ⟨1 + (M : 𝓞 F) * ((v⁻¹ : (𝓞 F)ˣ) * d₀), by simp only [map_add, map_one, map_mul, map_natCast]; ring⟩,
    by rw [hs_val, hd₀, mul_add, hvv, add_sub_cancel_left, hM_eq, FractionalIdeal.mem_spanSingleton]; exact ⟨(v⁻¹ : (𝓞 F)ˣ) * d₀, by rw [Algebra.smul_def, map_mul]; ring⟩,
    ⟨1, Units.ext (by change 1 = ((s * γ).det : F); exact hdet1.symm)⟩⟩⟩

/-- By Dirichlet's unit theorem, `(𝓞 F)ˣ / ((𝓞 F)ˣ)²` and `((𝓞 F)ˣ)_+ / ((𝓞 F)ˣ)²` are finite. -/
theorem finite_units_quot_sq (F : Type*) [Field F] [NumberField F] : Finite ((𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range) := by
  let S := (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  refine Finite.of_surjective (fun p : NumberField.Units.torsion F × (Fin (NumberField.Units.rank F) → Bool) ↦ (QuotientGroup.mk (p.1.1 * ∏ i, if p.2 i then NumberField.Units.fundSystem F i else 1) : (𝓞 F)ˣ ⧸ S)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨⟨ζ, e⟩, hx, -⟩ := NumberField.Units.exist_unique_eq_mul_prod F x
  refine ⟨⟨ζ, fun i ↦ decide (e i % 2 = 1)⟩, QuotientGroup.eq.mpr ⟨∏ i, NumberField.Units.fundSystem F i ^ (e i / 2), ?_⟩⟩
  have hprod : ∏ i, (if decide (e i % 2 = 1) then NumberField.Units.fundSystem F i else 1) * (NumberField.Units.fundSystem F i ^ (e i / 2)) ^ 2 = ∏ i, NumberField.Units.fundSystem F i ^ (e i) :=
    Finset.prod_congr rfl fun i _ ↦ by
      have hdiv : ((2 : ℕ) : ℤ) * (e i / 2) + e i % 2 = e i := by omega
      rcases Int.emod_two_eq_zero_or_one (e i) with h0 | h1
      · simp only [h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]; rw [← zpow_natCast, ← zpow_mul, mul_comm (e i / 2), ← add_zero (((2 : ℕ) : ℤ) * (e i / 2)), ← h0, hdiv]
      · simp only [h1, decide_true, ↓reduceIte]; rw [← zpow_natCast, ← zpow_mul, mul_comm (e i / 2), ← zpow_one_add, add_comm 1, ← h1, hdiv]
  change (∏ i, NumberField.Units.fundSystem F i ^ (e i / 2)) ^ 2 = _; dsimp only
  rw [show x = (ζ.1 * ∏ i, if decide (e i % 2 = 1) then NumberField.Units.fundSystem F i else 1) * (∏ i, NumberField.Units.fundSystem F i ^ (e i / 2)) ^ 2 by rw [hx, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, hprod], inv_mul_cancel_left]

theorem finite_totallyPositiveIntegerUnits_quot_sq (F : Type*) [Field F] [NumberField F] :
    Finite (NumberField.totallyPositiveIntegerUnits (K := F) ⧸ ((powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range).subgroupOf (NumberField.totallyPositiveIntegerUnits (K := F))) := by
  have := finite_units_quot_sq F; let S := (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  refine Finite.of_injective (QuotientGroup.lift (S.subgroupOf (NumberField.totallyPositiveIntegerUnits (K := F))) ((QuotientGroup.mk' S).comp (NumberField.totallyPositiveIntegerUnits (K := F)).subtype) fun _ hu ↦ (QuotientGroup.eq_one_iff _).mpr hu) fun a b h ↦ ?_
  induction a using QuotientGroup.induction_on with | H x => induction b using QuotientGroup.induction_on with | H y =>
  have hmem : (x : (𝓞 F)ˣ)⁻¹ * (y : (𝓞 F)ˣ) ∈ S := QuotientGroup.eq.mp (show (QuotientGroup.mk (x : (𝓞 F)ˣ) : (𝓞 F)ˣ ⧸ S) = QuotientGroup.mk (y : (𝓞 F)ˣ) from h)
  exact QuotientGroup.eq.mpr hmem

/-- `rmThetaCongSubgroup (P.t cl) e n r` has finite index in `GammaPrincipal P (natIdeal F hM) cl`. -/
theorem finiteIndex_rmThetaCongSubgroup_in_GammaPrincipal (P : PolarizationData F) (e : F) (n r : ℕ) (cl : NarrowClassGroup F) (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) :
    ((rmThetaCongSubgroup (P.t cl) e n r).subgroupOf (GammaPrincipal P (natIdeal F hM) cl)).FiniteIndex := by
  let 𝔪 := natIdeal F hM; have : Finite (𝓞 F ⧸ 𝔪.1) := Ideal.finiteQuotientOfFreeOfNeBot 𝔪.1 (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔪.2)
  let redU : (𝓞 F)ˣ →* (𝓞 F ⧸ 𝔪.1)ˣ := Units.map (Ideal.Quotient.mk 𝔪.1).toMonoidHom; let U₁ := redU.ker; have : Finite ((𝓞 F)ˣ ⧸ U₁) := Finite.of_injective _ (QuotientGroup.kerLift_injective redU)
  let sqHom : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2; let U₁sq := U₁.map sqHom; have : Finite ((𝓞 F)ˣ ⧸ sqHom.range) := finite_units_quot_sq F
  have : Finite (sqHom.range ⧸ U₁sq.subgroupOf sqHom.range) := Finite.of_surjective (QuotientGroup.lift U₁ ((QuotientGroup.mk' (U₁sq.subgroupOf sqHom.range)).comp sqHom.rangeRestrict) fun u hu ↦ (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩) fun q ↦ by obtain ⟨⟨_, u, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨QuotientGroup.mk u, rfl⟩
  have hU₁sq_fi : U₁sq.FiniteIndex := ⟨by rw [← Subgroup.relIndex_mul_index (show U₁sq ≤ sqHom.range from fun _ ⟨u, _, h⟩ ↦ ⟨u, h⟩)]; exact mul_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := U₁sq.subgroupOf sqHom.range)).index_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := sqHom.range)).index_ne_zero⟩
  let detUnit : GammaPrincipal P 𝔪 cl →* (𝓞 F)ˣ :=
    { toFun := fun γ ↦ (((mem_GammaPrincipal_iff P 𝔪 cl).mp γ.2).2.2.2.2.2.2.2).choose
      map_one' := Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 F) F <| by simpa using congrArg Units.val (((mem_GammaPrincipal_iff P 𝔪 cl).mp (1 : GammaPrincipal P 𝔪 cl).2).2.2.2.2.2.2.2).choose_spec
      map_mul' := fun γ₁ γ₂ ↦ Units.ext <| FaithfulSMul.algebraMap_injective (𝓞 F) F <| by
        have h1 := congrArg Units.val (((mem_GammaPrincipal_iff P 𝔪 cl).mp γ₁.2).2.2.2.2.2.2.2).choose_spec; have h2 := congrArg Units.val (((mem_GammaPrincipal_iff P 𝔪 cl).mp γ₂.2).2.2.2.2.2.2.2).choose_spec; have h12 := congrArg Units.val (((mem_GammaPrincipal_iff P 𝔪 cl).mp (γ₁ * γ₂).2).2.2.2.2.2.2.2).choose_spec
        simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Subgroup.coe_mul, map_mul, Units.val_mul] at h1 h2 h12 ⊢; rw [h12, ← h1, ← h2] }
  refine Subgroup.finiteIndex_of_le (H := U₁sq.comap detUnit) fun γ ⟨v, hv₁, hv_eq⟩ ↦ ?_
  have hdet_v : (γ.1.det : F) = algebraMap (𝓞 F) F v ^ 2 := by have hs := congrArg Units.val (((mem_GammaPrincipal_iff P 𝔪 cl).mp γ.2).2.2.2.2.2.2.2).choose_spec; change algebraMap (𝓞 F) F (detUnit γ : 𝓞 F) = (γ.1.det : F) at hs; rw [← hs, ← hv_eq]; simp [sqHom]
  have hv_sub : (v : 𝓞 F) - 1 ∈ 𝔪.1 := by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]; exact congrArg Units.val hv₁
  obtain ⟨_, _, h00s, h01, h10, _, h11s, _⟩ := (mem_GammaPrincipal_iff P 𝔪 cl).mp γ.2
  have hM_eq : (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by dsimp only [𝔪]; rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
  obtain ⟨hper, hper_inv⟩ := coe_periodIdeal_eq P cl
  have hdiag (x : F) (hxs : x - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F)) : ∃ a₀ : 𝓞 F, x = algebraMap (𝓞 F) F v + ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) * algebraMap (𝓞 F) F a₀ := by
    have hvF : algebraMap (𝓞 F) F v - 1 ∈ (𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) := by rw [FractionalIdeal.mem_coeIdeal]; exact ⟨(v : 𝓞 F) - 1, hv_sub, by simp⟩
    have hdiff : x - algebraMap (𝓞 F) F v ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree (P.t cl) e : ℕ) : F) := by rw [← hM_eq, show x - algebraMap (𝓞 F) F v = (x - 1) - (algebraMap (𝓞 F) F v - 1) by ring]; exact ((𝔪.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem hxs hvF
    rw [FractionalIdeal.mem_spanSingleton] at hdiff; obtain ⟨a₀, ha₀⟩ := hdiff; exact ⟨a₀, by rw [Algebra.smul_def] at ha₀; linear_combination -ha₀⟩
  obtain ⟨a₀, ha₀⟩ := hdiag _ h00s; obtain ⟨d₀, hd₀⟩ := hdiag _ h11s
  exact ⟨v, hdet_v, ⟨a₀, d₀, ha₀, hd₀⟩, by rwa [hper, hM_eq, mul_comm] at h01, by rwa [hper_inv, hM_eq, mul_comm] at h10⟩

section SymmetricUpgrade
variable [NumberField.IsTotallyReal F] (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F) (Γ₀ : Subgroup (GL (Fin 2) F))

/-- Left-coset space `GammaPrincipal P 𝔪 cl / Γ₀` and slash translate `φ ∣_k γ⁻¹`. -/
abbrev CosetSpace : Type := GammaPrincipal P 𝔪 cl ⧸ Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)
instance fintype_cosetSpace [(Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex] : Fintype (CosetSpace P 𝔪 cl Γ₀) := letI : Finite (CosetSpace P 𝔪 cl Γ₀) := Subgroup.finite_quotient_of_finiteIndex; Fintype.ofFinite _

def cosetSlash (hΓ₀ : Γ₀ ≤ GammaPrincipal P 𝔪 cl) {φ : HilbertHalfSpace F → ℂ} (hinv : ∀ γ ∈ Γ₀, slash k γ φ = φ) : CosetSpace P 𝔪 cl Γ₀ → HilbertHalfSpace F → ℂ := fun q ↦
  Quotient.liftOn' q (fun γ : GammaPrincipal P 𝔪 cl ↦ slash k γ.1⁻¹ φ) fun γ₁ γ₂ hrel ↦ by
    have hmem' : γ₂.1⁻¹ * γ₁.1 ∈ Γ₀ := by simpa [mul_inv_rev] using Γ₀.inv_mem ((QuotientGroup.leftRel_apply (s := Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl))).mp hrel)
    rw [show γ₂.1⁻¹ = (γ₂.1⁻¹ * γ₁.1) * γ₁.1⁻¹ by group, slash_mul k (hΓ₀ hmem').1 (inv_mem γ₁.2.1), hinv _ hmem']

private lemma slash_finset_prod {ι : Type*} (s : Finset ι) (γ : GL (Fin 2) F) (ψ : ι → HilbertHalfSpace F → ℂ) : slash (k * (s.card : ℤ)) γ (fun z ↦ ∏ i ∈ s, ψ i z) = fun z ↦ ∏ i ∈ s, slash k γ (ψ i) z := by
  induction s using Finset.induction_on with
  | empty => ext z; simp [slash, automorphyFactor, detNormFactor]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_comm, show (fun z ↦ ∏ i ∈ insert a s, ψ i z) = fun z ↦ ψ a z * ∏ i ∈ s, ψ i z from funext fun z ↦ Finset.prod_insert ha, slash_add_weight, ih]
    exact funext fun z ↦ (Finset.prod_insert (f := fun i ↦ slash k γ (ψ i) z) ha).symm

/-- **Symmetric-norm upgrade**: elementary symmetric polynomials, trace, and norm of coset translates lie in `ClassicalPrincipalForms`. -/
theorem symmElem_mem_classicalPrincipalForms (hΓ₀ : Γ₀ ≤ GammaPrincipal P 𝔪 cl) [(Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex]
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hinv : ∀ γ ∈ Γ₀, slash k γ φ = φ) (hbdd : ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)) (j : ℕ) :
    (fun z ↦ ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (CosetSpace P 𝔪 cl Γ₀)), ∏ q ∈ s, cosetSlash P k 𝔪 cl Γ₀ hΓ₀ hinv q z) ∈ ClassicalPrincipalForms P (k * j) 𝔪 cl := by
  let cs := cosetSlash P k 𝔪 cl Γ₀ hΓ₀ hinv
  have hfn : (fun z ↦ ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (CosetSpace P 𝔪 cl Γ₀)), ∏ q ∈ s, cs q z) = ∑ s ∈ Finset.powersetCard j Finset.univ, fun z ↦ ∏ q ∈ s, cs q z :=
    funext fun z ↦ (Finset.sum_apply z (Finset.powersetCard j Finset.univ) (fun s z ↦ ∏ q ∈ s, cs q z)).symm
  have hslash_sum (δ : GL (Fin 2) F) : slash (k * j) δ (fun z ↦ ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (CosetSpace P 𝔪 cl Γ₀)), ∏ q ∈ s, cs q z) = ∑ s ∈ Finset.powersetCard j Finset.univ, fun z ↦ ∏ q ∈ s, slash k δ (cs q) z := by
    rw [hfn]; ext z; have hz := congrFun (map_sum (slashLinear (k * j) δ) (fun s : Finset (CosetSpace P 𝔪 cl Γ₀) ↦ fun z ↦ ∏ q ∈ s, cs q z) (Finset.powersetCard j Finset.univ)) z
    simp only [slashLinear_apply, Finset.sum_apply] at hz ⊢; rw [hz]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [← show (s.card : ℤ) = (j : ℤ) by exact_mod_cast (Finset.mem_powersetCard.mp hs).2, slash_finset_prod]
  rw [ClassicalPrincipalForms, Submodule.mem_inf, Submodule.mem_inf]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, slashLinear_apply, sub_eq_zero]; intro δ hδ; rw [hslash_sum]
    let eQ : Equiv.Perm (CosetSpace P 𝔪 cl Γ₀) := MulAction.toPerm (⟨δ, hδ⟩⁻¹ : GammaPrincipal P 𝔪 cl)
    have hcs_δ (q : CosetSpace P 𝔪 cl Γ₀) : slash k δ (cs q) = cs (eQ q) := by induction q using QuotientGroup.induction_on with | H γ => change slash k δ (slash k γ.1⁻¹ φ) = slash k (δ⁻¹ * γ.1)⁻¹ φ; rw [← slash_mul k (inv_mem γ.2.1) hδ.1, mul_inv_rev, inv_inv]
    ext z; simp only [Finset.sum_apply, hcs_δ]
    exact Finset.sum_bij (fun s _ ↦ s.map eQ.toEmbedding) (fun s hs ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hs).2⟩) (fun _ _ _ _ h ↦ Finset.map_injective eQ.toEmbedding h)
      (fun s hs ↦ ⟨s.map eQ.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map]; exact (Finset.mem_powersetCard.mp hs).2⟩, by ext q; simp⟩) (fun s _ ↦ (Finset.prod_map s eQ.toEmbedding (fun q ↦ cs q z)).symm)
  · change IsHolomorphic (fun z ↦ ∑ s ∈ Finset.powersetCard j (Finset.univ : Finset (CosetSpace P 𝔪 cl Γ₀)), ∏ q ∈ s, cs q z); rw [hfn]
    have hhol_q (q : CosetSpace P 𝔪 cl Γ₀) : IsHolomorphic (cs q) := by induction q using QuotientGroup.induction_on with | H γ => exact hhol.slash k (inv_mem γ.2.1)
    have hprod_hol (s : Finset (CosetSpace P 𝔪 cl Γ₀)) : IsHolomorphic (fun z ↦ ∏ q ∈ s, cs q z) := by
      induction s using Finset.induction_on with | empty => simpa using isHolomorphic_const (F := F) 1 | @insert q s hq ih => simpa only [Finset.prod_insert hq] using (hhol_q q).mul ih
    exact Finset.sum_induction (fun s : Finset (CosetSpace P 𝔪 cl Γ₀) ↦ fun z ↦ ∏ q ∈ s, cs q z) IsHolomorphic (fun _ _ h₁ h₂ ↦ h₁.add h₂) isHolomorphic_zero fun s _ ↦ hprod_hol s
  · intro δ hδ; rw [hslash_sum]
    have hprod_bdd (s : Finset (CosetSpace P 𝔪 cl Γ₀)) : (fun z ↦ ∏ q ∈ s, slash k δ (cs q) z) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
      induction s using Finset.induction_on with | empty => simpa using Asymptotics.isBigO_refl (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) atImInfty | @insert q s hq ih =>
        have hq_bdd : slash k δ (cs q) =O[atImInfty] fun _ ↦ (1 : ℂ) := by induction q using QuotientGroup.induction_on with | H γ => rw [show slash k δ (cs (QuotientGroup.mk γ)) = slash k (γ.1⁻¹ * δ) φ from (slash_mul k (inv_mem γ.2.1) hδ φ).symm]; exact hbdd _ (mul_mem (inv_mem γ.2.1) hδ)
        simpa only [Finset.prod_insert hq, mul_one] using hq_bdd.mul ih
    exact Asymptotics.IsBigO.sum fun s _ ↦ hprod_bdd s

theorem cosetSum_mem_classicalPrincipalForms (hΓ₀ : Γ₀ ≤ GammaPrincipal P 𝔪 cl) [(Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex] {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hinv : ∀ γ ∈ Γ₀, slash k γ φ = φ) (hbdd : ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    (fun z ↦ ∑ q : CosetSpace P 𝔪 cl Γ₀, cosetSlash P k 𝔪 cl Γ₀ hΓ₀ hinv q z) ∈ ClassicalPrincipalForms P k 𝔪 cl := by simpa [Finset.powersetCard_one] using symmElem_mem_classicalPrincipalForms P k 𝔪 cl Γ₀ hΓ₀ hhol hinv hbdd 1

theorem cosetProd_mem_classicalPrincipalForms (hΓ₀ : Γ₀ ≤ GammaPrincipal P 𝔪 cl) [(Γ₀.subgroupOf (GammaPrincipal P 𝔪 cl)).FiniteIndex] {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hinv : ∀ γ ∈ Γ₀, slash k γ φ = φ) (hbdd : ∀ γ ∈ GL2Plus F, slash k γ φ =O[atImInfty] fun _ ↦ (1 : ℂ)) :
    (fun z ↦ ∏ q : CosetSpace P 𝔪 cl Γ₀, cosetSlash P k 𝔪 cl Γ₀ hΓ₀ hinv q z) ∈ ClassicalPrincipalForms P (k * Fintype.card (CosetSpace P 𝔪 cl Γ₀)) 𝔪 cl := by simpa [← Finset.card_univ, Finset.powersetCard_self] using symmElem_mem_classicalPrincipalForms P k 𝔪 cl Γ₀ hΓ₀ hhol hinv hbdd (Fintype.card (CosetSpace P 𝔪 cl Γ₀))

end SymmetricUpgrade
end Level2NSubgroups

end Lib.HilbertModularForms.Geometry.Engine
