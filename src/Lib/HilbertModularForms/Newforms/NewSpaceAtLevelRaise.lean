module

public import Lib.HilbertModularForms.Newforms.NewSpace
import Lib.HilbertModularForms.Newforms.DescentAux
import Lib.HilbertModularForms.Newforms.LocalDichotomy
import Lib.HilbertModularForms.Newforms.NewSpaceAtLift
import Lib.HilbertModularForms.Petersson.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Preservation of `newSpaceAt` under coprime level raising

Proves that `levelRaise k 𝔡` preserves `𝔭`-newness (`newSpaceAt`) whenever `𝔭 ∣ 𝔫` and `𝔭 ∤ 𝔡`
(`levelRaise_prime_mem_newSpaceAt` and `levelRaise_mem_newSpaceAt`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma isOpen_conj (U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) (hopen : IsOpen (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]))) (h : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
    IsOpen ((U.map (MulAut.conj h).toMonoidHom : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := by
  rw [show (U.map (MulAut.conj h).toMonoidHom : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) = (fun x ↦ h⁻¹ * x * h) ⁻¹' (U : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) from by
    ext x; simp only [SetLike.mem_coe, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Set.mem_preimage]
    exact ⟨fun ⟨u, hu, hux⟩ ↦ by simpa [← hux, mul_assoc] using hu, fun hx ↦ ⟨h⁻¹ * x * h, hx, by group⟩⟩]
  exact hopen.preimage ((continuous_const.mul continuous_id).mul continuous_const)

private lemma rightTranslate_mem_CuspForms {k : ℤ} {U : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])} (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {f : AdelicFn F}
    (hf : f ∈ CuspForms k U) : rightTranslate h₀ f ∈ CuspForms k (U.map (MulAut.conj h₀).toMonoidHom) :=
  ⟨⟨⟨⟨mem_automorphicSubmodule_iff.mpr fun γ hγ g ↦ by simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hf.1.1.1.1 γ hγ (g * h₀),
    mem_invariantSubmodule_iff.mpr fun u' ⟨u, hu, hu'⟩ z g ↦ by
      simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, ← hu', MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      rw [show g * (h₀ * u * h₀⁻¹) * h₀ = (g * h₀) * u by group]; exact mem_invariantSubmodule_iff.mp hf.1.1.1.2 u hu z (g * h₀)⟩,
    fun g ↦ hf.1.1.2 (g * h₀)⟩, fun g ↦ hf.1.2 (g * h₀)⟩, fun g ↦ hf.2 (g * h₀)⟩

private lemma levelRaise_one {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) : levelRaise k 1 f = f := by
  have hu : (idealIdele (FractionalIdeal.mk0 F (1 : (Ideal (𝓞 F))⁰)))⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_inv, toFractionalIdeal_idealIdele, map_one, inv_one]
  ext z g; simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, one_mul]
  exact mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL _ 1) (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z g

private lemma levelRaise_mul {k : ℤ} {𝔫 a b : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    levelRaise k (a * b) f = levelRaise k a (levelRaise k b f) := by
  let ϖab := idealIdele (FractionalIdeal.mk0 F (a * b)); let ϖa := idealIdele (FractionalIdeal.mk0 F a)
  let ϖb := idealIdele (FractionalIdeal.mk0 F b); let u := ϖab * (ϖa⁻¹ * ϖb⁻¹)
  have hu : u ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker]; dsimp only [u, ϖab, ϖa, ϖb]
    simp only [map_mul, map_inv, toFractionalIdeal_idealIdele]; rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
  have hdm (x y : 𝔸ᶠ[𝓞 F, F]ˣ) : diagGL x 1 * diagGL y 1 = diagGL (x * y) 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply]
  have hdiag : diagGL ϖa⁻¹ 1 * diagGL ϖb⁻¹ 1 = diagGL ϖab⁻¹ 1 * diagGL u 1 := by rw [hdm, hdm]; exact congrArg (diagGL · 1) (inv_mul_cancel_left ϖab (ϖa⁻¹ * ϖb⁻¹)).symm
  have hnorm : ((Ideal.absNorm (a * b).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) = (Ideal.absNorm a.1 : ℝ) ^ (-(k : ℝ) / 2) * (Ideal.absNorm b.1 : ℝ) ^ (-(k : ℝ) / 2) := by
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  ext z g; simp only [levelRaise, LinearMap.smul_apply, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, hnorm, Complex.ofReal_mul]
  rw [mul_assoc g, hdiag, ← mul_assoc g, mem_invariantSubmodule_iff.mp hf.1.1.2 (diagGL u 1) (diagGL_mem_K1_of_mem_integralUnits 𝔫 hu) z (g * diagGL ϖab⁻¹ 1)]; ring

private lemma levelRaise_eq_primeUniformizer {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {h : AdelicFn F} (hh : h ∈ ModularForms k (K1 𝔪)) :
    levelRaise k (primeIdeal0 𝔮) h = (((Ideal.absNorm (primeIdeal0 𝔮).1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ) : ℂ) •
      rightTranslate (diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime)⁻¹ 1) h := by
  let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime; let ι := idealIdele (FractionalIdeal.mk0 F (primeIdeal0 𝔮))
  have hu : ι * ϖ⁻¹ ∈ integralUnits (𝓞 F) F := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv]
    exact (congrArg (· * (toFractionalIdeal ϖ)⁻¹) (toFractionalIdeal_idealIdele _)).trans (by rw [toFractionalIdeal_primeUniformizer _ 𝔮.isPrime, mul_inv_cancel])
  have hrt : rightTranslate (diagGL ϖ⁻¹ 1) h = rightTranslate (diagGL ι⁻¹ 1) h := by
    ext z x; change h z (x * diagGL ϖ⁻¹ 1) = h z (x * diagGL ι⁻¹ 1)
    rw [show diagGL ϖ⁻¹ 1 = diagGL ι⁻¹ 1 * diagGL (ι * ϖ⁻¹) 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagGL, TauCeti.diagGL_apply, Matrix.mul_apply, Fin.sum_univ_two], ← mul_assoc]
    exact mem_invariantSubmodule_iff.mp hh.1.1.2 _ (diagGL_mem_K1_of_mem_integralUnits 𝔪 hu) z _
  rw [levelRaise, hrt]; rfl

omit [NumberField.IsTotallyReal F] in
private lemma conj_primeUniformizer_mem_K1 {𝔪 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F))
    {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 (𝔪 * primeIdeal0 𝔮)) :
    let d := diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime) 1; d * u * d⁻¹ ∈ K1 𝔪 := by
  intro d; let ϖ := primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime
  have hϖ_id : toFractionalIdeal ϖ = FractionalIdeal.mk0 F (primeIdeal0 𝔮) := toFractionalIdeal_primeUniformizer _ 𝔮.isPrime
  have hϖ_int : (ϖ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff ϖ).mp (by rw [hϖ_id, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  obtain ⟨tₘ, htₘ⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 F 𝔪)
  have htₘ_int : (tₘ : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := (toFractionalIdeal_le_one_iff tₘ).mp (by rw [htₘ, FractionalIdeal.coe_mk0]; exact FractionalIdeal.coeIdeal_le_one)
  have h10_fa : ∀ {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, v ∈ K1 (𝔪 * primeIdeal0 𝔮) →
      (v : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 * (↑ϖ⁻¹ : 𝔸ᶠ[𝓞 F, F]) ∈ finiteAdelicIdeal (FractionalIdeal.mk0 F 𝔪) := fun {v} hv ↦ by
    obtain ⟨_, _, hv10, _⟩ := (mem_level1_iff (N := (𝔪 * primeIdeal0 𝔮).1)).mp hv; rw [mem_finiteAdelicIdeal_iff tₘ htₘ]
    convert (mem_finiteAdelicIdeal_iff (tₘ * ϖ) (by rw [map_mul, htₘ, hϖ_id]; ext x; simp)).mp
      (coe_mem_finiteAdelicIdeal_of_mem_completedIdeal (ne_zero_ideal0 (𝔪 * primeIdeal0 𝔮)) hv10) using 1; simp only [mul_inv_rev, Units.val_mul]; ring
  have hconj (v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (i j : Fin 2) := TauCeti.diagGL_mul_mul_inv_apply ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)] v i j
  have hconj_int : ∀ {v : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]}, v ∈ K1 (𝔪 * primeIdeal0 𝔮) → ∀ i j,
      ((d * v * d⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ integralAdeles (𝓞 F) F := fun {v} hv i j ↦ by
    obtain ⟨hv_int, _, _, _⟩ := (mem_level1_iff (N := (𝔪 * primeIdeal0 𝔮).1)).mp hv
    change ((TauCeti.diagGL ![ϖ, 1] * v * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j ∈ _
    rw [hconj v i j]; fin_cases i <;> fin_cases j <;> dsimp
    · rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]; exact hv_int 0 0
    · rw [inv_one, Units.val_one, mul_one]; exact mul_mem hϖ_int (hv_int 0 1)
    · rw [one_mul]; simpa only [← mul_assoc, Units.mul_inv, one_mul] using mul_mem htₘ_int ((mem_finiteAdelicIdeal_iff tₘ htₘ).mp (h10_fa hv))
    · rw [inv_one, Units.val_one, one_mul, mul_one]; exact hv_int 1 1
  rw [mem_level1_iff]; refine ⟨hconj_int hu, fun i j ↦ by rw [show (d * u * d⁻¹)⁻¹ = d * u⁻¹ * d⁻¹ by group]; exact hconj_int ((K1 _).inv_mem hu) i j, ?_, ?_⟩
  · rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal (ne_zero_ideal0 𝔪)]
    change ((TauCeti.diagGL ![ϖ, 1] * u * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 ∈ _
    rw [hconj u 1 0]; simpa using h10_fa hu
  · obtain ⟨_, _, _, hu11⟩ := (mem_level1_iff (N := (𝔪 * primeIdeal0 𝔮).1)).mp hu
    have heq : ((d * u * d⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = (u : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by
      change ((TauCeti.diagGL ![ϖ, 1] * u * (TauCeti.diagGL ![ϖ, (1 : 𝔸ᶠ[𝓞 F, F]ˣ)])⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 = _; rw [hconj u 1 1]; simp
    exact (show (⟨_, hconj_int hu 1 1⟩ - 1 : integralAdeles (𝓞 F) F) = ⟨_, (mem_level1_iff.mp hu).1 1 1⟩ - 1 from Subtype.ext (by simp [heq])) ▸
      completedIdeal_mono F (Ideal.mul_le_left : (𝔪 * primeIdeal0 𝔮).1 ≤ 𝔪.1) hu11

private lemma diamond_eq_of_rayClassMk_eq {k : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔪))
    {𝔞₁ 𝔞₂ : idealsPrimeTo (narrowRayModulus 𝔪)} (heq : rayClassMk (narrowRayModulus 𝔪) 𝔞₁ = rayClassMk (narrowRayModulus 𝔪) 𝔞₂) :
    diamond 𝔪 𝔞₁ f = diamond 𝔪 𝔞₂ f := by
  obtain ⟨γ, hγ, hγ_id⟩ := mem_ray_iff.mp ((rayClassMk_eq_one_iff (I := 𝔞₁ * 𝔞₂⁻¹)).mp (by rw [map_mul, map_inv, heq, mul_inv_cancel]))
  let x := primeToIdele 𝔪 𝔞₁; let y := primeToIdele 𝔪 𝔞₂; let γ_𝔸 := unitEmbedding (𝓞 F) F γ; let u := (y * γ_𝔸)⁻¹ * x
  have hu : u ∈ integralUnits (𝓞 F) F := by rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, map_mul, toFractionalIdeal_primeToIdele, toFractionalIdeal_primeToIdele, toFractionalIdeal_unitEmbedding, hγ_id]; simp
  have hu_mem : (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔪.1 := by
    refine mem_completedIdeal_iff_forall_val.mpr fun v ↦ ?_; change Valued.v ((u : 𝔸ᶠ[𝓞 F, F]) v - 1) ≤ _
    by_cases hv : v.asIdeal ∣ 𝔪.1
    · have huv : (u : 𝔸ᶠ[𝓞 F, F]) v = algebraMap F (v.adicCompletion F) (γ⁻¹ : Fˣ) := by
        simp only [u, x, y, γ_𝔸, mul_inv_rev, Units.val_mul, FiniteAdeleRing.mul_apply, coe_units_inv_apply, primeToIdele_apply_eq_one 𝔪 𝔞₁ hv, primeToIdele_apply_eq_one 𝔪 𝔞₂ hv, inv_one, mul_one]; rw [← coe_units_inv_apply, ← map_inv, unitEmbedding_apply]; rfl
      have hval := (mem_congruenceSubgroup.mp ((congruenceSubgroup (narrowRayModulus 𝔪)).inv_mem (mem_congruenceSubgroup.mpr hγ))).valuation_sub_one_le (by simpa using hv)
      simp only [Modulus.exponent_def, narrowRayModulus_finitePart] at hval; rw [huv, ← map_one (algebraMap F (v.adicCompletion F)), ← map_sub]
      change Valued.v ((((γ⁻¹ : Fˣ) : F) - 1 : F) : v.adicCompletion F) ≤ _; rw [v.valuedAdicCompletion_eq_valuation', FractionalIdeal.count_coeIdeal F v (ne_zero_ideal0 𝔪)]; exact hval
    · rw [count_eq_zero_of_not_dvd hv, neg_zero, WithZero.exp_zero]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mp (sub_mem (mem_integralAdeles.mp (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1 v) (one_mem _))
  have hrt : rightTranslate (scalarGL (unitEmbedding (𝓞 F) F γ)) f = f := by
    let γ_mat : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) γ
    have hdiag : diagEmb γ_mat = scalarGL (unitEmbedding (𝓞 F) F γ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagEmb, γ_mat, scalarGL, Matrix.GeneralLinearGroup.coe_scalar, unitEmbedding_apply]
    have hsm : ∀ z : HilbertHalfSpace F, γ_mat • z = z := fun z ↦ by ext w; rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (by simp [toGLReal, γ_mat, sq])]; simp [toGLReal, γ_mat, UpperHalfPlane.num, UpperHalfPlane.denom]
    ext z g; have haut := congrFun (mem_automorphicSubmodule_iff.mp hf.1.1.1 γ_mat (by rw [mem_GL2Plus_iff]; simp [γ_mat, sq]) g) z
    simp only [slash, γ_mat, automorphyFactor_scalar, NumberField.norm_pos_of_isTotallyPositive γ.ne_zero (NumberField.isTotallyPositive_iff.mpr fun w hw ↦
      hγ.pos (show ⟨w, hw⟩ ∈ (narrowRayModulus 𝔪).infinitePart from mem_narrowModulus_infinitePart _)), ↓reduceIte, one_mul] at haut
    rw [hsm, hdiag, show scalarGL (unitEmbedding (𝓞 F) F γ) * g = g * scalarGL (unitEmbedding (𝓞 F) F γ) by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]] at haut; simpa [rightTranslate] using haut
  change rightTranslate (scalarGL x) f = rightTranslate (scalarGL y) f; rw [show x = y * γ_𝔸 * u by simp [u, mul_assoc], map_mul, map_mul]; ext z g
  have h1 := mem_invariantSubmodule_iff.mp hf.1.1.2 _ (scalarGL_mem_K1_of_sub_one_mem 𝔪 hu hu_mem) z (g * (scalarGL y * scalarGL γ_𝔸))
  have h2 := congrFun (congrFun hrt z) (g * scalarGL y); simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc] at h2
  change f z (g * (scalarGL y * scalarGL γ_𝔸 * scalarGL u)) = f z (g * scalarGL y); rw [← mul_assoc g _ (scalarGL u), h1]; exact h2

omit [NumberField.IsTotallyReal F] in
private lemma singlePlaceRep_inv_mul_mem_conj {𝔪 : (Ideal (𝓞 F))⁰} (𝔮 : HeightOneSpectrum (𝓞 F)) {u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hu : u ∈ K1 𝔪) :
    let d := diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime) 1; (singlePlaceRep 𝔮 u)⁻¹ * u ∈ (K1 (𝔪 * primeIdeal0 𝔮)).map (MulAut.conj d).toMonoidHom := by
  intro d; refine Subgroup.mem_map.mpr ⟨d⁻¹ * ((singlePlaceRep 𝔮 u)⁻¹ * u) * d, mem_K1_of_pointwise fun v ↦ ?_, by simp [MulAut.conj_apply]; group⟩
  by_cases hv : v = 𝔮
  · subst hv
    have h1 : ∀ a b, (((singlePlaceRep v u)⁻¹ * u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by
      rw [Units.val_mul]; exact (mul_apply_eq_at (singlePlaceRep_at v u).1.2 (fun _ _ ↦ rfl) a b).trans (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    have h2 : ∀ a b, ((u⁻¹ * singlePlaceRep v u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v = (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) a b v := fun a b ↦ by
      rw [Units.val_mul]; exact (mul_apply_eq_at (fun _ _ ↦ rfl) (singlePlaceRep_at v u).1.1 a b).trans (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    exact ⟨𝔪 * primeIdeal0 v, 1, (K1 _).one_mem, le_rfl,
      fun i j ↦ by simp only [Units.val_mul]; exact (mul_apply_eq_at (mul_apply_eq_at (fun _ _ ↦ rfl) h1) (fun _ _ ↦ rfl) i j).trans (by simp),
      fun i j ↦ by rw [show (d⁻¹ * ((singlePlaceRep v u)⁻¹ * u) * d)⁻¹ = d⁻¹ * (u⁻¹ * singlePlaceRep v u) * d by group]; simp only [Units.val_mul]
                   exact (mul_apply_eq_at (mul_apply_eq_at (fun _ _ ↦ rfl) h2) (fun _ _ ↦ rfl) i j).trans (by simp)⟩
  · obtain ⟨hd, hdinv⟩ := diag_unif_apply_ne 𝔮 hv
    refine ⟨𝔪, u, hu, by rw [count_mul_ideal0, count_eq_zero_of_not_dvd (𝔡 := primeIdeal0 𝔮) (not_dvd_of_ne hv), add_zero],
      conj_apply_eq_at hd hdinv fun i j ↦ by rw [Units.val_mul]; exact (mul_apply_eq_at ((singlePlaceRep_at 𝔮 u).2 hv).2 (fun _ _ ↦ rfl) i j).trans (by simp),
      fun i j ↦ by rw [show (d⁻¹ * ((singlePlaceRep 𝔮 u)⁻¹ * u) * d)⁻¹ = d⁻¹ * (u⁻¹ * singlePlaceRep 𝔮 u) * d by group]
                   exact conj_apply_eq_at hd hdinv (fun a b ↦ by rw [Units.val_mul]; exact (mul_apply_eq_at (fun _ _ ↦ rfl) ((singlePlaceRep_at 𝔮 u).2 hv).1 a b).trans (by simp)) i j⟩

private lemma coset_avg_mem_CuspForms_div {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {𝔭 𝔮 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hne : 𝔮 ≠ 𝔭) {h : AdelicFn F}
    (hh : h ∈ CuspForms k ((K1 (F := F) (idealDiv 𝔫 (primeIdeal0 𝔭) * primeIdeal0 𝔮)).map (MulAut.conj (diagGL (primeUniformizer (primeIdeal0 𝔮) 𝔮.isPrime) 1)).toMonoidHom))
    {ι : Type*} [Fintype ι] (r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (h_inv_sum : ∀ u ∈ K1 (F := F) 𝔫, rightTranslate u (∑ i : ι, rightTranslate (r i) h) = ∑ i : ι, rightTranslate (r i) h)
    (hr_disj : ∀ i v j₁ j₂, v ≠ 𝔮 → ((r i : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) j₁ j₂ v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) j₁ j₂ v) :
    (∑ i : ι, rightTranslate (r i) h) ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭))) := by
  let 𝔫' := idealDiv 𝔫 (primeIdeal0 𝔭)
  have hinv : (∑ i : ι, rightTranslate (r i) h) ∈ invariantSubmodule (K1 𝔫') := by
    rw [mem_invariantSubmodule_iff]; intro u hu z x; let uq := singlePlaceRep 𝔮 u; let ur := uq⁻¹ * u
    have huq : uq ∈ K1 𝔫 := mem_K1_of_pointwise fun v ↦ by
      by_cases hv : v = 𝔮
      · subst hv; refine ⟨𝔫', u, hu, ?_, (singlePlaceRep_at v u).1.1, (singlePlaceRep_at v u).1.2⟩
        conv_lhs => rw [idealDiv_spec (𝔮 := primeIdeal0 𝔭) hdiv]; rw [count_mul_ideal0, count_eq_zero_of_not_dvd (not_dvd_of_ne hne), zero_add]
      · exact ⟨𝔫, 1, (K1 𝔫).one_mem, le_rfl, ((singlePlaceRep_at 𝔮 u).2 hv).1, ((singlePlaceRep_at 𝔮 u).2 hv).2⟩
    have hur := singlePlaceRep_inv_mul_mem_conj 𝔮 hu
    have hcomm : ∀ i : ι, ur * r i = r i * ur := fun i ↦ by
      apply Units.ext; apply Matrix.ext; intro a b; apply Subtype.ext; funext v
      change (∑ m : Fin 2, (ur : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) a m * (r i : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) m b) v =
        (∑ m : Fin 2, (r i : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) a m * (ur : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) m b) v
      simp only [Fin.sum_univ_two, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply]; by_cases hv : v = 𝔮
      · subst hv; have hur1 : ∀ m n, (ur : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) m n v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) m n v := fun m n ↦ by
          change ((uq⁻¹ * u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) m n v = _; rw [Units.val_mul]
          exact (mul_apply_eq_at (singlePlaceRep_at v u).1.2 (fun _ _ ↦ rfl) m n).trans (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        fin_cases a <;> fin_cases b <;> simp [hur1]
      · fin_cases a <;> fin_cases b <;> simp [hr_disj i v _ _ hv]
    have hrt_u : rightTranslate u (∑ i : ι, rightTranslate (r i) h) = ∑ i : ι, rightTranslate (r i) h := by
      rw [show u = uq * ur by simp [ur], show rightTranslate (uq * ur) (∑ i : ι, rightTranslate (r i) h) = rightTranslate uq (rightTranslate ur (∑ i : ι, rightTranslate (r i) h)) by ext z' g'; simp [rightTranslate, mul_assoc],
        show rightTranslate ur (∑ i : ι, rightTranslate (r i) h) = ∑ i : ι, rightTranslate (r i) h from by
          rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show rightTranslate ur (rightTranslate (r i) h) = rightTranslate (r i) (rightTranslate ur h) by ext z' g'; simp [rightTranslate, mul_assoc, hcomm i],
            show rightTranslate ur h = h from by ext z' g'; exact mem_invariantSubmodule_iff.mp hh.1.1.1.2 ur hur z' g'], h_inv_sum uq huq]
    simpa [rightTranslate, Finset.sum_apply] using congrFun (congrFun hrt_u z) x
  exact ⟨⟨⟨⟨Submodule.sum_mem _ fun i _ ↦ mem_automorphicSubmodule_iff.mpr fun γ hγ x ↦ by simpa [rightTranslate, mul_assoc] using mem_automorphicSubmodule_iff.mp hh.1.1.1.1 γ hγ (x * _), hinv⟩,
    Submodule.sum_mem _ fun i _ x ↦ hh.1.1.2 (x * _)⟩, Submodule.sum_mem _ fun i _ x ↦ hh.1.2 (x * _)⟩, Submodule.sum_mem _ fun i _ x ↦ hh.2 (x * _)⟩

private lemma cuspFormsChar_of_rightTranslate_avg {k : ℤ} {𝔫 𝔮₀ : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {φ : AdelicFn F}
    (hφ : φ ∈ CuspFormsChar k (𝔫 * 𝔮₀) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔮₀.1)))) (h₀ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) {ι : Type*} [Fintype ι] (r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hΦ : (∑ i : ι, rightTranslate (r i) (rightTranslate h₀ φ)) ∈ CuspForms k (K1 𝔫)) : (∑ i : ι, rightTranslate (r i) (rightTranslate h₀ φ)) ∈ CuspFormsChar k 𝔫 χ := by
  let Φ := ∑ i : ι, rightTranslate (r i) (rightTranslate h₀ φ); refine ⟨⟨hΦ.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hΦ.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hdvd_mod : narrowRayModulus 𝔫 ∣ narrowRayModulus (𝔫 * 𝔮₀) := Modulus.dvd_iff.mpr ⟨dvd_mul_right 𝔫.1 𝔮₀.1, Finset.Subset.refl _⟩
  obtain ⟨c, hc⟩ := classMap_surjective hdvd_mod (rayClassMk (narrowRayModulus 𝔫) 𝔞); obtain ⟨𝔞', rfl⟩ := rayClassMk_surjective (narrowRayModulus (𝔫 * 𝔮₀)) c
  let 𝔞₁ := TauCeti.NumberFieldArithmetic.idealsAwayInclusion F (Modulus.support_mono hdvd_mod) 𝔞'
  have hcent : ∀ (ψ : AdelicFn F) (x : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]), rightTranslate (scalarGL (primeToIdele (𝔫 * 𝔮₀) 𝔞')) (rightTranslate x ψ) =
      rightTranslate x (rightTranslate (scalarGL (primeToIdele (𝔫 * 𝔮₀) 𝔞')) ψ) := fun ψ x ↦ by
    ext z g; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc]
    rw [show x * scalarGL (primeToIdele (𝔫 * 𝔮₀) 𝔞') = scalarGL (primeToIdele (𝔫 * 𝔮₀) 𝔞') * x by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]]
  have hφa' := (Submodule.mem_iInf _).1 hφ.1.2 𝔞'; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hφa'
  have hcomm_sum : rightTranslate (scalarGL (primeToIdele (𝔫 * 𝔮₀) 𝔞')) Φ = (χ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) • Φ := by
    change rightTranslate _ (∑ i : ι, rightTranslate (r i) (rightTranslate h₀ φ)) = _; simp only [map_sum]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hcent _ (r i), hcent _ h₀]
    change rightTranslate (r i) (rightTranslate h₀ (diamond (𝔫 * 𝔮₀) 𝔞' φ)) = _; rw [hφa', map_smul, map_smul, MonoidHom.comp_apply]
    exact congrArg (fun u : ℂˣ ↦ (u : ℂ) • rightTranslate (r i) (rightTranslate h₀ φ)) (congrArg χ hc)
  rw [diamond_eq_of_rayClassMk_eq hΦ.1 (hc.symm.trans (classMap_rayClassMk hdvd_mod 𝔞')),
    ← diamond_eq_rightTranslate_scalarGL 𝔞₁ (by rw [toFractionalIdeal_primeToIdele (𝔫 * 𝔮₀) 𝔞', TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion])
      (fun v hv ↦ primeToIdele_apply_eq_one (𝔫 * 𝔮₀) 𝔞' (dvd_mul_of_dvd_left hv 𝔮₀.1)) hΦ.1, hcomm_sum]

private lemma levelLower_mem_CuspFormsChar_of_mem {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} (𝔭 : HeightOneSpectrum (𝓞 F))
    {χ : NarrowRayClassGroup 𝔫 →* ℂˣ} {f : AdelicFn F} (hf : f ∈ CuspFormsChar k 𝔫 χ)
    (hK : levelLower k 𝔭 f ∈ CuspForms k (K1 (idealDiv 𝔫 (primeIdeal0 𝔭)))) (hdiv : 𝔭.asIdeal ∣ 𝔫.1) : levelLower k 𝔭 f ∈ CuspFormsChar k 𝔫 χ := by
  refine ⟨⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self hdiv))) hK.1, (Submodule.mem_iInf _).2 fun 𝔞 ↦ ?_⟩, hK.2⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  have hfa := (Submodule.mem_iInf _).1 hf.1.2 𝔞; rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hfa
  have hcomm : diamond 𝔫 𝔞 (levelLower k 𝔭 f) = levelLower k 𝔭 (diamond 𝔫 𝔞 f) := by
    ext z x; simp only [diamond, levelLower, rightTranslate, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [show scalarGL (primeToIdele 𝔫 𝔞) * diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1 =
      diagGL (primeUniformizer (primeIdeal0 𝔭) 𝔭.isPrime) 1 * scalarGL (primeToIdele 𝔫 𝔞) by ext i j; simp [scalarGL, Matrix.GeneralLinearGroup.coe_scalar, mul_comm]]
  rw [hcomm, hfa, map_smul]

/-- Raising a `𝔭`-new form at level `𝔫` (`𝔭 ∣ 𝔫`) by a distinct prime `𝔮 ≠ 𝔭` preserves
`𝔭`-newness at level `𝔫 * 𝔮`. -/
theorem levelRaise_prime_mem_newSpaceAt {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 𝔮 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hne : 𝔮 ≠ 𝔭) {u : AdelicFn F} (hu : u ∈ newSpaceAt k 𝔫 χ 𝔭) :
    levelRaise k (primeIdeal0 𝔮) u ∈ newSpaceAt k (𝔫 * primeIdeal0 𝔮) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 (primeIdeal0 𝔮).1))) 𝔭 := by
  classical
  let 𝔮₀ := primeIdeal0 𝔮; let 𝔭₀ := primeIdeal0 𝔭; let χ' := χ.comp (narrowClassMap (𝔫 := 𝔫 * 𝔮₀) (dvd_mul_right 𝔫.1 𝔮₀.1))
  refine ⟨⟨levelRaise_mem_char hu.1.1, (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hu.1)).2⟩, ?_⟩
  let ϖ_𝔮 := primeUniformizer 𝔮₀ 𝔮.isPrime; let d_𝔮 := diagGL ϖ_𝔮⁻¹ 1; let d_𝔮_inv := diagGL ϖ_𝔮 1
  have hd_inv : d_𝔮⁻¹ = d_𝔮_inv := by rw [diagGL_inv, inv_inv]
  let c_𝔮 : ℂ := ((Ideal.absNorm 𝔮₀.1 : ℝ) ^ (-(k : ℝ) / 2) : ℝ)
  have hu_eq : levelRaise k 𝔮₀ u = c_𝔮 • rightTranslate d_𝔮 u := levelRaise_eq_primeUniformizer 𝔮 (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hu.1).1
  let U₂ := K1 (F := F) 𝔫; let U₁ : Subgroup (GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) := (K1 (F := F) (𝔫 * 𝔮₀)).map (MulAut.conj d_𝔮_inv).toMonoidHom
  have hle : U₁ ≤ U₂ := by rintro _ ⟨v, hv, rfl⟩; exact conj_primeUniformizer_mem_K1 𝔮 hv
  have hopen₁ : IsOpen (U₁ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := isOpen_conj (K1 (𝔫 * 𝔮₀)) (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔮₀))) d_𝔮_inv
  have hcpt₂ : IsCompact (U₂ : Set (GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) := isCompact_level1 F 𝔫.1
  have hfin : Finite (U₂ ⧸ U₁.subgroupOf U₂) := by
    have : DiscreteTopology (U₂ ⧸ U₁.subgroupOf U₂) := QuotientGroup.discreteTopology (hopen₁.preimage continuous_subtypeVal)
    have : CompactSpace U₂ := isCompact_iff_compactSpace.mp hcpt₂
    exact Set.finite_univ_iff.mp <| by simpa [Set.image_univ, QuotientGroup.mk_surjective.range_eq] using (isCompact_univ.image QuotientGroup.continuous_mk).finite_of_discrete
  let _ : Fintype (U₂ ⧸ U₁.subgroupOf U₂) := Fintype.ofFinite _; let ι := U₂ ⧸ U₁.subgroupOf U₂
  let r : ι → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] := fun i ↦ singlePlaceRep 𝔮 (i.out : GL _ _)
  have hrU₂ : ∀ i : ι, r i ∈ U₂ := fun i ↦ mem_K1_of_pointwise fun v ↦ by
    by_cases hv : v = 𝔮
    · subst hv; exact ⟨𝔫, i.out.1, i.out.2, le_rfl, (singlePlaceRep_at v _).1.1, (singlePlaceRep_at v _).1.2⟩
    · exact ⟨𝔫, 1, (K1 𝔫).one_mem, le_rfl, ((singlePlaceRep_at 𝔮 _).2 hv).1, ((singlePlaceRep_at 𝔮 _).2 hv).2⟩
  have hinv_sum : ∀ {ψ : AdelicFn F} (_ : ψ ∈ invariantSubmodule U₁) (w : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]),
      w ∈ U₂ → rightTranslate w (∑ i : ι, rightTranslate (r i) ψ) = ∑ i : ι, rightTranslate (r i) ψ := fun {ψ} hψ w hw ↦ by
    rw [map_sum]; refine Fintype.sum_equiv (MulAction.toPerm (⟨w, hw⟩ : U₂)) _ _ fun i ↦ ?_
    obtain ⟨m, hm⟩ := QuotientGroup.mk_out_eq_mul (U₁.subgroupOf U₂) (⟨w, hw⟩ * i.out)
    have hmk : (QuotientGroup.mk (s := U₁.subgroupOf U₂) (⟨w, hw⟩ * i.out) : ι) = (⟨w, hw⟩ : U₂) • i := by
      change (⟨w, hw⟩ : U₂) • (QuotientGroup.mk (s := U₁.subgroupOf U₂) i.out : ι) = _; rw [QuotientGroup.out_eq']
    have hrel_out : (((⟨w, hw⟩ : U₂) • i).out : GL _ _)⁻¹ * (w * (i.out : GL _ _)) ∈ U₁ := by
      rw [show (((⟨w, hw⟩ : U₂) • i).out : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) = w * (i.out : GL _ _) * (m : GL _ _) by
        rw [hmk] at hm; simpa [Subgroup.coe_mul, mul_assoc] using congrArg (fun y : U₂ ↦ (y : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])) hm]
      rw [show (w * (i.out : GL _ _) * (m : GL _ _))⁻¹ * (w * (i.out : GL _ _)) = ((m : GL _ _)⁻¹) by group]; exact U₁.inv_mem m.2
    have hrel_ri : (r ((⟨w, hw⟩ : U₂) • i))⁻¹ * (w * r i) ∈ U₁ := by
      rw [show (r ((⟨w, hw⟩ : U₂) • i))⁻¹ * (w * r i) = ((r ((⟨w, hw⟩ : U₂) • i))⁻¹ * (((⟨w, hw⟩ : U₂) • i).out : GL _ _)) *
          ((((⟨w, hw⟩ : U₂) • i).out : GL _ _)⁻¹ * (w * (i.out : GL _ _))) * ((r i)⁻¹ * (i.out : GL _ _))⁻¹ by group]
      exact U₁.mul_mem (U₁.mul_mem (singlePlaceRep_inv_mul_mem_conj 𝔮 ((⟨w, hw⟩ : U₂) • i).out.2) hrel_out) (U₁.inv_mem (singlePlaceRep_inv_mul_mem_conj 𝔮 i.out.2))
    ext z x; change ψ z (x * w * r i) = ψ z (x * r ((⟨w, hw⟩ : U₂) • i))
    rw [show x * w * r i = (x * r ((⟨w, hw⟩ : U₂) • i)) * ((r ((⟨w, hw⟩ : U₂) • i))⁻¹ * (w * r i)) by group, mem_invariantSubmodule_iff.mp hψ _ hrel_ri z _]
  have hr_disj : ∀ i v j₁ j₂, v ≠ 𝔮 → ((r i : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) j₁ j₂ v = (1 : Matrix _ _ 𝔸ᶠ[𝓞 F, F]) j₁ j₂ v :=
    fun i _ j₁ j₂ hv ↦ ((singlePlaceRep_at 𝔮 _).2 hv).1 j₁ j₂
  let 𝔫' := idealDiv 𝔫 𝔭₀
  have hU1_le_div : U₁ ≤ (K1 (F := F) (𝔫' * 𝔮₀)).map (MulAut.conj d_𝔮_inv).toMonoidHom :=
    Subgroup.map_mono (level1_mono F (Ideal.le_of_dvd (mul_dvd_mul_right (idealDiv_dvd_self hdiv) _)))
  have horth_of_avg : ∀ {φ : AdelicFn F}, φ ∈ CuspFormsChar k (𝔫 * 𝔮₀) χ' →
      (∑ i : ι, rightTranslate (r i) (rightTranslate d_𝔮_inv φ)) ∈ oldSpaceAt k 𝔫 χ 𝔭 → peterssonInnerLevel k (K1 (𝔫 * 𝔮₀)) φ (levelRaise k 𝔮₀ u) = 0 := fun {φ} hφ hΦ_old ↦ by
    have hφ_cusp := CuspFormsChar_le_CuspForms k (𝔫 * 𝔮₀) χ' hφ
    have hcoset := coset_avg_peterssonInnerLevel_eq_zero hle hopen₁ hcpt₂ (CuspFormsChar_le_CuspForms k 𝔫 χ hu.1)
      (rightTranslate_mem_CuspForms d_𝔮_inv hφ_cusp) ι r hrU₂ (CuspFormsChar_le_CuspForms k 𝔫 χ (oldSpace_le_CuspFormsChar k 𝔫 χ (oldSpaceAt_le_oldSpace k 𝔫 χ 𝔭 hΦ_old))) (hu.2 _ hΦ_old)
    have hrt_eq := peterssonInnerLevel_rightTranslate (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔮₀))) (isCompact_level1 F (𝔫 * 𝔮₀).1) d_𝔮_inv
      hφ_cusp (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hu.1))
    have hrt_u : rightTranslate d_𝔮_inv (levelRaise k 𝔮₀ u) = c_𝔮 • u := by
      rw [hu_eq, map_smul]; congr 1; ext z x; change u z (x * d_𝔮_inv * d_𝔮) = u z x; rw [mul_assoc, ← hd_inv, inv_mul_cancel, mul_one]
    rw [hrt_u, peterssonInnerLevel_smul_right] at hrt_eq; rw [← hrt_eq, hcoset, mul_zero]
  let K : Submodule ℂ (AdelicFn F) :=
    { carrier := {g | g ∈ CuspForms k (K1 (𝔫 * 𝔮₀)) ∧ peterssonInnerLevel k (K1 (𝔫 * 𝔮₀)) g (levelRaise k 𝔮₀ u) = 0}
      zero_mem' := ⟨Submodule.zero_mem _, peterssonInnerLevel_zero_left _ _ _⟩
      add_mem' := fun {a b} ha hb ↦ ⟨Submodule.add_mem _ ha.1 hb.1, by
        rw [peterssonInnerLevel_add_left (isOpen_level1 F (ne_zero_ideal0 (𝔫 * 𝔮₀))) (isCompact_level1 F (𝔫 * 𝔮₀).1)
          ha.1 hb.1 (levelRaise_mem_CuspForms (CuspFormsChar_le_CuspForms k 𝔫 χ hu.1)), ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c {a} ha ↦ ⟨Submodule.smul_mem _ c ha.1, by rw [peterssonInnerLevel_smul_left, ha.2, mul_zero]⟩ }
  suffices hle_K : oldSpaceAt k (𝔫 * 𝔮₀) χ' 𝔭 ≤ K from fun g hg ↦ (hle_K hg).2
  refine iSup_le fun hdiv' ↦ iSup₂_le fun χ₁ hχ₁ ↦ ?_
  let 𝔪 := idealDiv (𝔫 * 𝔮₀) 𝔭₀; have h𝔪_eq : 𝔪 = 𝔫' * 𝔮₀ := idealDiv_mul_coprime hdiv
  refine sup_le (fun g hg ↦ ?_) fun g ⟨g₀, hg₀, hge⟩ ↦ ?_
  · have hg_char : g ∈ CuspFormsChar k (𝔫 * 𝔮₀) χ' := oldSpace_le_CuspFormsChar k (𝔫 * 𝔮₀) χ'
      (oldSpaceAt_le_oldSpace k (𝔫 * 𝔮₀) χ' 𝔭 ((le_iSup_of_le hdiv' <| le_iSup₂_of_le χ₁ hχ₁ le_sup_left : CuspFormsChar k 𝔪 χ₁ ≤ _) hg))
    have hh_conj := rightTranslate_mem_CuspForms d_𝔮_inv (h𝔪_eq ▸ CuspFormsChar_le_CuspForms k 𝔪 χ₁ hg)
    have hΦ_div := coset_avg_mem_CuspForms_div hdiv hne hh_conj r (fun w hw ↦ hinv_sum (ModularForms_antitone k hU1_le_div hh_conj.1).1.1.2 w hw) hr_disj
    have hΦ_char := cuspFormsChar_of_rightTranslate_avg hg_char d_𝔮_inv r ⟨ModularForms_antitone k (level1_mono F (Ideal.le_of_dvd (idealDiv_dvd_self hdiv))) hΦ_div.1, hΦ_div.2⟩
    have hΦ_old : (∑ i : ι, rightTranslate (r i) (rightTranslate d_𝔮_inv g)) ∈ oldSpaceAt k 𝔫 χ 𝔭 := by
      rcases char_factors_or_eq_zero_of_mem_K1_div hdiv hΦ_char hΦ_div with h0 | ⟨χ₀, hχ₀, hΦ₀⟩
      · rw [h0]; exact Submodule.zero_mem _
      · exact (le_iSup_of_le hdiv <| le_iSup₂_of_le χ₀ hχ₀ le_sup_left : CuspFormsChar k 𝔫' χ₀ ≤ _) hΦ₀
    exact ⟨CuspFormsChar_le_CuspForms k (𝔫 * 𝔮₀) χ' hg_char, horth_of_avg hg_char hΦ_old⟩
  · subst hge
    have hg_char : levelRaise k 𝔭₀ g₀ ∈ CuspFormsChar k (𝔫 * 𝔮₀) χ' := oldSpace_le_CuspFormsChar k (𝔫 * 𝔮₀) χ'
      (oldSpaceAt_le_oldSpace k (𝔫 * 𝔮₀) χ' 𝔭 ((le_iSup_of_le hdiv' <| le_iSup₂_of_le χ₁ hχ₁ le_sup_right : (CuspFormsChar k 𝔪 χ₁).map (levelRaise k 𝔭₀) ≤ _) (Submodule.mem_map_of_mem hg₀)))
    have hg₀_K1 : g₀ ∈ CuspForms k (K1 (𝔫' * 𝔮₀)) := h𝔪_eq ▸ CuspFormsChar_le_CuspForms k 𝔪 χ₁ hg₀
    have hh_conj := rightTranslate_mem_CuspForms d_𝔮_inv hg₀_K1
    let Φ₀ := ∑ i : ι, rightTranslate (r i) (rightTranslate d_𝔮_inv g₀)
    have hΦ₀_div : Φ₀ ∈ CuspForms k (K1 𝔫') := coset_avg_mem_CuspForms_div hdiv hne hh_conj r (fun w hw ↦ hinv_sum (ModularForms_antitone k hU1_le_div hh_conj.1).1.1.2 w hw) hr_disj
    let d_𝔭 := diagGL (primeUniformizer 𝔭₀ 𝔭.isPrime)⁻¹ 1
    have hcomm_dp_dq : d_𝔮_inv * d_𝔭 = d_𝔭 * d_𝔮_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [d_𝔮_inv, d_𝔭, diagGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    have hcomm_ri_dp : ∀ i : ι, r i * d_𝔭 = d_𝔭 * r i := fun i ↦ commute_of_disjoint_places hne (fun _ _ v hv ↦ hr_disj i v _ _ hv)
      (fun j₁ j₂ v hv ↦ by rw [show d_𝔭 = (diagGL (primeUniformizer 𝔭₀ 𝔭.isPrime) 1)⁻¹ from (diagGL_inv _).symm]; exact (diag_unif_apply_ne 𝔭 hv).2 j₁ j₂)
    have hsum_eq : (∑ i : ι, rightTranslate (r i) (rightTranslate d_𝔮_inv (levelRaise k 𝔭₀ g₀))) = levelRaise k 𝔭₀ Φ₀ := by
      rw [levelRaise_eq_primeUniformizer 𝔭 hg₀_K1.1, levelRaise_eq_primeUniformizer 𝔭 hΦ₀_div.1]
      dsimp only [Φ₀]; simp only [map_smul, map_sum, ← Finset.smul_sum]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [d_𝔭, 𝔭₀] at hcomm_dp_dq hcomm_ri_dp; ext z x; simp only [rightTranslate, LinearMap.coe_mk, AddHom.coe_mk]
      exact congrArg (g₀ z) (by rw [mul_assoc, hcomm_dp_dq, ← mul_assoc, mul_assoc x, hcomm_ri_dp, ← mul_assoc])
    have hlr_n : levelRaise k 𝔭₀ Φ₀ ∈ CuspForms k (K1 𝔫) := by
      have h1 := levelRaise_mem_CuspForms (𝔮 := 𝔭₀) hΦ₀_div; rwa [show 𝔫' * 𝔭₀ = 𝔫 by rw [mul_comm, ← idealDiv_spec (𝔮 := 𝔭₀) hdiv]] at h1
    have hlr_char := hsum_eq ▸ cuspFormsChar_of_rightTranslate_avg hg_char d_𝔮_inv r (hsum_eq ▸ hlr_n)
    have hΦ₀_char : Φ₀ ∈ CuspFormsChar k 𝔫 χ := by
      have hll : levelLower k 𝔭 (levelRaise k 𝔭₀ Φ₀) = Φ₀ := levelLower_levelRaise_eq 𝔭 hΦ₀_div.1
      exact hll ▸ levelLower_mem_CuspFormsChar_of_mem 𝔭 hlr_char (hll.symm ▸ hΦ₀_div) hdiv
    have hΦ_old : (∑ i : ι, rightTranslate (r i) (rightTranslate d_𝔮_inv (levelRaise k 𝔭₀ g₀))) ∈ oldSpaceAt k 𝔫 χ 𝔭 := by
      rw [hsum_eq]; rcases char_factors_or_eq_zero_of_mem_K1_div hdiv hΦ₀_char hΦ₀_div with h0 | ⟨χ₀, hχ₀, hΦ₀⟩
      · rw [h0, map_zero]; exact Submodule.zero_mem _
      · exact (le_iSup_of_le hdiv <| le_iSup₂_of_le χ₀ hχ₀ le_sup_right : (CuspFormsChar k 𝔫' χ₀).map (levelRaise k 𝔭₀) ≤ _) (Submodule.mem_map_of_mem hΦ₀)
    exact ⟨CuspFormsChar_le_CuspForms k (𝔫 * 𝔮₀) χ' hg_char, horth_of_avg hg_char hΦ_old⟩

/-- Raising a `𝔭`-new form at level `𝔫` (`𝔭 ∣ 𝔫`) by any ideal `𝔡` coprime to `𝔭` preserves
`𝔭`-newness at level `𝔫 * 𝔡`. -/
theorem levelRaise_mem_newSpaceAt {k : ℤ} {𝔫 𝔡 : (Ideal (𝓞 F))⁰} {χ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {𝔭 : HeightOneSpectrum (𝓞 F)} (hdiv : 𝔭.asIdeal ∣ 𝔫.1) (hndvd : ¬ 𝔭.asIdeal ∣ 𝔡.1) {u : AdelicFn F} (hu : u ∈ newSpaceAt k 𝔫 χ 𝔭) :
    levelRaise k 𝔡 u ∈ newSpaceAt k (𝔫 * 𝔡) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1))) 𝔭 := by
  classical
  have hmain : ∀ (N : ℕ) (𝔡 : (Ideal (𝓞 F))⁰), Ideal.absNorm 𝔡.1 = N → ¬ 𝔭.asIdeal ∣ 𝔡.1 →
      levelRaise k 𝔡 u ∈ newSpaceAt k (𝔫 * 𝔡) (χ.comp (narrowClassMap (dvd_mul_right 𝔫.1 𝔡.1))) 𝔭 := by
    intro N; induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro 𝔡 rfl hndvd; by_cases hd1 : 𝔡 = 1
      · subst hd1; rw [levelRaise_one (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hu.1).1]
        have hcast : ∀ {𝔪 : (Ideal (𝓞 F))⁰} (hm : 𝔪 = 𝔫) (hd : 𝔫.1 ∣ 𝔪.1), u ∈ newSpaceAt k 𝔪 (χ.comp (narrowClassMap hd)) 𝔭 := fun {𝔪} hm hd ↦ by
          subst hm; have hid : narrowClassMap hd = MonoidHom.id _ := MonoidHom.ext fun c ↦ by
            obtain ⟨I, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔪) c; rw [narrowClassMap, classMap_rayClassMk]
            exact congrArg (rayClassMk (narrowRayModulus 𝔪)) (Subtype.ext (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _))
          rwa [hid, MonoidHom.comp_id]
        exact hcast (mul_one 𝔫) _
      · have hex : ∃ 𝔮 : HeightOneSpectrum (𝓞 F), 𝔮.asIdeal ∣ 𝔡.1 := by
          by_contra hno; push Not at hno
          exact hd1 (Subtype.ext ((Ideal.eq_top_of_isUnit_mem _ ((narrowRayModulus 𝔡).mem_finitePart_of_forall_mem_pow_exponent
            fun v hv ↦ absurd hv (hno v)) isUnit_one).trans Ideal.one_eq_top.symm))
        obtain ⟨𝔮, h𝔮⟩ := hex; let 𝔡' := idealDiv 𝔡 (primeIdeal0 𝔮); have hd_eq : 𝔡 = primeIdeal0 𝔮 * 𝔡' := idealDiv_spec h𝔮
        have hlt : Ideal.absNorm 𝔡'.1 < Ideal.absNorm 𝔡.1 := by
          have hq1 : 1 < Ideal.absNorm (primeIdeal0 𝔮).1 := by
            have := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔮.ne_bot)
            have := Ideal.absNorm_eq_one_iff.not.mpr 𝔮.isPrime.ne_top; change 1 < Ideal.absNorm 𝔮.asIdeal; omega
          conv_rhs => rw [hd_eq, Submonoid.coe_mul, map_mul]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (ne_zero_ideal0 𝔡'))) hq1
        have hstep := levelRaise_prime_mem_newSpaceAt (dvd_mul_of_dvd_left hdiv 𝔡'.1)
          (fun h : 𝔮 = 𝔭 ↦ hndvd (h ▸ h𝔮)) (ih (Ideal.absNorm 𝔡'.1) hlt 𝔡' rfl fun h ↦ hndvd (dvd_trans h (idealDiv_dvd_self h𝔮)))
        rw [MonoidHom.comp_assoc, show (narrowClassMap (dvd_mul_right 𝔫.1 𝔡'.1)).comp
            (narrowClassMap (dvd_mul_right (𝔫 * 𝔡').1 (primeIdeal0 𝔮).1)) =
            narrowClassMap (dvd_trans (dvd_mul_right 𝔫.1 𝔡'.1) (dvd_mul_right (𝔫 * 𝔡').1 (primeIdeal0 𝔮).1)) from classMap_comp_classMap _ _] at hstep
        have hlr : levelRaise k 𝔡 u = levelRaise k (primeIdeal0 𝔮) (levelRaise k 𝔡' u) := by
          conv_lhs => rw [hd_eq]; exact levelRaise_mul (CuspFormsChar_le_ModularFormsChar k 𝔫 χ hu.1).1
        have hcast : ∀ {𝔪₁ 𝔪₂ : (Ideal (𝓞 F))⁰} (hm : 𝔪₁ = 𝔪₂) (h₁ : 𝔫.1 ∣ 𝔪₁.1) (h₂ : 𝔫.1 ∣ 𝔪₂.1) {f : AdelicFn F},
            f ∈ newSpaceAt k 𝔪₁ (χ.comp (narrowClassMap h₁)) 𝔭 → f ∈ newSpaceAt k 𝔪₂ (χ.comp (narrowClassMap h₂)) 𝔭 := fun hm _ _ _ hf ↦ by subst hm; exact hf
        rw [hlr]; exact hcast (by rw [hd_eq, mul_comm (primeIdeal0 𝔮) 𝔡', mul_assoc]) _ _ hstep
  exact hmain (Ideal.absNorm 𝔡.1) 𝔡 rfl hndvd

end Lib.HilbertModularForms
