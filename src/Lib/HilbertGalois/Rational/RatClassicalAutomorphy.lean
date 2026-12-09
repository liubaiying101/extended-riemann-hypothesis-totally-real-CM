module

public import Lib.HilbertGalois.Rational.LiftPeterssonDefs
import Lib.HilbertModularForms.Analytic.Components
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Classical `Γ₀(N)`-automorphy of rational adelic cusp forms

* `continuous_ratClassical`: continuity of `ratClassical g` on `ℍ`.
* `ratClassical_slash_gamma0`: weight-`k` `Γ₀(N)`-automorphy of `ratClassical g` with nebentypus
  `ratDirichletChar 𝔫 ψ` (via `u = diagEmb (scalar m)⁻¹ * diagEmb γ * scalarGL (primeToIdele 𝔫 (m)) ∈ K₁(𝔫)`
  for `m > 0`, `m ≡ γ 1 1 (mod N)`).
* `ratClassical_add_int`: `1`-periodicity `ratClassical g (m +ᵥ τ) = ratClassical g τ`.
* `ratDirichletChar_neg_one_of_ne_zero`: for odd `k` and `0 ≠ g ∈ S_k(𝔫, ψ)`, `χ_ψ(-1) = -1`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Continuity of `ratClassical g` on `ℍ` for any modular form `g ∈ M_k(K₁(𝔫))` over `ℚ`. -/
theorem continuous_ratClassical {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {g : AdelicFn ℚ}
    (hg : g ∈ ModularForms (k : ℤ) (K1 𝔫)) :
    Continuous (ratClassical g) := by
  have hcont : ContinuousOn
      (fun z : InfinitePlace ℚ → ℂ ↦ g (fun w ↦ UpperHalfPlane.ofComplex (z w)) 1)
      (halfSpaceSet ℚ) :=
    (ModularForms_le_holomorphic (k : ℤ) (K1 𝔫) hg 1).continuousOn
  refine (hcont.comp_continuous (continuous_pi fun _ ↦ UpperHalfPlane.continuous_coe)
    (fun τ _ ↦ τ.im_pos)).congr fun τ ↦ ?_
  change g (fun _ ↦ UpperHalfPlane.ofComplex (τ : ℂ)) 1 = ratClassical g τ
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos τ.im_pos]
  rfl

private lemma ratNarrowRayEquivZMod_idealClass_coe (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (I : TauCeti.GlobalNumberFields.integralIdealsPrimeTo (narrowRayModulus 𝔫)) :
    ((ratNarrowRayEquivZMod 𝔫
        (TauCeti.GlobalNumberFields.idealClass (narrowRayModulus 𝔫) I) :
          (ZMod (Ideal.absNorm 𝔫.1))ˣ) : ZMod (Ideal.absNorm 𝔫.1)) =
      Ideal.absNorm (I : Ideal (𝓞 ℚ)) := by
  have aux : ∀ (𝔪 : TauCeti.GlobalNumberFields.Modulus ℚ)
      (h : 𝔪 = TauCeti.GlobalNumberFields.ratModulus (Ideal.absNorm 𝔫.1)
        (absNorm_ne_zero_of_mem 𝔫))
      (J : TauCeti.GlobalNumberFields.integralIdealsPrimeTo 𝔪),
      ((h.symm.rec (motive := fun 𝔪' _ ↦
          TauCeti.GlobalNumberFields.RayClassGroup 𝔪' ≃* (ZMod (Ideal.absNorm 𝔫.1))ˣ)
          (TauCeti.GlobalNumberFields.ratModulusEquivZMod (Ideal.absNorm 𝔫.1)
            (absNorm_ne_zero_of_mem 𝔫))
          (TauCeti.GlobalNumberFields.idealClass 𝔪 J) : (ZMod (Ideal.absNorm 𝔫.1))ˣ) :
          ZMod (Ideal.absNorm 𝔫.1)) =
        Ideal.absNorm (J : Ideal (𝓞 ℚ)) := by
    rintro _ rfl J
    exact TauCeti.GlobalNumberFields.coe_ratModulusEquivZMod_idealClass _ _ J
  exact aux (narrowRayModulus 𝔫) (narrowRayModulus_eq_ratModulus 𝔫) I

private lemma toGLReal_mapGL_rat (w : InfinitePlace ℚ) (γ : SL(2, ℤ)) :
    toGLReal w (Matrix.SpecialLinearGroup.mapGL ℚ γ) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ := by
  have hcomp : (realEmb w).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := Subsingleton.elim _ _
  ext i j
  simp [toGLReal, Matrix.SpecialLinearGroup.mapGL, Matrix.GeneralLinearGroup.map_apply]

private lemma absNorm_span_natCast_rat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_singleton]
  have hz : Algebra.norm ℤ (n : 𝓞 ℚ) = (n : ℤ) := by
    exact_mod_cast (by rw [Algebra.coe_norm_int]; simp :
      (Algebra.norm ℤ (n : 𝓞 ℚ) : ℚ) = (n : ℚ))
  rw [hz, Int.natAbs_natCast]

private lemma primeToIdele_sub_one_mem_completedIdeal (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (𝔞 : TauCeti.GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫))
    (hy_int : (primeToIdele 𝔫 𝔞 : 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ integralAdeles (𝓞 ℚ) ℚ) :
    (⟨(primeToIdele 𝔫 𝔞 : 𝔸ᶠ[𝓞 ℚ, ℚ]), hy_int⟩ - 1 : integralAdeles (𝓞 ℚ) ℚ) ∈
      completedIdeal ℚ 𝔫.1 := by
  have h𝔫 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal h𝔫]
  obtain ⟨t, ht⟩ := toFractionalIdeal_surjective (FractionalIdeal.mk0 ℚ 𝔫)
  rw [mem_finiteAdelicIdeal_iff t ht, mem_integralAdeles]
  intro v
  rw [FiniteAdeleRing.mul_apply]
  by_cases hv : v.asIdeal ∣ 𝔫.1
  · simp only [Subalgebra.coe_sub, Subalgebra.coe_one, FiniteAdeleRing.sub_apply,
      FiniteAdeleRing.one_apply]
    rw [primeToIdele_apply_eq_one 𝔫 𝔞 hv, sub_self, mul_zero]
    exact zero_mem _
  · have hord : adicOrd t v = 0 := by
      rw [← count_coe_toFractionalIdeal t v, ht, FractionalIdeal.coe_mk0]
      exact (FractionalIdeal.count_coeIdeal_eq_zero_iff (nonZeroDivisors.ne_zero 𝔫.2)).mpr hv
    have htv : Valued.v (((t⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) v) ≤ 1 := by
      rw [valued_coe_units_inv_apply, adicOrd_eq_zero_iff.mp hord, inv_one]
    exact mul_mem ((HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mpr htv)
      (mem_integralAdeles.mp (Subtype.prop _) v)

/-- Weight-`k` `Γ₀(N)`-automorphy of `ratClassical g` with character `ratDirichletChar 𝔫 ψ`. -/
theorem ratClassical_slash_gamma0 {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (Ideal.absNorm 𝔫.1)) (τ : UpperHalfPlane) :
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
      ratClassical g (γ • τ) =
      ratDirichletChar 𝔫 ψ (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) *
        ratClassical g τ := by
  open TauCeti.GlobalNumberFields in
  set N := Ideal.absNorm 𝔫.1
  have hN0 : N ≠ 0 := absNorm_ne_zero_of_mem 𝔫
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
  set d : ℤ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have : NeZero N := ⟨hN0⟩
  set m : ℕ := (d : ZMod N).val + N
  have hm_pos : 0 < m := Nat.add_pos_right _ hNpos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hm_zmod : (m : ZMod N) = (d : ZMod N) := by
    dsimp only [m]
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
  have hd_unit : IsUnit (d : ZMod N) :=
    CongruenceSubgroup.isUnit_intCast_apply_one_one_of_mem_Gamma0 hγ
  have hm_cop : m.Coprime N := (ZMod.isUnit_iff_coprime m N).mp (hm_zmod ▸ hd_unit)
  let Im : Ideal (𝓞 ℚ) := Ideal.span {(m : 𝓞 ℚ)}
  have hIm_ne : Im ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hm_ne
  have hIm_mem : Im ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫) := by
    rw [narrowRayModulus_eq_ratModulus 𝔫, Modulus.mem_integralIdealsPrimeTo,
      isCoprimeTo_ratModulus_iff hIm_ne, absNorm_span_natCast_rat]
    exact hm_cop
  let 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫) :=
    TauCeti.NumberFieldArithmetic.integralIdealsAwayHom ℚ (narrowRayModulus 𝔫).support ⟨Im, hIm_mem⟩
  have hchar : (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) =
      ratDirichletChar 𝔫 ψ (d : ZMod N) := by
    have hcl : rayClassMk (narrowRayModulus 𝔫) 𝔞 =
        idealClass (narrowRayModulus 𝔫) ⟨Im, hIm_mem⟩ := (idealClass_apply _ _).symm
    have heq : ratNarrowRayEquivZMod 𝔫 (idealClass (narrowRayModulus 𝔫) ⟨Im, hIm_mem⟩) =
        hd_unit.unit := by
      apply Units.ext
      rw [ratNarrowRayEquivZMod_idealClass_coe 𝔫 ⟨Im, hIm_mem⟩]
      change ((Ideal.absNorm Im : ℕ) : ZMod N) = (d : ZMod N)
      rw [absNorm_span_natCast_rat, hm_zmod]
    have hcl2 : idealClass (narrowRayModulus 𝔫) ⟨Im, hIm_mem⟩ =
        (ratNarrowRayEquivZMod 𝔫).symm hd_unit.unit := by
      rw [← heq, MulEquiv.symm_apply_apply]
    rw [hcl, hcl2]
    conv_rhs => rw [← hd_unit.unit_spec]
    rw [ratDirichletChar, MulChar.ofUnitHom_coe]
    rfl
  let mq : ℚˣ := Units.mk0 (m : ℚ) (Nat.cast_ne_zero.mpr hm_ne)
  let γQ : GL (Fin 2) ℚ := Matrix.SpecialLinearGroup.mapGL ℚ γ
  let δ : GL (Fin 2) ℚ := (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹ * γQ
  let y : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ := primeToIdele 𝔫 𝔞
  let m_id : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ := Units.map (algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ]).toMonoidHom mq
  let z : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ := m_id⁻¹ * y
  have h𝔞_eq : (𝔞.1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = (Im : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :=
    TauCeti.NumberFieldArithmetic.coe_integralIdealsAwayHom _ _
  have hm_id_ideal : toFractionalIdeal m_id = 𝔞.1 := by
    apply Units.ext
    rw [show toFractionalIdeal m_id = toPrincipalIdeal (𝓞 ℚ) ℚ mq from
      toFractionalIdeal_unitEmbedding mq, coe_toPrincipalIdeal, h𝔞_eq,
      FractionalIdeal.coeIdeal_span_singleton]
    rfl
  have hz_unit : z ∈ integralUnits (𝓞 ℚ) ℚ := by
    rw [← ker_toFractionalIdeal, MonoidHom.mem_ker, map_mul, map_inv, hm_id_ideal,
      toFractionalIdeal_primeToIdele 𝔫 𝔞, inv_mul_cancel]
  obtain ⟨hz_int, hz_inv⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hz_unit
  have hy_int : (y : 𝔸ᶠ[𝓞 ℚ, ℚ]) ∈ integralAdeles (𝓞 ℚ) ℚ := by
    rw [← toFractionalIdeal_le_one_iff, toFractionalIdeal_primeToIdele 𝔫 𝔞, h𝔞_eq]
    exact FractionalIdeal.coeIdeal_le_one
  let u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] := diagEmb δ * scalarGL y
  have hu_eq : u = diagEmb γQ * scalarGL z := by
    have hscal0 : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) mq) = scalarGL m_id := by
      apply Units.ext; apply Matrix.ext; intro a b
      fin_cases a <;> fin_cases b <;>
        simp [diagEmb, scalarGL, m_id, Algebra.algebraMap_eq_smul_one]
    have hscal : diagEmb (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹ = scalarGL m_id⁻¹ := by
      rw [map_inv, hscal0, map_inv]
    have hcomm : scalarGL m_id⁻¹ * diagEmb γQ = diagEmb γQ * scalarGL m_id⁻¹ := by
      have hsc_inv : (↑(scalarGL m_id⁻¹) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) =
          Matrix.diagonal fun _ : Fin 2 ↦ ((m_id⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) := rfl
      apply Units.ext; apply Matrix.ext; intro a b
      rw [Units.val_mul, Units.val_mul, hsc_inv]
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    rw [show u = diagEmb δ * scalarGL y from rfl]
    dsimp only [δ]
    rw [map_mul, hscal, hcomm, mul_assoc, ← map_mul]
  have hu_K1 : u ∈ K1 𝔫 := by
    rw [hu_eq, K1, mem_level1_iff]
    have hγ_int : ∀ i j, (diagEmb γQ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j ∈
        integralAdeles (𝓞 ℚ) ℚ := fun i j ↦ by
      change algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℚ) ∈ _
      rw [show (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℚ) =
        algebraMap (𝓞 ℚ) ℚ ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : 𝓞 ℚ) by simp,
        IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ]
      exact (integralAdeles (𝓞 ℚ) ℚ).algebraMap_mem _
    have hγ_inv_int : ∀ i j, (↑(diagEmb γQ)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j ∈
        integralAdeles (𝓞 ℚ) ℚ := fun i j ↦ by
      rw [← map_inv, ← map_inv]
      change algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (((γ⁻¹ : SL(2, ℤ)) i j : ℤ) : ℚ) ∈ _
      rw [show (((γ⁻¹ : SL(2, ℤ)) i j : ℤ) : ℚ) =
        algebraMap (𝓞 ℚ) ℚ ((γ⁻¹ : SL(2, ℤ)) i j : 𝓞 ℚ) by simp,
        IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ]
      exact (integralAdeles (𝓞 ℚ) ℚ).algebraMap_mem _
    have hsc_val : (↑(scalarGL z) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) =
        Matrix.diagonal fun _ : Fin 2 ↦ (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) := rfl
    have hsz : (↑(scalarGL z)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) =
        Matrix.diagonal fun _ : Fin 2 ↦ ((z⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) := by
      rw [← map_inv (scalarGL (F := ℚ)) z]; rfl
    have hu_int : ∀ i j, ((diagEmb γQ * scalarGL z : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j ∈ integralAdeles (𝓞 ℚ) ℚ := fun i j ↦ by
      rw [Units.val_mul, hsc_val, Matrix.mul_diagonal]; exact mul_mem (hγ_int i j) hz_int
    have hu_inv_int : ∀ i j, (↑(diagEmb γQ * scalarGL z)⁻¹ :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) i j ∈ integralAdeles (𝓞 ℚ) ℚ := fun i j ↦ by
      rw [mul_inv_rev, Units.val_mul, hsz, Matrix.diagonal_mul]; exact mul_mem hz_inv (hγ_inv_int i j)
    refine ⟨hu_int, hu_inv_int, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
      have hmem10 : ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : 𝓞 ℚ) ∈ 𝔫.1 := by
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔫.1, Ideal.mem_span_singleton]
        exact ⟨q, by exact_mod_cast hq⟩
      convert (completedIdeal ℚ 𝔫.1).mul_mem_right ⟨(z : 𝔸ᶠ[𝓞 ℚ, ℚ]), hz_int⟩
        (algebraMap_mem_completedIdeal (K := ℚ) hmem10) using 1
      apply Subtype.ext
      change (diagEmb γQ * scalarGL z : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 0 =
        algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : 𝓞 ℚ) * (z : 𝔸ᶠ[𝓞 ℚ, ℚ])
      rw [Units.val_mul, hsc_val, Matrix.mul_diagonal]
      rw [show (diagEmb γQ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 0 =
        algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : 𝓞 ℚ) from by
        change algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℚ) = _
        rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ]; simp]
      rfl
    · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (m : ℤ) d N).mp (by simpa using hm_zmod)
      have hmem_dm : ((d - (m : ℤ) : ℤ) : 𝓞 ℚ) ∈ 𝔫.1 := by
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔫.1, Ideal.mem_span_singleton]
        exact ⟨q, by exact_mod_cast hq⟩
      have hcomp_dm := (completedIdeal ℚ 𝔫.1).mul_mem_right ⟨(z : 𝔸ᶠ[𝓞 ℚ, ℚ]), hz_int⟩
        (algebraMap_mem_completedIdeal (K := ℚ) hmem_dm)
      convert (completedIdeal ℚ 𝔫.1).add_mem hcomp_dm
        (primeToIdele_sub_one_mem_completedIdeal 𝔫 𝔞 hy_int) using 1
      apply Subtype.ext
      have hm_mul_z : algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] (m : 𝓞 ℚ) * (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) =
          (y : 𝔸ᶠ[𝓞 ℚ, ℚ]) := by
        rw [show (m : 𝓞 ℚ) = ((m : ℤ) : 𝓞 ℚ) from by simp,
          IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ]
        change (m_id : 𝔸ᶠ[𝓞 ℚ, ℚ]) * (((m_id⁻¹ : 𝔸ᶠ[𝓞 ℚ, ℚ]ˣ) : 𝔸ᶠ[𝓞 ℚ, ℚ]) * (y : 𝔸ᶠ[𝓞 ℚ, ℚ])) = _
        rw [← mul_assoc, Units.mul_inv, one_mul]
      change (diagEmb γQ * scalarGL z : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 1 - 1 =
        algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] ((d - (m : ℤ) : ℤ) : 𝓞 ℚ) * (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) +
          ((y : 𝔸ᶠ[𝓞 ℚ, ℚ]) - 1)
      rw [Units.val_mul, hsc_val, Matrix.mul_diagonal]
      rw [show (diagEmb γQ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]) 1 1 =
        algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] (d : 𝓞 ℚ) from by
        change algebraMap ℚ 𝔸ᶠ[𝓞 ℚ, ℚ] (d : ℚ) = _
        rw [IsScalarTower.algebraMap_apply (𝓞 ℚ) ℚ]; simp]
      rw [show ((d - (m : ℤ) : ℤ) : 𝓞 ℚ) = (d : 𝓞 ℚ) - (m : 𝓞 ℚ) by push_cast; rfl,
        map_sub, sub_mul]
      change _ = algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] (d : 𝓞 ℚ) * (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) -
        algebraMap (𝓞 ℚ) 𝔸ᶠ[𝓞 ℚ, ℚ] (m : 𝓞 ℚ) * (z : 𝔸ᶠ[𝓞 ℚ, ℚ]) + ((y : 𝔸ᶠ[𝓞 ℚ, ℚ]) - 1)
      rw [hm_mul_z]; ring
  have hmq_tp : NumberField.IsTotallyPositive (mq : ℚ) :=
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      change 0 < realEmb w (mq : ℚ)
      rw [show realEmb w = algebraMap ℚ ℝ from Subsingleton.elim _ _]
      change (0 : ℝ) < ((m : ℕ) : ℝ); positivity
  have hscal_mem : (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹ ∈ GL2Plus ℚ := by
    refine inv_mem ?_; rw [mem_GL2Plus_iff]
    rw [show ((Matrix.GeneralLinearGroup.scalar (Fin 2) mq).det : ℚ) = (mq : ℚ) * (mq : ℚ) by
      simp [sq]]
    exact hmq_tp.mul hmq_tp
  have hγQ_mem : γQ ∈ GL2Plus ℚ := by rw [mem_GL2Plus_iff]; simp [γQ]
  have hδ_mem : δ ∈ GL2Plus ℚ := mul_mem hscal_mem hγQ_mem
  have haut := congr_fun (mem_automorphicSubmodule_iff.mp hg.1.1.1.1.1 δ hδ_mem 1) (fun _ ↦ τ)
  rw [mul_one] at haut
  change slash (k : ℤ) δ (fun w ↦ g w (diagEmb δ)) (fun _ ↦ τ) = ratClassical g τ at haut
  have hslash_scal : slash (k : ℤ) (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹
      (fun w ↦ g w (diagEmb δ)) = fun w ↦ g w (diagEmb δ) := by
    ext w
    rw [slash, show (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) mq⁻¹ from (map_inv _ _).symm]
    have hnorm : 0 < Algebra.norm ℚ (((mq⁻¹ : ℚˣ) : ℚ)) := by
      rw [Algebra.norm_self]
      change 0 < (m : ℚ)⁻¹; positivity
    have hfac := automorphyFactor_scalar (k : ℤ) mq⁻¹ w
    rw [ite_eq_left hnorm] at hfac
    have hsmul : Matrix.GeneralLinearGroup.scalar (Fin 2) mq⁻¹ • w = w := by
      ext v
      rw [HilbertModularForms.smul_apply]
      have hsc : toGLReal v (Matrix.GeneralLinearGroup.scalar (Fin 2) mq⁻¹) =
          Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map (realEmb v).toMonoidHom mq⁻¹) := by
        apply Units.ext; apply Matrix.ext; intro a b
        fin_cases a <;> fin_cases b <;> simp [toGLReal, Matrix.scalar_apply]
      rw [hsc, UpperHalfPlane.glScalar_smul]
    rw [hfac, one_mul, hsmul]
  rw [show δ = (Matrix.GeneralLinearGroup.scalar (Fin 2) mq)⁻¹ * γQ from rfl,
    slash_mul (k : ℤ) hscal_mem hγQ_mem, hslash_scal] at haut
  have hγ_smul : γQ • (fun _ : InfinitePlace ℚ ↦ τ) = fun _ ↦ γ • τ := by
    ext w; rw [HilbertModularForms.smul_apply, toGLReal_mapGL_rat]; rfl
  have hfac_γ : automorphyFactor (k : ℤ) γQ (fun _ ↦ τ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) := by
    have hdet1 : detNormFactor (k : ℤ) γQ = 1 := by simp [detNormFactor, γQ]
    have huniv : (Finset.univ : Finset (InfinitePlace ℚ)) = {Rat.infinitePlace} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun w _ ↦ Subsingleton.elim w _⟩
    have hprod : ∏ w : InfinitePlace ℚ, (UpperHalfPlane.denom (toGLReal w γQ) τ) ^ (-(k : ℤ)) =
        (UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) τ) ^ (-(k : ℤ)) := by
      rw [huniv, Finset.prod_singleton, toGLReal_mapGL_rat]
    rw [automorphyFactor, hdet1, one_mul, hprod]; rfl
  have hdiam := (Submodule.mem_iInf _).mp hg.1.2 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hdiam
  have hdiam_app := congr_fun (congr_fun hdiam (fun _ ↦ γ • τ)) (diagEmb δ)
  change g (fun _ ↦ γ • τ) (diagEmb δ * scalarGL y) =
    (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * g (fun _ ↦ γ • τ) (diagEmb δ) at hdiam_app
  have hinv_u := mem_invariantSubmodule_iff.mp hg.1.1.1.1.2 u hu_K1 (fun _ ↦ γ • τ) 1
  rw [one_mul] at hinv_u
  have hval : (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * g (fun _ ↦ γ • τ) (diagEmb δ) =
      ratClassical g (γ • τ) := hdiam_app.symm.trans hinv_u
  calc
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) * ratClassical g (γ • τ)
        = automorphyFactor (k : ℤ) γQ (fun _ ↦ τ) *
            ((ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) * g (γQ • fun _ ↦ τ) (diagEmb δ)) := by
          rw [hfac_γ, hγ_smul, hval]
    _ = (ψ (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂ) *
          (automorphyFactor (k : ℤ) γQ (fun _ ↦ τ) * g (γQ • fun _ ↦ τ) (diagEmb δ)) := by ring
    _ = ratDirichletChar 𝔫 ψ (d : ZMod N) * ratClassical g τ := by
        rw [hchar]; exact congrArg ((ratDirichletChar 𝔫 ψ (d : ZMod N) : ℂ) * ·) haut

/-- Integer translation invariance `ratClassical g (m +ᵥ τ) = ratClassical g τ`. -/
theorem ratClassical_add_int {k : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (m : ℤ) (τ : UpperHalfPlane) :
    ratClassical g ((m : ℝ) +ᵥ τ) = ratClassical g τ := by
  have hγ : ModularGroup.T ^ m ∈ CongruenceSubgroup.Gamma0 (Ideal.absNorm 𝔫.1) := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    simp [ModularGroup.coe_T_zpow]
  have h := ratClassical_slash_gamma0 hg hγ τ
  rw [UpperHalfPlane.modular_T_zpow_smul] at h
  simpa [ModularGroup.coe_T_zpow] using h

/-- Parity of nebentypus: if `k` is odd and `0 ≠ g ∈ S_k(𝔫, ψ)`, then `χ_ψ(-1) = -1`. -/
theorem ratDirichletChar_neg_one_of_ne_zero {k : ℕ} (hk : Odd k) {𝔫 : (Ideal (𝓞 ℚ))⁰}
    {ψ : NarrowRayClassGroup 𝔫 →* ℂˣ} {g : AdelicFn ℚ}
    (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ) (hg0 : g ≠ 0) :
    ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1 := by
  have hnonzero : ∃ τ : UpperHalfPlane, ratClassical g τ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hg0
    refine component_injective ratPolarization (k : ℤ) 𝔫
      (CuspFormsChar_le_CuspForms (k : ℤ) 𝔫 ψ hg).1 (ModularForms (k : ℤ) (K1 𝔫)).zero_mem ?_
    ext c z
    have hc : c = 1 := (ratPolarization.mk_t c).symm.trans (by
      rw [show ratPolarization.t c = 1 from rfl, map_one])
    have hcomp : componentRep ratPolarization 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [componentRep, ratPolarization, diagGL]
    have hz : z = fun _ ↦ z Rat.infinitePlace := funext fun w ↦
      congrArg z (Subsingleton.elim w Rat.infinitePlace)
    rw [hc]
    change g z (componentRep ratPolarization 1) = 0
    rw [hcomp, hz]
    exact hzero (z Rat.infinitePlace)
  obtain ⟨τ, hτ⟩ := hnonzero
  have hγ : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 (Ideal.absNorm 𝔫.1) := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    simp
  have h := ratClassical_slash_gamma0 hg hγ τ
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    rw [ModularGroup.SL_neg_smul, one_smul]
  have hpow : (-1 : ℂ) ^ (-(k : ℤ)) = -1 := by
    rw [zpow_neg, zpow_natCast, hk.neg_one_pow, inv_neg, inv_one]
  rw [hsmul] at h
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), neg_zero,
    Int.cast_zero, zero_mul, Matrix.one_apply_eq, Int.cast_one,
    Int.cast_neg, zero_add, hpow] at h
  exact (mul_right_cancel₀ hτ (by simpa using h)).symm

end Lib.HilbertGalois.Rational
