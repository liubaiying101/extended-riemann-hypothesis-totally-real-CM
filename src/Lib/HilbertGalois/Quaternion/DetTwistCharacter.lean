module

public import Lib.HilbertGalois.Quaternion.LevelIsotypic
import Lib.HilbertGalois.Quaternion.QuadRamDividesD
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Extending `QuadRamChar` to a finite-idèle character trivial on `F₊ˣ`

Given `d % 8 = 1`, `[F₀ : F] = 2`, and `hsq` (totally positive global units are squares modulo
every prime dividing `d`), constructs for each `ψ : QuadRamChar F d 𝔫` a character
`ρ : (New.𝔸f F)ˣ →* ℂˣ` extending `u ↦ evalQuadRamChar F ψ u` on `det(K₁(𝔪))` and trivial on
totally positive principal idèles.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

private def diagUpperUnit (u : (integralAdeles (𝓞 F) F)ˣ) :
    GL (Fin 2) (integralAdeles (𝓞 F) F) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal ![(u : integralAdeles (𝓞 F) F), 1])
    (by simp [Matrix.det_diagonal])

omit [Algebra F New.Ω] in
private lemma diagUpperUnit_mem_GL2K1 (𝔪 : (Ideal (𝓞 F))⁰) (u : (integralAdeles (𝓞 F) F)ˣ) :
    diagUpperUnit F u ∈ TauCeti.GL2K1 (completedIdeal F 𝔪.1) := by
  rw [TauCeti.GL2K1.mem_iff]
  exact ⟨by simp [diagUpperUnit, zero_mem], by simp [diagUpperUnit, zero_mem]⟩

omit [Algebra F New.Ω] in
private lemma diagUpperUnit_det (u : (integralAdeles (𝓞 F) F)ˣ) :
    (diagUpperUnit F u).det = u := by
  apply Units.ext
  simp [diagUpperUnit, Matrix.det_diagonal]

private def quadRamUnitChar {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫) :
    (integralAdeles (𝓞 F) F)ˣ →* ℂˣ where
  toFun u := Units.mk0
    (evalQuadRamChar F ψ ⟨integralGL F (Fin 2) (diagUpperUnit F u),
      (level1_def F (quadRamModulus F d 𝔫).1).ge
        (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ u))⟩)
    (by
      let q : QuadRamQuot F d 𝔫 := QuotientGroup.mk
        ⟨integralGL F (Fin 2) (diagUpperUnit F u),
          (level1_def F (quadRamModulus F d 𝔫).1).ge
            (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ u))⟩
      rcases quadRamChar_eq_one_or_neg_one F ψ q with h | h
      · exact fun h0 ↦ one_ne_zero (h.symm.trans h0)
      · exact fun h0 ↦ neg_ne_zero.mpr one_ne_zero (h.symm.trans h0))
  map_one' := by
    apply Units.ext
    have h1 : diagUpperUnit F 1 = 1 := Units.ext (Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [diagUpperUnit])
    have heq : (⟨integralGL F (Fin 2) (diagUpperUnit F 1),
        (level1_def F (quadRamModulus F d 𝔫).1).ge
          (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ 1))⟩ :
          K1 (quadRamModulus F d 𝔫)) = 1 := Subtype.ext (by simp [h1])
    rw [Units.val_mk0, heq, evalQuadRamChar_one, Units.val_one]
  map_mul' u v := by
    apply Units.ext
    have hm : diagUpperUnit F (u * v) = diagUpperUnit F u * diagUpperUnit F v :=
      Units.ext (Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [diagUpperUnit])
    have heq : (⟨integralGL F (Fin 2) (diagUpperUnit F (u * v)),
        (level1_def F (quadRamModulus F d 𝔫).1).ge
          (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ (u * v)))⟩ :
          K1 (quadRamModulus F d 𝔫)) =
        ⟨integralGL F (Fin 2) (diagUpperUnit F u),
          (level1_def F (quadRamModulus F d 𝔫).1).ge
            (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ u))⟩ *
        ⟨integralGL F (Fin 2) (diagUpperUnit F v),
          (level1_def F (quadRamModulus F d 𝔫).1).ge
            (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ v))⟩ := by
      apply Subtype.ext; simp [hm, map_mul]
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, heq, evalQuadRamChar_mul]

private lemma quadRamUnitChar_sq {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} (ψ : QuadRamChar F d 𝔫)
    (u : (integralAdeles (𝓞 F) F)ˣ) :
    (quadRamUnitChar F ψ u : ℂ) = 1 ∨ (quadRamUnitChar F ψ u : ℂ) = -1 := by
  exact quadRamChar_eq_one_or_neg_one F ψ _

private lemma evalQuadRamChar_eq_quadRamUnitChar {d : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    (ψ : QuadRamChar F d 𝔫) (u : K1 (quadRamModulus F d 𝔫)) :
    ∃ M : GL (Fin 2) (integralAdeles (𝓞 F) F),
      u.1 = integralGL F (Fin 2) M ∧
      evalQuadRamChar F ψ u = (quadRamUnitChar F ψ M.det : ℂ) := by
  obtain ⟨M, hM, hMu⟩ := Subgroup.mem_map.mp ((level1_def F (quadRamModulus F d 𝔫).1).le u.2)
  refine ⟨M, hMu.symm, ?_⟩
  let u₀ : K1 (quadRamModulus F d 𝔫) :=
    ⟨integralGL F (Fin 2) (diagUpperUnit F M.det),
      (level1_def F (quadRamModulus F d 𝔫).1).ge
        (Subgroup.mem_map_of_mem _ (diagUpperUnit_mem_GL2K1 F _ M.det))⟩
  have hker : u⁻¹ * u₀ ∈ (quadRamCore F d 𝔫).subgroupOf (K1 (quadRamModulus F d 𝔫)) := by
    change u.1⁻¹ * u₀.1 ∈ quadRamCore F d 𝔫
    rw [← hMu, show u₀.1 = integralGL F (Fin 2) (diagUpperUnit F M.det) from rfl,
      ← map_inv, ← map_mul, mem_quadRamCore_iff F d 𝔫
        (mul_mem (inv_mem hM) (diagUpperUnit_mem_GL2K1 F _ M.det))]
    intro v _
    have hdet1 : (M⁻¹ * diagUpperUnit F M.det).det = 1 := by
      rw [map_mul, map_inv, diagUpperUnit_det, inv_mul_cancel]
    have hdet2 : (Matrix.GeneralLinearGroup.map (integralRes v)
        (M⁻¹ * diagUpperUnit F M.det)).det = 1 := by
      apply Units.ext
      let X : GL (Fin 2) (integralAdeles (𝓞 F) F) := M⁻¹ * diagUpperUnit F M.det
      have h0 := congrArg (integralRes v) (congrArg Units.val hdet1)
      change (integralRes v) ((X : Matrix (Fin 2) (Fin 2) _).det) = (integralRes v) 1 at h0
      rw [Matrix.det_fin_two, map_one, map_sub, map_mul, map_mul] at h0
      change ((X : Matrix (Fin 2) (Fin 2) _).map (integralRes v)).det = 1
      rw [Matrix.det_fin_two]
      exact h0
    dsimp only [quadRamSignInt, MonoidHom.comp_apply]
    rw [hdet2, map_one]
  have hmk : (QuotientGroup.mk u : QuadRamQuot F d 𝔫) = QuotientGroup.mk u₀ :=
    QuotientGroup.eq.mpr hker
  simp only [evalQuadRamChar, hmk]
  rfl

private def toIntegralUnit : (integralAdeles (𝓞 F) F)ˣ →* (New.𝔸f F)ˣ :=
  Units.map (integralAdeles (𝓞 F) F).subtype.toMonoidHom

omit [Algebra F New.Ω] in
private lemma toIntegralUnit_injective : Function.Injective (toIntegralUnit F) :=
  Units.map_injective Subtype.val_injective

omit [Algebra F New.Ω] in
private lemma toIntegralUnit_det (M : GL (Fin 2) (integralAdeles (𝓞 F) F)) :
    toIntegralUnit F M.det = (integralGL F (Fin 2) M).det := by
  apply Units.ext
  change ((M.det : integralAdeles (𝓞 F) F) : New.𝔸f F) = ((integralGL F (Fin 2) M).det : New.𝔸f F)
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply,
    Matrix.det_fin_two, Matrix.det_fin_two]
  simp [integralGL_apply]

private def totPosPrincipalIdeles [NumberField.IsTotallyReal F] : Subgroup (New.𝔸f F)ˣ where
  carrier := {y | ∃ x : Fˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ (x : F)) ∧
    Units.map (algebraMap F (New.𝔸f F)).toMonoidHom x = y}
  one_mem' := ⟨1, fun τ ↦ by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x₁, h₁, rfl⟩ ⟨x₂, h₂, rfl⟩
    exact ⟨x₁ * x₂, fun τ ↦ by simpa using mul_pos (h₁ τ) (h₂ τ), by simp [map_mul]⟩
  inv_mem' := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨x⁻¹, fun τ ↦ by simpa using inv_pos.mpr (h τ), by simp [map_inv]⟩

private def ratToℂUnits : ℚ →+ Additive ℂˣ where
  toFun q := Additive.ofMul (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (q : ℂ)))
    (Complex.exp_ne_zero _))
  map_zero' := by
    apply Additive.ofMul.symm.injective
    apply Units.ext
    simp
  map_add' q₁ q₂ := by
    apply Additive.ofMul.symm.injective
    apply Units.ext
    change Complex.exp (2 * Real.pi * Complex.I * ((q₁ + q₂ : ℚ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (q₁ : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (q₂ : ℂ))
    rw [← Complex.exp_add]
    congr 1; push_cast; ring

private def addCircleToℂUnits : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) ratToℂUnits fun q hq ↦ by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
    apply Additive.ofMul.symm.injective
    apply Units.ext
    change Complex.exp (2 * Real.pi * Complex.I * (((n • (1 : ℚ) : ℚ) : ℂ))) = 1
    rw [zsmul_eq_mul, mul_one, Rat.cast_intCast]
    rw [show 2 * Real.pi * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I n

private lemma addCircleToℂUnits_half :
    addCircleToℂUnits ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = Additive.ofMul (-1 : ℂˣ) := by
  apply Additive.ofMul.symm.injective
  apply Units.ext
  change Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℚ) : ℂ)) = -1
  push_cast
  rw [show (2 : ℂ) * Real.pi * Complex.I * (1 / 2) = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

theorem exists_detTwistChar [NumberField.IsTotallyReal F] {d : ℕ} (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 F))⁰)
    (hsq : ∀ ε : (𝓞 F)ˣ, (∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F)) →
      ∀ v : New.FinPlace F, (d : 𝓞 F) ∈ v.asIdeal → ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal)
    (ψ : QuadRamChar F d 𝔫) :
    ∃ ρ : (New.𝔸f F)ˣ →* ℂˣ,
      (∀ u : K1 (quadRamModulus F d 𝔫), (ρ u.1.det : ℂ) = evalQuadRamChar F ψ u) ∧
      (∀ γ ∈ GL2Plus F, ρ (diagEmb γ).det = 1) := by
  let H := totPosPrincipalIdeles F
  let qHom : (integralAdeles (𝓞 F) F)ˣ →* (New.𝔸f F)ˣ ⧸ H :=
    (QuotientGroup.mk' H).comp (toIntegralUnit F)
  have hker_triv : ∀ u ∈ qHom.ker, quadRamUnitChar F ψ u = 1 := by
    intro u hu
    dsimp only [qHom] at hu
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.coe_mk',
      QuotientGroup.eq_one_iff] at hu
    obtain ⟨x, hx_pos, hx_eq⟩ := hu
    have hx_int : Units.map (algebraMap F (New.𝔸f F)).toMonoidHom x ∈ integralUnits (𝓞 F) F := by
      rw [hx_eq]
      exact mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨u.1.2, u⁻¹.1.2⟩
    have hx_frac : toFractionalIdeal (Units.map (algebraMap F (New.𝔸f F)).toMonoidHom x) = 1 :=
      (ker_toFractionalIdeal (R := 𝓞 F) (K := F)).ge hx_int
    rw [show Units.map (algebraMap F (New.𝔸f F)).toMonoidHom x = unitEmbedding (𝓞 F) F x from rfl,
      toFractionalIdeal_unitEmbedding] at hx_frac
    have hx_frac' : (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) = 1 :=
      congrArg Units.val hx_frac
    have hx_mem : ∃ a : 𝓞 F, algebraMap (𝓞 F) F a = (x : F) := by
      have h1 : (x : F) ∈ (toPrincipalIdeal (𝓞 F) F x : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [coe_toPrincipalIdeal]
        exact FractionalIdeal.mem_spanSingleton_self _ _
      rw [hx_frac', FractionalIdeal.mem_one_iff] at h1
      exact h1
    have hx_inv_mem : ∃ b : 𝓞 F, algebraMap (𝓞 F) F b = (x : F)⁻¹ := by
      have h1 : ((x⁻¹ : Fˣ) : F) ∈
          ((toPrincipalIdeal (𝓞 F) F x⁻¹ : FractionalIdeal (𝓞 F)⁰ F)) := by
        rw [coe_toPrincipalIdeal]
        exact FractionalIdeal.mem_spanSingleton_self _ _
      rw [map_inv, Units.val_inv_eq_inv_val, hx_frac', inv_one,
        FractionalIdeal.mem_one_iff] at h1
      simpa using h1
    obtain ⟨a, ha_eq⟩ := hx_mem
    obtain ⟨b, hb_eq⟩ := hx_inv_mem
    let ε : (𝓞 F)ˣ := Units.mk a b
      (Subtype.ext (by
        change ((a : F) * (b : F)) = 1
        rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ha_eq, hb_eq,
          mul_inv_cancel₀ x.ne_zero]))
      (Subtype.ext (by
        change ((b : F) * (a : F)) = 1
        rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ha_eq, hb_eq,
          inv_mul_cancel₀ x.ne_zero]))
    have hε_pos : ∀ τ : InfinitePlace F, 0 < realEmb τ ((ε : 𝓞 F) : F) := fun τ ↦ by
      simpa [ε, RingOfIntegers.coe_eq_algebraMap, ha_eq] using hx_pos τ
    have hε_u : u = Units.map (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)).toMonoidHom ε := by
      apply toIntegralUnit_injective
      rw [← hx_eq]
      apply Units.ext
      change algebraMap F (New.𝔸f F) (x : F) = algebraMap (𝓞 F) (New.𝔸f F) (ε : 𝓞 F)
      rw [← ha_eq]
      rfl
    rw [hε_u]
    apply Units.ext
    change evalQuadRamChar F ψ ⟨integralGL F (Fin 2) (diagUpperUnit F _), _⟩ = 1
    refine evalQuadRamChar_eq_one_of_mem F ψ ?_
    let M := diagUpperUnit F
      (Units.map (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F)).toMonoidHom ε)
    change integralGL F (Fin 2) M ∈ quadRamCore F d 𝔫
    rw [mem_quadRamCore_iff F d 𝔫 (diagUpperUnit_mem_GL2K1 F _ _)]
    intro v hv
    have hdv := mem_ideal_of_mem_quadRamSet F hd8 hv
    obtain ⟨y, hy⟩ := hsq ε hε_pos v hdv
    have hy0 : integralRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) ((ε : 𝓞 F) - y ^ 2)) = 0 := by
      change IsLocalRing.residue (New.LocInt v) (integralEval v _) = 0
      refine (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr
        (mem_nonunits_iff.mpr fun hu ↦ ?_))
      obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
      have hz' : algebraMap (𝓞 F) (New.LocField v) ((ε : 𝓞 F) - y ^ 2) * (z : New.LocField v) = 1 :=
        congrArg Subtype.val hz
      have hlt : Valued.v (algebraMap (𝓞 F) (New.LocField v) ((ε : 𝓞 F) - y ^ 2)) < 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 F) F (New.LocField v)]
        erw [v.valuedAdicCompletion_eq_valuation' _, v.valuation_of_algebraMap]
        exact (intValuation_lt_one_iff_mem v _).mpr hy
      have hyle : Valued.v (z : New.LocField v) ≤ 1 := by
        have := z.2; rwa [HeightOneSpectrum.mem_adicCompletionIntegers] at this
      have h1 := congrArg Valued.v hz'
      rw [map_mul, map_one] at h1
      exact absurd h1 (ne_of_lt ((mul_le_mul_of_nonneg_left hyle zero_le).trans_lt (by simpa using hlt)))
    rw [quadRamSignInt_eq_one_iff (quadRamModulus_le_asIdeal F d 𝔫 hv)
      (diagUpperUnit_mem_GL2K1 F _ _)]
    refine ⟨integralRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) y), ?_⟩
    have hsub0 : integralRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (ε : 𝓞 F)) -
        integralRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) y) ^ 2 = 0 := by
      simpa [map_sub, map_pow] using hy0
    have hM00 : integralRes v (M.1 0 0) =
        integralRes v (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) (ε : 𝓞 F)) := rfl
    rw [hM00, ← sq]
    exact sub_eq_zero.mp hsub0
  let ψ_bar : qHom.range →* ℂˣ :=
    { toFun := fun y ↦ quadRamUnitChar F ψ y.2.choose
      map_one' := by
        have h := Classical.choose_spec (show ∃ u, qHom u = (1 : qHom.range) from (1 : qHom.range).2)
        exact hker_triv _ (MonoidHom.mem_ker.mpr h)
      map_mul' := fun y₁ y₂ ↦ by
        let u₁ := y₁.2.choose
        let u₂ := y₂.2.choose
        let u₁₂ := (y₁ * y₂).2.choose
        have h1 : qHom u₁ = y₁.1 := y₁.2.choose_spec
        have h2 : qHom u₂ = y₂.1 := y₂.2.choose_spec
        have h12 : qHom u₁₂ = (y₁ * y₂).1 := (y₁ * y₂).2.choose_spec
        have hk : u₁₂ * (u₁ * u₂)⁻¹ ∈ qHom.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, h1, h2, h12, Subgroup.coe_mul,
            mul_inv_cancel]
        have heq := hker_triv _ hk
        rw [map_mul, map_inv, map_mul, mul_inv_eq_one] at heq
        exact heq }
  have hψ_bar_apply (u : (integralAdeles (𝓞 F) F)ˣ) :
      ψ_bar ⟨qHom u, u, rfl⟩ = quadRamUnitChar F ψ u := by
    let u₀ := (⟨qHom u, u, rfl⟩ : qHom.range).2.choose
    have hu₀ : qHom u₀ = qHom u := (⟨qHom u, u, rfl⟩ : qHom.range).2.choose_spec
    have hk : u₀ * u⁻¹ ∈ qHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hu₀, mul_inv_cancel]
    have heq := hker_triv _ hk
    rw [map_mul, map_inv, mul_inv_eq_one] at heq
    exact heq
  let ψ_rat : Additive qHom.range →+ AddCircle (1 : ℚ) :=
    { toFun := fun x ↦ if ψ_bar x.toMul = 1 then 0 else ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
      map_zero' := by simp
      map_add' := fun x y ↦ by
        obtain ⟨u, hu⟩ := (x.toMul).2
        obtain ⟨v, hv⟩ := (y.toMul).2
        have hx : ψ_bar x.toMul = quadRamUnitChar F ψ u := by
          have := hψ_bar_apply u; rwa [show (⟨qHom u, u, rfl⟩ : qHom.range) = x.toMul from Subtype.ext hu] at this
        have hy : ψ_bar y.toMul = quadRamUnitChar F ψ v := by
          have := hψ_bar_apply v; rwa [show (⟨qHom v, v, rfl⟩ : qHom.range) = y.toMul from Subtype.ext hv] at this
        have hsq_x : (ψ_bar x.toMul : ℂ) = 1 ∨ (ψ_bar x.toMul : ℂ) = -1 :=
          hx ▸ quadRamUnitChar_sq F ψ u
        have hsq_y : (ψ_bar y.toMul : ℂ) = 1 ∨ (ψ_bar y.toMul : ℂ) = -1 :=
          hy ▸ quadRamUnitChar_sq F ψ v
        have hxy : (x + y).toMul = x.toMul * y.toMul := rfl
        rw [hxy, map_mul]
        rcases hsq_x with hx1 | hx1 <;> rcases hsq_y with hy1 | hy1
        · have hx' : ψ_bar x.toMul = 1 := Units.ext hx1
          have hy' : ψ_bar y.toMul = 1 := Units.ext hy1
          simp [hx', hy']
        · have hx' : ψ_bar x.toMul = 1 := Units.ext hx1
          have hy' : ψ_bar y.toMul = -1 := Units.ext hy1
          simp [hx', hy']
        · have hx' : ψ_bar x.toMul = -1 := Units.ext hx1
          have hy' : ψ_bar y.toMul = 1 := Units.ext hy1
          simp [hx', hy']
        · have hx' : ψ_bar x.toMul = -1 := Units.ext hx1
          have hy' : ψ_bar y.toMul = -1 := Units.ext hy1
          have hne : (-1 : ℂˣ) ≠ 1 := by simp [Units.ext_iff]; norm_num
          simp only [hx', hy', mul_neg, neg_neg, mul_one, hne, ↓reduceIte]
          have h12 : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) + ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = 0 := by
            rw [← QuotientAddGroup.mk_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
            exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples 1)
          exact h12.symm }
  let inc : Additive qHom.range →ₗ[ℤ] Additive ((New.𝔸f F)ˣ ⧸ H) :=
    { toFun := fun x ↦ Additive.ofMul x.toMul.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun n x ↦ by simp }
  have hinc_inj : Function.Injective inc := fun _ _ h ↦
    Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective h))
  obtain ⟨L, hL⟩ := CharacterModule.dual_surjective_of_injective inc hinc_inj ψ_rat
  let ρ_quot : (New.𝔸f F)ˣ ⧸ H →* ℂˣ :=
    { toFun := fun q ↦ (addCircleToℂUnits (L (Additive.ofMul q))).toMul
      map_one' := by simp
      map_mul' := fun q₁ q₂ ↦ by simp [map_add] }
  let ρ : (New.𝔸f F)ˣ →* ℂˣ := ρ_quot.comp (QuotientGroup.mk' H)
  refine ⟨ρ, fun u ↦ ?_, fun γ hγ ↦ ?_⟩
  · obtain ⟨M, huM, heval⟩ := evalQuadRamChar_eq_quadRamUnitChar F ψ u
    have hdet : u.1.det = toIntegralUnit F M.det := by rw [huM, toIntegralUnit_det]
    rw [heval, hdet]
    change (ρ_quot (qHom M.det) : ℂ) = (quadRamUnitChar F ψ M.det : ℂ)
    have hL_eq : L (Additive.ofMul (qHom M.det)) =
        ψ_rat (Additive.ofMul ⟨qHom M.det, M.det, rfl⟩) :=
      DFunLike.congr_fun hL (Additive.ofMul ⟨qHom M.det, M.det, rfl⟩)
    change (addCircleToℂUnits (L (Additive.ofMul (qHom M.det)))).toMul.1 = _
    rw [hL_eq]
    have hψm : ψ_bar ⟨qHom M.det, M.det, rfl⟩ = quadRamUnitChar F ψ M.det := hψ_bar_apply M.det
    change (addCircleToℂUnits (if ψ_bar ⟨qHom M.det, M.det, rfl⟩ = 1 then 0 else
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)))).toMul.1 = _
    rw [hψm]
    rcases quadRamUnitChar_sq F ψ M.det with h1 | h1
    · have h1' : quadRamUnitChar F ψ M.det = 1 := Units.ext h1
      simp [h1']
    · have h1' : quadRamUnitChar F ψ M.det = -1 := Units.ext h1
      have hne : (-1 : ℂˣ) ≠ 1 := by simp [Units.ext_iff]; norm_num
      rw [h1', ite_eq_right_iff.mpr (fun h ↦ absurd h hne), addCircleToℂUnits_half]
      rfl
  · have hmem : (diagEmb γ).det ∈ H := by
      refine ⟨γ.det, fun τ ↦ ?_, ?_⟩
      · have hpos := (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ)) τ
          (IsTotallyReal.isReal τ)
        simpa [realEmb, InfinitePlace.embedding_of_isReal_apply] using hpos
      · apply Units.ext
        change algebraMap F (New.𝔸f F) (γ.det : F) = ((diagEmb γ).det : New.𝔸f F)
        rw [diagEmb, Matrix.GeneralLinearGroup.val_det_apply,
          Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
        simp [map_sub, map_mul]
    change ρ_quot (QuotientGroup.mk' H (diagEmb γ).det) = 1
    rw [QuotientGroup.coe_mk', (QuotientGroup.eq_one_iff _).mpr hmem, map_one]

end Lib.HilbertGalois
