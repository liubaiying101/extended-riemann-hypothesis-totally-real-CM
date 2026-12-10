module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartHom
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDedekindQNormal
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Model
public import Lib.TateThesis.IdeleMeasure
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.Normalization.Basic

/-!
# Cyclotomic Base `O_ext` and Normalized Cusp Expansion `qO_V0_ext`

1. Defines `m_ext ep`, `K_ext ep := CyclotomicField (m_ext ep) ℚ`, `O_ext ep := 𝓞 (K_ext ep)`
   (`IsUniversallyJapanese`, `IsDedekindDomain`), `ιO_ext ep : O_ext ep →+* ℂ`, `ζ_aug_ext`,
   `ζ_ev_ext`, `C_ext_O ep`, `Y0Ext_O ep`, `L0Ext_O ep`, and `Q0_ext ep`.
2. Normalizes `rmExtNullChartToFormalRingQ0` to the injective homomorphism
   `qO_V0_ext : Γ(Y0Ext_O ep, W0_ext ep) →+* Q0_ext ep`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace
  Opposite Submodule TauCeti TauCeti.AlgebraicGeometry TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CyclotomicExtBase

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Explicit cyclotomic conductor `m_ext ep` containing `8`, `|discr F|`, `M_aug`,
`extEvenPhaseOrder ep`, and `ep.r' ^ 2`. -/
def m_ext (ep : ExtParams P 𝔫 cl) : ℕ :=
  8 * (NumberField.discr F).natAbs *
    Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
    extEvenPhaseOrder ep * (ep.r' * ep.r')

lemma m_ext_ne_zero (ep : ExtParams P 𝔫 cl) : m_ext ep ≠ 0 := by
  have : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
  have h1 : (NumberField.discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)
  have h2 : Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) ≠ 0 := Nat.card_pos.ne'
  have h3 : extEvenPhaseOrder ep ≠ 0 := extEvenPhaseOrder_ne_zero ep
  have h4 : ep.r' * ep.r' ≠ 0 := mul_ne_zero ep.hr'.pos.ne' ep.hr'.pos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2) h3) h4

instance instNeZeroMExt (ep : ExtParams P 𝔫 cl) : NeZero (m_ext ep) := ⟨m_ext_ne_zero ep⟩

/-- Cyclotomic number field `K_ext ep := ℚ(ζ_{m_ext ep})`. -/
abbrev K_ext (ep : ExtParams P 𝔫 cl) : Type := CyclotomicField (m_ext ep) ℚ

/-- Ring of integers `O_ext ep := 𝓞 (K_ext ep)`. -/
abbrev O_ext (ep : ExtParams P 𝔫 cl) : Type := 𝓞 (K_ext ep)

theorem isUniversallyJapanese_O_ext (ep : ExtParams P 𝔫 cl) :
    IsUniversallyJapanese (O_ext ep) := by
  have hft0 : Algebra.FiniteType ℤ (O_ext ep) := inferInstance
  have hft : @Algebra.FiniteType ℤ (O_ext ep) _ _ (Ring.toIntAlgebra (O_ext ep)) := by
    have heq : Ring.toIntAlgebra (O_ext ep) = (inferInstance : Algebra ℤ (O_ext ep)) :=
      Algebra.algebra_ext _ _ fun z ↦ by simp
    rw [heq]; exact hft0
  exact @isUniversallyJapanese_of_finiteType_int (O_ext ep) _ hft

/-- Complex embedding `ιK_ext ep : K_ext ep →+* ℂ`. -/
def ιK_ext (ep : ExtParams P 𝔫 cl) : K_ext ep →+* ℂ :=
  (cyclotomicComplexAlgHom (m_ext ep)).toRingHom

/-- Complex embedding `ιO_ext ep : O_ext ep →+* ℂ`. -/
def ιO_ext (ep : ExtParams P 𝔫 cl) : O_ext ep →+* ℂ :=
  (ιK_ext ep).comp (algebraMap (O_ext ep) (K_ext ep))

theorem hιO_ext (ep : ExtParams P 𝔫 cl) : Function.Injective (ιO_ext ep) :=
  (ιK_ext ep).injective.comp (IsFractionRing.injective (O_ext ep) (K_ext ep))

lemma exists_unit_in_O_ext_of_pow_eq_one (ep : ExtParams P 𝔫 cl) {d : ℕ} (hd : d ∣ m_ext ep)
    (z : ℂ) (hz : z ^ d = 1) : ∃ u : (O_ext ep)ˣ, ιO_ext ep u = z := by
  have : NeZero ((m_ext ep : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (m_ext_ne_zero ep)⟩
  have : IsCyclotomicExtension {m_ext ep} ℚ (K_ext ep) := CyclotomicField.isCyclotomicExtension (m_ext ep) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (K_ext ep)
    (Set.mem_singleton (m_ext ep)) (m_ext_ne_zero ep)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ m_ext ep - 1, Polynomial.monic_X_pow_sub_C _ (m_ext_ne_zero ep), by simp [hζ.pow_eq_one]⟩
  let ζO : O_ext ep := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ m_ext ep = 1 :=
    Subtype.ext ((map_pow (algebraMap (O_ext ep) (K_ext ep)) ζO (m_ext ep)).trans hζ.pow_eq_one)
  let ζO_u : (O_ext ep)ˣ :=
    ⟨ζO, ζO ^ (m_ext ep - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (m_ext_ne_zero ep)), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (m_ext_ne_zero ep)), hζO_pow]⟩
  have hζC : IsPrimitiveRoot (ιK_ext ep (ζO_u : O_ext ep)) (m_ext ep) :=
    hζ.map_of_injective (ιK_ext ep).injective
  obtain ⟨q, hq⟩ := hd
  have hzm : z ^ m_ext ep = 1 := by rw [hq, pow_mul, hz, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hzm
  refine ⟨ζO_u ^ a, ?_⟩
  change ιK_ext ep ((ζO_u ^ a : (O_ext ep)ˣ) : K_ext ep) = z
  push_cast; rw [map_pow]; exact ha

lemma augOrder_dvd_m_ext (ep : ExtParams P 𝔫 cl) :
    Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) ∣ m_ext ep :=
  ⟨8 * (NumberField.discr F).natAbs * (extEvenPhaseOrder ep * (ep.r' * ep.r')),
    by dsimp [m_ext]; ring⟩

lemma extEvenPhaseOrder_dvd_m_ext (ep : ExtParams P 𝔫 cl) : extEvenPhaseOrder ep ∣ m_ext ep :=
  ⟨8 * (NumberField.discr F).natAbs * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
    (ep.r' * ep.r'), by dsimp [m_ext]; ring⟩

lemma extSepPhaseOrder_dvd_m_ext (ep : ExtParams P 𝔫 cl) : extSepPhaseOrder ep ∣ m_ext ep :=
  ⟨2 * (NumberField.discr F).natAbs * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
    extEvenLevel F 𝔫 ^ 2, by dsimp [m_ext, extSepPhaseOrder, extEvenPhaseOrder]; ring⟩

lemma pow_zetaLevelComplex_aug (ep : ExtParams P 𝔫 cl) :
    (zetaLevelComplex (P.t cl) ep.e 1 ep.r' : ℂ) ^
      Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) = 1 := by
  have : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
  dsimp only [zetaLevelComplex]; rw [Units.val_mk0, ← Complex.exp_natCast_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]

lemma pow_zetaEvenComplex (ep : ExtParams P 𝔫 cl) :
    (zetaEvenComplex ep : ℂ) ^ extEvenPhaseOrder ep = 1 := by
  dsimp only [zetaEvenComplex]; rw [Units.val_mk0, ← Complex.exp_natCast_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (extEvenPhaseOrder_ne_zero ep)),
    Complex.exp_two_pi_mul_I]

lemma pow_zetaSepComplex (ep : ExtParams P 𝔫 cl) :
    (zetaSepComplex ep : ℂ) ^ extSepPhaseOrder ep = 1 := by
  dsimp only [zetaSepComplex]; rw [Units.val_mk0, ← Complex.exp_natCast_mul]
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (extSepPhaseOrder_ne_zero ep)),
    Complex.exp_two_pi_mul_I]

/-- Unit `ζ_aug_ext ep ∈ (O_ext ep)ˣ` lifting `zetaLevelComplex (P.t cl) ep.e 1 ep.r'`. -/
def ζ_aug_ext (ep : ExtParams P 𝔫 cl) : (O_ext ep)ˣ :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (augOrder_dvd_m_ext ep)
    (zetaLevelComplex (P.t cl) ep.e 1 ep.r' : ℂ) (pow_zetaLevelComplex_aug ep)).choose

lemma hζ_aug_ext (ep : ExtParams P 𝔫 cl) :
    ιO_ext ep (ζ_aug_ext ep) = zetaLevelComplex (P.t cl) ep.e 1 ep.r' :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (augOrder_dvd_m_ext ep)
    (zetaLevelComplex (P.t cl) ep.e 1 ep.r' : ℂ) (pow_zetaLevelComplex_aug ep)).choose_spec

/-- Unit `ζ_ev_ext ep ∈ (O_ext ep)ˣ` lifting `zetaEvenComplex ep`. -/
def ζ_ev_ext (ep : ExtParams P 𝔫 cl) : (O_ext ep)ˣ :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (extEvenPhaseOrder_dvd_m_ext ep)
    (zetaEvenComplex ep : ℂ) (pow_zetaEvenComplex ep)).choose

lemma hζ_ev_ext (ep : ExtParams P 𝔫 cl) : ιO_ext ep (ζ_ev_ext ep) = zetaEvenComplex ep :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (extEvenPhaseOrder_dvd_m_ext ep)
    (zetaEvenComplex ep : ℂ) (pow_zetaEvenComplex ep)).choose_spec

/-- Unit `ζ_sep_ext ep ∈ (O_ext ep)ˣ` lifting `zetaSepComplex ep`. -/
def ζ_sep_ext (ep : ExtParams P 𝔫 cl) : (O_ext ep)ˣ :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (extSepPhaseOrder_dvd_m_ext ep)
    (zetaSepComplex ep : ℂ) (pow_zetaSepComplex ep)).choose

lemma hζ_sep_ext (ep : ExtParams P 𝔫 cl) : ιO_ext ep (ζ_sep_ext ep) = zetaSepComplex ep :=
  (exists_unit_in_O_ext_of_pow_eq_one ep (extSepPhaseOrder_dvd_m_ext ep)
    (zetaSepComplex ep : ℂ) (pow_zetaSepComplex ep)).choose_spec

/-- Canonical projective closure `C_ext_O ep` over `O_ext ep`. -/
def C_ext_O (ep : ExtParams P 𝔫 cl) : RMExtNullClosure ep (ιO_ext ep) := Classical.arbitrary _

instance instIsIntegralCExtO (ep : ExtParams P 𝔫 cl) :
    AlgebraicGeometry.IsIntegral (C_ext_O ep).scheme.left :=
  isIntegral_rmExtNullClosure (C_ext_O ep)

/-- Normal proper integral scheme `Y0Ext_O ep := Y0Ext (C_ext_O ep)` over `Spec (O_ext ep)`. -/
abbrev Y0Ext_O (ep : ExtParams P 𝔫 cl) : Scheme.{0} := Y0Ext (C_ext_O ep)

instance instIsIntegralY0ExtO (ep : ExtParams P 𝔫 cl) :
    AlgebraicGeometry.IsIntegral (Y0Ext_O ep) :=
  isIntegral_Y0Ext (C_ext_O ep)

/-- Ample line bundle `L0Ext_O ep := L0Ext (C_ext_O ep)` on `Y0Ext_O ep`. -/
abbrev L0Ext_O (ep : ExtParams P 𝔫 cl) : InvertibleSheaf (Y0Ext_O ep) := L0Ext (C_ext_O ep)

/-- Target ring `Q0_ext ep := FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep) _ (O_ext ep)`. -/
abbrev Q0_ext (ep : ExtParams P 𝔫 cl) : Type _ :=
  FormalRingQ0 (rmExtQLattice ep) (rmExtCuspUnitSubgroup ep) (rmExtCuspUnitSubgroup_le_totPos ep) (O_ext ep)

instance instIsDomainQ0Ext (ep : ExtParams P 𝔫 cl) : IsDomain (Q0_ext ep) :=
  isDomain_formalRingQ0

end CyclotomicExtBase

section CuspNormalization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Principal chart `V0_ext ep` on `C_ext_O ep`. -/
abbrev V0_ext (ep : ExtParams P 𝔫 cl) : (C_ext_O ep).scheme.left.Opens :=
  (rmExtBundle (C_ext_O ep)).opens (Sum.inl (Sum.inl 0))

/-- Preimage chart `W0_ext ep := ν0Ext⁻¹ᵁ V0_ext ep` on `Y0Ext_O ep`. -/
abbrev W0_ext (ep : ExtParams P 𝔫 cl) : (Y0Ext_O ep).Opens :=
  ν0Ext (C_ext_O ep) ⁻¹ᵁ V0_ext ep

lemma isAffineOpen_V0_ext (ep : ExtParams P 𝔫 cl) : IsAffineOpen (V0_ext ep) :=
  let : Finite (ExtIndex ep) := ep.instFiniteExt
  Classical.choose ((isProjEmbedding_rmExtBundle (C_ext_O ep)).exists_affine_chart (Sum.inl (Sum.inl 0)))

lemma nonempty_V0_ext (ep : ExtParams P 𝔫 cl) : Nonempty (V0_ext ep) := by
  by_contra hne
  have h10 : (1 : Γ((C_ext_O ep).scheme.left, V0_ext ep)) = 0 :=
    TopCat.Presheaf.section_ext (C_ext_O ep).scheme.left.sheaf (V0_ext ep) 1 0
      fun x hx ↦ (hne ⟨⟨x, hx⟩⟩).elim
  have hm := congrArg (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep)) h10
  rw [map_one, map_zero] at hm
  exact one_ne_zero (α := Q0_ext ep) hm

instance instNonemptyV0Ext (ep : ExtParams P 𝔫 cl) : Nonempty (V0_ext ep) := nonempty_V0_ext ep

lemma genericPoint_mem_W0_ext (ep : ExtParams P 𝔫 cl) :
    genericPoint (Y0Ext_O ep) ∈ W0_ext ep := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  have : IsDominant (ν0Ext (C_ext_O ep)) := by
    dsimp only [ν0Ext]; exact Scheme.Hom.isDominant_fromNormalization _
  change ν0Ext (C_ext_O ep) (genericPoint (Y0Ext_O ep)) ∈ V0_ext ep
  rw [(ν0Ext (C_ext_O ep)).genericPoint_eq_of_isDominant]
  exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep)

instance instNonemptyW0Ext (ep : ExtParams P 𝔫 cl) : Nonempty (W0_ext ep) :=
  ⟨⟨genericPoint (Y0Ext_O ep), genericPoint_mem_W0_ext ep⟩⟩

lemma isAffineOpen_W0_ext (ep : ExtParams P 𝔫 cl) : IsAffineOpen (W0_ext ep) := by
  have : IsUniversallyJapanese (O_ext ep) := isUniversallyJapanese_O_ext ep
  have : IsFinite (ν0Ext (C_ext_O ep)) := isFinite_ν0Ext (C_ext_O ep)
  exact (isAffineOpen_V0_ext ep).preimage (ν0Ext (C_ext_O ep))

/-- Equivalence identifying `Γ(Spec K(C_ext), genMap⁻¹ᵁ V0)` with `K(C_ext)`. -/
def genMapAppEquiv_ext (ep : ExtParams P 𝔫 cl) :
    let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
    Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) ≃+*
      (C_ext_O ep).scheme.left.functionField := by
  intro genMap
  have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ := TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top
    (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep))
  have : IsIso ((Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
      (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op) := by
    rw [show homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]; infer_instance
  let ι := (Scheme.ΓSpecIso (C_ext_O ep).scheme.left.functionField).inv ≫
    (Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
      (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op
  exact (asIso ι).symm.commRingCatIsoToRingEquiv

lemma qExpK_ext_inj (ep : ExtParams P 𝔫 cl) :
    Function.Injective ((algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep))).comp
      (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
        (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep))) :=
  (IsFractionRing.injective (Q0_ext ep) _).comp
    (rmExtNullChartToFormalRingQ0_injective (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep))

/-- Function-field `q`-expansion `K(C_ext_O ep) →+* FractionRing (Q0_ext ep)`. -/
def qExpK_ext (ep : ExtParams P 𝔫 cl) :
    (C_ext_O ep).scheme.left.functionField →+* FractionRing (Q0_ext ep) :=
  letI : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
  IsFractionRing.lift (qExpK_ext_inj ep)

lemma qExpK_ext_comp (ep : ExtParams P 𝔫 cl)
    (b : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
    let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
    (qExpK_ext ep).comp (genMapAppEquiv_ext ep).toRingHom ((genMap.app (V0_ext ep)).hom b) =
      algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep))
        (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
          (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) b) := by
  intro genMap
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    ((C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep)).hom.toAlgebra
  have : IsFractionRing Γ((C_ext_O ep).scheme.left, V0_ext ep) (C_ext_O ep).scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen _ (V0_ext ep) (isAffineOpen_V0_ext ep)
  have hη : genericPoint (C_ext_O ep).scheme.left ∈ V0_ext ep :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem (V0_ext ep)
  have htop : genMap ⁻¹ᵁ V0_ext ep = ⊤ :=
    TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη
  have : IsIso ((Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
      (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op) := by
    rw [show homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]; infer_instance
  let ι := (Scheme.ΓSpecIso (C_ext_O ep).scheme.left.functionField).inv ≫
    (Spec (C_ext_O ep).scheme.left.functionField).presheaf.map
      (homOfLE (le_top : genMap ⁻¹ᵁ V0_ext ep ≤ ⊤)).op
  have key : genMap.app (V0_ext ep) = (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) ≫ ι :=
    Scheme.fromSpecStalk_app hη
  have heq : (genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom b) =
      (C_ext_O ep).scheme.left.germToFunctionField (V0_ext ep) b := by
    rw [key, CommRingCat.comp_apply]
    exact ConcreteCategory.congr_hom (asIso ι).hom_inv_id _
  change qExpK_ext ep ((genMapAppEquiv_ext ep) ((genMap.app (V0_ext ep)).hom b)) = _
  rw [heq]
  exact IsFractionRing.lift_algebraMap (A := Γ((C_ext_O ep).scheme.left, V0_ext ep))
    (K := (C_ext_O ep).scheme.left.functionField) (qExpK_ext_inj ep) b

/-- Injective cusp-chart `q`-expansion `qO_V0_ext ep : Γ(Y0Ext_O ep, W0_ext ep) →+* Q0_ext ep`. -/
def qO_V0_ext (ep : ExtParams P 𝔫 cl) : Γ(Y0Ext_O ep, W0_ext ep) →+* Q0_ext ep :=
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  letI : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep)
      Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) :=
    (genMap.app (V0_ext ep)).hom.toAlgebra
  have : IsIntegrallyClosed (Q0_ext ep) := isIntegrallyClosed_formalRingQ0_of_dedekind
  (liftIntegralClosureHom
    (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep))
    ((qExpK_ext ep).comp (genMapAppEquiv_ext ep).toRingHom)
    (qExpK_ext_comp ep)).comp (genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom.hom

theorem qO_V0_ext_comp_ν0 (ep : ExtParams P 𝔫 cl) (b : Γ((C_ext_O ep).scheme.left, V0_ext ep)) :
    qO_V0_ext ep (((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom b) =
      rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
        (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) b := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep)
      Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) :=
    (genMap.app (V0_ext ep)).hom.toAlgebra
  have : IsIntegrallyClosed (Q0_ext ep) := isIntegrallyClosed_formalRingQ0_of_dedekind
  refine IsFractionRing.injective (Q0_ext ep) (FractionRing (Q0_ext ep)) ?_
  dsimp only [qO_V0_ext]
  have hs := liftIntegralClosureHom_spec
    (rmExtNullChartToFormalRingQ0 (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
      (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep))
    ((qExpK_ext ep).comp (genMapAppEquiv_ext ep).toRingHom) (qExpK_ext_comp ep)
    ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom ((ν0Ext (C_ext_O ep)).app (V0_ext ep) b))
  have happ := genMap.fromNormalization_app (isAffineOpen_V0_ext ep)
  have heq : ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom
      ((ν0Ext (C_ext_O ep)).app (V0_ext ep) b)).1 = (genMap.app (V0_ext ep)).hom b := by
    have hcomp := congrArg (· ≫ (genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom) happ
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hcomp
    exact congrArg (fun φ ↦ (φ b).1) hcomp
  refine hs.trans ?_
  change qExpK_ext ep ((genMapAppEquiv_ext ep) _) = _
  rw [heq]; exact qExpK_ext_comp ep b

theorem qO_V0_ext_injective (ep : ExtParams P 𝔫 cl) : Function.Injective (qO_V0_ext ep) := by
  have : IsProper (C_ext_O ep).scheme.hom := isProper_rmExtNullClosure (C_ext_O ep)
  have : IsLocallyNoetherian (C_ext_O ep).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (C_ext_O ep).scheme.hom
  let genMap := (C_ext_O ep).scheme.left.fromSpecStalk (genericPoint (C_ext_O ep).scheme.left)
  let : Algebra Γ((C_ext_O ep).scheme.left, V0_ext ep)
      Γ(Spec (C_ext_O ep).scheme.left.functionField, genMap ⁻¹ᵁ V0_ext ep) :=
    (genMap.app (V0_ext ep)).hom.toAlgebra
  have : IsIntegrallyClosed (Q0_ext ep) := isIntegrallyClosed_formalRingQ0_of_dedekind
  intro x y hxy
  have h1 := liftIntegralClosureHom_spec _ _ (qExpK_ext_comp ep)
    ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom x)
  have h2 := liftIntegralClosureHom_spec _ _ (qExpK_ext_comp ep)
    ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom y)
  have hxy' : algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (qO_V0_ext ep x) =
      algebraMap (Q0_ext ep) (FractionRing (Q0_ext ep)) (qO_V0_ext ep y) :=
    congrArg (algebraMap (Q0_ext ep) _) hxy
  have hval : ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom x).1 =
      ((genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom y).1 :=
    (genMapAppEquiv_ext ep).injective ((qExpK_ext ep).injective (h1.symm.trans (hxy'.trans h2)))
  exact (ConcreteCategory.bijective_of_isIso (genMap.normalizationObjIso (isAffineOpen_V0_ext ep)).hom).1
    (Subtype.ext hval)

theorem qO_V0_ext_base (ep : ExtParams P 𝔫 cl) (o : O_ext ep) :
    qO_V0_ext ep (((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) le_top).hom
        ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) =
      ⟨FormalQSeries.constHom o, constHom_mem_formalRingQ0 _ _ _ o⟩ := by
  have heq : ((sY0Ext (C_ext_O ep)).appLE ⊤ (W0_ext ep) le_top).hom
      ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o) =
      ((ν0Ext (C_ext_O ep)).app (V0_ext ep)).hom
        (((C_ext_O ep).scheme.hom.appLE ⊤ (V0_ext ep) le_top).hom
          ((Scheme.ΓSpecIso (.of (O_ext ep))).inv o)) := by
    simp only [Scheme.Hom.appLE, sY0Ext, Scheme.Hom.comp_app, CommRingCat.comp_apply]
    exact (ConcreteCategory.congr_hom ((ν0Ext (C_ext_O ep)).naturality
      (homOfLE (le_top : V0_ext ep ≤ (C_ext_O ep).scheme.hom ⁻¹ᵁ ⊤)).op) _).symm
  rw [heq, qO_V0_ext_comp_ν0]
  exact rmExtNullChartToFormalRingQ0_base (hιO_ext ep) (ζ_aug_ext ep) (hζ_aug_ext ep)
    (ζ_ev_ext ep) (hζ_ev_ext ep) (ζ_sep_ext ep) (hζ_sep_ext ep) (C_ext_O ep) o

end CuspNormalization

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
