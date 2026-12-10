module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.EtaleDiamondLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.RMEtaleDiamond
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMDiamondOrbitGroup
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.StabilizerRigidity
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Prime-to-`p * M_glob * N(𝔫)` Ideal Representatives & Normalized RM Hodge Isomorphisms

Provides:
- `algebraNorm_pos_of_isTotallyPositive`, `absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive`.
- Prime-to-`p * M_glob * N(𝔫)` integral ideal representatives for `NarrowRayClassGroup 𝔫`,
  `diamondStab 𝔫`, `NarrowClassGroup F`, and `Cl⁺(F)[2]` (including totally positive square
  generators `𝔞^2 = (α)`).
- `rmDiamondHodgeIsoNormalized` (`(Ideal.absNorm 𝔞)⁻¹ • rmDiamondHodgeIso`) with composition
  (`_comp`) and totally-positive principal trivialization (`_principal_totPos`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain Limits
  MonoidalCategory NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.NumberFieldArithmetic
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section IdealRepresentatives

variable {F : Type} [Field F] [NumberField F]

/-- Every totally positive algebraic integer in a totally real field has strictly positive norm. -/
lemma algebraNorm_pos_of_isTotallyPositive [NumberField.IsTotallyReal F] {α : 𝓞 F}
    (hα : NumberField.IsTotallyPositive (α : F)) :
    0 < Algebra.norm ℤ α := by
  have hrat : (0 : ℝ) < (Algebra.norm ℚ (α : F) : ℝ) := by
    rw [← prod_realEmb_eq_norm_rat]
    exact Finset.prod_pos fun w _ ↦
      NumberField.isTotallyPositive_iff.mp hα w (IsTotallyReal.isReal w)
  rw [← Algebra.coe_norm_int] at hrat
  exact_mod_cast hrat

/-- For a totally positive algebraic integer `α : 𝓞 F`, `Ideal.absNorm (Ideal.span {α})` agrees
with `Algebra.norm ℤ α` (no sign discrepancy). -/
lemma absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive [NumberField.IsTotallyReal F]
    {α : 𝓞 F} (hα : NumberField.IsTotallyPositive (α : F)) :
    ((Ideal.absNorm (Ideal.span {α}) : ℕ) : ℤ) = Algebra.norm ℤ α := by
  rw [Ideal.absNorm_span_singleton, Int.natAbs_of_nonneg (algebraNorm_pos_of_isTotallyPositive hα).le]

/-- Prime-to-`p * M_glob * N(𝔫)` nonzero integral ideal representative in `NarrowRayClassGroup 𝔫`. -/
theorem exists_primeTo_p_MGlob_n_ideal_in_narrowRayClass (p M_glob : ℕ) [Fact p.Prime]
    [NeZero M_glob] (𝔫 : (Ideal (𝓞 F))⁰) (d : NarrowRayClassGroup 𝔫) :
    let M := p * M_glob * Ideal.absNorm 𝔫.1
    have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne M_glob))
      (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫).ne'
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫)),
      𝔞.1 ≠ ⊥ ∧ (Ideal.absNorm 𝔞.1).Coprime M ∧ ¬ p ∣ Ideal.absNorm 𝔞.1 ∧
      idealClass (narrowRayModulus 𝔫)
        (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞) = d := by
  intro M hM
  obtain ⟨𝔞, h𝔞_ne, hcop, hd⟩ := exists_primeTo_integralIdeal_in_rayClass hM 𝔫 d
  have hp_ndvd : ¬ p ∣ Ideal.absNorm 𝔞.1 := fun hp ↦
    (Fact.out : p.Prime).not_dvd_one <|
      (hcop.coprime_dvd_right ((dvd_mul_right p M_glob).trans (dvd_mul_right _ _))).gcd_eq_one ▸
        Nat.dvd_gcd hp dvd_rfl
  exact ⟨𝔞, h𝔞_ne, hcop, hp_ndvd, hd⟩

/-- Prime-to-`p * M_glob * N(𝔫)` nonzero integral ideal representative for `diamondStab 𝔫`. -/
theorem exists_primeTo_p_MGlob_n_ideal_in_diamondStab (p M_glob : ℕ) [Fact p.Prime]
    [NeZero M_glob] (𝔫 : (Ideal (𝓞 F))⁰) (d : diamondStab 𝔫) :
    let M := p * M_glob * Ideal.absNorm 𝔫.1
    have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne M_glob))
      (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫).ne'
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫)),
      𝔞.1 ≠ ⊥ ∧ (Ideal.absNorm 𝔞.1).Coprime M ∧ ¬ p ∣ Ideal.absNorm 𝔞.1 ∧
      idealClass (narrowRayModulus 𝔫)
        (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞) = d.1 :=
  exists_primeTo_p_MGlob_n_ideal_in_narrowRayClass p M_glob 𝔫 d.1

private lemma narrowModulus_dvd_narrowRayModulus (𝔫 : (Ideal (𝓞 F))⁰) :
    narrowModulus F ∣ narrowRayModulus 𝔫 :=
  (Modulus.dvd_iff (K := F) (𝔪 := narrowModulus F) (𝔫 := narrowRayModulus 𝔫)).mpr
    ⟨by rw [narrowModulus_finitePart, narrowRayModulus_finitePart]; exact Ideal.dvd_iff_le.mpr le_top,
      Finset.Subset.refl _⟩

/-- Prime-to-`p * M_glob * N(𝔫)` nonzero integral ideal representative for every narrow class
`c : NarrowClassGroup F`. -/
theorem exists_primeTo_p_MGlob_n_ideal_in_narrowClass (p M_glob : ℕ) [Fact p.Prime]
    [NeZero M_glob] (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    let M := p * M_glob * Ideal.absNorm 𝔫.1
    have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne M_glob))
      (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫).ne'
    ∃ 𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫)),
      𝔞.1 ≠ ⊥ ∧ (Ideal.absNorm 𝔞.1).Coprime M ∧ ¬ p ∣ Ideal.absNorm 𝔞.1 ∧
      narrowRayToNarrowClass 𝔫
        (idealClass (narrowRayModulus 𝔫)
          (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞)) = c := by
  intro M hM
  obtain ⟨d, hd⟩ := classMap_surjective (narrowModulus_dvd_narrowRayModulus 𝔫)
    (narrowEquivNarrowClassGroup.symm c)
  obtain ⟨𝔞, hne, hcop, hp, hda⟩ := exists_primeTo_p_MGlob_n_ideal_in_narrowRayClass p M_glob 𝔫 d
  refine ⟨𝔞, hne, hcop, hp, ?_⟩
  rw [hda]
  change narrowEquivNarrowClassGroup (classMap (narrowModulus_dvd_narrowRayModulus 𝔫) d) = c
  rw [hd, MulEquiv.apply_symm_apply]

/-- For every 2-torsion narrow class `c ∈ Cl⁺(F)[2]` (`c ^ 2 = 1`), there exists a
prime-to-`p * M_glob * N(𝔫)` nonzero integral ideal `𝔞` representing `c` together with a totally
positive `α : 𝓞 F` with `𝔞 ^ 2 = Ideal.span {α}` and `¬ p ∣ Ideal.absNorm (Ideal.span {α})`. -/
theorem exists_primeTo_p_MGlob_n_ideal_in_narrowClassTwoTorsion [NumberField.IsTotallyReal F]
    (p M_glob : ℕ) [Fact p.Prime] [NeZero M_glob] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (hc : c ^ 2 = 1) :
    let M := p * M_glob * Ideal.absNorm 𝔫.1
    have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero (NeZero.ne M_glob))
      (Ideal.absNorm_pos_of_nonZeroDivisors 𝔫).ne'
    ∃ (𝔞 : integralIdealsPrimeTo (narrowRayModulus (levelMulNat (F := F) hM 𝔫))) (α : 𝓞 F),
      𝔞.1 ≠ ⊥ ∧ (Ideal.absNorm 𝔞.1).Coprime M ∧ ¬ p ∣ Ideal.absNorm 𝔞.1 ∧
      narrowRayToNarrowClass 𝔫
        (idealClass (narrowRayModulus 𝔫)
          (integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞)) = c ∧
      NumberField.IsTotallyPositive (α : F) ∧ 𝔞.1 ^ 2 = Ideal.span {α} ∧
      ¬ p ∣ Ideal.absNorm (Ideal.span {α}) := by
  intro M hM
  obtain ⟨𝔞, hne, hcop, hp, hc𝔞⟩ := exists_primeTo_p_MGlob_n_ideal_in_narrowClass p M_glob 𝔫 c
  let 𝔞_n := integralIdealsPrimeToInclusion (narrowRayModulus_dvd_levelMulNat hM 𝔫) 𝔞
  let 𝔞_0 := integralIdealsPrimeToInclusion (narrowModulus_dvd_narrowRayModulus 𝔫) 𝔞_n
  have hsq1 : idealClass (narrowModulus F) (𝔞_0 ^ 2) = 1 := by
    apply narrowEquivNarrowClassGroup.injective
    rw [map_one, map_pow, map_pow]
    have hcl : classMap (narrowModulus_dvd_narrowRayModulus 𝔫) (idealClass (narrowRayModulus 𝔫) 𝔞_n) =
        idealClass (narrowModulus F) 𝔞_0 := classMap_idealClass _ 𝔞_n
    rw [← hcl]; exact (congrArg (· ^ 2) hc𝔞).trans hc
  obtain ⟨α, _, hαpos, hspan⟩ := (idealClass_eq_one_iff_exists_generator (𝔞_0 ^ 2)).mp hsq1
  have htp : NumberField.IsTotallyPositive (α : F) :=
    NumberField.isTotallyPositive_iff.mpr fun w hw ↦
      hαpos ⟨w, hw⟩ (mem_narrowModulus_infinitePart ⟨w, hw⟩)
  have hsq : 𝔞.1 ^ 2 = Ideal.span {α} := by simpa [𝔞_0, 𝔞_n] using hspan
  have hpα : ¬ p ∣ Ideal.absNorm (Ideal.span {α}) := by
    rw [← hsq, map_pow]; exact fun h ↦ hp ((Fact.out : p.Prime).dvd_of_dvd_pow h)
  exact ⟨𝔞, α, hne, hcop, hp, hc𝔞, htp, hsq, hpα⟩

end IdealRepresentatives

section NormalizedRMHodgeIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Norm-normalized Hodge isomorphism `(Ideal.absNorm 𝔞)⁻¹ • rmDiamondHodgeIso U c 𝔞`. -/
def rmDiamondHodgeIsoNormalized (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) (𝔞 : Ideal (𝓞 F)) (h𝔞 : 𝔞 ≠ ⊥) (hp : ¬ p ∣ Ideal.absNorm 𝔞) :
    let Qa := rmIdealQuotient U c 𝔞 h𝔞 hp
    globalHodgeLine (unramifiedCurve U c) Qa.quotient (Module.finrank ℚ F) ≅
      globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F) :=
  rmDiamondHodgeIso U c 𝔞 h𝔞 hp ≪≫
    globalSectionsSmulIso
      (globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F))
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hp).unit⁻¹

/-- Composition coherence of `rmDiamondHodgeIsoNormalized` under ideal multiplication `𝔞 * 𝔟`. -/
theorem rmDiamondHodgeIsoNormalized_comp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {𝔞 𝔟 : Ideal (𝓞 F)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hpa : ¬ p ∣ Ideal.absNorm 𝔞) (hpb : ¬ p ∣ Ideal.absNorm 𝔟) :
    have hpab : ¬ p ∣ Ideal.absNorm (𝔞 * 𝔟) := by
      rw [map_mul]; exact fun h ↦ ((Fact.out : p.Prime).dvd_mul.mp h).elim hpa hpb
    let Qa := rmIdealQuotient U c 𝔞 h𝔞 hpa
    let Qab := rmIdealQuotient U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab
    let : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
    let : SmoothOfRelativeDimension (Module.finrank ℚ F) Qab.quotient.toOver.hom := Qab.smoothDim
    let compHom := idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
      (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
    have : Etale (AbelianScheme.toOverHom compHom).left :=
      etale_idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
        (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
        (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
        (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
    rmDiamondHodgeIsoNormalized U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab =
      hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F) compHom ≪≫
        rmDiamondHodgeIsoNormalized U c 𝔞 h𝔞 hpa ≪≫
        globalSectionsSmulIso _ (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb).unit⁻¹ := by
  intro hpab
  apply Iso.ext; apply ObjectProperty.hom_ext
  let Qa := rmIdealQuotient U c 𝔞 h𝔞 hpa
  let Qab := rmIdealQuotient U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) Qab.quotient.toOver.hom := Qab.smoothDim
  let compHom : Qa.quotient ⟶ Qab.quotient :=
    idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
      (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
  have : Etale (AbelianScheme.toOverHom compHom).left :=
    etale_idealQuotientComp (Module.finrank ℚ F) (unramifiedAbelian U c)
      (unramifiedRMAction U c) (unramifiedClosedInProjSpace U c) h𝔞 h𝔟
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa)
      (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb)
  have h1 : (rmDiamondHodgeIso U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab).hom.hom =
      (hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F) compHom).hom.hom ≫
      (rmDiamondHodgeIso U c 𝔞 h𝔞 hpa).hom.hom :=
    congrArg (fun k ↦ k.hom.hom) (rmDiamondHodgeIso_comp U c h𝔞 h𝔟 hpa hpb)
  let ua : Γ(unramifiedCurve U c, ⊤)ˣ :=
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔞) hpa).unit⁻¹
  let ub : Γ(unramifiedCurve U c, ⊤)ˣ :=
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm 𝔟) hpb).unit⁻¹
  let uab : Γ(unramifiedCurve U c, ⊤)ˣ :=
    (isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (𝔞 * 𝔟)) hpab).unit⁻¹
  have hu : uab = ub * ua := by
    dsimp only [ua, ub, uab]; rw [← mul_inv, inv_inj]; ext
    simp [IsUnit.unit_spec, map_mul, mul_comm]
  let ω := globalHodgeLine (unramifiedCurve U c) (unramifiedAbelian U c) (Module.finrank ℚ F)
  have hsmul : ω.obj.globalSectionsSmul (uab : Γ(unramifiedCurve U c, ⊤)) =
      ω.obj.globalSectionsSmul (ua : Γ(unramifiedCurve U c, ⊤)) ≫
        ω.obj.globalSectionsSmul (ub : Γ(unramifiedCurve U c, ⊤)) := by
    rw [hu, Units.val_mul, Scheme.Modules.globalSectionsSmul_mul]
  have hL : (rmDiamondHodgeIso U c (𝔞 * 𝔟) (mul_ne_zero h𝔞 h𝔟) hpab).hom.hom ≫
      ω.obj.globalSectionsSmul (uab : Γ(unramifiedCurve U c, ⊤)) =
      (hodgeIso_of_etaleIsog (unramifiedCurve U c) (Module.finrank ℚ F) compHom).hom.hom ≫
      ((rmDiamondHodgeIso U c 𝔞 h𝔞 hpa).hom.hom ≫
        ω.obj.globalSectionsSmul (ua : Γ(unramifiedCurve U c, ⊤))) ≫
      ω.obj.globalSectionsSmul (ub : Γ(unramifiedCurve U c, ⊤)) := by
    rw [h1, hsmul, Category.assoc, Category.assoc]
  exact hL

/-- For a totally positive `α : 𝓞 F` prime to `p`, the norm-normalized Hodge isomorphism of
`Ideal.span {α}` is canonically trivial (`= 𝟙 _`). -/
theorem rmDiamondHodgeIsoNormalized_principal_totPos (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) {α : 𝓞 F} (hα_pos : NumberField.IsTotallyPositive (α : F))
    (hp : ¬ p ∣ Ideal.absNorm (Ideal.span {α})) :
    let hα : α ≠ 0 := fun h ↦ by
      have := NumberField.isTotallyPositive_iff.mp hα_pos
        (Classical.arbitrary (InfinitePlace F)) (IsTotallyReal.isReal _)
      simp [h] at this
    let S' := unramifiedCurve U c
    let A' := unramifiedAbelian U c
    let hN := isUnit_natCast_unramifiedCurve U c (Ideal.absNorm (Ideal.span {α})) hp
    let Qa := rmIdealQuotient U c (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.mpr hα) hp
    letI : SmoothOfRelativeDimension (Module.finrank ℚ F) Qa.quotient.toOver.hom := Qa.smoothDim
    let isoP := idealQuotientPrincipalIso (Module.finrank ℚ F) A' (unramifiedRMAction U c)
      (unramifiedClosedInProjSpace U c) hα hN
    have : Etale (AbelianScheme.toOverHom Qa.π).left := Qa.etale
    have : Etale (AbelianScheme.toOverHom isoP.hom).left := isIso_toOverHom_of_isIso isoP.hom
    (hodgeIso_of_etaleIsog S' (Module.finrank ℚ F) isoP.hom ≪≫
      rmDiamondHodgeIsoNormalized U c (Ideal.span {α})
        (Ideal.span_singleton_eq_bot.not.mpr hα) hp).hom.hom = 𝟙 _ := by
  intro hα S' A' hN Qa isoP _ _
  have hnorm : ((Ideal.absNorm (Ideal.span {α}) : ℕ) : Γ(S', ⊤)) =
      ((Algebra.norm ℤ α : ℤ) : Γ(S', ⊤)) := by
    rw [← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hα_pos]; simp
  have hunit : hN.unit⁻¹ = (isUnit_algebraNorm_of_isUnit_absNorm hN).unit⁻¹ := by
    rw [inv_inj]; ext; simpa [IsUnit.unit_spec] using hnorm
  let ω := globalHodgeLine S' A' (Module.finrank ℚ F)
  let a : ω.obj ⟶ (globalHodgeLine S' Qa.quotient (Module.finrank ℚ F)).obj :=
    (hodgeIso_of_etaleIsog S' (Module.finrank ℚ F) isoP.hom).hom.hom
  let b : (globalHodgeLine S' Qa.quotient (Module.finrank ℚ F)).obj ⟶ ω.obj :=
    (rmDiamondHodgeIso U c (Ideal.span {α}) (Ideal.span_singleton_eq_bot.not.mpr hα) hp).hom.hom
  let uα : Γ(S', ⊤)ˣ := hN.unit⁻¹
  have hp0 : ω.obj.globalSectionsSmul
        (((isUnit_algebraNorm_of_isUnit_absNorm hN).unit⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) ≫
      (a ≫ b) = 𝟙 _ :=
    rmDiamondHodgeIso_principal_normalized U c hα hp
  have hstep : a ≫ b ≫ ω.obj.globalSectionsSmul (uα : Γ(S', ⊤)) = 𝟙 _ := by
    rw [← Category.assoc, show uα = (isUnit_algebraNorm_of_isUnit_absNorm hN).unit⁻¹ from hunit,
      ← Scheme.Modules.globalSectionsSmul_naturality]
    exact hp0
  exact hstep

end NormalizedRMHodgeIso

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
