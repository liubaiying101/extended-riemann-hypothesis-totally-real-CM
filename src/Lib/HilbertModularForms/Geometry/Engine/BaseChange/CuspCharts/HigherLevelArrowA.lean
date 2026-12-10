module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinChart
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinCuspLift
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LocalQuotientFinite
public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactCuspChartProps
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
import Lib.RingTheory.Jacobson.Int
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.TypeStar

/-!
# Cusp Maximal Ideals and Arrow A (`G.C0_aug → MD.C0_r`) Integrality (`M2b`)

Defines the infinity-cusp ideals `globC0CuspIdeal`, `rC0CuspIdeal`, `joinC0CuspIdeal`, proves the
closed-point helper `isClosed_singleton_of_finite_quotient`, and proves **Arrow A**
(`isIntegral_adicCompletion_glob_to_r`):
`AdicCompletion 𝔪_{c_glob} 𝒪_{G.C0_aug, c_glob} →+* AdicCompletion 𝔪_{c_r} 𝒪_{MD.C0_r, c_r}`
is integral.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Scheme
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section FiniteFiberHelpers

theorem isMaximal_comap_of_section {A O : Type*} [CommRing A] [CommRing O]
    (ev : A →+* O) (sec : O →+* A) (hsec : ∀ o, ev (sec o) = o) (𝔭 : Ideal O) [𝔭.IsMaximal] :
    (𝔭.comap ev).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective ev fun o ↦ ⟨sec o, hsec o⟩

theorem finite_quotient_of_surj_section {A O : Type*} [CommRing A] [CommRing O]
    (ev : A →+* O) (sec : O →+* A) (hsec : ∀ o, ev (sec o) = o) (𝔭 : Ideal O) [Finite (O ⧸ 𝔭)] :
    Finite (A ⧸ 𝔭.comap ev) := by
  have hsurj : Function.Surjective ((Ideal.Quotient.mk 𝔭).comp ev) := fun y ↦ by
    obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨sec o, by simp [hsec]⟩
  have hker : RingHom.ker ((Ideal.Quotient.mk 𝔭).comp ev) = 𝔭.comap ev := by
    ext x; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let e : (A ⧸ 𝔭.comap ev) ≃+* (O ⧸ 𝔭) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact Finite.of_equiv (O ⧸ 𝔭) e.symm.toEquiv

theorem isClosed_singleton_of_finite_quotient {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U)
    (P : Ideal Γ(X, U)) [hP_max : P.IsMaximal] [Finite (Γ(X, U) ⧸ P)] :
    IsClosed ({hU.fromSpec ⟨P, hP_max.isPrime⟩} : Set X) := by
  let pt : Spec (.of Γ(X, U)) := ⟨P, hP_max.isPrime⟩
  let z : X := hU.fromSpec pt
  have hzU : z ∈ U := by rw [← SetLike.mem_coe, ← hU.range_fromSpec]; exact ⟨pt, rfl⟩
  have hP_eq : (hU.primeIdealOf ⟨z, hzU⟩).asIdeal = P := by
    have h1 : hU.fromSpec (hU.primeIdealOf ⟨z, hzU⟩) = hU.fromSpec pt := hU.fromSpec_primeIdealOf ⟨z, hzU⟩
    exact congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective h1)
  let _ : Algebra Γ(X, U) (X.presheaf.stalk z) := X.presheaf.algebra_section_stalk ⟨z, hzU⟩
  have hlocU : IsLocalization.AtPrime (X.presheaf.stalk z) P := by
    convert hU.isLocalization_stalk ⟨z, hzU⟩; exact hP_eq.symm
  have hfin_res : Finite (ResidueField (X.presheaf.stalk z)) := by
    let φ : Γ(X, U) →+* ResidueField (X.presheaf.stalk z) :=
      (residue (X.presheaf.stalk z)).comp (algebraMap Γ(X, U) (X.presheaf.stalk z))
    have hker_le : P ≤ RingHom.ker φ := fun a ha ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff]
      have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal P (X.presheaf.stalk z)
      exact hmap ▸ Ideal.mem_map_of_mem _ ha
    have hsurj : Function.Surjective φ := fun y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective P.primeCompl r
      dsimp only at hmk
      have hs0 : Ideal.Quotient.mk P s.1 ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp s.2
      let _ : Field (Γ(X, U) ⧸ P) := Ideal.Quotient.field P
      obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (Ideal.Quotient.mk P s.1)⁻¹
      have hst : s.1 * t - 1 ∈ P := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ht, mul_inv_cancel₀ hs0, sub_self]
      refine ⟨a * t, ?_⟩
      change residue _ (algebraMap Γ(X, U) (X.presheaf.stalk z) (a * t)) = residue _ r
      have hsp : r * algebraMap Γ(X, U) (X.presheaf.stalk z) s.1 =
          algebraMap Γ(X, U) (X.presheaf.stalk z) a := by
        have := IsLocalization.mk'_spec (S := X.presheaf.stalk z) a s; rwa [hmk] at this
      have hst0 : residue _ (algebraMap Γ(X, U) (X.presheaf.stalk z) (s.1 * t)) = 1 := by
        have hm : φ (s.1 * t - 1) = 0 := hker_le hst
        rwa [map_sub, map_one, sub_eq_zero] at hm
      calc residue _ (algebraMap Γ(X, U) (X.presheaf.stalk z) (a * t))
          = residue _ (r * algebraMap Γ(X, U) (X.presheaf.stalk z) (s.1 * t)) := by
              rw [map_mul, ← hsp, mul_assoc, ← map_mul]
        _ = residue _ r := by rw [map_mul, hst0, mul_one]
    exact Finite.of_surjective (Ideal.Quotient.lift P φ hker_le) fun y ↦
      let ⟨a, ha⟩ := hsurj y; ⟨Ideal.Quotient.mk P a, ha⟩
  rw [← closure_eq_iff_isClosed]; apply Set.Subset.antisymm _ subset_closure
  intro w hw; rw [Set.mem_singleton_iff]
  have hzw : z ⤳ w := specializes_iff_mem_closure.mpr hw
  obtain ⟨W, hW, hwW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (Set.mem_univ w)
  have hzW : z ∈ W := hzw.mem_open W.isOpen hwW
  let qz := (hW.primeIdealOf ⟨z, hzW⟩).asIdeal; let qw := (hW.primeIdealOf ⟨w, hwW⟩).asIdeal
  let _ : Algebra Γ(X, W) (X.presheaf.stalk z) := X.presheaf.algebra_section_stalk ⟨z, hzW⟩
  have hlocW : IsLocalization.AtPrime (X.presheaf.stalk z) qz := hW.isLocalization_stalk ⟨z, hzW⟩
  let ψ : Γ(X, W) →+* ResidueField (X.presheaf.stalk z) :=
    (residue (X.presheaf.stalk z)).comp (algebraMap Γ(X, W) (X.presheaf.stalk z))
  have hkerW : RingHom.ker ψ = qz := by
    ext x; rw [RingHom.mem_ker, RingHom.comp_apply, residue_eq_zero_iff]
    constructor
    · intro hx; by_contra hnot
      exact (mem_maximalIdeal _).mp hx (IsLocalization.map_units (X.presheaf.stalk z) (⟨x, hnot⟩ : qz.primeCompl))
    · intro hx
      have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal qz (X.presheaf.stalk z)
      exact hmap ▸ Ideal.mem_map_of_mem _ hx
  have hinjW : Function.Injective (Ideal.Quotient.lift qz ψ (le_of_eq hkerW.symm)) :=
    (injective_iff_map_eq_zero _).mpr fun q hq ↦ by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hkerW ▸ hq)
  have _ : Finite (Γ(X, W) ⧸ qz) := Finite.of_injective _ hinjW
  have _ : IsDomain (Γ(X, W) ⧸ qz) := Ideal.Quotient.isDomain qz
  have hqz_max : qz.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient qz).mpr (Finite.isField_of_domain (Γ(X, W) ⧸ qz))
  have hle : qz ≤ qw := by
    have hspW : (⟨z, hzW⟩ : W) ⤳ (⟨w, hwW⟩ : W) :=
      W.isOpenEmbedding.isInducing.specializes_iff.mp hzw
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hspW.map hW.isoSpec.hom.continuous)
  have heq_p : hW.primeIdealOf ⟨z, hzW⟩ = hW.primeIdealOf ⟨w, hwW⟩ :=
    PrimeSpectrum.ext (hqz_max.eq_of_le (hW.primeIdealOf ⟨w, hwW⟩).isPrime.ne_top hle)
  exact congrArg Subtype.val ((hW.isoSpec.hom.homeomorph.injective heq_p).symm)

theorem finite_cycAway_quot {N D : ℕ} (𝔭 : Ideal (CycAway N D)) [𝔭.IsMaximal] :
    Finite (CycAway N D ⧸ 𝔭) := by
  let _ : Algebra ℤ (CycAway N D) := Ring.toIntAlgebra (CycAway N D)
  have _ : Algebra.FiniteType ℤ (CycAway N D) := finiteType_int_cycAway_ringInt N D
  let _ : Field (CycAway N D ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  have _ : Algebra.FiniteType ℤ (CycAway N D ⧸ 𝔭) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ 𝔭) Ideal.Quotient.mk_surjective
  have _ : IsJacobsonRing ℤ := Lib.RingTheory.Jacobson.isJacobsonRing_int
  have _ : Module.Finite ℤ (CycAway N D ⧸ 𝔭) :=
    finite_of_finite_type_of_isJacobsonRing ℤ (CycAway N D ⧸ 𝔭)
  exact Lib.RingTheory.Jacobson.finite_of_moduleFinite_int (CycAway N D ⧸ 𝔭)

end FiniteFiberHelpers

section ArrowA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
  {par : ThetaHigherLevelParams P he hn hr hr3 i p}
  {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
  {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}

/-- Constant-term evaluation on `G.C0_aug`'s standard affine chart `V₀_glob`. -/
def globC0ConstEval (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) →+*
      OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m :=
  FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
    (rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug))

/-- Infinity cusp maximal ideal on `G.C0_aug`'s affine chart `V₀_glob` over `S.𝔭`. -/
def globC0CuspIdeal (G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m)
    (S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD)
    (ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ)
    (hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r) :
    Ideal Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) :=
  S.𝔭.comap (globC0ConstEval G ζ_T hζ_T)

/-- Constant-term evaluation on `MD.C0_r`'s standard affine chart `V₀_r`. -/
def rC0ConstEval (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) →+* JoinOBig MD :=
  let _ := MD.instNeZero_Mbig
  FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ _).subtype.comp
    (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r))

/-- Infinity cusp maximal ideal on `MD.C0_r`'s affine chart `V₀_r` over `MD.B.S_big.𝔭`. -/
def rC0CuspIdeal (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    Ideal Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) :=
  let _ := MD.instNeZero_Mbig
  MD.B.S_big.𝔭.comap (rC0ConstEval MD)

/-- Infinity cusp prime ideal on `C0_j`'s Segre affine chart `joinNullV0 C0_j`. -/
def joinC0CuspIdeal {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : Ideal Γ(C0_j.scheme.left, joinNullV0 C0_j) :=
  let _ := MD.instNeZero_Mbig
  MD.B.S_big.𝔭.comap (FormalQSeries.constCoeffHom.comp (joinNullChartToFormalQSeries C0_j))

theorem isMaximal_globC0CuspIdeal : (globC0CuspIdeal G S ζ_T hζ_T).IsMaximal := by
  let _ : IsDedekindDomain (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :=
    isDedekindDomain_cycAway (M * m) _
  have _ : S.𝔭.IsMaximal := S.h𝔭_prime.isMaximal S.h𝔭_ne_bot
  exact isMaximal_comap_of_section (globC0ConstEval G ζ_T hζ_T)
    (openBaseRingHom G.C0_aug.scheme.hom _) (fun o ↦ by
      change FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug
        (openBaseRingHom G.C0_aug.scheme.hom _ o)).1) = o
      rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]
      exact ite_eq_left rfl) S.𝔭

theorem isMaximal_rC0CuspIdeal (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    (rC0CuspIdeal MD).IsMaximal := by
  let _ := MD.instNeZero_Mbig
  let _ : IsDedekindDomain (JoinOBig MD) := isDedekindDomain_cycAway _ _
  have _ : MD.B.S_big.𝔭.IsMaximal := MD.B.S_big.h𝔭_prime.isMaximal MD.B.S_big.h𝔭_ne_bot
  exact isMaximal_comap_of_section (rC0ConstEval MD) (openBaseRingHom MD.C0_r.scheme.hom _) (fun o ↦ by
    change FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r
      (openBaseRingHom MD.C0_r.scheme.hom _ o)).1) = o
    rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]
    exact ite_eq_left rfl) MD.B.S_big.𝔭

theorem isPrime_joinC0CuspIdeal {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : (joinC0CuspIdeal C0_j).IsPrime :=
  let _ := MD.instNeZero_Mbig
  Ideal.comap_isPrime _ MD.B.S_big.𝔭

theorem rC0CuspIdeal_comap_toGlob (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    (rC0CuspIdeal MD).comap (MD.toGlobC0.appLE ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
      ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) (le_of_eq MD.toGlobC0_pre_V0.symm)).hom =
      globC0CuspIdeal G S ζ_T hζ_T := by
  let _ := MD.instNeZero_Mbig
  ext x; simp only [Ideal.mem_comap, rC0CuspIdeal, globC0CuspIdeal, rC0ConstEval, globC0ConstEval,
    RingHom.comp_apply, Subring.coe_subtype]
  rw [MD.toGlobC0_q0 x, ← MD.B.h𝔭_over, Ideal.mem_comap]; rfl

theorem joinC0CuspIdeal_comap_r {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    (joinC0CuspIdeal C0_j).comap ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j)).hom =
      rC0CuspIdeal MD := by
  let _ := MD.instNeZero_Mbig
  ext x; simp only [Ideal.mem_comap, joinC0CuspIdeal, rC0CuspIdeal, rC0ConstEval, RingHom.comp_apply,
    Subring.coe_subtype]
  rw [joinNullChartToFormalQSeries_comp_r C0_j x]
  change (formalQSeriesOfLe (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par)) _
    (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r x).1).coeff (PosSupport.zero _) ∈ _ ↔ _
  dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  have h0 : (PosSupport.zero par.M_hi_big : F) ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.zero_mem _
  rw [dite_eq_left h0]; rfl

theorem isNoetherianRing_rmAugC0 {r' : ℕ} {hr' : Odd r'} {hr1' : 1 < r'}
    [Fintype (RMLevelIndex P e (r' * r' * n))] {O : Type} [CommRing O] [IsNoetherianRing O]
    {ιO : O →+* ℂ} (C0 : RMAugNullClosure P he hn hr' hr1' ιO) :
    IsNoetherianRing Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) :=
  isNoetherianRing_of_surjective _ _ (rmAugC0ChartPres C0) (rmAugC0ChartPres_surj C0)

theorem isNoetherianRing_joinNull {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) : IsNoetherianRing Γ(C0_j.scheme.left, joinNullV0 C0_j) := by
  let _ := MD.instFin_big; let _ : IsNoetherianRing (JoinOBig MD) := isNoetherianRing_cycAway _ _
  let _ : ∀ b : Bool, Finite (joinNullIdx MD b) := fun b ↦ by cases b <;> dsimp [joinNullIdx] <;> infer_instance
  let _ : Finite (∀ b : Bool, joinNullIdx MD b) := inferInstance
  exact isNoetherianRing_of_surjective _ _ (joinNullChartPresentation C0_j) (joinNullChartPresentation_surj C0_j)

/-- **Arrow A (`M2b`):** completed stalk map `𝒪̂_{G.C0_aug, c_glob} →+* 𝒪̂_{MD.C0_r, c_r}` is integral. -/
theorem isIntegral_adicCompletion_glob_to_r
    (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) :
    let φ := (MD.toGlobC0.appLE ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
      ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) (le_of_eq MD.toGlobC0_pre_V0.symm)).hom
    let c := globC0CuspIdeal G S ζ_T hζ_T
    let p_r := rC0CuspIdeal MD
    let _ : c.IsPrime := isMaximal_globC0CuspIdeal.isPrime
    let _ : p_r.IsPrime := (isMaximal_rC0CuspIdeal MD).isPrime
    let f_loc := Localization.localRingHom c p_r φ (rC0CuspIdeal_comap_toGlob MD).symm
    have hle : (maximalIdeal (Localization.AtPrime c)).map f_loc ≤ maximalIdeal (Localization.AtPrime p_r) :=
      Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
        (mem_maximalIdeal _).mp hx (isUnit_of_map_unit f_loc x hu)
    (adicCompletionLiftQuotHom (maximalIdeal (Localization.AtPrime c))
      (maximalIdeal (Localization.AtPrime p_r)) f_loc hle).IsIntegral := by
  intro φ c p_r _ _ f_loc hle
  let _ := MD.instNeZero_Mbig
  let _ : IsNoetherianRing (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) := isNoetherianRing_cycAway _ _
  let _ : IsNoetherianRing (JoinOBig MD) := isNoetherianRing_cycAway _ _
  have _ : IsNoetherianRing Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) :=
    isNoetherianRing_rmAugC0 G.C0_aug
  have _ : IsNoetherianRing Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) :=
    isNoetherianRing_rmAugC0 MD.C0_r
  have _ : c.IsMaximal := isMaximal_globC0CuspIdeal
  have hfinQ : let _ : Algebra _ _ := φ.toAlgebra
      Module.Finite Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
        (Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) ⧸ c.map φ) := by
    classical
    let _ : Algebra _ _ := φ.toAlgebra
    let _ : Algebra (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) (JoinOBig MD) := MD.B.i_O.toAlgebra
    obtain ⟨t_q, ht_q⟩ := Module.finite_def.mp MD.B.hO_big_quot_fin
    let t : Finset (JoinOBig MD) := t_q.image Quotient.out
    let baseR := openBaseRingHom MD.C0_r.scheme.hom ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0))
    let baseG := openBaseRingHom G.C0_aug.scheme.hom ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
    have hbase_comm (o : OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) :
        baseR (MD.B.i_O o) = φ (baseG o) := by
      have h1 := openBaseRingHom_comp_app MD.toGlobC0 (MD.C0_r.scheme.hom ≫ Spec.map (CommRingCat.ofHom MD.B.i_O))
        G.C0_aug.scheme.hom MD.toGlobC0_hom ((rmAugC0Bundle G.C0_aug).opens (Sum.inl 0)) o
      have h2 : MD.toGlobC0.appLE _ _ (le_of_eq MD.toGlobC0_pre_V0.symm) (baseG o) =
          MD.C0_r.scheme.left.presheaf.map (homOfLE (le_of_eq MD.toGlobC0_pre_V0.symm)).op
            (MD.toGlobC0.app _ (baseG o)) := rfl
      change baseR (MD.B.i_O o) = MD.toGlobC0.appLE _ _ (le_of_eq MD.toGlobC0_pre_V0.symm) (baseG o)
      rw [h2, h1]; dsimp only [baseR, openBaseRingHom]
      have h3 : (Scheme.ΓSpecIso (.of (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m))).inv ≫
          (MD.C0_r.scheme.hom ≫ Spec.map (CommRingCat.ofHom MD.B.i_O)).appTop =
          CommRingCat.ofHom MD.B.i_O ≫ (Scheme.ΓSpecIso (.of (JoinOBig MD))).inv ≫ MD.C0_r.scheme.hom.appTop := by
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc]
        congr 1; exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom MD.B.i_O)).symm
      have h5 : MD.C0_r.scheme.left.presheaf.map (homOfLE (le_top : _ ≤ ⊤)).op ≫
          MD.C0_r.scheme.left.presheaf.map (homOfLE (le_of_eq MD.toGlobC0_pre_V0.symm)).op =
          MD.C0_r.scheme.left.presheaf.map (homOfLE (le_top : (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0) ≤ ⊤)).op := by
        rw [← Functor.map_comp]; rfl
      have h4 := congrArg (fun g ↦ (MD.C0_r.scheme.left.presheaf.map
          (homOfLE (le_top : (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0) ≤ ⊤)).op) (g o))
        (congrArg CommRingCat.Hom.hom h3)
      have h6 := ConcreteCategory.congr_hom h5 (((Scheme.ΓSpecIso (.of (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m))).inv ≫
        (MD.C0_r.scheme.hom ≫ Spec.map (CommRingCat.ofHom MD.B.i_O)).appTop) o)
      exact h4.symm.trans h6.symm
    have hbase_mem (s : OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) (hs : s ∈ S.𝔭) :
        baseR (MD.B.i_O s) ∈ c.map φ := by
      rw [hbase_comm s]; refine Ideal.mem_map_of_mem φ ?_
      change globC0ConstEval G ζ_T hζ_T (baseG s) ∈ S.𝔭
      have hconst : globC0ConstEval G ζ_T hζ_T (baseG s) = s := by
        change FormalQSeries.constCoeffHom ((rmAugNullChartToFormalRingQ0 G.hιO ζ_T hζ_T G.C0_aug (baseG s)).1) = s
        rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]; exact ite_eq_left rfl
      rwa [hconst]
    have hmap_le : ∀ z ∈ S.𝔭.map MD.B.i_O, baseR z ∈ c.map φ := fun z hz ↦
      Submodule.span_induction (fun _ ⟨s, hs, hse⟩ ↦ hse ▸ hbase_mem s hs) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
        (fun a _ _ hb ↦ by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hb) hz
    have hbase_span (o : JoinOBig MD) :
        Ideal.Quotient.mk (c.map φ) (baseR o) ∈
          Submodule.span Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
            ((t.image fun g ↦ Ideal.Quotient.mk (c.map φ) (baseR g)) : Set _) := by
      have ho : Ideal.Quotient.mk (S.𝔭.map MD.B.i_O) o ∈ Submodule.span _ (t_q : Set _) := ht_q ▸ Submodule.mem_top
      have hgen : ∀ q ∈ Submodule.span (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m) (t_q : Set _),
          ∀ x : JoinOBig MD, Ideal.Quotient.mk (S.𝔭.map MD.B.i_O) x = q →
            Ideal.Quotient.mk (c.map φ) (baseR x) ∈
              Submodule.span Γ(G.C0_aug.scheme.left, (rmAugC0Bundle G.C0_aug).opens (Sum.inl 0))
                ((t.image fun g ↦ Ideal.Quotient.mk (c.map φ) (baseR g)) : Set _) := fun q hq ↦ by
        refine Submodule.span_induction (fun y hy x hx ↦ ?_) (fun x hx ↦ ?_)
          (fun q₁ q₂ _ _ h1 h2 x hx ↦ ?_) (fun r' q₁ _ h1 x hx ↦ ?_) hq
        · have hd : x - Quotient.out y ∈ S.𝔭.map MD.B.i_O := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx]
            have hout : Ideal.Quotient.mk (S.𝔭.map MD.B.i_O) (Quotient.out y) = y := Quotient.out_eq y
            rw [hout, sub_self]
          rw [show Ideal.Quotient.mk (c.map φ) (baseR x) = Ideal.Quotient.mk (c.map φ) (baseR (Quotient.out y)) from
            Ideal.Quotient.eq.mpr (by rw [← map_sub]; exact hmap_le _ hd)]
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hy)))
        · rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hmap_le _ (Ideal.Quotient.eq_zero_iff_mem.mp hx))]
          exact Submodule.zero_mem _
        · obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁; obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
          have hd : baseR x - baseR (x₁ + x₂) ∈ c.map φ := by
            rw [← map_sub]; exact hmap_le _ (Ideal.Quotient.eq.mp (hx.trans (map_add _ x₁ x₂).symm))
          rw [Ideal.Quotient.eq.mpr hd, map_add, map_add]; exact Submodule.add_mem _ (h1 x₁ rfl) (h2 x₂ rfl)
        · obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
          have hd : baseR x - baseR (MD.B.i_O r' * x₁) ∈ c.map φ := by
            rw [← map_sub]; exact hmap_le _ (Ideal.Quotient.eq.mp hx)
          rw [Ideal.Quotient.eq.mpr hd, map_mul, hbase_comm r', map_mul]
          exact Submodule.smul_mem _ (baseG r') (h1 x₁ rfl)
      exact hgen _ ho o rfl
    refine Module.finite_def.mpr ⟨t.image fun g ↦ Ideal.Quotient.mk (c.map φ) (baseR g), eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    let _ : Algebra (JoinOBig MD) Γ(MD.C0_r.scheme.left, (rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) := baseR.toAlgebra
    obtain ⟨f_sum, hf_sum⟩ := (Finsupp.mem_span_range_iff_exists_finsupp.mp (MD.toGlobC0_span x))
    rw [← hf_sum, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    change Ideal.Quotient.mk (c.map φ) (baseR (f_sum a) * φ a) ∈ _
    rw [show Ideal.Quotient.mk (c.map φ) (baseR (f_sum a) * φ a) = a • Ideal.Quotient.mk (c.map φ) (baseR (f_sum a)) by
      change Ideal.Quotient.mk (c.map φ) (baseR (f_sum a) * φ a) = Ideal.Quotient.mk (c.map φ) (φ a * baseR (f_sum a))
      rw [mul_comm (baseR (f_sum a)) (φ a)]]
    exact Submodule.smul_mem _ a (hbase_span (f_sum a))
  exact isIntegral_adicCompletion_of_finite_quotient f_loc hle
    (moduleFinite_quotient_localization_of_quotient_finite φ c p_r (rC0CuspIdeal_comap_toGlob MD) hfinQ)

end ArrowA
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
