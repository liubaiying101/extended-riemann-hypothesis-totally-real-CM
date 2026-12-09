module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpKer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpMaps
import Mathlib.Tactic.HaveI

/-!
# General-Cusp Function-Field `q`-Expansion on `Z0JoinGlob` (`GeneralCuspZ0QExp`)

Constructs `z0Join_qExpO : (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.functionField →+*
FractionRing (FormalQSeries F (z0AmbLat ch) U.G.OGlob)` unconditionally for ALL primes `p`
(including `p = 2`), compatible with:
- `joinToBase` (`td_q.qExpO ∘ kZToTwistedField`),
- `joinToC0` (`rmAugNullChartToFormalRingQ0`), and
- `U.G.OGlob`-constants (`toStalkO`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def z0Join_φ₀ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    let M := U.G
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    Γ((Z0JoinGlob M 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left, stp.W₀) →+*
      FractionRing (FormalQSeries F (z0AmbLat ch) M.OGlob) :=
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
  letI := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  letI := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  letI := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q ch.g_q).scheme.hom stp.W₀
  have : IsDomain M.OGlob := M.isDomain_OGlob
  have : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  have hwd : ∀ u₁ u₂, z0PiTens stp u₁ = z0PiTens stp u₂ → z0PhiTens stp u₁ = z0PhiTens stp u₂ :=
    fun u₁ u₂ h ↦ sub_eq_zero.mp (by
      rw [← map_sub]; exact (ker_z0PiTens_iff stp (u₁ - u₂)).mpr (by rw [map_sub, h, sub_self]))
  { toFun := fun s ↦ z0PhiTens stp (surjective_z0PiTens stp s).choose
    map_one' := by
      have h1 : z0PiTens stp (surjective_z0PiTens stp 1).choose = z0PiTens stp 1 :=
        (surjective_z0PiTens stp 1).choose_spec.trans (map_one _).symm
      rw [hwd _ _ h1, map_one]
    map_mul' := fun a b ↦ by
      have hm : z0PiTens stp (surjective_z0PiTens stp (a * b)).choose =
          z0PiTens stp ((surjective_z0PiTens stp a).choose * (surjective_z0PiTens stp b).choose) := by
        rw [(surjective_z0PiTens stp (a * b)).choose_spec, map_mul,
          (surjective_z0PiTens stp a).choose_spec, (surjective_z0PiTens stp b).choose_spec]
      rw [hwd _ _ hm, map_mul]
    map_zero' := by
      have h0 : z0PiTens stp (surjective_z0PiTens stp 0).choose = z0PiTens stp 0 :=
        (surjective_z0PiTens stp 0).choose_spec.trans (map_zero _).symm
      rw [hwd _ _ h0, map_zero]
    map_add' := fun a b ↦ by
      have ha : z0PiTens stp (surjective_z0PiTens stp (a + b)).choose =
          z0PiTens stp ((surjective_z0PiTens stp a).choose + (surjective_z0PiTens stp b).choose) := by
        rw [(surjective_z0PiTens stp (a + b)).choose_spec, map_add,
          (surjective_z0PiTens stp a).choose_spec, (surjective_z0PiTens stp b).choose_spec]
      rw [hwd _ _ ha, map_add] }

lemma z0Join_φ₀_injective {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    Function.Injective (z0Join_φ₀ stp) :=
  (injective_iff_map_eq_zero _).mpr fun s hs ↦ by
    have h0 := (ker_z0PiTens_iff stp _).mp hs
    rwa [(surjective_z0PiTens stp s).choose_spec] at h0

lemma z0Join_φ₀_z0PiTens {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) (u) :
    z0Join_φ₀ stp (z0PiTens stp u) = z0PhiTens stp u := by
  show z0PhiTens stp (surjective_z0PiTens stp (z0PiTens stp u)).choose = _
  refine sub_eq_zero.mp ?_
  rw [← map_sub]
  exact (ker_z0PiTens_iff stp _).mpr
    (by rw [map_sub, (surjective_z0PiTens stp (z0PiTens stp u)).choose_spec, sub_self])

lemma z0_hM₁ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (ch.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch := left_le_fracIdealSup _ _

lemma z0_hM₂ {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) :
      FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch := right_le_fracIdealSup _ _

/-- Canonical function-field `q`-expansion on `Z0JoinGlob` over `U.G.OGlob` (unconditional). -/
def z0Join_qExpO (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.functionField →+*
      FractionRing (FormalQSeries F (z0AmbLat ch) U.G.OGlob) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let stp := mkZ0QExpSetup U 𝔫 q ch
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  letI : Nonempty stp.W₀ := ⟨⟨genericPoint Z0, stp.hgenW₀⟩⟩
  letI : Algebra Γ(Z0, stp.W₀) Z0.functionField := (Z0.germToFunctionField stp.W₀).hom.toAlgebra
  haveI : IsFractionRing Γ(Z0, stp.W₀) Z0.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z0 stp.W₀ stp.hW₀_aff
  IsFractionRing.lift (A := Γ(Z0, stp.W₀)) (z0Join_φ₀_injective stp)

/-- `z0Join_qExpO` on germs of sections over the setup chart `W₀`. -/
lemma z0Join_qExpO_germ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q)
    (s : Γ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left, (mkZ0QExpSetup U 𝔫 q ch).W₀)) :
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : Nonempty (mkZ0QExpSetup U 𝔫 q ch).W₀ :=
      ⟨⟨genericPoint _, (mkZ0QExpSetup U 𝔫 q ch).hgenW₀⟩⟩
    z0Join_qExpO U 𝔫 q ch (((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.germToFunctionField
        (mkZ0QExpSetup U 𝔫 q ch).W₀).hom s) = z0Join_φ₀ (mkZ0QExpSetup U 𝔫 q ch) s := by
  let stp := mkZ0QExpSetup U 𝔫 q ch
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  have : Nonempty stp.W₀ := ⟨⟨genericPoint Z0, stp.hgenW₀⟩⟩
  let _ : Algebra Γ(Z0, stp.W₀) Z0.functionField := (Z0.germToFunctionField stp.W₀).hom.toAlgebra
  have : IsFractionRing Γ(Z0, stp.W₀) Z0.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z0 stp.W₀ stp.hW₀_aff
  exact IsFractionRing.lift_algebraMap (A := Γ(Z0, stp.W₀)) (z0Join_φ₀_injective stp) s

theorem z0Join_qExpO_joinToBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme U.G 𝔫 ch.c₀) :=
      isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsDominant (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
      isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
    letI : IsDomain (FormalQSeries F ch.cp_q.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    ∀ z : (orbitBaseScheme U.G 𝔫 ch.c₀).functionField,
      z0Join_qExpO U 𝔫 q ch
          ((dominantFunctionFieldMap (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left).hom z) =
        formalQSeriesFracOfLe (z0_hM₁ ch) U.G.OGlob
          (ch.td_q.qExpO (kZToTwistedField U.G 𝔫 ch.c₀ z)) := by
  let M := U.G; let c₀ := ch.c₀; let stp := mkZ0QExpSetup U 𝔫 q ch
  let Z0 := (Z0JoinGlob M 𝔫 c₀ ch.c_q ch.g_q).scheme.left
  have : IsDomain M.OGlob := M.isDomain_OGlob
  have : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob M 𝔫 c₀ ch.c_q ch.hg_q_gl2
  have : IsDominant (joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left := isDominant_joinToBase M 𝔫 c₀ ch.c_q ch.g_q
  have : IsDomain (FormalQSeries F ch.cp_q.M_big M.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  have : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
  have : Nonempty stp.W₀ := ⟨⟨genericPoint Z0, stp.hgenW₀⟩⟩
  let _ : Algebra Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) (orbitBaseScheme M 𝔫 c₀).functionField :=
    ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom.toAlgebra
  have : IsFractionRing Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁) (orbitBaseScheme M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen (orbitBaseScheme M 𝔫 c₀) stp.V₁ stp.hV₁_aff
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext
    (A := Γ(orbitBaseScheme M 𝔫 c₀, stp.V₁))
    (f1 := (z0Join_qExpO U 𝔫 q ch).comp
      (dominantFunctionFieldMap (joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left).hom)
    (f2 := (formalQSeriesFracOfLe (z0_hM₁ ch) M.OGlob).comp
      (ch.td_q.qExpO.comp (kZToTwistedField M 𝔫 c₀))) fun a ↦ ?_)
  have hgerm : (dominantFunctionFieldMap (joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left).hom
        (((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom a) =
      (Z0.germToFunctionField stp.W₀).hom
        ((joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left.appLE stp.V₁ stp.W₀ stp.hW₀_le₁ a) := by
    have h := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left stp.V₁) a
    simp only [CommRingCat.comp_apply] at h
    rw [h]
    exact (germToFunctionField_presheaf_map stp.hW₀_le₁ _).symm
  change z0Join_qExpO U 𝔫 q ch ((dominantFunctionFieldMap _).hom
    (((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom a)) = _
  rw [hgerm, z0Join_qExpO_germ]
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug ch.c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ ch.c_q ch.g_q).scheme.hom stp.W₀
  have htmul : (joinToBase M 𝔫 c₀ ch.c_q ch.g_q).left.appLE stp.V₁ stp.W₀ stp.hW₀_le₁ a =
      z0PiTens stp (a ⊗ₜ[M.OGlob] 1) := by
    dsimp only [z0PiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  rw [htmul, z0Join_φ₀_z0PiTens stp]
  dsimp only [z0PhiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl

end Z0QExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
