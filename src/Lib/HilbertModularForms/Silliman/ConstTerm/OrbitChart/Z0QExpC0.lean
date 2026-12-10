module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExp
import Mathlib.Tactic.HaveI

/-!
# `C0_aug`-Side Compatibility of the General-Cusp `q`-Expansion (`Z0QExpC0`)

`z0Join_qExpO_joinToC0`: on the standard null chart `V₂ = (rmAugC0Bundle (U.G.C0_aug c_q)).opens
(Sum.inl 0)`, `z0Join_qExpO ∘ joinToC0` is the null-chart `q`-expansion
`rmAugNullChartToFormalRingQ0 U.G.hιO stp.ζ_T stp.hζ_T (U.G.C0_aug c_q)`, pushed into the ambient
lattice `z0AmbLat ch`.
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

section Z0QExpC0

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `z0Join_qExpO` restricted along `joinToC0` is the null-chart `q`-expansion on `V₂`. -/
theorem z0Join_qExpO_joinToC0 (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (U.G.C0_aug ch.c_q).scheme.left := (rmAugMinCompactData (U.G.X ch.c_q) (U.G.C_aug ch.c_q)).integral_lo
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsDominant (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left :=
      isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    letI : Nonempty (mkZ0QExpSetup U 𝔫 q ch).V₂ := (mkZ0QExpSetup U 𝔫 q ch).hV₂_ne
    ∀ b : Γ((U.G.C0_aug ch.c_q).scheme.left, (mkZ0QExpSetup U 𝔫 q ch).V₂),
      z0Join_qExpO U 𝔫 q ch ((dominantFunctionFieldMap (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left).hom
          (((U.G.C0_aug ch.c_q).scheme.left.germToFunctionField (mkZ0QExpSetup U 𝔫 q ch).V₂).hom b)) =
        algebraMap (FormalQSeries F (z0AmbLat ch) U.G.OGlob) _
          (formalQSeriesOfLe (z0_hM₂ ch) U.G.OGlob
            (rmAugNullChartToFormalRingQ0 U.G.hιO (mkZ0QExpSetup U 𝔫 q ch).ζ_T
              (mkZ0QExpSetup U 𝔫 q ch).hζ_T (U.G.C0_aug ch.c_q) b).1) := by
  let M := U.G; let c₀ := ch.c₀; let stp := mkZ0QExpSetup U 𝔫 q ch
  let Z0 := (Z0JoinGlob M 𝔫 c₀ ch.c_q ch.g_q).scheme.left
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (M.C0_aug ch.c_q).scheme.left := (rmAugMinCompactData (M.X ch.c_q) (M.C_aug ch.c_q)).integral_lo
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob M 𝔫 c₀ ch.c_q ch.hg_q_gl2
  have _ : IsDominant (joinToC0 M 𝔫 c₀ ch.c_q ch.g_q).left := isDominant_joinToC0 M 𝔫 c₀ ch.c_q ch.g_q
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  let _ : Nonempty stp.V₂ := stp.hV₂_ne
  let _ : Nonempty stp.W₀ := ⟨⟨genericPoint Z0, stp.hgenW₀⟩⟩
  intro b
  have hgerm : (dominantFunctionFieldMap (joinToC0 M 𝔫 c₀ ch.c_q ch.g_q).left).hom
        (((M.C0_aug ch.c_q).scheme.left.germToFunctionField stp.V₂).hom b) =
      (Z0.germToFunctionField stp.W₀).hom
        ((joinToC0 M 𝔫 c₀ ch.c_q ch.g_q).left.appLE stp.V₂ stp.W₀ stp.hW₀_le₂ b) := by
    have h := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (joinToC0 M 𝔫 c₀ ch.c_q ch.g_q).left stp.V₂) b
    simp only [CommRingCat.comp_apply] at h
    rw [h]
    exact (germToFunctionField_presheaf_map stp.hW₀_le₂ _).symm
  rw [hgerm, z0Join_qExpO_germ]
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug ch.c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ ch.c_q ch.g_q).scheme.hom stp.W₀
  have htmul : (joinToC0 M 𝔫 c₀ ch.c_q ch.g_q).left.appLE stp.V₂ stp.W₀ stp.hW₀_le₂ b =
      z0PiTens stp (1 ⊗ₜ[M.OGlob] b) := by
    dsimp only [z0PiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  rw [htmul, z0Join_φ₀_z0PiTens stp]
  dsimp only [z0PhiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change (algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _)
      (formalQSeriesOfLe (z0_hM₂ ch) M.OGlob (rmAugNullChartToFormalRingQ0 M.hιO stp.ζ_T stp.hζ_T
        (M.C0_aug ch.c_q) (((M.C0_aug ch.c_q).scheme.left.presheaf.map
          (homOfLE stp.hV₂_eq.ge).op).hom b)).1) = _
  congr 4
  change ((M.C0_aug ch.c_q).scheme.left.presheaf.map (𝟙 _)).hom b = b
  rw [CategoryTheory.Functor.map_id]; rfl

end Z0QExpC0

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
