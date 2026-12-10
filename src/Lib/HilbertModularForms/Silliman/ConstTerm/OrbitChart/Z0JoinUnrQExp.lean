module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrFFExt
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.UnrQExpGeneric
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinNormIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0QExpC0
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Unramified `q`-Expansion & Unit Invariance on `Z0JNormUnr` (`Z0JoinUnrQExp`)

1. `z0UnitSubgroup` and `z0UnitSubgroup_le_totPos`: common totally-positive congruence unit subgroup
   stabilizing both the base-side (`ch.cp_q.C_unit`) and `C0`-side (`rmAugCuspUnitSubgroup`)
   `q`-expansions of `Z0JoinGlob`.
2. `z0Join_qExpO_unit`: `z0UnitSubgroup ch`-invariance of `z0Join_qExpO U 𝔫 q ch`.
3. `z0UnrQExpO`: integral `O_unr`-valued function-field `q`-expansion on `Z0JNormUnr U 𝔫 ch`, with
   `z0UnrQExpO_toZ0`, `z0UnrQExpO_const`, and `z0UnrQExpO_unit`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0JoinUnrQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma smulUnit_constHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (v : (𝓞 F)ˣ) (hv : v ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (r : R) :
    FormalQSeries.smulUnit v hv (FormalQSeries.constHom (M := M) r) =
      FormalQSeries.constHom (M := M) r := by
  apply FormalQSeries.ext; funext ν
  have hzero : PosSupport.smulUnit v⁻¹ (inv_mem hv) ν = PosSupport.zero M ↔ ν = PosSupport.zero M := by
    constructor <;> intro h <;> apply Subtype.ext
    · have h1 := congrArg Subtype.val h
      change (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 = 0 at h1
      have hv0 : (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr v⁻¹.ne_zero
      exact (mul_eq_zero.mp h1).resolve_left hv0
    · have h1 := congrArg Subtype.val h; change _ * ν.1 = 0; rw [h1]; exact mul_zero _
  change (if PosSupport.smulUnit v⁻¹ (inv_mem hv) ν = PosSupport.zero M then r else 0) =
    if ν = PosSupport.zero M then r else 0
  by_cases hν : ν = PosSupport.zero M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hzero.mpr hν) h, ite_eq_left_iff.mpr fun h ↦ absurd hν h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hzero.mp h) hν, ite_eq_right_iff.mpr fun h ↦ absurd h hν]

/-- Common unit-invariance subgroup for `z0Join_qExpO` and `z0UnrQExpO`. -/
abbrev z0UnitSubgroup {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) : Subgroup (𝓞 F)ˣ :=
  rmAugCuspUnitSubgroup (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q) ⊓
    sqCongUnitSubgroup (F := F) ch.cp_q.C_unit

lemma z0UnitSubgroup_le_totPos {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    z0UnitSubgroup ch ≤ NumberField.totallyPositiveIntegerUnits (K := F) :=
  inf_le_left.trans (rmAugCuspUnitSubgroup_le_totPos (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q))

/-- **(Q1)**: `z0Join_qExpO U 𝔫 q ch` is invariant under `z0UnitSubgroup ch`. -/
theorem z0Join_qExpO_unit (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q)
    (v : (𝓞 F)ˣ) (hv : v ∈ z0UnitSubgroup ch) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    ∀ z : (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.functionField,
      smulUnitFrac (z0AmbLat ch) v (z0UnitSubgroup_le_totPos ch hv) (z0Join_qExpO U 𝔫 q ch z) =
        z0Join_qExpO U 𝔫 q ch z := by
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q
  let stp := mkZ0QExpSetup U 𝔫 q ch
  let Z0 := (Z0JoinGlob M 𝔫 c₀ c_q ch.g_q).scheme.left
  let _ : IsDomain M.OGlob := M.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob M 𝔫 c₀ c_q ch.hg_q_gl2
  let _ : IsDomain (FormalQSeries F ch.cp_q.M_big M.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  let _ : Nonempty stp.W₀ := ⟨⟨genericPoint Z0, stp.hgenW₀⟩⟩
  let _ : Algebra Γ(Z0, stp.W₀) Z0.functionField := (Z0.germToFunctionField stp.W₀).hom.toAlgebra
  have _ : IsFractionRing Γ(Z0, stp.W₀) Z0.functionField :=
    functionField_isFractionRing_of_isAffineOpen Z0 stp.W₀ stp.hW₀_aff
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q ch.g_q).scheme.hom stp.W₀
  have _ : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) :=
    isIntegral_orbitBaseScheme M 𝔫 c₀
  have _ : Nonempty stp.V₁ := ⟨⟨genericPoint (orbitBaseScheme M 𝔫 c₀), stp.hgenV₁⟩⟩
  have hv_pos := z0UnitSubgroup_le_totPos ch hv
  have hphi : ∀ t, smulUnitFrac (z0AmbLat ch) v hv_pos (z0PhiTens stp t) = z0PhiTens stp t := by
    intro t; induction t using TensorProduct.inductionOn with
    | tmul a b =>
      have hmul : a ⊗ₜ[M.OGlob] b = (a ⊗ₜ[M.OGlob] 1) * (1 ⊗ₜ[M.OGlob] b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one a, one_mul b]
      rw [hmul, map_mul, map_mul]
      have ha : smulUnitFrac (z0AmbLat ch) v hv_pos (z0PhiTens stp (a ⊗ₜ[M.OGlob] 1)) =
          z0PhiTens stp (a ⊗ₜ[M.OGlob] 1) := by
        obtain ⟨u, hu, hu2⟩ := (sqCongUnitSubgroup_eq_map (F := F) ch.cp_q.C_unit ▸ hv.2 :
          v ∈ (congUnitSubgroup (F := F) ch.cp_q.C_unit).map (powMonoidHom 2))
        have hsm : ∀ (w₁ w₂ : (𝓞 F)ˣ) (h1 : w₁ ∈ NumberField.totallyPositiveIntegerUnits (K := F))
            (h2 : w₂ ∈ NumberField.totallyPositiveIntegerUnits (K := F)), w₁ = w₂ →
            smulUnitFrac (R := M.OGlob) ch.cp_q.M_big w₁ h1 =
              smulUnitFrac (R := M.OGlob) ch.cp_q.M_big w₂ h2 := by rintro w _ h1 h2 rfl; rfl
        have hL : z0PhiTens stp (a ⊗ₜ[M.OGlob] 1) =
            formalQSeriesFracOfLe (z0_hM₁ ch) M.OGlob (ch.td_q.qExpO (kZToTwistedField M 𝔫 c₀
              (((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁).hom a))) := by
          dsimp only [z0PhiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
        rw [hL, formalQSeriesFracOfLe_comm_smulUnitFrac (z0_hM₁ ch) M.OGlob v hv_pos,
          hsm v (u ^ 2) hv_pos (unitSq_mem_totallyPositive u) hu2.symm,
          ch.td_q.hqExpO_unit u (Ideal.mem_span_singleton.mpr (Ideal.mem_span_singleton.mp hu))]
      have hb : smulUnitFrac (z0AmbLat ch) v hv_pos (z0PhiTens stp (1 ⊗ₜ[M.OGlob] b)) =
          z0PhiTens stp (1 ⊗ₜ[M.OGlob] b) := by
        dsimp only [z0PhiTens]; rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        let f₀ := rmAugNullChartToFormalRingQ0 M.hιO stp.ζ_T stp.hζ_T (M.C0_aug c_q)
          (((M.C0_aug c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom b)
        change smulUnitFrac (z0AmbLat ch) v hv_pos
            (algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _
              (formalQSeriesOfLe (z0_hM₂ ch) M.OGlob f₀.1)) =
          algebraMap (FormalQSeries F (z0AmbLat ch) M.OGlob) _
            (formalQSeriesOfLe (z0_hM₂ ch) M.OGlob f₀.1)
        rw [smulUnitFrac_algebraMap, formalQSeriesOfLe_smulUnit]
        congr 2; exact f₀.2 ⟨v, hv.1⟩
      rw [ha, hb]
    | add x y hx hy =>
      have hadd : (z0PhiTens stp) (x + y) = (z0PhiTens stp) x + (z0PhiTens stp) y :=
        (z0PhiTens stp).map_add' x y
      rw [hadd, RingHom.map_add (smulUnitFrac (z0AmbLat ch) v hv_pos), hx, hy]
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Γ(Z0, stp.W₀))
    (f1 := (smulUnitFrac (z0AmbLat ch) v hv_pos).comp (z0Join_qExpO U 𝔫 q ch))
    (f2 := z0Join_qExpO U 𝔫 q ch) fun s ↦ ?_)
  change smulUnitFrac (z0AmbLat ch) v hv_pos (z0Join_qExpO U 𝔫 q ch ((Z0.germToFunctionField stp.W₀).hom s)) =
    z0Join_qExpO U 𝔫 q ch ((Z0.germToFunctionField stp.W₀).hom s)
  rw [z0Join_qExpO_germ]
  obtain ⟨t, rfl⟩ := surjective_z0PiTens stp s
  rw [z0Join_φ₀_z0PiTens]; exact hphi t

lemma z0Join_toStalkO_injective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    let R := Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
    letI : AlgebraicGeometry.IsIntegral R.scheme.left := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    Function.Injective (toStalkO R.scheme.hom (genericPoint R.scheme.left)) := fun a b hab ↦ by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  have h := congrArg (z0Join_qExpO U 𝔫 q ch) hab
  rw [z0Join_qExpO_const, z0Join_qExpO_const] at h
  have h0 := congrArg (fun f : FormalQSeries F (z0AmbLat ch) U.G.OGlob ↦ f.coeff (PosSupport.zero _))
    (IsFractionRing.injective _ _ h)
  change (if PosSupport.zero (z0AmbLat ch) = PosSupport.zero _ then a else 0) =
    (if PosSupport.zero (z0AmbLat ch) = PosSupport.zero _ then b else 0) at h0
  simpa using h0

def z0Norm_φK (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    letI : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    U.G.KGlob →+* (selfNorm Z0).functionField :=
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  (dominantFunctionFieldMap (selfNormTo Z0)).hom.comp
    (IsFractionRing.lift (z0Join_toStalkO_injective U 𝔫 q ch))

lemma z0Norm_hφK (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) (a : U.G.OGlob) :
    let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    letI : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    toStalkO (selfNormTo Z0 ≫ (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
        (genericPoint (selfNorm Z0)) a =
      z0Norm_φK U 𝔫 q ch (algebraMap U.G.OGlob U.G.KGlob a) := by
  dsimp only
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have h1 : (dominantFunctionFieldMap (selfNormTo Z0)).hom
      (toStalkO (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom (genericPoint Z0) a) =
      toStalkO (selfNormTo Z0 ≫ (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
        (genericPoint (selfNorm Z0)) a := by
    have h := ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (selfNormTo Z0) ⊤)
      (toGlobalO (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom a)
    refine h.trans ?_
    change ((selfNorm Z0).presheaf.germ _ (genericPoint (selfNorm Z0)) _).hom
        ((selfNormTo Z0).app ⊤ (toGlobalO _ a)) =
      ((selfNorm Z0).presheaf.germ ⊤ (genericPoint (selfNorm Z0)) _).hom
        (((Scheme.ΓSpecIso (.of U.G.OGlob)).inv ≫ (selfNormTo Z0 ≫ _).appTop).hom a)
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [← h1]; dsimp only [z0Norm_φK]; rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap]

lemma z0Norm_hq (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
    let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    ∀ k : U.G.KGlob,
      ((mapFracFormalQSeriesRing (z0AmbLat ch) (IsFractionRing.injective U.G.OGlob U.G.KGlob)).comp
          ((z0Join_qExpO U 𝔫 q ch).comp (NormScheme.normFunctionFieldHom Z0 Z0.functionField).hom))
          (z0Norm_φK U 𝔫 q ch k) =
        algebraMap (FormalQSeries F (z0AmbLat ch) U.G.KGlob) _ (FormalQSeries.constHom k) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let qExpK := (mapFracFormalQSeriesRing (z0AmbLat ch) (IsFractionRing.injective U.G.OGlob U.G.KGlob)).comp
    ((z0Join_qExpO U 𝔫 q ch).comp (NormScheme.normFunctionFieldHom Z0 Z0.functionField).hom)
  refine fun k ↦ RingHom.congr_fun (IsFractionRing.ringHom_ext (A := U.G.OGlob)
    (f1 := qExpK.comp (z0Norm_φK U 𝔫 q ch))
    (f2 := (algebraMap (FormalQSeries F (z0AmbLat ch) U.G.KGlob) _).comp FormalQSeries.constHom)
    fun a ↦ ?_) k
  change (mapFracFormalQSeriesRing (z0AmbLat ch) (IsFractionRing.injective U.G.OGlob U.G.KGlob))
    (z0Join_qExpO U 𝔫 q ch
      ((NormScheme.normFunctionFieldHom Z0 Z0.functionField).hom
        ((dominantFunctionFieldMap (selfNormTo Z0)).hom
          (IsFractionRing.lift (z0Join_toStalkO_injective U 𝔫 q ch)
            (algebraMap U.G.OGlob U.G.KGlob a))))) =
    algebraMap (FormalQSeries F (z0AmbLat ch) U.G.KGlob) _
      (FormalQSeries.constHom (algebraMap U.G.OGlob U.G.KGlob a))
  rw [IsFractionRing.lift_algebraMap,
    (NormScheme.normFunctionFieldHom_commutes Z0 Z0.functionField _).trans
      (by rw [Algebra.algebraMap_self, RingHom.id_apply]), z0Join_qExpO_const,
    mapFracFormalQSeriesRing_algebraMap]
  congr 1; apply FormalQSeries.ext; funext ν
  change algebraMap U.G.OGlob U.G.KGlob (if ν = PosSupport.zero _ then a else 0) =
    if ν = PosSupport.zero _ then algebraMap U.G.OGlob U.G.KGlob a else 0
  split_ifs <;> simp

/-- **(Q2)**: Integral `O_unr`-valued function-field `q`-expansion on `Z0JNormUnr U 𝔫 ch`. -/
def z0UnrQExpO (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    (Z0JNormUnr U 𝔫 ch).functionField →+* FractionRing (FormalQSeries F (z0AmbLat ch) U.S.OUnr) :=
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  let stp := mkZ0QExpSetup U 𝔫 q ch
  have _ := isIntegralHom_selfNormTo Z0
  unrQExpO U (selfNormTo Z0 ≫ (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) (z0AmbLat ch)
    (selfNormTo Z0 ⁻¹ᵁ stp.W₀) (stp.hW₀_aff.preimage (selfNormTo Z0))
    (by
      change selfNormTo Z0 (genericPoint (selfNorm Z0)) ∈ stp.W₀
      rw [(selfNormTo Z0).genericPoint_eq_of_isDominant]; exact stp.hgenW₀)
    (z0Norm_φK U 𝔫 q ch) (z0Norm_hφK U 𝔫 q ch)
    ((z0Join_qExpO U 𝔫 q ch).comp (NormScheme.normFunctionFieldHom Z0 Z0.functionField).hom)
    ((mapFracFormalQSeriesRing (z0AmbLat ch) (IsFractionRing.injective U.G.OGlob U.G.KGlob)).comp
      ((z0Join_qExpO U 𝔫 q ch).comp (NormScheme.normFunctionFieldHom Z0 Z0.functionField).hom))
    rfl (z0Norm_hq U 𝔫 q ch)

/-- Compatibility of `z0UnrQExpO` with `z0Join_qExpO` along `selfNormTo` and `normUnrToNorm`. -/
theorem z0UnrQExpO_toZ0 (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : AlgebraicGeometry.IsIntegral (selfNorm (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left) :=
      isIntegral_selfNorm _
    letI : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDominant (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom) :=
      isDominant_pullbackFst_gUnr U _
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.functionField,
      z0UnrQExpO U 𝔫 q ch
          ((dominantFunctionFieldMap (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)).hom
            ((dominantFunctionFieldMap (selfNormTo (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left)).hom z)) =
        mapFracFormalQSeriesRing (z0AmbLat ch) U.S.toUnr_injective (z0Join_qExpO U 𝔫 q ch z) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  intro z
  rw [z0UnrQExpO, unrQExpO_toGlobal, RingHom.comp_apply,
    (NormScheme.normFunctionFieldHom_commutes Z0 Z0.functionField _).trans
      (by rw [Algebra.algebraMap_self, RingHom.id_apply])]

/-- `z0UnrQExpO` maps `U.S.OUnr`-constants to constant formal `q`-series. -/
theorem z0UnrQExpO_const (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q) (r : U.S.OUnr) :
    letI : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
      isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    z0UnrQExpO U 𝔫 q ch
        (toStalkO (normUnrBase U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
          (genericPoint (Z0JNormUnr U 𝔫 ch)) r) =
      algebraMap (FormalQSeries F (z0AmbLat ch) U.S.OUnr) _ (FormalQSeries.constHom r) := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  let _ : AlgebraicGeometry.IsIntegral Z0 := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.KGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  exact unrQExpO_const U (selfNormTo Z0 ≫ (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom)
    (z0AmbLat ch) _ _ _ _ _ _ _ _ _ r

/-- `z0UnrQExpO U 𝔫 q ch` is invariant under `z0UnitSubgroup ch`. -/
theorem z0UnrQExpO_unit (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (q : Quotient (cuspDiaSetoid p 𝔫)) (ch : GeneralCuspLiftChoice U 𝔫 q)
    (v : (𝓞 F)ˣ) (hv : v ∈ z0UnitSubgroup ch) :
    letI : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    ∀ z : (Z0JNormUnr U 𝔫 ch).functionField,
      smulUnitFrac (z0AmbLat ch) v (z0UnitSubgroup_le_totPos ch hv) (z0UnrQExpO U 𝔫 q ch z) =
        z0UnrQExpO U 𝔫 q ch z := by
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let _ : AlgebraicGeometry.IsIntegral (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left :=
    isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  let _ : AlgebraicGeometry.IsIntegral (Z0JNormUnr U 𝔫 ch) := isIntegral_Z0JNormUnr U 𝔫 ch
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  let stp := mkZ0QExpSetup U 𝔫 q ch
  refine RingHom.congr_fun <| normUnr_functionField_ext U
    (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom stp.hW₀_aff stp.hgenW₀
    ((smulUnitFrac (z0AmbLat ch) v (z0UnitSubgroup_le_totPos ch hv)).comp (z0UnrQExpO U 𝔫 q ch))
    (z0UnrQExpO U 𝔫 q ch) (fun t ↦ ?_) (fun r ↦ ?_)
  · rw [RingHom.comp_apply, z0UnrQExpO_toZ0]
    have _ : Nonempty stp.W₀ := ⟨⟨genericPoint _, stp.hgenW₀⟩⟩
    have hcomm := RingHom.congr_fun (mapFracFormalQSeriesRing_comm_smulUnitFrac (z0AmbLat ch)
      U.S.toUnr_injective v (z0UnitSubgroup_le_totPos ch hv))
      (z0Join_qExpO U 𝔫 q ch
        (((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left.germToFunctionField stp.W₀).hom t))
    rw [RingHom.comp_apply, RingHom.comp_apply] at hcomm
    rw [← hcomm, z0Join_qExpO_unit U 𝔫 q ch v hv]
  · rw [RingHom.comp_apply, z0UnrQExpO_const, smulUnitFrac_algebraMap, smulUnit_constHom]

end Z0JoinUnrQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
