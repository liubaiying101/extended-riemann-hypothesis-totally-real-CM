module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameFunctionFieldIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.TameGlobQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Function-Field Finiteness & Birational Equivalence (`MuTorsionFinite`)

Proves:
1. `finiteDimensional_U_1_over_Uab`: `FiniteDimensional ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField`.
2. `bijective_ψ_Y_to_Uab`: `Function.Bijective (ψ_Y_to_Uab M c)` (via `integralClosure.isFractionRing_of_finite_extension`).
3. `finiteDimensional_U_1_over_Y`: `FiniteDimensional (M.Y c).functionField (U_1 M 𝔫 c).functionField`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsionFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma mem_finsetInf_opens_u1 {Z : Scheme.{0}} {α : Type*} (s : Finset α)
    (U : α → Z.Opens) (x : Z) : x ∈ s.inf U ↔ ∀ a ∈ s, x ∈ U a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s _ ih => simp [ih]

theorem finiteDimensional_U_1_over_Uab (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    letI : Algebra ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField :=
      (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.toAlgebra
    FiniteDimensional ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField := by
  classical
  have : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  have : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_u1_U_ab M c
  have : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  have : LocallyOfFiniteType (sU_1 M 𝔫 c) := locallyOfFiniteType_sU_1 M 𝔫 c
  obtain ⟨τ₀, -, hdense⟩ := exists_generic_muTorsClosure M 𝔫 c
  let pt_U : Spec (.of ℂ) ⟶ U_1 M 𝔫 c := ((muTorsClosure M 𝔫 c).point τ₀).left
  let str := (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).structureMap
  have : IsFinite str := (rmMTorsion (M.X c) (torsNorm_ne_zero 𝔫)).finite
  obtain ⟨W₀, hW₀_aff, hW₀_pt⟩ := exists_isAffineOpen_landsIn ((M.X c).ηU τ₀)
  let U_fac : ∀ k : MuTorsTargetIdx P 𝔫 c, (muTorsTarget M 𝔫 c k).left.Opens
    | .inl () => W₀
    | .inr _ => str ⁻¹ᵁ W₀
  have hU_fac_aff : ∀ k, IsAffineOpen (U_fac k)
    | .inl () => hW₀_aff
    | .inr _ => hW₀_aff.preimage str
  let : Fintype (MuTorsTargetIdx P 𝔫 c) := Fintype.ofFinite _
  let V_pi : (∏ᶜ muTorsTarget M 𝔫 c).left.Opens :=
    Finset.univ.inf fun k ↦ (Pi.π (muTorsTarget M 𝔫 c) k).left ⁻¹ᵁ U_fac k
  obtain ⟨hV_pi_aff, hV_pi_adj⟩ :=
    isAffineOpen_pi_inf_opens (muTorsTarget M 𝔫 c) U_fac hU_fac_aff
  let incl := (muTorsClosure M 𝔫 c).incl.left
  let W : (U_1 M 𝔫 c).Opens := incl ⁻¹ᵁ V_pi
  have hW_aff : IsAffineOpen W := hV_pi_aff.preimage incl
  have hV_pi_pt : LandsIn (pt_U ≫ incl) V_pi := by
    intro x _
    change (pt_U ≫ incl) x ∈ V_pi
    dsimp only [V_pi]
    rw [mem_finsetInf_opens_u1]
    rintro (_ | t) _
    · change (pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inl ())).left) x ∈ W₀
      rw [← Over.comp_left]
      change (((muTorsClosure M 𝔫 c).point τ₀ ≫
        (muTorsClosure M 𝔫 c).proj (.inl ())).left) x ∈ W₀
      rw [ReducedClosure.point_comp_proj]
      exact hW₀_pt trivial
    · change (pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inr t)).left) x ∈ str ⁻¹ᵁ W₀
      rw [← Over.comp_left]
      change (((muTorsClosure M 𝔫 c).point τ₀ ≫
        (muTorsClosure M 𝔫 c).proj (.inr t)).left) x ∈ str ⁻¹ᵁ W₀
      rw [ReducedClosure.point_comp_proj]
      change ((rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ₀).left ≫ str) x ∈ W₀
      rw [rmTorsionComplexPt_comp_structureMap]
      exact hW₀_pt trivial
  have hW_pt : LandsIn pt_U W := landsIn_preimage.2 hV_pi_pt
  let π := u1ToUab M 𝔫 c
  let sZ := (M.X c).U_ab.ι ≫ (M.C c).scheme.hom
  refine finiteDimensional_functionField_of_algebraic_eval
    (sU_1 M 𝔫 c) sZ π (u1ToUab_base M 𝔫 c) pt_U hdense hW_aff hW_pt fun s ↦ ?_
  let ι_U := evalFunctionFieldHom pt_U hdense hW_aff hW_pt
  let K_Z : Subfield ℂ := (ι_U.comp (dominantFunctionFieldMap π).hom).fieldRange
  have hK_Z_open : ∀ (U' : (M.X c).U_ab.toScheme.Opens) (hU' : LandsIn ((M.X c).ηU τ₀) U')
      (a : Γ((M.X c).U_ab.toScheme, U')),
      evalAtComplexPoint ((M.X c).ηU τ₀) hU' a ∈ K_Z := by
    intro U' hU' a
    have : Nonempty U' := ⟨⟨((M.X c).ηU τ₀) (IsLocalRing.closedPoint ℂ), hU' trivial⟩⟩
    have hpre : LandsIn pt_U (π ⁻¹ᵁ U') := landsIn_preimage.2 <| by
      change LandsIn ((pt_U ≫ u1ToUab M 𝔫 c)) U'
      rw [← Over.comp_left]
      change LandsIn (((muTorsClosure M 𝔫 c).point τ₀ ≫
        (muTorsClosure M 𝔫 c).proj (.inl ())).left) U'
      rw [ReducedClosure.point_comp_proj]
      exact hU'
    have : Nonempty (π ⁻¹ᵁ U') := ⟨⟨pt_U (IsLocalRing.closedPoint ℂ), hpre trivial⟩⟩
    refine ⟨((M.X c).U_ab.toScheme).germToFunctionField U' a, ?_⟩
    change ι_U (dominantFunctionFieldMap π
      (((M.X c).U_ab.toScheme).germToFunctionField U' a)) = _
    rw [← ConcreteCategory.comp_apply, germToFunctionField_comp_dominantFunctionFieldMap,
      ConcreteCategory.comp_apply, evalFunctionFieldHom_germ_open pt_U hdense hW_aff hW_pt hpre]
    have hpt_inl : ((muTorsClosure M 𝔫 c).point τ₀).left ≫ u1ToUab M 𝔫 c = (M.X c).ηU τ₀ := by
      rw [← Over.comp_left]
      change ((muTorsClosure M 𝔫 c).point τ₀ ≫ (muTorsClosure M 𝔫 c).proj (.inl ())).left = _
      rw [ReducedClosure.point_comp_proj]; rfl
    change ofSection (π.app U' a) (.of ℂ) pt_U = ofSection a (.of ℂ) ((M.X c).ηU τ₀)
    rw [Scheme.Hom.app_eq_appLE, ofSection_appLE π le_rfl a hpre, show pt_U ≫ π = (M.X c).ηU τ₀ from hpt_inl]
  obtain ⟨s', hs'⟩ := (Scheme.Hom.app_surjective incl V_pi hV_pi_aff) s
  let : Algebra M.OGlob Γ((∏ᶜ muTorsTarget M 𝔫 c).left, V_pi) :=
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
      (∏ᶜ muTorsTarget M 𝔫 c).hom.appLE ⊤ V_pi (fun _ _ ↦ trivial)).hom.toAlgebra
  have h_alg : ∀ x : Γ((∏ᶜ muTorsTarget M 𝔫 c).left, V_pi),
      IsAlgebraic K_Z (evalAtComplexPoint pt_U hW_pt (incl.app V_pi x)) := by
    intro x
    have hx_mem : x ∈ (⊤ : Subalgebra M.OGlob Γ((∏ᶜ muTorsTarget M 𝔫 c).left, V_pi)) := trivial
    rw [← hV_pi_adj] at hx_mem
    induction hx_mem using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨_, ⟨k, rfl⟩, a, rfl⟩ := hy
      have hsub : V_pi ≤ (Pi.π (muTorsTarget M 𝔫 c) k).left ⁻¹ᵁ U_fac k :=
        Finset.inf_le (f := fun j ↦ (Pi.π (muTorsTarget M 𝔫 c) j).left ⁻¹ᵁ U_fac j)
          (Finset.mem_univ k)
      have h_ev : evalAtComplexPoint pt_U hW_pt
          (incl.app V_pi (((Pi.π (muTorsTarget M 𝔫 c) k).left.appLE (U_fac k) V_pi hsub) a)) =
          evalAtComplexPoint (pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) k).left)
            (landsIn_preimage.1 ((landsIn_preimage.1 hW_pt).mono hsub)) a := by
        change ofSection (incl.app V_pi _) (.of ℂ) pt_U = ofSection a (.of ℂ) _
        rw [Scheme.Hom.app_eq_appLE, ofSection_appLE incl le_rfl _ hW_pt,
          ofSection_appLE (Pi.π (muTorsTarget M 𝔫 c) k).left hsub a (landsIn_preimage.1 hW_pt),
          Category.assoc]
      change IsAlgebraic K_Z (evalAtComplexPoint pt_U hW_pt _)
      rw [h_ev]
      rcases k with ⟨⟨⟩⟩ | t
      · have hpt_eq : pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inl ())).left = (M.X c).ηU τ₀ := by
          rw [← Over.comp_left]
          change ((muTorsClosure M 𝔫 c).point τ₀ ≫
            (muTorsClosure M 𝔫 c).proj (.inl ())).left = _
          rw [ReducedClosure.point_comp_proj]; rfl
        have hmem := hK_Z_open W₀ hW₀_pt a
        change IsAlgebraic K_Z (ofSection a (.of ℂ) _)
        rw [hpt_eq]
        exact isAlgebraic_algebraMap (⟨evalAtComplexPoint ((M.X c).ηU τ₀) hW₀_pt a, hmem⟩ : K_Z)
      · have hpt_eq : pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inr t)).left =
            (rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) τ₀).left := by
          rw [← Over.comp_left]
          change ((muTorsClosure M 𝔫 c).point τ₀ ≫
            (muTorsClosure M 𝔫 c).proj (.inr t)).left = _
          rw [ReducedClosure.point_comp_proj]; rfl
        obtain ⟨q, hq_mon, hq_ev⟩ := str.isIntegral_app W₀ hW₀_aff a
        let φ₀ : Γ((M.X c).U_ab.toScheme, W₀) →+* K_Z :=
          RingHom.codRestrict (evalAtComplexPoint ((M.X c).ηU τ₀) hW₀_pt) K_Z fun b ↦
            hK_Z_open W₀ hW₀_pt b
        refine isAlgebraic_of_isIntegral_over_algebraic (K := K_Z)
          ((Subfield.subtype K_Z).comp φ₀) (fun b ↦ isAlgebraic_algebraMap (φ₀ b)) ?_
        refine ⟨q, hq_mon, ?_⟩
        have ht_lands : LandsIn (pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inr t)).left)
            (str ⁻¹ᵁ W₀) := by
          rw [hpt_eq, landsIn_preimage, rmTorsionComplexPt_comp_structureMap]
          exact hW₀_pt
        let ev_t := evalAtComplexPoint
          (pt_U ≫ incl ≫ (Pi.π (muTorsTarget M 𝔫 c) (.inr t)).left) ht_lands
        have hq0 : Polynomial.eval₂ (ev_t.comp (str.app W₀).hom) (ev_t a) q = 0 := by
          rw [← Polynomial.hom_eval₂ q (str.app W₀).hom ev_t a, hq_ev, map_zero]
        have h_ring : (Subfield.subtype K_Z).comp φ₀ = ev_t.comp (str.app W₀).hom :=
          RingHom.ext fun b ↦ by
            change (Subfield.subtype K_Z) (φ₀ b) = ev_t ((str.app W₀).hom b)
            change ofSection b (.of ℂ) ((M.X c).ηU τ₀) = ofSection (str.app W₀ b) (.of ℂ) _
            rw [Scheme.Hom.app_eq_appLE, ofSection_appLE str le_rfl b ht_lands,
              hpt_eq, rmTorsionComplexPt_comp_structureMap]
        rw [h_ring]
        exact hq0
    | algebraMap r =>
      have htop_uab : LandsIn ((M.X c).ηU τ₀) ⊤ := fun _ _ ↦ trivial
      have hOGlob : M.ιO r ∈ K_Z := by
        have hmem := hK_Z_open ⊤ htop_uab
          (((M.X c).U_ab.ι ≫ (M.C c).scheme.hom).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
        have heq : evalAtComplexPoint ((M.X c).ηU τ₀) htop_uab
            (((M.X c).U_ab.ι ≫ (M.C c).scheme.hom).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) =
            M.ιO r := by
          change ofSection _ (.of ℂ) ((M.X c).ηU τ₀) = M.ιO r
          rw [ofSection_appTop, show (M.X c).ηU τ₀ ≫ (M.X c).U_ab.ι ≫ (M.C c).scheme.hom =
              Spec.map (CommRingCat.ofHom M.ιO) from by
            rw [← Category.assoc, (M.X c).ηU_eq]; exact ((M.C c).point τ₀).w,
            ofSection_ΓSpecIso_inv]; rfl
        rwa [heq] at hmem
      have h_alg_eq : evalAtComplexPoint pt_U hW_pt (incl.app V_pi (algebraMap M.OGlob _ r)) =
          M.ιO r := by
        change ofSection (incl.app V_pi _) (.of ℂ) pt_U = M.ιO r
        rw [Scheme.Hom.app_eq_appLE, ofSection_appLE incl le_rfl _ hW_pt]
        have h_base : incl ≫ (∏ᶜ muTorsTarget M 𝔫 c).hom = sU_1 M 𝔫 c := (muTorsClosure M 𝔫 c).incl.w
        have hle_top : V_pi ≤ (∏ᶜ muTorsTarget M 𝔫 c).hom ⁻¹ᵁ ⊤ := fun _ _ ↦ Set.mem_univ _
        have h_top_pi : LandsIn (pt_U ≫ incl ≫ (∏ᶜ muTorsTarget M 𝔫 c).hom) ⊤ := fun _ _ ↦ trivial
        have h_ev2 := ofSection_appLE (∏ᶜ muTorsTarget M 𝔫 c).hom hle_top
          ((Scheme.ΓSpecIso (.of M.OGlob)).inv r) (landsIn_preimage.1 hW_pt)
        change ofSection ((∏ᶜ muTorsTarget M 𝔫 c).hom.appLE ⊤ V_pi hle_top
            ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) (.of ℂ) (pt_U ≫ incl) = M.ιO r
        rw [h_ev2, Category.assoc, h_base, show pt_U ≫ sU_1 M 𝔫 c = Spec.map (CommRingCat.ofHom M.ιO)
            from ((muTorsClosure M 𝔫 c).point τ₀).w, ofSection_ΓSpecIso_inv]; rfl
      change IsAlgebraic K_Z (evalAtComplexPoint pt_U hW_pt _)
      rw [h_alg_eq]
      exact isAlgebraic_algebraMap (⟨M.ιO r, hOGlob⟩ : K_Z)
    | add x y _ _ hx hy =>
      change IsAlgebraic K_Z (evalAtComplexPoint pt_U hW_pt (incl.app V_pi (x + y)))
      rw [map_add, map_add]
      exact (algebraicSubfield K_Z).add_mem hx hy
    | mul x y _ _ hx hy =>
      change IsAlgebraic K_Z (evalAtComplexPoint pt_U hW_pt (incl.app V_pi (x * y)))
      rw [map_mul, map_mul]
      exact (algebraicSubfield K_Z).mul_mem hx hy
  have h_mem : (incl.app V_pi) s' = s := hs'
  rw [← h_mem]
  exact h_alg s'

theorem finiteDimensional_U_1_over_Y (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
    letI : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
    letI : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_u1_U_ab M c
    letI : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
    letI : Algebra (M.Y c).functionField (U_1 M 𝔫 c).functionField :=
      ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.comp (ψ_Y_to_Uab M c)).toAlgebra
    FiniteDimensional (M.Y c).functionField (U_1 M 𝔫 c).functionField := by
  have : AlgebraicGeometry.IsIntegral (M.Y c) := isIntegral_Y_glob M c
  have : AlgebraicGeometry.IsIntegral (U_1 M 𝔫 c) := isIntegral_U_1 M 𝔫 c
  have : AlgebraicGeometry.IsIntegral (M.X c).U_ab.toScheme := isIntegral_u1_U_ab M c
  have : IsDominant (u1ToUab M 𝔫 c) := isDominant_u1ToUab M 𝔫 c
  let : Algebra (M.Y c).functionField (U_1 M 𝔫 c).functionField :=
    ((dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.comp (ψ_Y_to_Uab M c)).toAlgebra
  let : Algebra ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField :=
    (dominantFunctionFieldMap (u1ToUab M 𝔫 c)).hom.toAlgebra
  let e := RingEquiv.ofBijective (ψ_Y_to_Uab M c) (bijective_ψ_Y_to_Uab M c)
  let : Algebra (M.Y c).functionField ((M.X c).U_ab.toScheme).functionField :=
    (ψ_Y_to_Uab M c).toAlgebra
  have : IsScalarTower (M.Y c).functionField ((M.X c).U_ab.toScheme).functionField
      (U_1 M 𝔫 c).functionField := .of_algebraMap_eq' rfl
  have : Module.Finite (M.Y c).functionField ((M.X c).U_ab.toScheme).functionField := by
    rw [Module.finite_def]
    refine ⟨{1}, eq_top_iff.mpr fun x _ ↦ ?_⟩
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    refine ⟨e.symm x, ?_⟩
    change (ψ_Y_to_Uab M c) (e.symm x) * 1 = x
    exact (mul_one _).trans (e.apply_symm_apply x)
  have : FiniteDimensional ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField :=
    finiteDimensional_U_1_over_Uab M 𝔫 c
  exact Module.Finite.trans ((M.X c).U_ab.toScheme).functionField (U_1 M 𝔫 c).functionField

end MuTorsionFinite

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
