module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugMinCompact
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionClosure
import Lib.HilbertModularForms.Silliman.ConstTerm.PiProductAffineHolomorphic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Finite-Dimensionality of the Function Field Extension `K(U'_{c₀}) / K(Z_{c₀})`

Proves `finiteDimensional_orbitTorsion_functionField`:
for `M : S7CommonGlobalModels P p m_aux hpm`, any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰` (even or
odd), and any narrow class `c₀ : NarrowClassGroup F`, the dominant morphism
`orbitTorsionToBase : U'_{c₀} ⟶ Z_{c₀}` induces a finite-dimensional function field extension
`FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField (orbitTorsionScheme M 𝔫 c₀).functionField`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section OrbitFunctionFieldFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every section on a suitable affine open around `(M.X c₀).ηU τ` is integral over the affine
coordinate ring of a neighborhood of `((M.C0_aug c₀).point τ).left`. -/
private lemma exists_affineOpen_Uab_integral_over_C0
    (M : S7CommonGlobalModels P p m_aux hpm) (c₀ : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    ∃ (V₀ : (M.C0_aug c₀).scheme.left.Opens) (_ : IsAffineOpen V₀)
      (hV₀_pt : LandsIn ((M.C0_aug c₀).point τ).left V₀)
      (U₀ : (M.X c₀).U_ab.toScheme.Opens) (_ : IsAffineOpen U₀)
      (hU₀_pt : LandsIn ((M.X c₀).ηU τ) U₀),
      ∀ s : Γ((M.X c₀).U_ab.toScheme, U₀),
        ∃ q : Polynomial Γ((M.C0_aug c₀).scheme.left, V₀),
          q.Monic ∧ Polynomial.eval₂ (evalAtComplexPoint ((M.C0_aug c₀).point τ).left hV₀_pt)
            (evalAtComplexPoint ((M.X c₀).ηU τ) hU₀_pt s) q = 0 := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let D := rmAugMinCompactData (M.X c₀) (M.C_aug c₀)
  let V_compl := rmAugCuspLocusCompl (M.C0_aug c₀)
  have h_eq : rmAugOpenAbelianLocus (M.X c₀) (M.C_aug c₀) =
      (rmAugProjNull (M.C_aug c₀)).left ⁻¹ᵁ V_compl := D.U_eq_preimage_compl (M.hA3 c₀)
  let f_aug : (rmAugOpenAbelianLocus (M.X c₀) (M.C_aug c₀)).toScheme ⟶ V_compl.toScheme :=
    (rmAugProjNull (M.C_aug c₀)).left.resLE V_compl (rmAugOpenAbelianLocus (M.X c₀) (M.C_aug c₀)) h_eq.le
  have hf_aug_fin : IsFinite f_aug := D.isFinite_resLE (M.hA3 c₀)
  let f_V : (M.X c₀).U_ab.toScheme ⟶ V_compl.toScheme :=
    (rmAugOpenAbelianIso (M.X c₀) (M.C_aug c₀)).inv ≫ f_aug
  have : IsFinite f_V := MorphismProperty.comp_mem @IsFinite _ _ inferInstance hf_aug_fin
  have hf_V_ι : f_V ≫ V_compl.ι = rmAugNullMapToC0 (M.X c₀) (M.C0_aug c₀) := by
    dsimp only [f_V, f_aug]
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
    have hfac : (rmAugOpenAbelianIso (M.X c₀) (M.C_aug c₀)).inv ≫
        (rmAugOpenAbelianLocus (M.X c₀) (M.C_aug c₀)).ι =
        rmAugGraphSection (M.X c₀) (M.C_aug c₀) := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc, hfac, rmAugGraphSection_comp_projNull]
  obtain ⟨W_c, hW_c_aff, hW_c_pt⟩ := exists_isAffineOpen_landsIn ((M.X c₀).ηU τ ≫ f_V)
  let V₀ : (M.C0_aug c₀).scheme.left.Opens := V_compl.ι ''ᵁ W_c
  have hV₀_aff : IsAffineOpen V₀ := hW_c_aff.image_of_isOpenImmersion V_compl.ι
  have hpt_C0 : ((M.X c₀).ηU τ ≫ f_V) ≫ V_compl.ι = ((M.C0_aug c₀).point τ).left := by
    rw [Category.assoc, hf_V_ι, rmAugNullMapToC0_comp_ηU]
  have hV₀_pt : LandsIn ((M.C0_aug c₀).point τ).left V₀ := by
    rw [← hpt_C0]; intro x _
    exact ⟨((M.X c₀).ηU τ ≫ f_V) x, hW_c_pt trivial, rfl⟩
  let U₀ : (M.X c₀).U_ab.toScheme.Opens := f_V ⁻¹ᵁ W_c
  have hU₀_aff : IsAffineOpen U₀ := hW_c_aff.preimage f_V
  have hU₀_pt : LandsIn ((M.X c₀).ηU τ) U₀ := landsIn_preimage.2 hW_c_pt
  refine ⟨V₀, hV₀_aff, hV₀_pt, U₀, hU₀_aff, hU₀_pt, fun s ↦ ?_⟩
  let : Algebra Γ(V_compl.toScheme, W_c) Γ((M.X c₀).U_ab.toScheme, U₀) :=
    (f_V.app W_c).hom.toAlgebra
  obtain ⟨q₀, hq₀_mon, hq₀_ev⟩ := f_V.isIntegral_app W_c hW_c_aff s
  let e_iso : Γ((M.C0_aug c₀).scheme.left, V₀) ≅ Γ(V_compl.toScheme, W_c) := V_compl.ι.appIso W_c
  refine ⟨q₀.map e_iso.inv.hom, hq₀_mon.map e_iso.inv.hom, ?_⟩
  have h_eval_comp : (evalAtComplexPoint ((M.C0_aug c₀).point τ).left hV₀_pt).comp e_iso.inv.hom =
      evalAtComplexPoint ((M.X c₀).ηU τ ≫ f_V) hW_c_pt := by
    ext r
    change ofSection (e_iso.inv r) (.of ℂ) ((M.C0_aug c₀).point τ).left =
      ofSection r (.of ℂ) ((M.X c₀).ηU τ ≫ f_V)
    rw [← hpt_C0]
    have happ : V_compl.ι.appLE V₀ W_c (V_compl.ι.preimage_image_eq W_c).ge (e_iso.inv r) = r := by
      rw [← V_compl.ι.appIso_hom' W_c]; exact ConcreteCategory.congr_hom e_iso.inv_hom_id r
    rw [← ofSection_appLE V_compl.ι (V_compl.ι.preimage_image_eq W_c).ge (e_iso.inv r) hW_c_pt, happ]
  have h_eval_fV : evalAtComplexPoint ((M.X c₀).ηU τ ≫ f_V) hW_c_pt =
      (evalAtComplexPoint ((M.X c₀).ηU τ) hU₀_pt).comp (f_V.app W_c).hom := by
    ext r
    change ofSection r (.of ℂ) ((M.X c₀).ηU τ ≫ f_V) = ofSection (f_V.app W_c r) (.of ℂ) ((M.X c₀).ηU τ)
    rw [Scheme.Hom.app_eq_appLE, ofSection_appLE f_V le_rfl r hU₀_pt]
  rw [Polynomial.eval₂_map, h_eval_comp, h_eval_fV, ← Polynomial.hom_eval₂,
    show Polynomial.eval₂ (f_V.app W_c).hom s q₀ = 0 from hq₀_ev, map_zero]

/-- **Main Function-Field Finiteness Theorem:** `K(U'_{c₀}) / K(Z_{c₀})` is finite-dimensional
for every `c₀ : NarrowClassGroup F` and every nonzero ideal `𝔫` (even or odd). -/
theorem finiteDimensional_orbitTorsion_functionField
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) :=
      isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
      isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI : IsDominant (orbitTorsionToBase M 𝔫 c₀).left :=
      isDominant_orbitTorsionToBase M 𝔫 c₀
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField
        (orbitTorsionScheme M 𝔫 c₀).functionField :=
      (dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left).hom.toAlgebra
    FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField
      (orbitTorsionScheme M 𝔫 c₀).functionField := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : Fintype (OrbitTorsIdx M 𝔫 c₀) := Fintype.ofFinite _
  let π := (orbitTorsionToBase M 𝔫 c₀).left
  have : LocallyOfFiniteType (orbitTorsionBase M 𝔫 c₀) :=
    locallyOfFiniteType_orbitTorsionBase M 𝔫 c₀
  obtain ⟨τ₀, -, hdense_U⟩ := exists_generic_orbitTorsionClosure M 𝔫 c₀
  let pt_U : Spec (.of ℂ) ⟶ orbitTorsionScheme M 𝔫 c₀ := ((orbitTorsionClosure M 𝔫 c₀).point τ₀).left
  let pt_Z : Spec (.of ℂ) ⟶ orbitBaseScheme M 𝔫 c₀ := ((orbitBaseClosure M 𝔫 c₀).point τ₀).left
  have hpt_π : pt_U ≫ π = pt_Z := by rw [← Over.comp_left, orbitTorsionToBase_point]
  let c₁ : NarrowClassGroup F := orbitClass 𝔫 c₀ 1
  obtain ⟨V₀, -, hV₀_pt, U₀, hU₀_aff, hU₀_pt, hU₀_int⟩ :=
    exists_affineOpen_Uab_integral_over_C0 M c₁ τ₀
  choose U_ab_op hU_ab_aff hU_ab_pt using fun j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
    exists_isAffineOpen_landsIn ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀))
  let U_fac : ∀ k : OrbitTorsIdx M 𝔫 c₀, (orbitTorsionTarget M 𝔫 c₀ k).left.Opens
    | Sum.inl j => U_ab_op j
    | Sum.inr ⟨j, _⟩ => (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap ⁻¹ᵁ U_ab_op j
  have hU_fac_aff : ∀ k, IsAffineOpen (U_fac k) := by
    rintro (j | ⟨j, _⟩)
    · exact hU_ab_aff j
    · have := (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).finite
      exact (hU_ab_aff j).preimage _
  have hU_fac_pt : ∀ k, LandsIn (pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj k).left) (U_fac k) := by
    rintro (j | ⟨j, t⟩)
    · rw [← Over.comp_left, ReducedClosure.point_comp_proj]; exact hU_ab_pt j
    · rw [← Over.comp_left, ReducedClosure.point_comp_proj, landsIn_preimage]
      have hstr : (rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t
            (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)).left ≫
          (rmMTorsion (M.X (orbitClass 𝔫 c₀ j.2)) (torsNorm_ne_zero 𝔫)).structureMap =
          (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) := by
        dsimp only [rmTorsionComplexPt]
        exact (Over.w (rmMTorsionLift _ _ _ _)).trans (Category.id_comp _)
      change LandsIn ((rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2) t _).left ≫ _) (U_ab_op j)
      rw [hstr]; exact hU_ab_pt j
  obtain ⟨hV_aff, hV_adj⟩ :=
    isAffineOpen_pi_inf_opens (orbitTorsionTarget M 𝔫 c₀) U_fac hU_fac_aff
  let V : (∏ᶜ orbitTorsionTarget M 𝔫 c₀).left.Opens :=
    Finset.univ.inf fun k ↦ (Pi.π (orbitTorsionTarget M 𝔫 c₀) k).left ⁻¹ᵁ U_fac k
  let W : (orbitTorsionScheme M 𝔫 c₀).Opens := (orbitTorsionClosure M 𝔫 c₀).incl.left ⁻¹ᵁ V
  have hW_aff : IsAffineOpen W := hV_aff.preimage (orbitTorsionClosure M 𝔫 c₀).incl.left
  have hW_pt : LandsIn pt_U W := by
    intro x _
    change (orbitTorsionClosure M 𝔫 c₀).incl.left (pt_U x) ∈ V
    have hinf : ∀ (s : Finset (OrbitTorsIdx M 𝔫 c₀))
        (f : OrbitTorsIdx M 𝔫 c₀ → (∏ᶜ orbitTorsionTarget M 𝔫 c₀).left.Opens)
        (y : (∏ᶜ orbitTorsionTarget M 𝔫 c₀).left), (∀ a ∈ s, y ∈ f a) → y ∈ s.inf f := by
      intro s f y; classical
      induction s using Finset.induction with
      | empty => intro _; trivial
      | insert a s _ ih =>
        intro h; rw [Finset.inf_insert]
        exact ⟨h a (Finset.mem_insert_self a s), ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)⟩
    refine hinf Finset.univ _ _ fun k _ ↦ ?_
    have hk := hU_fac_pt k (Set.mem_univ x)
    simpa [ReducedClosure.proj, Over.comp_left, Scheme.Hom.comp_apply] using hk
  refine finiteDimensional_functionField_of_algebraic_eval
    (orbitTorsionBase M 𝔫 c₀) (orbitBaseBase M 𝔫 c₀) π (orbitTorsionToBase M 𝔫 c₀).w
    pt_U hdense_U hW_aff hW_pt ?_
  let ι_U := evalFunctionFieldHom pt_U hdense_U hW_aff hW_pt
  let K_Z : Subfield ℂ := (ι_U.comp (dominantFunctionFieldMap π).hom).fieldRange
  have hK_Z_open : ∀ (W_Z : (orbitBaseScheme M 𝔫 c₀).Opens) (hW_Z : LandsIn pt_Z W_Z)
      (t : Γ(orbitBaseScheme M 𝔫 c₀, W_Z)), evalAtComplexPoint pt_Z hW_Z t ∈ K_Z := by
    intro W_Z hW_Z t
    have : Nonempty W_Z := ⟨⟨pt_Z (IsLocalRing.closedPoint ℂ), hW_Z trivial⟩⟩
    have hpre : LandsIn pt_U (π ⁻¹ᵁ W_Z) := landsIn_preimage.2 (hpt_π.symm ▸ hW_Z)
    have : Nonempty (π ⁻¹ᵁ W_Z : (orbitTorsionScheme M 𝔫 c₀).Opens) :=
      ⟨⟨pt_U (IsLocalRing.closedPoint ℂ), hpre trivial⟩⟩
    refine ⟨(orbitBaseScheme M 𝔫 c₀).germToFunctionField W_Z t, ?_⟩
    change ι_U (dominantFunctionFieldMap π ((orbitBaseScheme M 𝔫 c₀).germToFunctionField W_Z t)) = _
    rw [← ConcreteCategory.comp_apply, germToFunctionField_comp_dominantFunctionFieldMap,
      ConcreteCategory.comp_apply, evalFunctionFieldHom_germ_open pt_U hdense_U hW_aff hW_pt hpre]
    change ofSection (π.app W_Z t) (.of ℂ) pt_U = ofSection t (.of ℂ) pt_Z
    rw [Scheme.Hom.app_eq_appLE, ofSection_appLE π le_rfl t hpre, hpt_π]
  have hOGlob_K_Z (r : M.OGlob) : M.ιO r ∈ K_Z := by
    have htop : LandsIn pt_Z ⊤ := fun _ _ ↦ trivial
    have hmem := hK_Z_open ⊤ htop
      ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r))
    have heq : evalAtComplexPoint pt_Z htop
        ((orbitBaseBase M 𝔫 c₀).appTop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) = M.ιO r := by
      change ofSection _ (.of ℂ) pt_Z = M.ιO r
      rw [ofSection_appTop, show pt_Z ≫ orbitBaseBase M 𝔫 c₀ =
        Spec.map (CommRingCat.ofHom M.ιO) from ((orbitBaseClosure M 𝔫 c₀).point τ₀).w,
        ofSection_ΓSpecIso_inv]; rfl
    rwa [heq] at hmem
  let K₀ : Subfield ℂ :=
    Subfield.closure (Set.range M.ιO ∪ Set.range (evalAtComplexPoint ((M.X c₁).ηU τ₀) hU₀_pt))
  have hK₀_alg : ∀ z ∈ K₀, IsAlgebraic K_Z z := by
    have hle : K₀ ≤ algebraicSubfield K_Z := Subfield.closure_le.mpr <| by
      rintro z (⟨r, rfl⟩ | ⟨s, rfl⟩)
      · exact isAlgebraic_algebraMap (⟨M.ιO r, hOGlob_K_Z r⟩ : K_Z)
      · have hpt_11 : pt_Z ≫ ((orbitBaseClosure M 𝔫 c₀).proj (1, 1)).left =
            ((M.C0_aug c₁).point τ₀).left := by
          rw [← Over.comp_left, ReducedClosure.point_comp_proj]
          have h11 : (M.C0_aug c₁).point (orbitElem M 𝔫 c₀ 1 1 • τ₀) =
              (M.C0_aug c₁).point ((orbitRep P 𝔫 c₀ 1 * (1 : diamondOrbitSubgroup P 𝔫 c₀).1) • τ₀) :=
            (etaU_and_torsion_eq_of_mk_eq M 𝔫 c₀ (γ₁ := orbitG0Rep M 𝔫 c₀ 1) (γ₂ := 1)
              (by rw [mk_orbitG0Rep]; rfl) 1 τ₀).2.2
          have hτ : (orbitRep P 𝔫 c₀ 1 * (1 : diamondOrbitSubgroup P 𝔫 c₀).1) • τ₀ = τ₀ := by
            rw [orbitRep_one]; simp
          rw [hτ] at h11
          exact congrArg Over.Hom.left h11
        have hV₀_KZ (a : Γ((M.C0_aug c₁).scheme.left, V₀)) :
            IsAlgebraic K_Z (evalAtComplexPoint ((M.C0_aug c₁).point τ₀).left hV₀_pt a) := by
          let W_Z := ((orbitBaseClosure M 𝔫 c₀).proj (1, 1)).left ⁻¹ᵁ V₀
          have hW_Z : LandsIn pt_Z W_Z := landsIn_preimage.2 (hpt_11.symm ▸ hV₀_pt)
          have hmem := hK_Z_open W_Z hW_Z (((orbitBaseClosure M 𝔫 c₀).proj (1, 1)).left.app V₀ a)
          have heq : evalAtComplexPoint pt_Z hW_Z (((orbitBaseClosure M 𝔫 c₀).proj (1, 1)).left.app V₀ a) =
              evalAtComplexPoint ((M.C0_aug c₁).point τ₀).left hV₀_pt a := by
            change ofSection _ (.of ℂ) pt_Z = ofSection a (.of ℂ) ((M.C0_aug c₁).point τ₀).left
            rw [Scheme.Hom.app_eq_appLE, ofSection_appLE _ le_rfl a hW_Z, hpt_11]
          exact isAlgebraic_algebraMap (⟨evalAtComplexPoint ((M.C0_aug c₁).point τ₀).left hV₀_pt a,
            by rw [← heq]; exact hmem⟩ : K_Z)
        exact isAlgebraic_of_isIntegral_over_algebraic _ hV₀_KZ (hU₀_int s)
    exact fun z hz ↦ hle hz
  have h_uab_alg (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
      (b : Γ((M.X (orbitClass 𝔫 c₀ j.2)).U_ab.toScheme, U_ab_op j)) :
      IsAlgebraic K_Z (evalAtComplexPoint
        ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)) (hU_ab_pt j) b) := by
    obtain ⟨q, hq0, hq_ev⟩ := isAlgebraic_moebius_affineCoord (hr3₁ := M.hr3 c₁) (M.hpad c₁)
      (hr3₂ := M.hr3 (orbitClass 𝔫 c₀ j.2)) (M.hpad (orbitClass 𝔫 c₀ j.2))
      (M.isUnit_card_base c₁) (M.isUnit_card_base (orbitClass 𝔫 c₀ j.2))
      (M.X c₁) (M.X (orbitClass 𝔫 c₀ j.2)) (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2)
      τ₀ hU₀_aff hU₀_pt (hU_ab_pt j) b
    have hq_mon : (Polynomial.C q.leadingCoeff⁻¹ * q).Monic :=
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
        (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hq0))
    refine isAlgebraic_of_isIntegral_over_algebraic (K := K_Z) (algebraMap K₀ ℂ) (fun a ↦ hK₀_alg a.1 a.2)
      ⟨Polynomial.C q.leadingCoeff⁻¹ * q, hq_mon, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have : Polynomial.eval₂ (algebraMap K₀ ℂ)
        (evalAtComplexPoint ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀))
          (hU_ab_pt j) b) q = 0 := by simpa [Polynomial.aeval_def] using hq_ev
    rw [this, mul_zero]
  intro s
  obtain ⟨t, rfl⟩ := (orbitTorsionClosure M 𝔫 c₀).incl.left.app_surjective V hV_aff s
  have hpt_V : LandsIn (pt_U ≫ (orbitTorsionClosure M 𝔫 c₀).incl.left) V := landsIn_preimage.1 hW_pt
  have hev_t : evalAtComplexPoint pt_U hW_pt ((orbitTorsionClosure M 𝔫 c₀).incl.left.app V t) =
      evalAtComplexPoint (pt_U ≫ (orbitTorsionClosure M 𝔫 c₀).incl.left) hpt_V t := by
    change ofSection _ (.of ℂ) pt_U = ofSection t (.of ℂ) _
    rw [Scheme.Hom.app_eq_appLE, ofSection_appLE _ le_rfl t hW_pt]
  rw [hev_t]
  let : Algebra M.OGlob Γ((∏ᶜ orbitTorsionTarget M 𝔫 c₀).left, V) :=
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
      (∏ᶜ orbitTorsionTarget M 𝔫 c₀).hom.appLE ⊤ V (fun _ _ ↦ trivial)).hom.toAlgebra
  have ht_mem := (SetLike.ext_iff.mp hV_adj t).mpr trivial
  refine Algebra.adjoin_induction
    (p := fun u _ ↦ IsAlgebraic K_Z
      (evalAtComplexPoint (pt_U ≫ (orbitTorsionClosure M 𝔫 c₀).incl.left) hpt_V u))
    ?_ ?_ ?_ ?_ ht_mem
  · rintro _ hk
    obtain ⟨k, ⟨a, rfl⟩⟩ := Set.mem_iUnion.mp hk
    have hev_k : evalAtComplexPoint (pt_U ≫ (orbitTorsionClosure M 𝔫 c₀).incl.left) hpt_V
        (((Pi.π (orbitTorsionTarget M 𝔫 c₀) k).left.appLE (U_fac k) V
          (Finset.inf_le (f := fun k' ↦ (Pi.π (orbitTorsionTarget M 𝔫 c₀) k').left ⁻¹ᵁ U_fac k')
            (Finset.mem_univ k))) a) =
        evalAtComplexPoint (pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj k).left) (hU_fac_pt k) a := by
      change ofSection _ (.of ℂ) _ = ofSection a (.of ℂ) _
      rw [ofSection_appLE _ _ a hpt_V, Category.assoc]; rfl
    rw [hev_k]
    rcases k with j | ⟨j, t_idx⟩
    · have hpt_j : pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left =
          (M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) := by
        rw [← Over.comp_left, ReducedClosure.point_comp_proj]; rfl
      have heq_a : evalAtComplexPoint (pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)).left)
            (hU_fac_pt (Sum.inl j)) a =
          evalAtComplexPoint ((M.X (orbitClass 𝔫 c₀ j.2)).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀))
            (hU_ab_pt j) a := by
        change ofSection a (.of ℂ) _ = ofSection a (.of ℂ) _
        rw [hpt_j]
      rw [heq_a]; exact h_uab_alg j a
    · let c_q := orbitClass 𝔫 c₀ j.2
      let str := (rmMTorsion (M.X c_q) (torsNorm_ne_zero 𝔫)).structureMap
      have : IsFinite str := (rmMTorsion (M.X c_q) (torsNorm_ne_zero 𝔫)).finite
      let : Algebra Γ((M.X c_q).U_ab.toScheme, U_ab_op j)
          Γ((rmMTorsion (M.X c_q) (torsNorm_ne_zero 𝔫)).carrier, str ⁻¹ᵁ U_ab_op j) :=
        (str.app (U_ab_op j)).hom.toAlgebra
      obtain ⟨q, hq_mon, hq_ev⟩ := str.isIntegral_app (U_ab_op j) (hU_ab_aff j) a
      refine isAlgebraic_of_isIntegral_over_algebraic (K := K_Z)
        (evalAtComplexPoint ((M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)) (hU_ab_pt j))
        (h_uab_alg j) ⟨q, hq_mon, ?_⟩
      have hpt_str : (pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t_idx⟩)).left) ≫ str =
          (M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀) := by
        rw [← Over.comp_left, ReducedClosure.point_comp_proj]
        dsimp only [orbitTorsionPts, rmTorsionComplexPt, str]
        exact (Over.w (rmMTorsionLift _ _ _ _)).trans (Category.id_comp _)
      have hev_str : evalAtComplexPoint ((M.X c_q).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • τ₀)) (hU_ab_pt j) =
          (evalAtComplexPoint (pt_U ≫ ((orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t_idx⟩)).left)
            (hU_fac_pt (Sum.inr ⟨j, t_idx⟩))).comp (str.app (U_ab_op j)).hom := by
        ext b
        change ofSection b (.of ℂ) _ = ofSection (str.app (U_ab_op j) b) (.of ℂ) _
        rw [Scheme.Hom.app_eq_appLE, ofSection_appLE str le_rfl b (hU_fac_pt (Sum.inr ⟨j, t_idx⟩)), hpt_str]
      rw [hev_str, ← Polynomial.hom_eval₂, show Polynomial.eval₂ (str.app (U_ab_op j)).hom a q = 0 from hq_ev, map_zero]
  · intro r
    have hev_r : evalAtComplexPoint (pt_U ≫ (orbitTorsionClosure M 𝔫 c₀).incl.left) hpt_V
        (algebraMap M.OGlob _ r) = M.ιO r := by
      change ofSection ((∏ᶜ orbitTorsionTarget M 𝔫 c₀).hom.appLE ⊤ V (fun _ _ ↦ trivial)
        ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) (.of ℂ) _ = M.ιO r
      rw [ofSection_appLE _ (U := ⊤) (W := V) (fun _ _ ↦ trivial) _ hpt_V, Category.assoc,
        (orbitTorsionClosure M 𝔫 c₀).incl.w,
        show pt_U ≫ orbitTorsionBase M 𝔫 c₀ = Spec.map (CommRingCat.ofHom M.ιO) from
          ((orbitTorsionClosure M 𝔫 c₀).point τ₀).w, ofSection_ΓSpecIso_inv]; rfl
    rw [hev_r]; exact isAlgebraic_algebraMap (⟨M.ιO r, hOGlob_K_Z r⟩ : K_Z)
  · intro x y _ _ hx hy; simpa [map_add] using hx.add hy
  · intro x y _ _ hx hy; simpa [map_mul] using hx.mul hy

end OrbitFunctionFieldFinite

end Lib.HilbertModularForms.Silliman.ConstTerm
