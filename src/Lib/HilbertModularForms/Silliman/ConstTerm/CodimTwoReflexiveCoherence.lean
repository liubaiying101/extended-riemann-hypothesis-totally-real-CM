module

public import Lib.HilbertModularForms.Silliman.IsotypicSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.Engine.HartogsExtension
import Lib.HilbertModularForms.Geometry.Engine.ProjSectionGlue
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-!
# Codimension-`≥ 2` Reflexive Pushforward Coherence and Residual `G ⧸ H₁` Sheaf Action

Establishes coherence for `ℰ_r := (π_* (j'_* ω_{U'}^{⊗ (2r+1)}))^{H₁}` without requiring global
trivializations of `ω` or inverting `|H₁|`:
1. `isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible`: on a locally Noetherian
   normal integral scheme `Y` with open `U` of complement codimension `≥ 2`, `U.ι_* ℱ` is
   quasi-coherent and finite-type for any invertible sheaf `ℱ` on `U`.
2. `residualQuotientSheafAction` & `residualQuotientSheafAction_comp_incl`: canonical residual
   `G ⧸ H₁` sheaf action on `isotypicSheaf H₁ 1 ℳ ρH` for `H₁ ◁ G` (without `|H₁| ∈ Γ(Y, ⊤)ˣ`).
3. `isQuasicoherent_and_isFiniteType_quotientInvariants`: `isotypicSheaf H₁ 1 (π_* ℱ') ρH` is
   quasi-coherent and finite-type for finite `π : Y' ⟶ Y_base`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  Opposite TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section CodimTwoCoherence

/-- On a locally Noetherian normal integral scheme `Y` with open subscheme `U` whose complement has
codimension `≥ 2`, the pushforward `(pushforward U.ι).obj ℱ.obj` of ANY invertible sheaf `ℱ` on `U`
is quasi-coherent AND of finite type on `Y` (NO `htriv` and NO `S8` needed). -/
theorem isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible
    {Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y]
    (U : Y.Opens) (hU_ne : (U : Set Y).Nonempty)
    (hcodim : ∀ x ∉ U, 2 ≤ Order.coheight x)
    (ℱ : InvertibleSheaf U.toScheme) :
    ((pushforward U.ι).obj ℱ.obj).IsQuasicoherent ∧
      ((pushforward U.ι).obj ℱ.obj).IsFiniteType := by
  classical
  have : QuasiCompact U.ι := inferInstance
  have : QuasiSeparated U.ι := inferInstance
  have hqcoh : ((pushforward U.ι).obj ℱ.obj).IsQuasicoherent :=
    isQuasicoherent_pushforward ℱ.obj U.ι
  refine ⟨hqcoh, isFiniteType_of_finite_sections ((pushforward U.ι).obj ℱ.obj) fun V hV ↦ ?_⟩
  have : IsNoetherianRing Γ(Y, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  by_cases hVne : (V : Set Y).Nonempty
  · have : Nonempty V := hVne.to_subtype
    have : IsDomain Γ(Y, V) := AlgebraicGeometry.IsIntegral.component_integral V
    have hUVne : ((U ⊓ V : Y.Opens) : Set Y).Nonempty := by
      obtain ⟨x, _, hxU, hxV⟩ := PreirreducibleSpace.isPreirreducible_univ U.1 V.1 U.2 V.2
        ⟨hU_ne.some, trivial, hU_ne.some_mem⟩ ⟨hVne.some, trivial, hVne.some_mem⟩
      exact ⟨x, hxU, hxV⟩
    obtain ⟨x₀, hx₀U, hx₀V⟩ := hUVne
    obtain ⟨W₀, eW₀, hx₀W₀⟩ := ℱ.obj.exists_mem_trivialization ⟨x₀, hx₀U⟩
    have : IsAffine V.toScheme := hV
    have : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
    have : IsNoetherian V.toScheme := ⟨⟩
    have : Nonempty U := hU_ne.to_subtype
    have hW₀_dense : Dense (W₀ : Set U.toScheme) := W₀.isOpen.dense ⟨⟨x₀, hx₀U⟩, hx₀W₀⟩
    let U_V : U.toScheme.Opens := U.ι ⁻¹ᵁ V
    have hUV_ne : Nonempty U_V := ⟨⟨⟨x₀, hx₀U⟩, hx₀V⟩⟩
    choose T_pt e_pt hu_mem using fun u : U_V ↦ ℱ.obj.exists_mem_trivialization u.1
    let W_pt (u : U_V) : U.toScheme.Opens := T_pt u ⊓ U_V
    have hW_mem (u : U_V) : u.1 ∈ W_pt u := ⟨hu_mem u, u.2⟩
    have hqc_UV : IsCompact (U_V : Set U.toScheme) := by
      let U'_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
      have : TopologicalSpace.NoetherianSpace V.toScheme := IsNoetherian.noetherianSpace
      have hcompV : IsCompact (U'_V : Set V.toScheme) :=
        isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (U'_V : Set V.toScheme))
      have himg : (U.ι.base '' (U_V : Set U.toScheme)) = V.ι.base '' (U'_V : Set V.toScheme) := by
        ext y
        simp only [Set.mem_image, SetLike.mem_coe, U_V, U'_V, Scheme.Hom.mem_preimage]
        exact ⟨fun ⟨x, hxV, hxy⟩ ↦ ⟨⟨y, hxy ▸ hxV⟩, hxy ▸ x.2, rfl⟩,
          fun ⟨x, hxU, hxy⟩ ↦ ⟨⟨y, hxy ▸ hxU⟩, hxy ▸ x.2, rfl⟩⟩
      exact U.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr (himg ▸ hcompV.image V.ι.continuous)
    obtain ⟨S, hS⟩ := hqc_UV.elim_finite_subcover (fun u : U_V ↦ (W_pt u : Set U.toScheme))
      (fun u ↦ (W_pt u).2) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩)
    let ιV : Γ(Y, V) →+* U.toScheme.functionField :=
      (U.toScheme.germToFunctionField U_V).hom.comp (U.ι.app V).hom
    have hηU : genericPoint Y ∈ U :=
      ((genericPoint_spec Y).mem_open_set_iff U.2).mpr ⟨hU_ne.some, trivial, hU_ne.some_mem⟩
    have hηV : genericPoint Y ∈ V :=
      ((genericPoint_spec Y).mem_open_set_iff V.2).mpr ⟨hVne.some, trivial, hVne.some_mem⟩
    have hη_eq : U.ι (genericPoint U.toScheme) = genericPoint Y :=
      genericPoint_eq_of_isOpenImmersion U.ι
    let eFF : Y.functionField ≃+* U.toScheme.functionField :=
      (eqToIso (congrArg Y.presheaf.stalk hη_eq).symm ≪≫
        asIso (U.ι.stalkMap (genericPoint U.toScheme))).commRingCatIsoToRingEquiv
    have heFF_germ (r : Γ(Y, V)) : eFF (Y.germToFunctionField V r) = ιV r := by
      have h1 := ConcreteCategory.congr_hom
        (U.ι.germ_stalkMap V (genericPoint U.toScheme) (by rw [hη_eq]; exact hηV)) r
      have h2_gen : ∀ {y : Y} (hy : y = genericPoint Y) (hyV : y ∈ V),
          (eqToIso (congrArg Y.presheaf.stalk hy).symm).hom.hom (Y.germToFunctionField V r) =
            Y.presheaf.germ V y hyV r := by
        intro y hy hyV; subst hy; rfl
      change (asIso (U.ι.stalkMap (genericPoint U.toScheme))).hom.hom
        ((eqToIso (congrArg Y.presheaf.stalk hη_eq).symm).hom.hom (Y.germToFunctionField V r)) =
        U.toScheme.germToFunctionField U_V (U.ι.app V r)
      rw [h2_gen hη_eq (by rw [hη_eq]; exact hηV)]; exact h1
    have hιV_inj : Function.Injective ιV := fun x y hxy ↦
      Y.germToFunctionField_injective V (eFF.injective (by rw [heFF_germ, heFF_germ, hxy]))
    have hfrac : ∀ z : U.toScheme.functionField, ∃ p q : Γ(Y, V), q ≠ 0 ∧ ιV q * z = ιV p := by
      intro z
      have : IsFractionRing Γ(Y, V) Y.functionField :=
        functionField_isFractionRing_of_isAffineOpen Y V hV
      obtain ⟨p, q, hq, hdiv⟩ := IsFractionRing.div_surjective (A := Γ(Y, V)) (eFF.symm z)
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      refine ⟨p, q, hq0, ?_⟩
      have hq_ff : Y.germToFunctionField V q ≠ 0 := fun h0 ↦
        hq0 (Y.germToFunctionField_injective V (h0.trans (map_zero _).symm))
      have hmul : Y.germToFunctionField V q * eFF.symm z = Y.germToFunctionField V p := by
        rw [← hdiv]; exact mul_div_cancel₀ _ hq_ff
      have hmul' := congrArg eFF hmul
      rw [map_mul, eFF.apply_symm_apply, heFF_germ, heFF_germ] at hmul'
      exact hmul'
    have hT_ne (u : U_V) : Nonempty (T_pt u) := ⟨⟨u.1, hu_mem u⟩⟩
    have hgen_frac (u : U_V) : ∃ p q : Γ(Y, V), q ≠ 0 ∧
        ιV q * (@trivializationGeneratorRationalUnit _ _ ℱ.obj W₀ (T_pt u) eW₀ hW₀_dense
          (e_pt u) (hT_ne u) : U.toScheme.functionField) = ιV p :=
      hfrac _
    choose p_u q_u hq_ne hq_eq using hgen_frac
    let Q : Γ(Y, V) := ∏ u ∈ S, q_u u
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ ↦ hq_ne u
    have hιVQ_ne : ιV Q ≠ 0 := fun h0 ↦ hQ_ne (hιV_inj (h0.trans (map_zero _).symm))
    have hUιV_bij : Function.Bijective (U.ι.app V) := by
      have : IsNormalScheme V.toScheme := IsNormalScheme.opens V
      let U'_V : V.toScheme.Opens := V.ι ⁻¹ᵁ U
      have hcodimV : ∀ x ∉ U'_V, 2 ≤ Order.coheight x := fun x hx ↦ by
        rw [← coheight_eq_of_isOpenImmersion V.ι]
        exact hcodim (V.ι x) hx
      have hhart : Function.Bijective (V.toScheme.presheaf.map U'_V.leTop.op) :=
        hartogs_sections_bijective_of_isInvertible ⟨𝟙_ V.toScheme.Modules, inferInstance⟩
          U'_V hcodimV
      have hbi_ι {W : Y.Opens} {A : Y.Opens} (hAW : A ≤ W) : Function.Bijective (W.ι.app A) := by
        have heq : W.ι ''ᵁ (W.ι ⁻¹ᵁ A) = A := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr hAW]
        have : IsIso (W.ι.app A) := by
          change IsIso (Y.presheaf.map (homOfLE (W.ι.image_preimage_le A)).op)
          rw [show homOfLE (W.ι.image_preimage_le A) = eqToHom heq from Subsingleton.elim _ _]
          infer_instance
        exact ConcreteCategory.bijective_of_isIso _
      have hbiV1 : Function.Bijective (V.ι.app V) := hbi_ι le_rfl
      have hbiV2 : Function.Bijective (V.ι.app (U ⊓ V)) := hbi_ι inf_le_right
      have hbiU2 : Function.Bijective (U.ι.app (U ⊓ V)) := hbi_ι inf_le_left
      have hres_UV : Function.Bijective
          (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) := by
        have hnat := V.ι.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
        have htop_eq : V.ι ⁻¹ᵁ V = ⊤ := Scheme.Opens.ι_preimage_self V
        have hpre_eq : V.ι ⁻¹ᵁ (U ⊓ V) = U'_V := by
          rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, inf_top_eq]
        have hmap_bij : Function.Bijective
            (V.toScheme.presheaf.map
              (homOfLE (V.ι.preimage_mono (inf_le_right : U ⊓ V ≤ V))).op) := by
          have hsq : V.toScheme.presheaf.map (eqToHom htop_eq.symm).op ≫
              V.toScheme.presheaf.map U'_V.leTop.op =
              V.toScheme.presheaf.map
                (homOfLE (V.ι.preimage_mono (inf_le_right : U ⊓ V ≤ V))).op ≫
                V.toScheme.presheaf.map (eqToHom hpre_eq.symm).op := by
            rw [← Functor.map_comp, ← Functor.map_comp]; rfl
          have h1 : IsIso (V.toScheme.presheaf.map (eqToHom htop_eq.symm).op) := inferInstance
          have h2 : IsIso (V.toScheme.presheaf.map (eqToHom hpre_eq.symm).op) := inferInstance
          have hb := (hhart.comp (ConcreteCategory.bijective_of_isIso
            (V.toScheme.presheaf.map (eqToHom htop_eq.symm).op)))
          rw [← ConcreteCategory.coe_comp, hsq, ConcreteCategory.coe_comp] at hb
          exact (Function.Bijective.of_comp_iff'
            (ConcreteCategory.bijective_of_isIso
              (V.toScheme.presheaf.map (eqToHom hpre_eq.symm).op)) _).mp hb
        have hcomp_bij : Function.Bijective (Y.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op ≫
            V.ι.app (U ⊓ V)) := by
          rw [hnat]
          exact hmap_bij.comp hbiV1
        exact (Function.Bijective.of_comp_iff' hbiV2 _).mp hcomp_bij
      have hpreU : U.ι ⁻¹ᵁ (U ⊓ V) = U_V := by
        rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, top_inf_eq]
      have hnatU := U.ι.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
      have hisoU_map : IsIso (U.toScheme.presheaf.map
          (homOfLE (U.ι.preimage_mono (inf_le_right : U ⊓ V ≤ V))).op) := by
        have heq : homOfLE (U.ι.preimage_mono (inf_le_right : U ⊓ V ≤ V)) = eqToHom hpreU :=
          Subsingleton.elim _ _
        rw [heq]; infer_instance
      have hcompU : Function.Bijective
          (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono (inf_le_right : U ⊓ V ≤ V))).op ∘
            U.ι.app V) := by
        rw [← ConcreteCategory.coe_comp]
        change Function.Bijective (U.ι.app V ≫
          U.toScheme.presheaf.map ((TopologicalSpace.Opens.map U.ι.base).map
            (homOfLE (inf_le_right : U ⊓ V ≤ V)).op.unop).op)
        rw [← hnatU]
        exact hbiU2.comp hres_UV
      exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso _) _).mp hcompU
    have hex_reg : ∀ s : Γ(ℱ.obj, U_V), ∃ a : Γ(Y, V),
        ιV a = ιV Q * rationalFunction ℱ.obj eW₀ hW₀_dense U_V s := by
      intro s
      have hW_le (u : U_V) : W_pt u ≤ U_V := inf_le_right
      have hloc (u : S) : ∃ f : Γ(U.toScheme, W_pt u.1),
          let _ : Nonempty (W_pt u.1) := ⟨⟨u.1.1, hW_mem u.1⟩⟩
          U.toScheme.germToFunctionField (W_pt u.1) f =
            ιV Q * rationalFunction ℱ.obj eW₀ hW₀_dense U_V s := by
        have : Nonempty (W_pt u.1) := ⟨⟨u.1.1, hW_mem u.1⟩⟩
        have : Nonempty (T_pt u.1) := hT_ne u.1
        obtain ⟨c, hc⟩ := exists_rationalFunction_eq_mul ℱ.obj eW₀ hW₀_dense (e_pt u.1)
          (homOfLE inf_le_left : W_pt u.1 ⟶ T_pt u.1)
          (ℱ.obj.presheaf.map (homOfLE (hW_le u.1)).op s)
        rw [rationalFunction_map] at hc
        let Q_rest : Γ(Y, V) := ∏ v ∈ S.erase u.1, q_u v
        have hQ_fac : Q = q_u u.1 * Q_rest := (Finset.mul_prod_erase S q_u u.2).symm
        let f : Γ(U.toScheme, W_pt u.1) :=
          c * U.toScheme.presheaf.map (homOfLE (hW_le u.1)).op (U.ι.app V (p_u u.1 * Q_rest))
        refine ⟨f, ?_⟩
        dsimp only [f]
        rw [map_mul, TopCat.Presheaf.germ_res_apply]
        change U.toScheme.germToFunctionField (W_pt u.1) c * ιV (p_u u.1 * Q_rest) = _
        rw [map_mul, hQ_fac, map_mul, hc]
        have hqu := hq_eq u.1
        calc U.toScheme.germToFunctionField (W_pt u.1) c * (ιV (p_u u.1) * ιV Q_rest)
            = U.toScheme.germToFunctionField (W_pt u.1) c *
                ((ιV (q_u u.1) * (@trivializationGeneratorRationalUnit _ _ ℱ.obj W₀ (T_pt u.1)
                  eW₀ hW₀_dense (e_pt u.1) (hT_ne u.1) : _)) * ιV Q_rest) := by rw [← hqu]
          _ = (ιV (q_u u.1) * ιV Q_rest) *
                (U.toScheme.germToFunctionField (W_pt u.1) c *
                  (@trivializationGeneratorRationalUnit _ _ ℱ.obj W₀ (T_pt u.1)
                    eW₀ hW₀_dense (e_pt u.1) (hT_ne u.1) : _)) := by ring
      choose f_u hf_u using hloc
      have hcov_S : U_V ≤ ⨆ u : S, W_pt u.1 := fun x hx ↦ by
        obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp (hS hx)
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨u, huS⟩, hxu⟩
      obtain ⟨f_UV, hf_UV, -⟩ := U.toScheme.sheaf.existsUnique_gluing'
        (fun u : S ↦ W_pt u.1) U_V (fun u ↦ homOfLE (hW_le u.1)) hcov_S f_u fun u v ↦ by
        by_cases hne : ((W_pt u.1 ⊓ W_pt v.1 : U.toScheme.Opens) : Set U.toScheme).Nonempty
        · have : Nonempty (W_pt u.1 ⊓ W_pt v.1 : U.toScheme.Opens) := hne.to_subtype
          have : Nonempty (W_pt u.1) := ⟨⟨u.1.1, hW_mem u.1⟩⟩
          have : Nonempty (W_pt v.1) := ⟨⟨v.1.1, hW_mem v.1⟩⟩
          apply U.toScheme.germToFunctionField_injective (W_pt u.1 ⊓ W_pt v.1)
          change U.toScheme.germToFunctionField (W_pt u.1 ⊓ W_pt v.1)
              (U.toScheme.presheaf.map (homOfLE inf_le_left).op (f_u u)) =
            U.toScheme.germToFunctionField (W_pt u.1 ⊓ W_pt v.1)
              (U.toScheme.presheaf.map (homOfLE inf_le_right).op (f_u v))
          rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hf_u u, hf_u v]
        · have hbot : W_pt u.1 ⊓ W_pt v.1 = ⊥ := eq_bot_iff.mpr fun z hz ↦ hne ⟨z, hz⟩
          have hsub : Subsingleton Γ(U.toScheme, W_pt u.1 ⊓ W_pt v.1) := by
            rw [hbot]
            exact CommRingCat.subsingleton_of_isTerminal (U.toScheme.sheaf.isTerminalOfEmpty)
          exact @Subsingleton.elim _ hsub _ _
      obtain ⟨u₀, hu₀S, _⟩ := Set.mem_iUnion₂.mp (hS (show ⟨x₀, hx₀U⟩ ∈ U_V from hx₀V))
      have : Nonempty (W_pt u₀) := ⟨⟨u₀.1, hW_mem u₀⟩⟩
      have hf_germ : U.toScheme.germToFunctionField U_V f_UV =
          ιV Q * rationalFunction ℱ.obj eW₀ hW₀_dense U_V s := by
        have h1 : U.toScheme.germToFunctionField (W_pt u₀)
            (U.toScheme.presheaf.map (homOfLE (hW_le u₀)).op f_UV) =
            U.toScheme.germToFunctionField U_V f_UV :=
          TopCat.Presheaf.germ_res_apply U.toScheme.presheaf (homOfLE (hW_le u₀))
            (genericPoint U.toScheme) (Scheme.genericPoint_mem _) f_UV
        rw [← h1, ← hf_u ⟨u₀, hu₀S⟩]
        exact congrArg (U.toScheme.germToFunctionField (W_pt u₀)) (hf_UV ⟨u₀, hu₀S⟩)
      obtain ⟨a, ha⟩ := hUιV_bij.2 f_UV
      exact ⟨a, by change U.toScheme.germToFunctionField U_V (U.ι.app V a) = _; rw [ha, hf_germ]⟩
    let Φ : Γ((pushforward U.ι).obj ℱ.obj, V) →ₗ[Γ(Y, V)] Γ(Y, V) :=
      { toFun := fun s ↦ (hex_reg s).choose
        map_add' := fun s₁ s₂ ↦ hιV_inj <| by
          have hadd : rationalFunction ℱ.obj eW₀ hW₀_dense U_V (s₁ + s₂ : Γ(ℱ.obj, U_V)) =
              rationalFunction ℱ.obj eW₀ hW₀_dense U_V s₁ +
                rationalFunction ℱ.obj eW₀ hW₀_dense U_V s₂ := map_add _ s₁ s₂
          rw [map_add, (hex_reg (s₁ + s₂)).choose_spec, (hex_reg s₁).choose_spec,
            (hex_reg s₂).choose_spec, hadd, mul_add]
        map_smul' := fun r s ↦ hιV_inj <| by
          simp only [RingHom.id_apply, smul_eq_mul, map_mul, (hex_reg s).choose_spec]
          rw [(hex_reg (r • s)).choose_spec]
          have hsm : rationalFunction ℱ.obj eW₀ hW₀_dense U_V (r • s) =
              ιV r * rationalFunction ℱ.obj eW₀ hW₀_dense U_V s :=
            rationalFunction_smul ℱ.obj eW₀ hW₀_dense U_V (U.ι.app V r) s
          rw [hsm]; ring }
    have hΦ_inj : Function.Injective Φ := fun s₁ s₂ h ↦ by
      have h1 : ιV (hex_reg s₁).choose = ιV (hex_reg s₂).choose := congrArg ιV h
      rw [(hex_reg s₁).choose_spec, (hex_reg s₂).choose_spec] at h1
      exact rationalFunction_injective ℱ.obj eW₀ hW₀_dense U_V (mul_left_cancel₀ hιVQ_ne h1)
    have hfin_range : Module.Finite Γ(Y, V) (LinearMap.range Φ) := inferInstance
    exact Module.Finite.equiv (LinearEquiv.ofInjective Φ hΦ_inj).symm
  · have hbot : U.ι ⁻¹ᵁ V = ⊥ := eq_bot_iff.mpr fun z hz ↦ hVne ⟨U.ι z, hz⟩
    have hsub : Subsingleton Γ((pushforward U.ι).obj ℱ.obj, V) := by
      rw [pushforward_obj_obj, hbot]
      exact Module.subsingleton Γ(U.toScheme, ⊥) _
    exact Module.Finite.of_surjective (0 : Γ(Y, V) →ₗ[Γ(Y, V)] _) fun x ↦ ⟨0, Subsingleton.elim _ _⟩

end CodimTwoCoherence

section ResidualQuotientAction

/-- Auxiliary lift into `isotypicSubsheafAux` for a morphism annihilated by `ρ h - ψ h`. -/
def isotypicSubsheafAuxLift {Y : Scheme.{0}} {H : Type} [Monoid H]
    (ψ : H →* Γ(Y, ⊤)ˣ) (ℳ : Y.Modules) (ρ : H →* CategoryTheory.End ℳ)
    {𝒩 : Y.Modules} (f : 𝒩 ⟶ ℳ)
    (hf : ∀ h : H, f ≫ (ρ h).asHom = f ≫ ℳ.globalSectionsSmul (ψ h : Γ(Y, ⊤))) :
    ∀ l : List H, { m : 𝒩 ⟶ (isotypicSubsheafAux ψ ℳ ρ l).1 //
      m ≫ (isotypicSubsheafAux ψ ℳ ρ l).2 = f }
  | [] => ⟨f, by simp [isotypicSubsheafAux]⟩
  | h :: l =>
      let prev := isotypicSubsheafAuxLift ψ ℳ ρ f hf l
      let m := kernel.lift _ prev.1 (by
        rw [← Category.assoc, prev.2, Preadditive.comp_sub, hf h, sub_self])
      ⟨m, by
        dsimp [isotypicSubsheafAux, m]
        rw [← Category.assoc, kernel.lift_ι, prev.2]⟩

/-- `isotypicSheafIncl` intertwines `ρ h` with scalar multiplication by `ψ h`. -/
lemma isotypicSheafIncl_comp_act {Y : Scheme.{0}} {H : Type} [Monoid H] [Finite H]
    (ψ : H →* Γ(Y, ⊤)ˣ) (ℳ : Y.Modules) (ρ : H →* CategoryTheory.End ℳ) (h : H) :
    isotypicSheafIncl H ψ ℳ ρ ≫ (ρ h).asHom =
      isotypicSheafIncl H ψ ℳ ρ ≫ ℳ.globalSectionsSmul (ψ h : Γ(Y, ⊤)) := by
  let _ : Fintype H := Fintype.ofFinite H
  ext U x
  change ((ρ h).asHom.app U) ((isotypicSheafIncl H ψ ℳ ρ).app U x) =
    ((ℳ.globalSectionsSmul (ψ h : Γ(Y, ⊤))).app U) ((isotypicSheafIncl H ψ ℳ ρ).app U x)
  rw [Scheme.Modules.globalSectionsSmul_app]
  exact (isotypicSubsheafAux_mem_range_app ψ ℳ ρ U _
    ((isotypicSheafIncl H ψ ℳ ρ).app U x)).mp ⟨x, rfl⟩ h
    (Finset.mem_toList.mpr (Finset.mem_univ h))

/-- Constructive lift of `ρG g` to the `H₁`-invariant subsheaf when `H₁ ◁ G`. -/
def residualLift {Y : Scheme.{0}} {G : Type} [Group G] [Fintype G]
    (H₁ : Subgroup G) [H₁.Normal] [Fintype H₁]
    (ℳ : Y.Modules) (ρG : G →* CategoryTheory.End ℳ) (g : G) :
    let ρH : H₁ →* CategoryTheory.End ℳ := ρG.comp H₁.subtype
    let ℰ := isotypicSheaf H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH
    { φ : ℰ ⟶ ℰ // φ ≫ isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH =
      isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH ≫ (ρG g).asHom } := by
  let ρH : H₁ →* CategoryTheory.End ℳ := ρG.comp H₁.subtype
  let ι := isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH
  refine isotypicSubsheafAuxLift (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH (ι ≫ (ρG g).asHom) (fun h ↦ ?_)
    (@Finset.univ H₁ (Fintype.ofFinite H₁)).toList
  let h' : H₁ := ⟨g⁻¹ * (h : G) * g, Subgroup.Normal.conj_mem' inferInstance (h : G) h.2 g⟩
  have hcomm : (ρG g).asHom ≫ (ρH h).asHom = (ρH h').asHom ≫ (ρG g).asHom := by
    change (ρG g).asHom ≫ (ρG h.1).asHom = (ρG (g⁻¹ * h.1 * g)).asHom ≫ (ρG g).asHom
    rw [← End.mul_asHom, ← End.mul_asHom, ← map_mul, ← map_mul]
    congr 2; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have hinv := isotypicSheafIncl_comp_act (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH h'
  rw [Category.assoc, hcomm, ← Category.assoc, hinv, Category.assoc]
  simp only [MonoidHom.one_apply, Units.val_one, globalSectionsSmul_one, Category.id_comp, Category.comp_id]; rfl

/-- Given finite `G` with `H₁ ◁ G` acting on `ℳ : Y.Modules`, `isotypicSheaf H₁ 1 ℳ ρH` carries a
canonical residual `G ⧸ H₁` action (NO `|H₁| ∈ Γ(Y, ⊤)ˣ` needed). -/
def residualQuotientSheafAction {Y : Scheme.{0}} {G : Type} [Group G] [Fintype G]
    (H₁ : Subgroup G) [H₁.Normal] [Fintype H₁]
    (ℳ : Y.Modules) [ℳ.IsQuasicoherent] (ρG : G →* CategoryTheory.End ℳ) :
    (G ⧸ H₁) →* CategoryTheory.End
      (isotypicSheaf H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ (ρG.comp H₁.subtype)) := by
  let ρH : H₁ →* CategoryTheory.End ℳ := ρG.comp H₁.subtype
  let ℰ := isotypicSheaf H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH
  let ι : ℰ ⟶ ℳ := isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH
  let actG : G →* CategoryTheory.End ℰ :=
    { toFun := fun g ↦ End.of (residualLift H₁ ℳ ρG g).1
      map_one' := End.ext <| (cancel_mono ι).mp <| by
        rw [End.one_asHom, Category.id_comp]
        exact (residualLift H₁ ℳ ρG 1).2.trans (by rw [map_one, End.one_asHom, Category.comp_id])
      map_mul' := fun g₁ g₂ ↦ End.ext <| (cancel_mono ι).mp <| by
        rw [End.mul_asHom, Category.assoc, (residualLift H₁ ℳ ρG (g₁ * g₂)).2,
          (residualLift H₁ ℳ ρG g₁).2, ← Category.assoc, (residualLift H₁ ℳ ρG g₂).2,
          Category.assoc, ← End.mul_asHom, map_mul] }
  refine QuotientGroup.lift H₁ actG fun h hh ↦ End.ext <| (cancel_mono ι).mp ?_
  rw [End.one_asHom, Category.id_comp]
  refine (residualLift H₁ ℳ ρG h).2.trans
    ((isotypicSheafIncl_comp_act (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ ρH ⟨h, hh⟩).trans ?_)
  simp only [MonoidHom.one_apply, Units.val_one, globalSectionsSmul_one, Category.comp_id]; rfl

/-- Compatibility of `residualQuotientSheafAction` with `isotypicSheafIncl`. -/
theorem residualQuotientSheafAction_comp_incl {Y : Scheme.{0}} {G : Type} [Group G] [Fintype G]
    (H₁ : Subgroup G) [H₁.Normal] [Fintype H₁]
    (ℳ : Y.Modules) [ℳ.IsQuasicoherent] (ρG : G →* CategoryTheory.End ℳ) (g : G) :
    (residualQuotientSheafAction H₁ ℳ ρG (QuotientGroup.mk g)).asHom ≫
        isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ (ρG.comp H₁.subtype) =
      isotypicSheafIncl H₁ (1 : H₁ →* Γ(Y, ⊤)ˣ) ℳ (ρG.comp H₁.subtype) ≫ (ρG g).asHom :=
  (residualLift H₁ ℳ ρG g).2

/-- `(π_* ℱ')^{H₁}` on locally Noetherian `Y_base` is `IsQuasicoherent` and `IsFiniteType`. -/
theorem isQuasicoherent_and_isFiniteType_quotientInvariants
    {Y' Y_base : Scheme.{0}} [IsLocallyNoetherian Y_base] (π : Y' ⟶ Y_base) [IsFinite π]
    (ℱ' : Y'.Modules) [ℱ'.IsQuasicoherent] [ℱ'.IsFiniteType] {H₁ : Type} [Group H₁] [Fintype H₁]
    (ρH : H₁ →* CategoryTheory.End ((pushforward π).obj ℱ')) :
    (isotypicSheaf H₁ (1 : H₁ →* Γ(Y_base, ⊤)ˣ) ((pushforward π).obj ℱ') ρH).IsQuasicoherent ∧
      (isotypicSheaf H₁ (1 : H₁ →* Γ(Y_base, ⊤)ˣ) ((pushforward π).obj ℱ') ρH).IsFiniteType := by
  have hpf := isQuasicoherent_and_isFiniteType_pushforward_of_isFinite π ℱ'
  have := hpf.1; have := hpf.2; exact ⟨inferInstance, inferInstance⟩

end ResidualQuotientAction

end Lib.HilbertModularForms.Silliman.ConstTerm
