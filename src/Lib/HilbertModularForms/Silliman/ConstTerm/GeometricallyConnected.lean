module

public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ComponentSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomIrreducibleOfAlgClosed
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelFunctionFieldQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMLevelLiftQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNullFiniteCriterion
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Unconditional Geometric Connectedness of the Generic Fiber of `rmMinCompactAug`

Proves `GeometricallyConnected` of the generic fiber of `rmMinCompactAugBase` for
`mkS7ComponentGlobalLocal P p m_aux hpm`:
1. Lifts `zetaLevelComplex' P C.e 1 C.r C.i` into `(OGlob M_T C.M m_aux)ˣ` via `C.hM_dvd_lev`.
2. Connects `rmMinCompactAug.functionField` to `C.scheme.left.functionField` over `Spec O` via
   `toNormalization`, `rmAugGraphSection`, and `X.U_ab.ι`.
3. Composes with `exists_rmLevelClosure_functionField_qExp` and applies
   `geometricallyConnected_genericFiber_of_functionField_qExp` to conclude
   `GeometricallyConnected` of the generic fiber of `rmMinCompactAugBase`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section GeometricallyConnectedGenericFiber

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [IsTotallyReal F] in
/-- Unit `ζ_{M'} ∈ O_glob(M_T, M, m)ˣ` lifting `zetaLevelComplex' P e n r i` whenever
`Nat.card (RMLevelIndex P e (r^i * (r * r * n))) ∣ M`. -/
theorem exists_zetaLevelComplex'_in_oGlob (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r i : ℕ)
    (M m : ℕ) [NeZero M] [NeZero m] [Finite (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    (hdvd : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ∣ M) :
    let M_T := Nat.card (RMLevelIndex P e (r * r * n))
    let D := M_T * M * m
    have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero Nat.card_pos.ne' (NeZero.ne M)) (NeZero.ne m)
    ∃ ζ' : (OGlob M_T M m)ˣ,
      cycAwayComplexHom (M * m) D hD ζ' = (zetaLevelComplex' P e n r i : ℂ) := by
  intro M_T D hD
  let K := CyclotomicField (M * m) ℚ
  have : NeZero (M * m) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne m)⟩
  have : NeZero ((M * m : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne (M * m))⟩
  have : IsCyclotomicExtension {M * m} ℚ K := CyclotomicField.isCyclotomicExtension (M * m) ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton (M * m)) (NeZero.ne (M * m))
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ (M * m) - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne (M * m)), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  have hζO_pow : ζO ^ (M * m) = 1 :=
    Subtype.ext ((map_pow (algebraMap (𝓞 K) K) ζO (M * m)).trans hζ.pow_eq_one)
  let ζO_u : (𝓞 K)ˣ :=
    ⟨ζO, ζO ^ (M * m - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne (M * m))), hζO_pow],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne (M * m))), hζO_pow]⟩
  let ιL := cyclotomicComplexAlgHom (M * m)
  have hζC : IsPrimitiveRoot (ιL ((ζO_u : 𝓞 K) : K)) (M * m) :=
    hζ.map_of_injective ιL.toRingHom.injective
  let M' := Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have hpow' : (zetaLevelComplex' P e n r i : ℂ) ^ M' = 1 := by
    dsimp only [zetaLevelComplex', M']
    rw [Units.val_mk0, ← Complex.exp_natCast_mul]
    have hM'0 : (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [mul_div_cancel₀ _ hM'0, Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := hdvd
  have hpowMm : (zetaLevelComplex' P e n r i : ℂ) ^ (M * m) = 1 := by
    rw [hq, mul_assoc, pow_mul, hpow', one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hpowMm
  let alg : 𝓞 K →+* OGlob M_T M m := algebraMap _ _
  refine ⟨Units.map alg.toMonoidHom (ζO_u ^ a), ?_⟩
  change cycAwayComplexHom (M * m) D hD (alg ((ζO_u ^ a : (𝓞 K)ˣ) : 𝓞 K)) = _
  rw [cycAwayComplexHom, RingHom.comp_apply,
    show (alg _ : CycAway (M * m) D) = algebraMap (𝓞 K) (CycAway (M * m) D) _ from rfl,
    awayLift_algebraMap (m := M * m) D hD]
  push_cast; rw [map_pow]; exact ha

/-- A dominant morphism `f : Spec (.of L) ⟶ Y` from a field spectrum into an integral scheme induces
a compatible function-field morphism `Y.functionField ⟶ .of L`. -/
private theorem exists_functionField_hom_of_dominant_Spec {L : Type} [Field L]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (f : Spec (.of L) ⟶ Y) [IsDominant f] :
    ∃ ψ : Y.functionField ⟶ CommRingCat.of L,
      Spec.map ψ ≫ Y.fromSpecStalk (genericPoint Y) = f := by
  have hgen : f (IsLocalRing.closedPoint L) = genericPoint Y := by
    have hpt : (IsLocalRing.closedPoint L : Spec (.of L)) = genericPoint (Spec (.of L)) :=
      @Subsingleton.elim (PrimeSpectrum L) inferInstance _ _
    rw [hpt]; exact f.genericPoint_eq_of_isDominant
  let ψ : Y.functionField ⟶ CommRingCat.of L :=
    Y.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ Scheme.stalkClosedPointTo f
  refine ⟨ψ, ?_⟩
  dsimp only [ψ, Scheme.stalkClosedPointTo]
  rw [Spec.map_comp_assoc, Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    show Spec.map (f.stalkMap (IsLocalRing.closedPoint L)) ≫ Y.fromSpecStalk (f (IsLocalRing.closedPoint L)) =
      (Spec (.of L)).fromSpecStalk (IsLocalRing.closedPoint L) ≫ f from Scheme.SpecMap_stalkMap_fromSpecStalk f,
    ← Spec_stalkClosedPointIso, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- An open immersion `j : U ⟶ Z` between integral schemes induces a compatible function-field
isomorphism `Z.functionField ≅ U.functionField`. -/
private theorem exists_functionField_iso_of_isOpenImmersion {U Z : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Z] (j : U ⟶ Z) [IsOpenImmersion j] :
    ∃ e : Z.functionField ≅ U.functionField,
      Spec.map e.hom ≫ Z.fromSpecStalk (genericPoint Z) = U.fromSpecStalk (genericPoint U) ≫ j := by
  have hgen : j (genericPoint U) = genericPoint Z := genericPoint_eq_of_isOpenImmersion j
  let e_sp : Z.functionField ≅ Z.presheaf.stalk (j (genericPoint U)) :=
    { hom := Z.presheaf.stalkSpecializes (specializes_of_eq hgen)
      inv := Z.presheaf.stalkSpecializes (specializes_of_eq hgen.symm)
      hom_inv_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl]
      inv_hom_id := by rw [TopCat.Presheaf.stalkSpecializes_comp, TopCat.Presheaf.stalkSpecializes_refl] }
  let e : Z.functionField ≅ U.functionField := e_sp ≪≫ asIso (j.stalkMap (genericPoint U))
  refine ⟨e, ?_⟩
  change Spec.map (Z.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ j.stalkMap (genericPoint U)) ≫ _ = _
  rw [Spec.map_comp_assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

/-- Unconditional geometric connectedness of the generic fiber of `rmMinCompactAug` over any
`O` with injective `ιO : O →+* ℂ` and lifted `ζ' : Oˣ` for `zetaLevelComplex' P e n r i`. -/
theorem geometricallyConnected_rmMinCompactAug_genericFiber_general
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsDomain O] [CharZero O] [IsNoetherianRing O] [Countable O]
    {ιO : O →+* ℂ} (hιO : Function.Injective ιO)
    (ζ' : Oˣ) (hζ' : ιO ζ' = zetaLevelComplex' P e n r i)
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) :
    GeometricallyConnected (pullback.snd (rmMinCompactAugBase X C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  let D := rmAugMinCompactData X C_aug
  let Y_O := rmMinCompactAug X C_aug
  have : AlgebraicGeometry.IsIntegral C.scheme.left := isIntegral_rmLevelClosure C
  have : AlgebraicGeometry.IsIntegral C_aug.scheme.left := isIntegral_rmAugLevelClosure X C_aug
  have : AlgebraicGeometry.IsIntegral Y_O := isIntegral_rmMinCompactAug X C_aug
  have : Nonempty X.U_ab := ⟨⟨X.U_ab.ι (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ)), by
    have h := Set.mem_range_self (f := X.U_ab.ι) (X.ηU X.τ₀ (IsLocalRing.closedPoint ℂ))
    rwa [Scheme.Opens.range_ι] at h⟩⟩
  have : AlgebraicGeometry.IsIntegral X.U_ab.toScheme := isIntegral_of_isOpenImmersion X.U_ab.ι
  have : IsProper C_aug.scheme.hom := isProper_rmAugLevelClosure C_aug
  have : IsLocallyNoetherian C_aug.scheme.left := LocallyOfFiniteType.isLocallyNoetherian C_aug.scheme.hom
  have : QuasiCompact D.genMap := inferInstance
  have : QuasiSeparated D.genMap := inferInstance
  let f_norm : Spec (.of C_aug.scheme.left.functionField) ⟶ Y_O := D.genMap.toNormalization
  have : IsDominant f_norm := inferInstanceAs (IsDominant D.genMap.toNormalization)
  obtain ⟨ψ₁, hψ₁⟩ := exists_functionField_hom_of_dominant_Spec f_norm
  have hgraph_eq : rmAugGraphSection X C_aug = (rmAugOpenAbelianIso X C_aug).inv ≫ (rmAugOpenAbelianLocus X C_aug).ι :=
    (IsOpenImmersion.lift_fac _ _ _).symm
  have : IsOpenImmersion (rmAugGraphSection X C_aug) := by rw [hgraph_eq]; infer_instance
  obtain ⟨e₂, he₂⟩ := exists_functionField_iso_of_isOpenImmersion (rmAugGraphSection X C_aug)
  obtain ⟨e₃, he₃⟩ := exists_functionField_iso_of_isOpenImmersion X.U_ab.ι
  obtain ⟨φO_C, qExp_C, hφO_C, hqExp_C⟩ := exists_rmLevelClosure_functionField_qExp hιO ζ' hζ' C
  let ψ : Y_O.functionField ⟶ C.scheme.left.functionField := ψ₁ ≫ e₂.hom ≫ e₃.inv
  have hψ_base : Spec.map ψ ≫ Y_O.fromSpecStalk (genericPoint Y_O) ≫ rmMinCompactAugBase X C_aug =
      C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫ C.scheme.hom := by
    have h1 : f_norm ≫ rmMinCompactAugBase X C_aug =
        C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) ≫ C_aug.scheme.hom := by
      have hassoc : f_norm ≫ rmMinCompactAugBase X C_aug =
          (D.genMap.toNormalization ≫ D.genMap.fromNormalization) ≫ C0.scheme.hom :=
        (Category.assoc D.genMap.toNormalization D.genMap.fromNormalization C0.scheme.hom).symm
      rw [hassoc, D.genMap.toNormalization_fromNormalization]
      change (C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) ≫
        (rmAugProjNull C_aug).left) ≫ C0.scheme.hom = _
      rw [Category.assoc, Over.w (rmAugProjNull C_aug)]
    have h2 : rmAugGraphSection X C_aug ≫ C_aug.scheme.hom = X.U_ab.ι ≫ C.scheme.hom := by
      rw [← Over.w (rmAugProj1 C_aug), ← Category.assoc, rmAugGraphSection_comp_proj1]
    calc Spec.map ψ ≫ Y_O.fromSpecStalk (genericPoint Y_O) ≫ rmMinCompactAugBase X C_aug
        = Spec.map e₃.inv ≫ Spec.map e₂.hom ≫ (Spec.map ψ₁ ≫ Y_O.fromSpecStalk (genericPoint Y_O)) ≫
            rmMinCompactAugBase X C_aug := by rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Category.assoc]
      _ = Spec.map e₃.inv ≫ Spec.map e₂.hom ≫ C_aug.scheme.left.fromSpecStalk (genericPoint C_aug.scheme.left) ≫
            C_aug.scheme.hom := by rw [hψ₁, h1]
      _ = Spec.map e₃.inv ≫ X.U_ab.toScheme.fromSpecStalk (genericPoint X.U_ab.toScheme) ≫
            rmAugGraphSection X C_aug ≫ C_aug.scheme.hom := by rw [← Category.assoc (Spec.map e₂.hom), he₂, Category.assoc]
      _ = Spec.map e₃.inv ≫ (X.U_ab.toScheme.fromSpecStalk (genericPoint X.U_ab.toScheme) ≫ X.U_ab.ι) ≫
            C.scheme.hom := by rw [h2, Category.assoc]
      _ = Spec.map e₃.inv ≫ Spec.map e₃.hom ≫ C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫
            C.scheme.hom := by rw [← he₃, Category.assoc]
      _ = C.scheme.left.fromSpecStalk (genericPoint C.scheme.left) ≫ C.scheme.hom := by
          rw [← Category.assoc (Spec.map e₃.inv), ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
  let φO_Y : O →+* Y_O.functionField :=
    (Scheme.Spec.preimage (Y_O.fromSpecStalk (genericPoint Y_O) ≫ rmMinCompactAugBase X C_aug)).unop.hom
  have hφO_Y_spec : Spec.map (CommRingCat.ofHom φO_Y) =
      Y_O.fromSpecStalk (genericPoint Y_O) ≫ rmMinCompactAugBase X C_aug :=
    Scheme.Spec.map_preimage _
  have hψ_φO : ψ.hom.comp φO_Y = φO_C := by
    have hsp : Spec.map (CommRingCat.ofHom (ψ.hom.comp φO_Y)) = Spec.map (CommRingCat.ofHom φO_C) := by
      change Spec.map (CommRingCat.ofHom φO_Y ≫ ψ) = _
      rw [Spec.map_comp, hφO_Y_spec, hψ_base, hφO_C]
    exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective hsp))
  let M_lev := rmLevelLiftQLattice P he hn hr i
  let : IsDomain (FormalQSeries F M_lev (FractionRing O)) := isDomain_formalQSeries
  let qExp_Y : Y_O.functionField →+* FractionRing (FormalQSeries F M_lev (FractionRing O)) :=
    qExp_C.comp ψ.hom
  have hqExp_Y_O (o : O) : qExp_Y (φO_Y o) =
      algebraMap (FormalQSeries F M_lev (FractionRing O)) _
        (FormalQSeries.constHom (algebraMap O (FractionRing O) o)) := by
    change qExp_C ((ψ.hom.comp φO_Y) o) = _; rw [hψ_φO]; exact hqExp_C o
  have hφO_Y_inj : Function.Injective φO_Y := fun a b hab ↦ by
    have h1 := congrArg qExp_Y hab
    rw [hqExp_Y_O, hqExp_Y_O] at h1
    have h2 : FormalQSeries.constHom (M := M_lev) (algebraMap O (FractionRing O) a) =
        FormalQSeries.constHom (M := M_lev) (algebraMap O (FractionRing O) b) :=
      IsFractionRing.injective (FormalQSeries F M_lev (FractionRing O)) _ h1
    have h3 : algebraMap O (FractionRing O) a = algebraMap O (FractionRing O) b := by
      have hc := congrArg (fun f : FormalQSeries F M_lev (FractionRing O) ↦ f.coeff (PosSupport.zero M_lev)) h2
      classical
      change (if PosSupport.zero M_lev = PosSupport.zero M_lev then algebraMap O (FractionRing O) a else 0) =
        (if PosSupport.zero M_lev = PosSupport.zero M_lev then algebraMap O (FractionRing O) b else 0) at hc
      simpa using hc
    exact IsFractionRing.injective O (FractionRing O) h3
  let φK_Y : FractionRing O →+* Y_O.functionField := IsFractionRing.lift hφO_Y_inj
  have hφK_comm : Spec.map (CommRingCat.ofHom φK_Y) ≫
      Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))) =
      Y_O.fromSpecStalk (genericPoint Y_O) ≫ rmMinCompactAugBase X C_aug := by
    rw [← Spec.map_comp, ← hφO_Y_spec]
    congr 1; apply CommRingCat.hom_ext; ext o
    exact IsFractionRing.lift_algebraMap hφO_Y_inj o
  have hqExp_Y_K (c : FractionRing O) : qExp_Y (φK_Y c) =
      algebraMap (FormalQSeries F M_lev (FractionRing O)) _ (FormalQSeries.constHom c) := by
    let φ_Q : FractionRing O →+* FractionRing (FormalQSeries F M_lev (FractionRing O)) :=
      (algebraMap (FormalQSeries F M_lev (FractionRing O)) _).comp FormalQSeries.constHom
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) c
    rw [map_div₀, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
      hqExp_Y_O, hqExp_Y_O]
    exact (map_div₀ φ_Q _ _).symm
  exact geometricallyConnected_genericFiber_of_functionField_qExp
    (rmMinCompactAugBase X C_aug) M_lev φK_Y hφK_comm qExp_Y hqExp_Y_K

/-- Unconditional geometric connectedness (`hgc`, Gap C1) for `mkS7ComponentGlobalLocal P p m_aux hpm`. -/
theorem geometricallyConnected_rmMinCompactAug_genericFiber
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (p m_aux : ℕ) [Fact p.Prime] [NeZero m_aux]
    (hpm : ¬ p ∣ m_aux) :
    let C := mkS7ComponentGlobalLocal P p m_aux hpm
    let O := OGlob (Nat.card (RMLevelIndex P C.e (C.r * C.r * 1))) C.M m_aux
    letI : IsDomain O := isDomain_cycAway (C.M * m_aux) _
    letI : IsNoetherianRing O := isNoetherianRing_cycAway (C.M * m_aux) _
    GeometricallyConnected (pullback.snd (rmMinCompactAugBase C.G.X C.G.C_aug)
      (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O))))) := by
  let C := mkS7ComponentGlobalLocal P p m_aux hpm
  let M_T := Nat.card (RMLevelIndex P C.e (C.r * C.r * 1))
  let O := OGlob M_T C.M m_aux
  let : IsDomain O := isDomain_cycAway (C.M * m_aux) _
  let : IsNoetherianRing O := isNoetherianRing_cycAway (C.M * m_aux) _
  let : Countable O := countable_cycAway (C.M * m_aux) _
  have : CharZero O := charZero_cycAway (C.M * m_aux) _ (NeZero.ne _)
  have hιO : Function.Injective (cycAwayComplexHom (C.M * m_aux) (M_T * C.M * m_aux) (NeZero.ne _)) :=
    cycAwayComplexHom_injective _ _ (NeZero.ne _)
  obtain ⟨ζ', hζ'⟩ := exists_zetaLevelComplex'_in_oGlob P C.e 1 C.r C.i C.M m_aux C.hM_dvd_lev
  exact geometricallyConnected_rmMinCompactAug_genericFiber_general hιO ζ' hζ' C.G.X C.G.C_aug

end GeometricallyConnectedGenericFiber

end Lib.HilbertModularForms.Silliman.ConstTerm
