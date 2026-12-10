module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetDyadic
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Etale.IndEtale

/-!
# Base-Change Tensor Identification and Function-Field Isomorphism

Constructs:
- `baseChangeTensorEquiv : yOneBaseRing S N ≃+* (S ⊗[O] yOneBaseRing O N)` for base change `O →+* S`,
- `baseChangeYOneRingHom_frac_injective`,
- `baseChangeFracIso : xOneField O M' ≃+* xOneField (FractionRing O) M'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section BaseChangeTensor

private lemma specMap_appTop_eq {X : Scheme.{0}} [IsAffine X] {R : Type} [CommRing R]
    (f : X ⟶ Spec (.of R)) :
    X.isoSpec.inv ≫ f =
      Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) := by
  have hnat := Scheme.isoSpec_hom_naturality f
  have hsp : (Spec (.of R)).isoSpec.hom ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 _ := by
    change (Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv = 𝟙 _
    simp
  calc X.isoSpec.inv ≫ f
      = X.isoSpec.inv ≫ (f ≫ (Spec (.of R)).isoSpec.hom ≫
          Spec.map (Scheme.ΓSpecIso (.of R)).inv) := by
        rw [hsp, Category.comp_id]
    _ = (X.isoSpec.inv ≫ (f ≫ (Spec (.of R)).isoSpec.hom)) ≫
          Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
        simp only [Category.assoc]
    _ = (X.isoSpec.inv ≫ X.isoSpec.hom) ≫
          Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
        rw [← hnat]; simp only [Category.assoc]
    _ = Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) := by
        rw [Iso.inv_hom_id, Category.id_comp, ← Spec.map_comp]

lemma baseChange_isPullback_spec {O S : Type} [CommRing O] [CommRing S] [Algebra O S]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hNO : IsUnit (N : O)) (hNS : IsUnit (N : S)) :
    let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
    IsPullback (Spec.map (CommRingCat.ofHom (baseToYOneRingHom S N)))
      (Spec.map (CommRingCat.ofHom (baseChangeYOneRingHom (algebraMap O S) hN)))
      (Spec.map (CommRingCat.ofHom (algebraMap O S)))
      (Spec.map (CommRingCat.ofHom (algebraMap O (yOneBaseRing O N)))) := by
  let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
  let Y_O := (EllObj.yOne (Spec (.of O)) N).base
  let Y_S := (EllObj.yOne (Spec (.of S)) N).base
  have _ : IsAffine Y_O := EllObj.isAffine_yOne_base _ N (spec_residueField_ne_zero_of_isUnit hNO)
  have _ : IsAffine Y_S := EllObj.isAffine_yOne_base _ N (spec_residueField_ne_zero_of_isUnit hNS)
  have hp := yOne_isPullback_of_ringHom (algebraMap O S) hN
  let p := (yOneBaseIsoProd (Spec (.of S)) hN).inv ≫
    Limits.prod.map (Spec.map (CommRingCat.ofHom (algebraMap O S))) (𝟙 (UniversalTate.yOne.{0} N)) ≫
    (yOneBaseIsoProd (Spec (.of O)) hN).hom
  have hSO : (EllObj.yOne (Spec (.of O)) N).base.isoSpec.inv ≫
      (EllObj.yOne (Spec (.of O)) N).structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap O (yOneBaseRing O N))) :=
    specMap_appTop_eq (EllObj.yOne (Spec (.of O)) N).structureMap
  have hSS : (EllObj.yOne (Spec (.of S)) N).base.isoSpec.inv ≫
      (EllObj.yOne (Spec (.of S)) N).structureMap =
      Spec.map (CommRingCat.ofHom (baseToYOneRingHom S N)) :=
    specMap_appTop_eq (EllObj.yOne (Spec (.of S)) N).structureMap
  have hp_spec : Y_S.isoSpec.inv ≫ p ≫ Y_O.isoSpec.hom =
      Spec.map (CommRingCat.ofHom (baseChangeYOneRingHom (algebraMap O S) hN)) := by
    have hnat := Scheme.isoSpec_hom_naturality p
    rw [← hnat, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]; rfl
  refine IsPullback.of_iso hp.flip Y_S.isoSpec (Iso.refl _) Y_O.isoSpec (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [← hSS, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Iso.refl_hom, Category.comp_id]
  · calc p ≫ Y_O.isoSpec.hom
        = (Y_S.isoSpec.hom ≫ Y_S.isoSpec.inv) ≫ p ≫ Y_O.isoSpec.hom := by
          rw [Iso.hom_inv_id, Category.id_comp]
      _ = Y_S.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (baseChangeYOneRingHom (algebraMap O S) hN)) := by
          rw [Category.assoc, hp_spec]
  · simp
  · rw [← hSO, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Iso.refl_hom, Category.comp_id]

/-- Base change of `Y₁(N)` induces `yOneBaseRing S N ≃+* S ⊗[O] yOneBaseRing O N`. -/
def baseChangeTensorEquiv {O S : Type} [CommRing O] [CommRing S] [Algebra O S]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hNO : IsUnit (N : O)) (hNS : IsUnit (N : S)) :
    let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
    yOneBaseRing S N ≃+* (S ⊗[O] yOneBaseRing O N) :=
  let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
  let hp_iso := baseChange_isPullback_spec (O := O) (S := S) hN hNO hNS
  let isoSpec : Spec (.of (yOneBaseRing S N)) ≅ Spec (.of (S ⊗[O] yOneBaseRing O N)) :=
    hp_iso.isoPullback ≪≫ pullbackSpecIso O S (yOneBaseRing O N)
  ((Scheme.Spec.preimageIso isoSpec).unop.symm).commRingCatIsoToRingEquiv

lemma baseChangeTensorEquiv_symm_tmul_left {O S : Type} [CommRing O] [CommRing S] [Algebra O S]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hNO : IsUnit (N : O)) (hNS : IsUnit (N : S)) (s : S) :
    let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
    (baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm (s ⊗ₜ[O] 1) =
      baseToYOneRingHom S N s := by
  let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
  let hp_iso := baseChange_isPullback_spec (O := O) (S := S) hN hNO hNS
  let isoSpec : Spec (.of (yOneBaseRing S N)) ≅ Spec (.of (S ⊗[O] yOneBaseRing O N)) :=
    hp_iso.isoPullback ≪≫ pullbackSpecIso O S (yOneBaseRing O N)
  have hhom : Spec.map (CommRingCat.ofHom
      (baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom) = isoSpec.hom := by
    change Scheme.Spec.map (Scheme.Spec.preimage isoSpec.hom) = isoSpec.hom
    exact Scheme.Spec.map_preimage isoSpec.hom
  have hcomp : Spec.map (CommRingCat.ofHom
      ((baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom.comp
        Algebra.TensorProduct.includeLeftRingHom)) =
      Spec.map (CommRingCat.ofHom (baseToYOneRingHom S N)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hhom]
    dsimp only [isoSpec, Iso.trans_hom]
    rw [Category.assoc, pullbackSpecIso_hom_fst, hp_iso.isoPullback_hom_fst]
  have hinj : CommRingCat.ofHom ((baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom.comp
      Algebra.TensorProduct.includeLeftRingHom) = CommRingCat.ofHom (baseToYOneRingHom S N) :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hcomp)
  exact congrArg (fun f ↦ f.hom s) hinj

lemma baseChangeTensorEquiv_symm_tmul_right {O S : Type} [CommRing O] [CommRing S] [Algebra O S]
    {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hNO : IsUnit (N : O)) (hNS : IsUnit (N : S))
    (y : yOneBaseRing O N) :
    let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
    (baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm (1 ⊗ₜ[O] y) =
      baseChangeYOneRingHom (algebraMap O S) hN y := by
  let _ : Algebra O (yOneBaseRing O N) := (baseToYOneRingHom O N).toAlgebra
  let hp_iso := baseChange_isPullback_spec (O := O) (S := S) hN hNO hNS
  let isoSpec : Spec (.of (yOneBaseRing S N)) ≅ Spec (.of (S ⊗[O] yOneBaseRing O N)) :=
    hp_iso.isoPullback ≪≫ pullbackSpecIso O S (yOneBaseRing O N)
  have hhom : Spec.map (CommRingCat.ofHom
      (baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom) = isoSpec.hom := by
    change Scheme.Spec.map (Scheme.Spec.preimage isoSpec.hom) = isoSpec.hom
    exact Scheme.Spec.map_preimage isoSpec.hom
  have hcomp : Spec.map (CommRingCat.ofHom
      ((baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := O) (A := S)
          (B := yOneBaseRing O N)).toRingHom)) =
      Spec.map (CommRingCat.ofHom (baseChangeYOneRingHom (algebraMap O S) hN)) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, hhom]
    dsimp only [isoSpec, Iso.trans_hom]
    rw [Category.assoc, AlgHom.toRingHom_eq_coe, pullbackSpecIso_hom_snd, hp_iso.isoPullback_hom_snd]
  have hinj : CommRingCat.ofHom ((baseChangeTensorEquiv (O := O) (S := S) hN hNO hNS).symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := O) (A := S)
        (B := yOneBaseRing O N)).toRingHom) =
      CommRingCat.ofHom (baseChangeYOneRingHom (algebraMap O S) hN) :=
    Quiver.Hom.op_inj (Scheme.Spec.map_injective hcomp)
  exact congrArg (fun f ↦ f.hom y) hinj

end BaseChangeTensor

section FracBaseChange

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [Algebra ℤ_[2] O] [CharZero O]
variable {M' : ℕ} [NeZero M']

omit [IsDiscreteValuationRing O] in
lemma baseChangeYOneRingHom_frac_injective (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] :
    Function.Injective (baseChangeYOneRingHom (algebraMap O (FractionRing O)) hM'4) := by
  let K₀ := FractionRing O
  have hM'K : IsUnit (M' : K₀) := (Nat.cast_ne_zero.mpr (NeZero.ne M')).isUnit
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have h_inj_O : Function.Injective (baseToYOneRingHom O M') :=
    baseToYOneRingHom_injective O hM'4 hM'
  let e := baseChangeTensorEquiv (O := O) (S := K₀) hM'4 hM' hM'K
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro y hy
  by_contra hy0
  have hy_ten : (1 : K₀) ⊗ₜ[O] y = 0 := by
    rw [← e.apply_symm_apply ((1 : K₀) ⊗ₜ[O] y),
      baseChangeTensorEquiv_symm_tmul_right (O := O) (S := K₀) hM'4 hM' hM'K y, hy, map_zero]
  let f : O →ₗ[O] yOneBaseRing O M' := LinearMap.toSpanSingleton O (yOneBaseRing O M') y
  have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦ by
    have hsub : baseToYOneRingHom O M' (r₁ - r₂) * y = 0 := by
      change (r₁ - r₂) • y = 0
      change f (r₁ - r₂) = 0
      rw [map_sub, hr, sub_self]
    exact sub_eq_zero.mp (h_inj_O (((mul_eq_zero.mp hsub).resolve_right hy0).trans (map_zero _).symm))
  have _ : Module.Flat O K₀ := inferInstance
  have hfl_inj : Function.Injective (f.lTensor K₀) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf_inj
  have h0 : (f.lTensor K₀) ((1 : K₀) ⊗ₜ[O] (1 : O)) = (f.lTensor K₀) 0 := by
    rw [map_zero, LinearMap.lTensor_tmul]
    simpa [f] using hy_ten
  have h10 : (1 : K₀) ⊗ₜ[O] (1 : O) = 0 := hfl_inj h0
  have h1 : (1 : K₀) = 0 := by
    have := congrArg (TensorProduct.rid O K₀) h10
    simp at this
  exact one_ne_zero h1

omit [IsDiscreteValuationRing O] [Algebra ℤ_[2] O] in
lemma baseChangeYOne_clear_denom (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (z : yOneBaseRing (FractionRing O) M') :
    ∃ (c : O) (_ : c ≠ 0) (y : yOneBaseRing O M'),
      baseToYOneRingHom (FractionRing O) M' (algebraMap O (FractionRing O) c) * z =
        baseChangeYOneRingHom (algebraMap O (FractionRing O)) hM'4 y := by
  let K₀ := FractionRing O
  have hM'K : IsUnit (M' : K₀) := (Nat.cast_ne_zero.mpr (NeZero.ne M')).isUnit
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let e := baseChangeTensorEquiv (O := O) (S := K₀) hM'4 hM' hM'K
  suffices h : ∀ t : K₀ ⊗[O] yOneBaseRing O M', ∃ (c : O) (_ : c ≠ 0) (y : yOneBaseRing O M'),
      baseToYOneRingHom K₀ M' (algebraMap O K₀ c) * e.symm t =
        baseChangeYOneRingHom (algebraMap O K₀) hM'4 y by
    obtain ⟨c, hc, y, hy⟩ := h (e z)
    rw [e.symm_apply_apply] at hy
    exact ⟨c, hc, y, hy⟩
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul s y =>
    obtain ⟨a, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := O) s
    have hc0 : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc
    refine ⟨c, hc0, a • y, ?_⟩
    have hcK : algebraMap O K₀ c ≠ 0 :=
      (map_ne_zero_iff (algebraMap O K₀) (IsFractionRing.injective O K₀)).mpr hc0
    have hmul : baseToYOneRingHom K₀ M' (algebraMap O K₀ c) *
        e.symm ((algebraMap O K₀ a / algebraMap O K₀ c) ⊗ₜ[O] y) =
        e.symm (algebraMap O K₀ a ⊗ₜ[O] y) := by
      rw [← baseChangeTensorEquiv_symm_tmul_left (O := O) (S := K₀) hM'4 hM' hM'K, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_div_cancel₀ _ hcK]
    rw [hmul]
    have hsm : algebraMap O K₀ a ⊗ₜ[O] y = (1 : K₀) ⊗ₜ[O] (a • y) := by
      calc algebraMap O K₀ a ⊗ₜ[O] y
          = (a • (1 : K₀)) ⊗ₜ[O] y := by rw [Algebra.smul_def, mul_one]
        _ = (1 : K₀) ⊗ₜ[O] (a • y) := TensorProduct.smul_tmul a 1 y
    rw [hsm]
    exact baseChangeTensorEquiv_symm_tmul_right (O := O) (S := K₀) hM'4 hM' hM'K (a • y)
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨c₁, hc₁, y₁, hy₁⟩ := ih₁
    obtain ⟨c₂, hc₂, y₂, hy₂⟩ := ih₂
    refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, c₂ • y₁ + c₁ • y₂, ?_⟩
    have hs₁ : baseChangeYOneRingHom (algebraMap O K₀) hM'4 (c₂ • y₁) =
        baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) *
          baseChangeYOneRingHom (algebraMap O K₀) hM'4 y₁ := by
      change baseChangeYOneRingHom (algebraMap O K₀) hM'4 (baseToYOneRingHom O M' c₂ * y₁) = _
      rw [map_mul, baseChangeYOneRingHom_comp_base]
    have hs₂ : baseChangeYOneRingHom (algebraMap O K₀) hM'4 (c₁ • y₂) =
        baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) *
          baseChangeYOneRingHom (algebraMap O K₀) hM'4 y₂ := by
      change baseChangeYOneRingHom (algebraMap O K₀) hM'4 (baseToYOneRingHom O M' c₁ * y₂) = _
      rw [map_mul, baseChangeYOneRingHom_comp_base]
    calc baseToYOneRingHom K₀ M' (algebraMap O K₀ (c₁ * c₂)) * e.symm (t₁ + t₂)
        = baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) *
            (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) * e.symm t₁) +
          baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) *
            (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) * e.symm t₂) := by
          rw [map_mul, map_mul, map_add, mul_add]; ring
      _ = baseChangeYOneRingHom (algebraMap O K₀) hM'4 (c₂ • y₁ + c₁ • y₂) := by
          rw [hy₁, hy₂, map_add, hs₁, hs₂]

omit [IsDiscreteValuationRing O] in
/-- Field isomorphism `xOneField O M' ≃+* xOneField (FractionRing O) M'`. -/
def baseChangeFracIso (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] :
    xOneField O M' ≃+* xOneField (FractionRing O) M' := by
  let K₀ := FractionRing O
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  let φ := baseChangeYOneRingHom (algebraMap O K₀) hM'4
  let g : yOneBaseRing O M' →+* xOneField K₀ M' :=
    (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M')).comp φ
  have hg : Function.Injective g :=
    (IsFractionRing.injective _ _).comp (baseChangeYOneRingHom_frac_injective O hM'4 hM')
  let toF : xOneField O M' →+* xOneField K₀ M' :=
    IsFractionRing.lift (A := yOneBaseRing O M') (K := xOneField O M') (g := g) hg
  have hsurj : Function.Surjective toF := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := yOneBaseRing K₀ M') x
    have hb0 : (b : yOneBaseRing K₀ M') ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    obtain ⟨c₁, hc₁, y₁, hy₁⟩ := baseChangeYOne_clear_denom O hM'4 hM' a
    obtain ⟨c₂, hc₂, y₂, hy₂⟩ := baseChangeYOne_clear_denom O hM'4 hM' b
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    have hb₁ : baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) ≠ 0 := by
      rw [← baseChangeYOneRingHom_comp_base (algebraMap O K₀) hM'4 c₁]
      intro h0
      have h1 : baseToYOneRingHom O M' c₁ = 0 :=
        baseChangeYOneRingHom_frac_injective O hM'4 hM' (h0.trans (map_zero _).symm)
      exact hc₁ (baseToYOneRingHom_injective O hM'4 hM' (h1.trans (map_zero _).symm))
    have hc₂_mul_b : baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) * b ≠ 0 := by
      refine mul_ne_zero ?_ hb0
      rw [← baseChangeYOneRingHom_comp_base (algebraMap O K₀) hM'4 c₂]
      intro h0
      have h1 : baseToYOneRingHom O M' c₂ = 0 :=
        baseChangeYOneRingHom_frac_injective O hM'4 hM' (h0.trans (map_zero _).symm)
      exact hc₂ (baseToYOneRingHom_injective O hM'4 hM' (h1.trans (map_zero _).symm))
    refine ⟨algebraMap (yOneBaseRing O M') (xOneField O M') (c₂ • y₁) /
        algebraMap (yOneBaseRing O M') (xOneField O M') (c₁ • y₂), ?_⟩
    rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    change g (c₂ • y₁) / g (c₁ • y₂) = _
    have hs₁ : φ (c₂ • y₁) = baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) *
        (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) * a) := by
      change φ (baseToYOneRingHom O M' c₂ * y₁) = _
      rw [map_mul, baseChangeYOneRingHom_comp_base (algebraMap O K₀) hM'4 c₂]; exact hy₁ ▸ rfl
    have hs₂ : φ (c₁ • y₂) = baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁) *
        (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂) * b) := by
      change φ (baseToYOneRingHom O M' c₁ * y₂) = _
      rw [map_mul, baseChangeYOneRingHom_comp_base (algebraMap O K₀) hM'4 c₁]; exact hy₂ ▸ rfl
    simp only [g, RingHom.comp_apply, hs₁, hs₂, map_mul]
    have hnz1 : (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M'))
        (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₁)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb₁
    have hnz2 : (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M'))
        (baseToYOneRingHom K₀ M' (algebraMap O K₀ c₂)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (fun h0 ↦ hc₂_mul_b (by rw [h0, zero_mul]))
    have hnzb : (algebraMap (yOneBaseRing K₀ M') (xOneField K₀ M')) b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hb0
    field_simp
  exact RingEquiv.ofBijective toF ⟨toF.injective, hsurj⟩

end FracBaseChange

end Lib.HilbertModularForms.Geometry.Classical.X1
