module

public import Lib.BrumerStark.ClassNumber.ChiNormRange
public import Lib.BrumerStark.ClassNumber.Lemma55
public import Lib.BrumerStark.ClassNumber.Lemma56Defs
public import Lib.BrumerStark.ClassNumber.RayClassExtInj
public import Lib.BrumerStark.ClassNumber.RayClassNormSurj
public import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.ClassQuotient
import Lib.BrumerStark.ClassNumber.ChiTensor
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.Ribet.RingBridge
import Mathlib.Algebra.Module.Injective
import Mathlib.GroupTheory.Index
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.Ideal.Over
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.AddCircle
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Card
import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Component
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Dasgupta–Kakde Lemma 5.6: Ray-Dual Cardinality Modulo `N_I`

Formalizes Dasgupta–Kakde (2023), Lemma 5.6:

* `componentNormCharSet O G G' I χ`: the set `{α : G →* Oˣ | α|_{G'} = χ ∧ ¬ I ≤ α.ker}`
  of characters in the `χ`-component nontrivial on `I`.
* `chiComponentModNormEquivCharGroupRing`: canonical `O`-algebra isomorphism
  `chiComponentModNorm O G G' χ I ≃ₐ[O] (componentNormCharSet O G G' I χ).charGroupRing`
  (DK Corollary 2.3).
* `card_rayDual_chiComponentModNorm_mul_fixedField`: CFT norm surjectivity + minus-part
  extension injectivity for `H / H^I` (totally ramified at `Σ_ℓ`), giving
  `#(R_I ⊗ Cl^T(H)^∨) * #(R_{H^I} ⊗ Cl^T(H^I)^∨) = #(R ⊗ Cl^T(H)^∨)`.
* `card_rayDual_chiComponentModNorm_eq` (DK Lemma 5.6) is in `Lemma56Main`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

section Helpers

private def rayClassRepT (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] (T : Finset (HeightOneSpectrum (𝓞 F))) :
    Representation ℤ (K ≃ₐ[F] K) (Additive (RayClassGroup (smoothingModulusT F K T))) where
  toFun σ := (rayClassAutT T σ).toAdditive.toIntLinearMap
  map_one' := LinearMap.ext fun x => by
    change Additive.ofMul (rayClassAutT T (1 : K ≃ₐ[F] K) (Additive.toMul x)) = x
    rw [rayClassAutT_one, MonoidHom.id_apply]; rfl
  map_mul' σ τ := LinearMap.ext fun x => by
    change Additive.ofMul (rayClassAutT T (σ * τ) (Additive.toMul x)) =
      Additive.ofMul (rayClassAutT T σ (rayClassAutT T τ (Additive.toMul x)))
    rw [rayClassAutT_mul, MonoidHom.comp_apply]

private lemma of_smul_asModuleEquiv {G M : Type*} [Monoid G] [AddCommGroup M]
    (ρ : Representation ℤ G M) (g : G) (x : ρ.asModule) :
    ρ.asModuleEquiv (MonoidAlgebra.of ℤ G g • x) = ρ g (ρ.asModuleEquiv x) := by
  rw [Representation.asModuleEquiv_map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]

private def contragredientRep {G K : Type} [CommGroup G] [AddCommGroup K]
    (ρ : Representation ℤ G K) : Representation ℤ G (K →+ AddCircle (1 : ℚ)) where
  toFun g := (AddMonoidHom.mk' (fun φ : K →+ AddCircle (1 : ℚ) =>
    φ.comp (ρ g⁻¹).toAddMonoidHom) (fun _ _ => rfl)).toIntLinearMap
  map_one' := by ext φ x; simp
  map_mul' g h := by ext φ x; simp [mul_inv_rev]

private lemma chiProj_lTensor_comm_rev {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G₁ G₂ : Type} [CommGroup G₁] [Fintype G₁] [CommGroup G₂] [Fintype G₂]
    (π : G₂ →* G₁) (G₂' : Subgroup G₂) [Fintype G₂'] (hG₂' : Nat.Coprime (Nat.card G₂') ℓ)
    (G₁' : Subgroup G₁) [Fintype G₁'] (hG₁' : Nat.Coprime (Nat.card G₁') ℓ)
    (eG' : G₂' ≃* G₁') (heG' : ∀ g : G₂', (eG' g : G₁) = π (g : G₂)) (χ₂ : G₂' →* Oˣ)
    (M₁ M₂ : Type*) [AddCommGroup M₁] [AddCommGroup M₂] [Module (MonoidAlgebra ℤ G₁) M₁]
    [Module (MonoidAlgebra ℤ G₂) M₂] (f : M₁ →+ M₂)
    (hf : ∀ (g : G₂) (m : M₁), f (MonoidAlgebra.of ℤ G₁ (π g) • m) = MonoidAlgebra.of ℤ G₂ g • f m)
    (x : O ⊗[ℤ] M₁) :
    f.toIntLinearMap.lTensor O (chiProj (ℓ := ℓ) O G₁' hG₁' (χ₂.comp eG'.symm.toMonoidHom) M₁ x) =
      chiProj (ℓ := ℓ) O G₂' hG₂' χ₂ M₂ (f.toIntLinearMap.lTensor O x) := by
  induction x using TensorProduct.inductionOn with
  | tmul o m =>
    rw [chiProj_tmul, map_sum, LinearMap.lTensor_tmul, chiProj_tmul]
    refine (Fintype.sum_equiv eG' _ _ fun g => ?_).symm
    rw [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap]
    have hinv : invCardG' (ℓ := ℓ) O G₁' hG₁' = invCardG' (ℓ := ℓ) O G₂' hG₂' := by
      unfold invCardG'; congr 1; apply Units.ext; simp [Fintype.card_congr eG'.toEquiv]
    change _ = (invCardG' (ℓ := ℓ) O G₁' hG₁' * ((χ₂.comp eG'.symm.toMonoidHom) (eG' g)⁻¹ : Oˣ) * o) ⊗ₜ[ℤ]
      f (MonoidAlgebra.of ℤ G₁ ((eG' g : G₁') : G₁) • m)
    rw [heG' g, hf (g : G₂) m, hinv, ← map_inv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, eG'.symm_apply_apply]
  | add _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

private lemma oTensorToPi_injective {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ_[ℓ] O) (p : ℕ)
    (X : Type) [AddCommGroup X] (hX : ∀ x : X, (ℓ ^ p) • x = 0) :
    Function.Injective (oTensorToPi (ℓ := ℓ) O b p X hX) := by
  let q := ℓ ^ p; let inv : (ι → X) →+ (O ⊗[ℤ] X) :=
    ⟨⟨fun f => ∑ i : ι, b i ⊗ₜ[ℤ] f i, by simp⟩, fun _ _ => by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  refine Function.HasLeftInverse.injective ⟨inv, fun z => ?_⟩
  induction z using TensorProduct.inductionOn with
  | tmul o' x =>
    simp only [inv, oTensorToPi, LinearMap.toAddMonoidHom_coe, TensorProduct.lift.tmul,
      LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    conv_rhs => rw [← b.sum_repr o', TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    let c := PadicInt.toZModPow p (b.repr o' i)
    have hc : (c.val : ℤ_[ℓ]) - b.repr o' i ∈ RingHom.ker (PadicInt.toZModPow p) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, sub_eq_zero, ZMod.natCast_zmod_val]
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hc; rcases hc with ⟨r, hr⟩
    have hrep : b.repr o' i = (c.val : ℤ_[ℓ]) - (q : ℤ_[ℓ]) * r := by simp only [q, Nat.cast_pow]; linear_combination -hr
    have hsmul : zmodSmul q X hX c x = c.val • x := by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, show ((c.val : ℕ) : ZMod q) = ((c.val : ℤ) : ZMod q) from by simp]
      unfold zmodSmul; rw [ZMod.lift_coe]; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, natCast_zsmul]; rfl
    have hqzero : (((q : ℤ_[ℓ]) * r) • b i) ⊗ₜ[ℤ] x = 0 := by
      rw [show ((q : ℤ_[ℓ]) * r) • b i = q • (r • b i) from by
        rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ] q], TensorProduct.smul_tmul, hX x, TensorProduct.tmul_zero]
    have hcz : (c.val : ℤ_[ℓ]) • b i = (c.val : ℤ) • b i := by simp only [Algebra.smul_def, map_natCast]
    rw [hsmul, hrep, sub_smul, TensorProduct.sub_tmul, hqzero, sub_zero, hcz, TensorProduct.smul_tmul, natCast_zsmul]
  | add _ _ ha hb => rw [map_add, map_add, ha, hb]

private lemma oTensorToPi_baseChange_gSMul {ℓ : ℕ} [Fact ℓ.Prime] (O : Type) [CommRing O] [Algebra ℤ_[ℓ] O]
    {G : Type} [CommGroup G] {ι : Type} (b : Module.Basis ι ℤ_[ℓ] O) (p : ℕ)
    (X : Type) [AddCommGroup X] [Module (MonoidAlgebra ℤ G) X] (hX : ∀ x : X, (ℓ ^ p) • x = 0)
    (g₀ : G) (z : O ⊗[ℤ] X) (i : ι) :
    oTensorToPi (ℓ := ℓ) O b p X hX (LinearMap.baseChange O (gSMul X g₀) z) i =
      gSMul X g₀ (oTensorToPi (ℓ := ℓ) O b p X hX z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul o x =>
    simp only [LinearMap.baseChange_tmul, oTensorToPi, LinearMap.toAddMonoidHom_coe,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
    set d := PadicInt.toZModPow p (b.repr o i)
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective d; rw [← hn]; simp only [zmodSmul, ZMod.lift_coe]
    change (n • AddMonoidHom.id X) (gSMul X g₀ x) = gSMul X g₀ ((n • AddMonoidHom.id X) x); simp
  | add _ _ ha hb => simp only [map_add, Pi.add_apply, ha, hb]

end Helpers

section Lemma56

variable {ℓ : ℕ} [Fact ℓ.Prime] (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

private lemma rayClassNormTower_fixedField_surjective_of_sigmaEll
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F H Sram)
    (G' I : Subgroup (H ≃ₐ[F] H)) (hSig_nonempty : (sigmaEll F H Sram G').Nonempty)
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
    Function.Surjective (rayClassNormTower F H (IntermediateField.fixedField I) D.T) := by
  classical
  obtain ⟨v, hv⟩ := hSig_nonempty
  obtain ⟨⟨Q₀, hQ₀p, hQ₀lo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
  exact rayClassNormTower_fixedField_surjective F H D.T I w (hI_inertia v hv w hQ₀lo)
    fun v' hv'T hw' => (hSram v).mp (Finset.mem_filter.mp hv).1
      (D.hram v (HeightOneSpectrum.ext (hQ₀lo.over.trans hw'.over.symm) ▸ D.hT_ℓ v' hv'T))

/-- When `H / H^I` is totally ramified at some prime above `v₀ ∈ Σ_ℓ` (disjoint from `T`),
the ray-class norm `Cl^T(H) → Cl^T(H^I)` is surjective and extension `Cl^T(H^I)_ℓ⁻ → Cl^T(H)_ℓ⁻`
is injective, yielding the exact cardinality relation
`#(R_I ⊗ Cl^T(H)^∨) * #(R_{H^I} ⊗ Cl^T(H^I)^∨) = #(R ⊗ Cl^T(H)^∨)` (DK Lemma 5.6, eqs. (72)–(76)). -/
theorem card_rayDual_chiComponentModNorm_mul_fixedField
    (D : DKSData ℓ F H) (Sram : Finset (HeightOneSpectrum (𝓞 F)))
    (hSram : IsRamifiedPrimeSet F H Sram)
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [HasEnoughRootsOfUnity O (Monoid.exponent (H ≃ₐ[F] H))]
    (G' : Subgroup (H ≃ₐ[F] H)) (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (χ : G' →* Oˣ) (hχ_faithful : Function.Injective χ)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (I : Subgroup (H ≃ₐ[F] H)) (hI_ne : I ≠ ⊥) (hI_ell : IsPGroup ℓ I)
    (hSig_nonempty : (sigmaEll F H Sram G').Nonempty)
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H)) :
    letI : NumberField (IntermediateField.fixedField I) := NumberField.of_intermediateField _
    letI : IsAbelianGalois F (IntermediateField.fixedField I) := IsAbelianGalois.tower_bot F _ H
    let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (IntermediateField.fixedField I)
    let eG' := primeToEllMapFixedFieldEquiv F H G' hG'_coprime I hI_ell
    let χ_I : G'.map π →* Oˣ := χ.comp eG'.symm.toMonoidHom
    let R := chiComponent O (H ≃ₐ[F] H) G' χ
    let R_I := chiComponentModNorm O (H ≃ₐ[F] H) G' χ I
    let R_sub := chiComponent O (IntermediateField.fixedField I ≃ₐ[F] IntermediateField.fixedField I)
      (G'.map π) χ_I
    Nat.card (R_I ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T) *
      Nat.card (R_sub ⊗[MonoidAlgebra ℤ (IntermediateField.fixedField I ≃ₐ[F] IntermediateField.fixedField I)]
        tauCetiRayDualModuleT F (IntermediateField.fixedField I) D.T) =
      Nat.card (R ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T) := by
  classical
  let _ := hI_ne; let _ := hχ_faithful; let K := IntermediateField.fixedField I
  let _ : NumberField K := NumberField.of_intermediateField K; let _ : IsAbelianGalois F K := IsAbelianGalois.tower_bot F K H
  have hcI : cmConjAut F H ∉ I := cmConjAut_notMem_isPGroup F H D.hℓ_odd I hI_ell
  let _ : NumberField.IsCMField K := isCMField_fixedField I hcI
  let G := H ≃ₐ[F] H; let G_K := K ≃ₐ[F] K; let π : G →* G_K := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) K
  let eG' : G' ≃* G'.map π := primeToEllMapFixedFieldEquiv F H G' hG'_coprime I hI_ell; let χ_I : G'.map π →* Oˣ := χ.comp eG'.symm.toMonoidHom
  have hG'_I : Nat.Coprime (Nat.card (G'.map π)) ℓ := by rwa [← Nat.card_congr eG'.toEquiv]
  have _ : Module.Flat ℤ O := moduleFlat_int_of_isDVR_padicInt ℓ O
  let C_H := (rayClassRepT F H D.T).asModule; let C_K := (rayClassRepT F K D.T).asModule
  let eCH := (rayClassRepT F H D.T).asModuleEquiv; let eCK := (rayClassRepT F K D.T).asModuleEquiv
  let M_H := tauCetiRayDualModuleT F H D.T; let M_K := tauCetiRayDualModuleT F K D.T
  let eMH := (tauCetiRayDualRepT F H D.T).asModuleEquiv; let eMK := (tauCetiRayDualRepT F K D.T).asModuleEquiv
  let extC : C_K →+ C_H :=
    ⟨⟨fun y => eCH.symm (Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul (eCK y)))), by simp⟩, fun a b => by
      change eCH.symm (Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul (eCK a) * Additive.toMul (eCK b)))) = _; rw [map_mul, ofMul_mul, map_add]⟩
  have hextC_smul : ∀ (σ : G) (y : C_K), extC (MonoidAlgebra.of ℤ G_K (π σ) • y) = MonoidAlgebra.of ℤ G σ • extC y := fun σ y => by
    apply eCH.injective
    have hL := congrArg Additive.toMul (of_smul_asModuleEquiv (rayClassRepT F K D.T) (π σ) y)
    have hR := of_smul_asModuleEquiv (rayClassRepT F H D.T) σ (extC y)
    change Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul (eCK (MonoidAlgebra.of ℤ G_K (π σ) • y)))) = eCH (MonoidAlgebra.of ℤ G σ • extC y)
    rw [hL, hR]; change Additive.ofMul (rayClassExtTower F H K D.T (rayClassAutT D.T (π σ) (Additive.toMul (eCK y)))) =
      Additive.ofMul (rayClassAutT D.T σ (Additive.toMul (eCH (extC y))))
    simp only [extC, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eCH.apply_symm_apply, toMul_ofMul]
    rw [rayClassAutT_rayClassExtTower F H K D.T σ (π σ) (fun a => AlgEquiv.restrictNormal_commutes σ K a)]
  let Ker := extC.ker; have hπ_surj : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective H
  let kerRep : Representation ℤ G_K Ker :=
    { toFun := fun σK =>
        { toFun := fun ⟨y, hy⟩ => ⟨MonoidAlgebra.of ℤ G_K σK • y, by obtain ⟨σ, rfl⟩ := hπ_surj σK; rw [AddMonoidHom.mem_ker, hextC_smul, AddMonoidHom.mem_ker.mp hy, smul_zero]⟩
          map_add' := fun a b => Subtype.ext (smul_add _ a.1 b.1)
          map_smul' := fun n ⟨y, _⟩ => Subtype.ext (smul_comm n (MonoidAlgebra.of ℤ G_K σK) y).symm }
      map_one' := by ext ⟨y, _⟩; simp [← MonoidAlgebra.one_def]
      map_mul' := fun a b => by ext ⟨y, _⟩; simp [← mul_smul] }
  let KerMod := kerRep.asModule; let eKer := kerRep.asModuleEquiv
  let kerDualRep := contragredientRep kerRep; let KerDualMod := kerDualRep.asModule; let eKerDual := kerDualRep.asModuleEquiv
  have _ : Finite KerMod := Finite.of_injective (fun x : KerMod => Additive.toMul (eCK (eKer x).1))
    fun a b hab => eKer.injective (Subtype.ext (eCK.injective (Additive.toMul.injective hab)))
  let eKerDualMod : KerDualMod ≃+ (KerMod →+ AddCircle (1 : ℚ)) :=
    { toFun := fun φ => (eKerDual φ).comp eKer.toAddMonoidHom, invFun := fun f => eKerDual.symm (f.comp eKer.symm.toAddMonoidHom),
      left_inv := fun φ => eKerDual.injective (by ext k; simp), right_inv := fun f => by ext k; simp, map_add' := fun a b => by ext k; simp }
  let f_ext : M_H →+ M_K := ⟨⟨fun φ => eMK.symm ((eMH φ).comp ((rayClassExtTower F H K D.T).toAdditive)),
    eMK.injective (AddMonoidHom.ext fun _ => by simp)⟩, fun _ _ => eMK.injective (AddMonoidHom.ext fun _ => by simp)⟩
  let f_N : M_K →+ M_H := ⟨⟨fun ψ => eMH.symm ((eMK ψ).comp ((rayClassNormTower F H K D.T).toAdditive)),
    eMH.injective (AddMonoidHom.ext fun _ => by simp)⟩, fun _ _ => eMH.injective (AddMonoidHom.ext fun _ => by simp)⟩
  let res_Ker : M_K →+ KerDualMod := ⟨⟨fun ψ => eKerDualMod.symm (AddMonoidHom.mk' (fun k => (eMK ψ) (eCK (eKer k).1))
    fun a b => by rw [map_add, AddSubgroup.coe_add, map_add, map_add]), eKerDualMod.injective (AddMonoidHom.ext fun _ => by simp)⟩,
    fun _ _ => eKerDualMod.injective (AddMonoidHom.ext fun _ => by simp)⟩
  have hres_apply (ψ : M_K) (k : KerMod) : (eKerDualMod (res_Ker ψ)) k = (eMK ψ) (eCK (eKer k).1) := by
    dsimp only [res_Ker]; exact congrArg (fun f => f k) (eKerDualMod.apply_symm_apply _)
  have hf_ext_smul : ∀ (σ : G) (φ : M_H), f_ext (MonoidAlgebra.of ℤ G σ • φ) = MonoidAlgebra.of ℤ G_K (π σ) • f_ext φ := fun σ φ => by
    apply eMK.injective; refine AddMonoidHom.ext fun y => ?_
    change (eMH (MonoidAlgebra.of ℤ G σ • φ)) (Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul y))) = (eMK (MonoidAlgebra.of ℤ G_K (π σ) • f_ext φ)) y
    rw [of_smul_asModuleEquiv (tauCetiRayDualRepT F H D.T) σ φ, of_smul_asModuleEquiv (tauCetiRayDualRepT F K D.T) (π σ)]
    change (eMH φ) (Additive.ofMul (rayClassAutT D.T σ⁻¹ (rayClassExtTower F H K D.T (Additive.toMul y)))) =
      (eMH φ) (Additive.ofMul (rayClassExtTower F H K D.T (rayClassAutT D.T (π σ)⁻¹ (Additive.toMul y))))
    rw [rayClassAutT_rayClassExtTower F H K D.T σ⁻¹ (π σ⁻¹) (fun a => AlgEquiv.restrictNormal_commutes σ⁻¹ K a), map_inv]
  have hf_N_smul : ∀ (σ : G) (ψ : M_K), f_N (MonoidAlgebra.of ℤ G_K (π σ) • ψ) = MonoidAlgebra.of ℤ G σ • f_N ψ := fun σ ψ => by
    apply eMH.injective; refine AddMonoidHom.ext fun x => ?_
    change (eMK (MonoidAlgebra.of ℤ G_K (π σ) • ψ)) (Additive.ofMul (rayClassNormTower F H K D.T (Additive.toMul x))) = (eMH (MonoidAlgebra.of ℤ G σ • f_N ψ)) x
    rw [of_smul_asModuleEquiv (tauCetiRayDualRepT F K D.T) (π σ) ψ, of_smul_asModuleEquiv (tauCetiRayDualRepT F H D.T) σ]
    change (eMK ψ) (Additive.ofMul (rayClassAutT D.T (π σ)⁻¹ (rayClassNormTower F H K D.T (Additive.toMul x)))) =
      (eMK ψ) (Additive.ofMul (rayClassNormTower F H K D.T (rayClassAutT D.T σ⁻¹ (Additive.toMul x))))
    rw [rayClassNormTower_rayClassAutT F H K D.T σ⁻¹ (Additive.toMul x), map_inv]
  have hres_smul : ∀ (σK : G_K) (ψ : M_K), res_Ker (MonoidAlgebra.of ℤ G_K σK • ψ) = MonoidAlgebra.of ℤ G_K (MonoidHom.id G_K σK) • res_Ker ψ := fun σK ψ => by
    apply eKerDualMod.injective; refine AddMonoidHom.ext fun k => ?_; rw [hres_apply]
    change (eMK (MonoidAlgebra.of ℤ G_K σK • ψ)) (eCK (eKer k).1) = (eKerDual (MonoidAlgebra.of ℤ G_K σK • res_Ker ψ)) (eKer k)
    rw [of_smul_asModuleEquiv (tauCetiRayDualRepT F K D.T) σK ψ, of_smul_asModuleEquiv kerDualRep σK (res_Ker ψ)]
    change (eMK ψ) (Additive.ofMul (rayClassAutT D.T σK⁻¹ (Additive.toMul (eCK (eKer k).1)))) = (eKerDualMod (res_Ker ψ)) (eKer.symm (kerRep σK⁻¹ (eKer k)))
    rw [hres_apply, eKer.apply_symm_apply]
    have hker_inv : eCK (kerRep σK⁻¹ (eKer k)).1 = Additive.ofMul (rayClassAutT D.T σK⁻¹ (Additive.toMul (eCK (eKer k).1))) := by
      change eCK (MonoidAlgebra.of ℤ G_K σK⁻¹ • (eKer k).1) = _; rw [of_smul_asModuleEquiv]; rfl
    rw [hker_inv]
  have hex_ext : Function.Exact f_ext res_Ker := fun ψ => ⟨fun hψ => by
    have hker : extC.ker ≤ ((eMK ψ).comp eCK.toAddMonoidHom).ker := fun y hy => by
      have hk := DFunLike.congr_fun (congrArg eKerDualMod hψ) (eKer.symm ⟨y, hy⟩); rw [hres_apply, eKer.apply_symm_apply] at hk; exact hk
    let φ₀ : extC.range →+ AddCircle (1 : ℚ) := (QuotientAddGroup.lift extC.ker ((eMK ψ).comp eCK.toAddMonoidHom) hker).comp
      (QuotientAddGroup.quotientKerEquivRange extC).symm.toAddMonoidHom
    obtain ⟨φ₁, hφ₁⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom extC.range.subtype Subtype.val_injective φ₀
    refine ⟨eMH.symm (φ₁.comp eCH.symm.toAddMonoidHom), eMK.injective (AddMonoidHom.ext fun y => ?_)⟩
    change φ₁ (eCH.symm (Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul y)))) = (eMK ψ) y
    rw [show eCH.symm (Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul y))) = extC (eCK.symm y) from by simp [extC]]
    have h1 := DFunLike.congr_fun hφ₁ ⟨extC (eCK.symm y), ⟨eCK.symm y, rfl⟩⟩
    change φ₁ (extC (eCK.symm y)) = (QuotientAddGroup.lift extC.ker _ hker) ((QuotientAddGroup.quotientKerEquivRange extC).symm
      (QuotientAddGroup.quotientKerEquivRange extC (QuotientAddGroup.mk (eCK.symm y)))) at h1
    rw [(QuotientAddGroup.quotientKerEquivRange extC).symm_apply_apply, QuotientAddGroup.lift_mk] at h1; simpa using h1,
    fun ⟨φ, hφ⟩ => by
      subst hφ; apply eKerDualMod.injective; refine AddMonoidHom.ext fun k => ?_; rw [hres_apply]
      change (eMK (f_ext φ)) (eCK (eKer k).1) = 0
      simp only [f_ext, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eMK.apply_symm_apply, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, Function.comp_apply]
      rw [show Additive.ofMul (rayClassExtTower F H K D.T (Additive.toMul (eCK (eKer k).1))) = eCH (extC (eKer k).1) from by simp [extC],
        AddMonoidHom.mem_ker.mp (eKer k).2, map_zero, map_zero]⟩
  have hf_N_inj : Function.Injective f_N := by
    have hsurj := rayClassNormTower_fixedField_surjective_of_sigmaEll F H D Sram hSram G' I hSig_nonempty hI_inertia
    intro ψ₁ ψ₂ h; apply eMK.injective; refine AddMonoidHom.ext fun y => ?_; obtain ⟨x, hx⟩ := hsurj (Additive.toMul y)
    have h1 := DFunLike.congr_fun (congrArg eMH h) (Additive.ofMul x)
    simp only [f_N, AddMonoidHom.coe_mk, ZeroHom.coe_mk, eMH.apply_symm_apply, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive] at h1
    rw [← ofMul_toMul y, ← hx]; exact h1
  have hKerMod_zero : ∀ k : KerMod, chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I⁻¹ KerMod (1 ⊗ₜ[ℤ] k) = 0 := fun k => by
    let N := Nat.card KerMod; have hN : N ≠ 0 := Nat.card_pos.ne'; let p := multiplicity ℓ N; let q := ℓ ^ p; let m := N / q
    have hqm : q * m = N := Nat.mul_div_cancel' (pow_multiplicity_dvd ℓ N)
    have hm_cop : Nat.Coprime m ℓ := ((Fact.out : Nat.Prime ℓ).coprime_iff_not_dvd.mpr fun ⟨t, ht⟩ =>
      absurd ((multiplicity_dvd_iff_le hN).mp ⟨t, by rw [← hqm, ht, pow_succ']; ring⟩) (Nat.not_succ_le_self p)).symm
    let o₁ : O := ((isUnit_natCast_of_coprime_padicAlg (ℓ := ℓ) hm_cop).unit⁻¹ : Oˣ); let k₁ : KerMod := m • k
    have hk₁_q : q • k₁ = 0 := by change q • (m • k) = 0; rw [← mul_nsmul', hqm, addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard k)]
    rw [show (1 : O) ⊗ₜ[ℤ] k = o₁ • ((1 : O) ⊗ₜ[ℤ] k₁) from by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, show o₁ ⊗ₜ[ℤ] k₁ = (m • o₁) ⊗ₜ[ℤ] k from (TensorProduct.smul_tmul m o₁ k).symm]; simp [o₁, nsmul_eq_mul],
      LinearMap.map_smul]
    suffices h1 : chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I⁻¹ KerMod (1 ⊗ₜ[ℤ] k₁) = 0 by rw [h1, smul_zero]
    let X : AddSubgroup KerMod :=
      { carrier := {x | q • x = 0}, zero_mem' := smul_zero q,
        add_mem' := fun {a b} ha hb => show q • (a + b) = 0 by rw [smul_add, ha, hb, add_zero],
        neg_mem' := fun {a} ha => show q • (-a) = 0 by rw [smul_neg, ha, neg_zero] }
    let xRep : Representation ℤ G_K X :=
      { toFun := fun σK =>
          { toFun := fun ⟨x, hx⟩ => ⟨MonoidAlgebra.of ℤ G_K σK • x, show q • (MonoidAlgebra.of ℤ G_K σK • x) = 0 by
              rw [← Nat.cast_smul_eq_nsmul ℤ q, smul_comm, Nat.cast_smul_eq_nsmul, hx, smul_zero]⟩
            map_add' := fun a b => Subtype.ext (smul_add _ a.1 b.1), map_smul' := fun n ⟨x, _⟩ => Subtype.ext (smul_comm n (MonoidAlgebra.of ℤ G_K σK) x).symm }
        map_one' := by ext ⟨x, _⟩; simp [← MonoidAlgebra.one_def], map_mul' := fun a b => by ext ⟨x, _⟩; simp [← mul_smul] }
    let XMod := xRep.asModule; let eX := xRep.asModuleEquiv; let inclX : XMod →+ KerMod := X.subtype.comp eX.toAddMonoidHom
    have hinclX : ∀ (σK : G_K) (x : XMod), inclX (MonoidAlgebra.of ℤ G_K σK • x) = MonoidAlgebra.of ℤ G_K σK • inclX x := fun σK x => by
      change (eX (MonoidAlgebra.of ℤ G_K σK • x)).1 = MonoidAlgebra.of ℤ G_K σK • (eX x).1; rw [of_smul_asModuleEquiv]; rfl
    let k₁X : XMod := eX.symm ⟨k₁, hk₁_q⟩; have hchi_id : χ_I⁻¹.comp (MulEquiv.refl (G'.map π)).symm.toMonoidHom = χ_I⁻¹ := by ext g; rfl
    have hcomm := chiProj_lTensor_comm (ℓ := ℓ) O (MonoidHom.id G_K) (G'.map π) hG'_I (G'.map π) hG'_I (MulEquiv.refl _) (fun _ => rfl) χ_I⁻¹ XMod KerMod inclX hinclX ((1 : O) ⊗ₜ[ℤ] k₁X)
    rw [hchi_id] at hcomm
    rw [show (1 : O) ⊗ₜ[ℤ] k₁ = inclX.toIntLinearMap.lTensor O ((1 : O) ⊗ₜ[ℤ] k₁X) by simp [inclX, k₁X], ← hcomm]
    suffices hzX : chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I⁻¹ XMod (1 ⊗ₜ[ℤ] k₁X) = 0 by rw [hzX, map_zero]
    let zX := chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I⁻¹ XMod (1 ⊗ₜ[ℤ] k₁X)
    have hqX : ∀ x : XMod, (ℓ ^ p) • x = 0 := fun x => eX.injective (by rw [map_nsmul, map_zero]; exact Subtype.ext (eX x).2)
    have _ : Module.Free ℤ_[ℓ] O := moduleFree_padicInt_of_isDVR O; let b := Module.Free.chooseBasis ℤ_[ℓ] O
    let ι := Module.Free.ChooseBasisIndex ℤ_[ℓ] O; let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ_[ℓ] O
    let cH' : G' := ⟨cmConjAut F H, Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index⟩; let cK : G_K := cmConjAut F K
    have hcK_mem : cK ∈ G'.map π := by dsimp only [cK]; rw [← restrictNormal_cmConjAut_fixedField I hcI]; exact Subgroup.mem_map_of_mem π cH'.2
    let cK' : G'.map π := ⟨cK, hcK_mem⟩
    have hχcK : χ_I⁻¹ cK' = -1 := by
      have hcK'_eq : cK' = eG' cH' := Subtype.ext (restrictNormal_cmConjAut_fixedField I hcI).symm
      simp only [MonoidHom.inv_apply, χ_I, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hcK'_eq, eG'.symm_apply_apply, hχ_odd cH' rfl, inv_neg, inv_one]
    have hneg_zX : LinearMap.baseChange O (gSMul XMod cK) zX = -zX := by
      dsimp only [zX]; rw [← chiProj_baseChange_gSMul, LinearMap.baseChange_tmul, gSMul_apply, chiProj_g_smul (g₀ := cK') (χ := χ_I⁻¹) (m := k₁X), hχcK, Units.val_neg, Units.val_one, neg_one_smul]
    apply oTensorToPi_injective (ℓ := ℓ) O b p XMod hqX; ext i; simp only [map_zero, Pi.zero_apply]
    let xi : XMod := oTensorToPi (ℓ := ℓ) O b p XMod hqX zX i; let yi : RayClassGroup (smoothingModulusT F K D.T) := Additive.toMul (eCK (eKer (eX xi).1).1)
    have hyi_ext : rayClassExtTower F H K D.T yi = 1 := by simpa [extC, yi] using congrArg (fun t => Additive.toMul (eCH t)) (AddMonoidHom.mem_ker.mp (eKer (eX xi).1).2)
    have hyi_ell : ∃ n : ℕ, yi ^ (ℓ ^ n) = 1 := ⟨p, by simpa [yi, map_nsmul] using congrArg (fun t => Additive.toMul (eCK (eKer (eX t).1).1)) (hqX xi)⟩
    have hyi_minus : rayClassAutT D.T cK yi = yi⁻¹ := by
      have hact := oTensorToPi_baseChange_gSMul (ℓ := ℓ) O b p XMod hqX cK zX i; rw [hneg_zX, map_neg, Pi.neg_apply] at hact
      have h3 : Additive.toMul (eCK (eKer (eX (gSMul XMod cK xi)).1).1) = yi⁻¹ := by simpa [xi, yi, toMul_neg] using (congrArg (fun t => Additive.toMul (eCK (eKer (eX t).1).1)) hact).symm
      have h4 : Additive.toMul (eCK (eKer (eX (gSMul XMod cK xi)).1).1) = rayClassAutT D.T cK yi := by
        simp only [gSMul_apply]; rw [of_smul_asModuleEquiv xRep cK xi, show (xRep cK (eX xi)).1 = MonoidAlgebra.of ℤ G_K cK • (eX xi).1 from rfl,
          of_smul_asModuleEquiv kerRep cK, show (kerRep cK (eKer (eX xi).1)).1 = MonoidAlgebra.of ℤ G_K cK • (eKer (eX xi).1).1 from rfl, of_smul_asModuleEquiv]; rfl
      exact h4.symm.trans h3
    exact eX.injective (Subtype.ext (eKer.injective (Subtype.ext (eCK.injective (Additive.toMul.injective
      (rayClassExtTower_eq_one_of_minus D.hℓ_odd F H D.T D.hT_cond1 I hcI yi hyi_ell hyi_minus hyi_ext))))))
  have hKerDual_zero : ∀ z : O ⊗[ℤ] KerDualMod, chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I KerDualMod z = 0 := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul o φ => exact chiProj_dual_eq_zero_of_eq_zero O (G'.map π) hG'_I χ_I KerMod KerDualMod eKerDualMod (fun g φ k => by
        change (eKerDual (MonoidAlgebra.of ℤ G_K g • φ)) (eKer k) = (eKerDual φ) (eKer (MonoidAlgebra.of ℤ G_K g⁻¹ • k)); rw [of_smul_asModuleEquiv, of_smul_asModuleEquiv]; rfl) hKerMod_zero o φ
    | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
  let P_H := LinearMap.range (chiProj (ℓ := ℓ) O G' hG'_coprime χ M_H)
  let P_K := LinearMap.range (chiProj (ℓ := ℓ) O (G'.map π) hG'_I χ_I M_K)
  let π_ext : P_H →+ P_K :=
    { toFun := fun x => ⟨f_ext.toIntLinearMap.lTensor O x.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨f_ext.toIntLinearMap.lTensor O y, by
        rw [← chiProj_lTensor_comm (ℓ := ℓ) O π G' hG'_coprime (G'.map π) hG'_I eG' (fun _ => rfl) χ M_H M_K f_ext hf_ext_smul y, hy]⟩⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  let ι_N : P_K →+ P_H :=
    { toFun := fun x => ⟨f_N.toIntLinearMap.lTensor O x.1, by obtain ⟨y, hy⟩ := x.2; exact ⟨f_N.toIntLinearMap.lTensor O y, by
        rw [← chiProj_lTensor_comm_rev (ℓ := ℓ) O π G' hG'_coprime (G'.map π) hG'_I eG' (fun _ => rfl) χ M_K M_H f_N hf_N_smul y, hy]⟩⟩
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hπ_ext_surj : Function.Surjective π_ext :=
    chiProj_range_surjective_of_exact O π (MonoidHom.id G_K) G' hG'_coprime (G'.map π) hG'_I
      (G'.map π) hG'_I eG' (fun _ => rfl) (MulEquiv.refl _) (fun _ => rfl) χ M_H M_K KerDualMod
      f_ext res_Ker hf_ext_smul hres_smul hex_ext hKerDual_zero
  have hι_N_inj : Function.Injective ι_N := fun x y hxy => Subtype.ext <|
    Module.Flat.lTensor_preserves_injective_linearMap f_N.toIntLinearMap hf_N_inj (congrArg Subtype.val hxy)
  let _ : Fintype I := Fintype.ofFinite I
  have hcomp_MH : ∀ m : M_H, f_N (f_ext m) = ∑ σ : I, gSMul M_H σ.1 m := fun m => by
    apply eMH.injective; refine AddMonoidHom.ext fun c => ?_
    have hsum_c : ∀ f : I → M_H, eMH (∑ σ : I, f σ) c = ∑ σ : I, eMH (f σ) c := fun f => by
      induction Finset.univ (α := I) using Finset.induction with | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_c]; dsimp only [f_N, f_ext]; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, eMH.apply_symm_apply,
      eMK.apply_symm_apply, AddMonoidHom.comp_apply, MonoidHom.coe_toAdditive, Function.comp_apply, toMul_ofMul]
    change (eMH m) (Additive.ofMul (rayClassExtTower F H K D.T (rayClassNormTower F H K D.T (Additive.toMul c)))) =
      ∑ σ : I, (eMH (MonoidAlgebra.of ℤ G σ.1 • m)) c
    rw [rayClassExtTower_rayClassNormTower F H K D.T (Additive.toMul c)]
    have hprod_sum : ∀ (S : Finset (H ≃ₐ[K] H)) (u : (H ≃ₐ[K] H) → RayClassGroup (smoothingModulusT F H D.T)),
        (eMH m) (Additive.ofMul (∏ σ ∈ S, u σ)) = ∑ σ ∈ S, (eMH m) (Additive.ofMul (u σ)) := fun S u => by
      induction S using Finset.induction_on with | empty => simp | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih]; exact map_add (eMH m) _ _
    rw [hprod_sum]; refine Fintype.sum_equiv ((galFixedFieldEquiv I).toEquiv.trans (Equiv.inv I)) _ _ fun σ => ?_
    rw [of_smul_asModuleEquiv]; simp only [Equiv.trans_apply, Equiv.inv_apply, Subgroup.coe_inv]; rfl
  let normP : P_H →+ P_H := ι_N.comp π_ext
  have hnormP : ∀ x : P_H, (normP x : O ⊗[ℤ] M_H) = ∑ σ : I, LinearMap.baseChange O (gSMul M_H σ.1) x.1 := by
    intro ⟨z, hz⟩; change f_N.toIntLinearMap.lTensor O (f_ext.toIntLinearMap.lTensor O z) =
      ∑ σ : I, LinearMap.baseChange O (gSMul M_H σ.1) z; clear hz
    induction z using TensorProduct.inductionOn with
    | tmul o m => simp only [LinearMap.lTensor_tmul, AddMonoidHom.coe_toIntLinearMap, hcomp_MH m, TensorProduct.tmul_sum, LinearMap.baseChange_tmul]
    | add _ _ ha hb => simp only [map_add, ha, hb, Finset.sum_add_distrib]
  have hrange_eq : AddMonoidHom.range normP = AddMonoidHom.range ι_N := by
    ext x; exact ⟨fun ⟨y, hy⟩ => ⟨π_ext y, hy⟩, fun ⟨y, hy⟩ => by obtain ⟨z, rfl⟩ := hπ_ext_surj y; exact ⟨z, hy⟩⟩
  have hcard_range : Nat.card (AddMonoidHom.range normP) = Nat.card P_K := by
    rw [hrange_eq]; exact (Nat.card_congr (Equiv.ofBijective ι_N.rangeRestrict
      ⟨fun a b hab => hι_N_inj (congrArg Subtype.val hab), ι_N.rangeRestrict_surjective⟩)).symm
  have hmul := card_quot_chiComponent_mul_range_norm (ℓ := ℓ) O G' hG'_coprime χ I M_H normP hnormP
  rw [hcard_range, ← Nat.card_congr (chiComponentTensorEquiv (ℓ := ℓ) O (G'.map π) hG'_I χ_I M_K).toEquiv] at hmul
  exact hmul
end Lemma56
end Lib.BrumerStark.ClassNumber
