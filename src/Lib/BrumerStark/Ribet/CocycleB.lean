module

public import Lib.BrumerStark.Ribet.CocycleDefs
import Lib.BrumerStark.Ribet.CocycleFinite
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.ClassField.Places.ProfiniteGalois
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Cocycle Law, Kernel `kerKappaH`, and Generation of `B⁰, B¹` (DK §9.3–§9.4)

Proves the `1`-cocycle identity for `κ` (DK eqs. (121)–(122), `dk.txt L3787–3812`), defines the
normal open subgroup `kerKappaH ≤ Gal(New.Ω/H)`, and proves that `{κ(σ)}` generates `B⁰` and
`{-A_v / C_v : v ∈ Sram}` generates `B¹` over `R_Ψ`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra Matrix IsMulCommutative

namespace Lib.BrumerStark.Ribet

section CocycleLaw

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]
  {D : DKSData ℓ F H} {Sram : Finset (HeightOneSpectrum (𝓞 F))}
  {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  {G' : Subgroup (H ≃ₐ[F] H)} {χ : G' →* Oˣ} {θ : chiComponent O (H ≃ₐ[F] H) G' χ} {m : ℕ}
  {E : EisensteinCongruenceDatum ℓ F H D Sram O G' χ θ m}
  [Algebra F New.Ω] [Algebra H New.Ω] [IsScalarTower F H New.Ω]
  {G : OrdinaryHilbertGaloisRepDatum E}

/-- **DK eqs. (121)–(122)** (`dk.txt L3791–3811`): `κ` is a `1`-cocycle for the `ψ⁻¹`-twisted
`Gal(H/F)`-action on `B⁰(ψ⁻¹)`:
`κ(σ σ') = κ(σ) + groupRingSMul ℤ_ℓ[G]⁻ (σ|_H) (κ(σ'))`. -/
theorem kappa_mul [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (σ σ' : Gal(New.Ω/F)) :
    kappa W hSram hG'_index hχ_odd (σ * σ') =
      kappa W hSram hG'_index hχ_odd σ +
        groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ)
          (kappa W hSram hG'_index hχ_odd σ') := by
  obtain ⟨aT, -, haT_eq, -, haT_congr, -⟩ :=
    diag_mem_Tsub_and_congr_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W σ
  obtain ⟨-, dT', -, hdT'_eq, -, hdT'_congr⟩ :=
    diag_mem_Tsub_and_congr_I hG'_coprime hG'_index hχ_odd hΘ_not_unit W σ'
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (epsPow_sub_one_mem_span_pow (E := E) σ)
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let psi := psiGal (O := O) (G' := G') (χ := χ) (θ := θ)
  let uσ : RΨ := ((psi σ)⁻¹).val; let uσ' : RΨ := ((psi σ')⁻¹).val
  have hsmul_rhs : (groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H σ)
      (kappa W hSram hG'_index hχ_odd σ')).val.val =
      (Brel W hSram).mkQ ⟨(uσ * uσ') • W.b σ', (B_RΨ W hSram).smul_mem _ (b_mem_B W hSram σ')⟩ := by
    change (minusToRΨSharp D.hℓ_odd hG'_index χ hχ_odd θ (algebraMap _ (ellMinusGroupRing F H ℓ)
      (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ))) •
      (kappa W hSram hG'_index hχ_odd σ').val).val = _
    rw [minusToRΨSharp_single, show algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) RΨ
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ)⁻¹ (1 : ℤ)) = uσ from rfl,
      Submodule.coe_smul, show (kappa W hSram hG'_index hχ_odd σ').val.val =
        (Brel W hSram).mkQ ⟨uσ' • W.b σ', (B_RΨ W hSram).smul_mem _ (b_mem_B W hSram σ')⟩ from rfl,
      ← LinearMap.map_smul]
    congr 1; ext1; exact (mul_smul uσ uσ' (W.b σ')).symm
  apply TwistMod.ext; apply Subtype.ext
  change (Brel W hSram).mkQ ⟨((psi (σ * σ'))⁻¹).val • W.b (σ * σ'), _⟩ =
    (Brel W hSram).mkQ ⟨uσ • W.b σ, _⟩ + (groupRingSMul (ellMinusGroupRing F H ℓ)
      (AlgEquiv.restrictNormalHom H σ) (kappa W hSram hG'_index hχ_odd σ')).val.val
  rw [hsmul_rhs, ← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change ((psi (σ * σ'))⁻¹).val • W.b (σ * σ') - (uσ • W.b σ + (uσ * uσ') • W.b σ') ∈ BrelK W hSram
  have hk_tsub : TotalFrac.ofPadicIntHom G (epsPow E σ).val - 1 =
      ((ℓ : TotalFrac G) ^ m) * TotalFrac.ofPadicIntHom G k := by
    simpa [map_sub, map_one, map_mul, map_pow, map_natCast] using congrArg (TotalFrac.ofPadicIntHom G) hk
  have hu_psi : algebraMap RΨ (TotalFrac G) uσ' * algebraMap RΨ (TotalFrac G) (psi σ').val = 1 := by
    rw [show uσ' = ((psi σ')⁻¹).val from rfl, ← map_mul, Units.inv_mul, map_one]
  rw [show ((psi (σ * σ'))⁻¹).val = uσ * uσ' by rw [map_mul, mul_inv_rev, mul_comm]; rfl,
    show (uσ * uσ') • W.b (σ * σ') - (uσ • W.b σ + (uσ * uσ') • W.b σ') =
      (uσ * uσ') • (TotalFrac.ofTsubHom G (aT - padicIntToTsub E (epsPow E σ).val) * W.b σ' +
        ((ℓ : TotalFrac G) ^ m) * ((padicIntToTsub E k) • W.b σ')) +
      uσ • (TotalFrac.ofTsubHom G (algebraMap RΨ E.Tsub uσ' *
        (dT' - algebraMap RΨ E.Tsub (psi σ').val)) * W.b σ) by
    simp only [Algebra.smul_def, map_mul, show ∀ t : E.Tsub, algebraMap E.Tsub (TotalFrac G) t =
        TotalFrac.ofTsubHom G t from fun _ ↦ rfl, (TotalFrac.ofTsubHom G).map_mul,
      (TotalFrac.ofTsubHom G).map_sub, show ∀ r : RΨ, TotalFrac.ofTsubHom G (algebraMap RΨ E.Tsub r) =
        algebraMap RΨ (TotalFrac G) r from fun _ ↦ rfl, haT_eq, hdT'_eq,
      ofTsubHom_padicIntToTsub, W.b_mul σ σ']
    linear_combination algebraMap RΨ (TotalFrac G) uσ * algebraMap RΨ (TotalFrac G) uσ' * W.b σ' * hk_tsub +
      algebraMap RΨ (TotalFrac G) uσ * W.b σ * hu_psi]
  exact (BrelK W hSram).add_mem ((BrelK W hSram).smul_mem _ ((BrelK W hSram).add_mem
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨_, haT_congr, _, b_mem_B W hSram σ', rfl⟩)))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨_, (B W hSram).smul_mem _ (b_mem_B W hSram σ'), rfl⟩))))
    ((BrelK W hSram).smul_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.subset_span ⟨_, (I_sub E).mul_mem_left _ hdT'_congr, _, b_mem_B W hSram σ, rfl⟩))))

/-- The subgroup `ker(κ|_{G_H}) = {σ ∈ Gal(New.Ω/F) | σ|_H = 1 ∧ κ(σ) = 0}` cutting out the
finite Galois extension `L/F` containing `H` (DK §9.4 `L'`, `dk.txt L3915–3917`). -/
def kerKappaH [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Subgroup Gal(New.Ω/F) where
  carrier := {σ | AlgEquiv.restrictNormalHom H σ = 1 ∧ kappa W hSram hG'_index hχ_odd σ = 0}
  one_mem' := ⟨map_one _, kappa_one W hSram hG'_index hχ_odd⟩
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [map_mul, ha.1, hb.1, mul_one], ?_⟩
    rw [kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram a b, ha.2, hb.2, zero_add]
    exact smul_zero _
  inv_mem' {a} ha := by
    refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
    have h0 := kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram a a⁻¹
    rw [mul_inv_cancel, kappa_one, ha.2, zero_add, ha.1] at h0
    have h1 : groupRingSMul (ellMinusGroupRing F H ℓ) (1 : H ≃ₐ[F] H)
        (kappa W hSram hG'_index hχ_odd a⁻¹) = kappa W hSram hG'_index hχ_odd a⁻¹ := by
      unfold groupRingSMul
      have hs : (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : ℤ) : MonoidAlgebra ℤ (H ≃ₐ[F] H)) = 1 :=
        MonoidAlgebra.one_def.symm
      rw [hs, map_one, one_smul]
    rw [h1] at h0
    exact h0.symm

/-- `kerKappaH` is normal in `Gal(New.Ω/F)`. -/
theorem normal_kerKappaH [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hgn : AlgEquiv.restrictNormalHom H (g * n) = AlgEquiv.restrictNormalHom H g := by
    rw [map_mul, hn.1, mul_one]
  refine ⟨by rw [map_mul, hgn, map_inv, mul_inv_cancel], ?_⟩
  rw [kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram (g * n) g⁻¹, hgn,
    kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram g n, hn.2]
  have hz : groupRingSMul (ellMinusGroupRing F H ℓ) (AlgEquiv.restrictNormalHom H g)
      (0 : B0Twist W hSram hG'_index hχ_odd) = 0 := smul_zero _
  rw [hz, add_zero, ← kappa_mul hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram g g⁻¹,
    mul_inv_cancel, kappa_one]

/-- `kerKappaH` is open in the Krull topology on `Gal(New.Ω/F)`. -/
theorem isOpen_kerKappaH [IsDomain O] [IsDiscreteValuationRing O] [Module.Finite ℤ_[ℓ] O]
    (hG'_coprime : Nat.Coprime (Nat.card G') ℓ)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1)
    (hΘ_not_unit : ¬ IsUnit (trivialZeroFreeTheta θ))
    (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    IsOpen (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram : Set Gal(New.Ω/F)) := by
  classical
  have hopen_H : IsOpen {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := F) (M := H)
    have heq : {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} =
        ⋂ x ∈ S, {σ : Gal(New.Ω/F) | σ • algebraMap H New.Ω x = algebraMap H New.Ω x} := by
      ext σ; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h x _ ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ (algebraMap H New.Ω).injective ?_⟩
      · change σ (algebraMap H New.Ω x) = algebraMap H New.Ω x
        rw [← AlgEquiv.restrictNormal_commutes σ H x]
        change algebraMap H New.Ω (AlgEquiv.restrictNormalHom H σ x) = algebraMap H New.Ω x; rw [h]; rfl
      · change algebraMap H New.Ω (σ.restrictNormal H x) = algebraMap H New.Ω x
        rw [AlgEquiv.restrictNormal_commutes σ H x]
        exact (hS ▸ Submodule.span_le.mpr fun y hy ↦ h y hy : (⊤ : Submodule F H) ≤
          { carrier := {y : H | σ (algebraMap H New.Ω y) = algebraMap H New.Ω y}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
            smul_mem' := fun c y hy ↦ by
              simp only [Set.mem_ofPred_eq] at hy ⊢
              rw [Algebra.smul_def, map_mul, map_mul, ← IsScalarTower.algebraMap_apply F H New.Ω c,
                σ.commutes, hy, IsScalarTower.algebraMap_apply F H New.Ω c] }) Submodule.mem_top
    rw [heq]; exact S.finite_toSet.isOpen_biInter fun x _ ↦
      (New.isLocallyConstant_smul (Γ := Gal(New.Ω/F)) (algebraMap H New.Ω x)) {algebraMap H New.Ω x}
  let RΨ := trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ
  let _ : Algebra ℤ_[ℓ] (TotalFrac G) := (TotalFrac.ofPadicIntHom G).toAlgebra
  let _ : IsScalarTower ℤ_[ℓ] RΨ (TotalFrac G) := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change TotalFrac.ofTtildeHom G (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O a)) =
      TotalFrac.ofTtildeHom G (algebraMap RΨ E.Ttilde (algebraMap ℤ_[ℓ] RΨ a))
    rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] O RΨ, IsScalarTower.algebraMap_apply O RΨ E.Ttilde]
  let _ : Algebra ℤ_[ℓ] G.O' := ((algebraMap O G.O').comp (algebraMap ℤ_[ℓ] O)).toAlgebra
  let _ : IsScalarTower ℤ_[ℓ] O G.O' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Finite O G.O' := G.finite; have _ : Module.Finite ℤ_[ℓ] G.O' := Module.Finite.trans O G.O'
  have hfin_RΨ : Module.Finite ℤ_[ℓ] RΨ := by
    have hgen : ∀ x : MonoidAlgebra O (H ≃ₐ[F] H), x ∈ Submodule.span O
        (Finset.univ.image fun g : H ≃ₐ[F] H ↦ MonoidAlgebra.single g (1 : O) : Set _) := fun x ↦ by
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact zero_mem _ | add _ _ ha hb => exact add_mem ha hb
      | single g c =>
        rw [show MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : O) by simp]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ g))))
    have _ : Module.Finite O (MonoidAlgebra O (H ≃ₐ[F] H)) := Module.finite_def.mpr ⟨_, eq_top_iff.mpr fun x _ ↦ hgen x⟩
    have _ : Module.Finite O (chiComponent O (H ≃ₐ[F] H) G' χ) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ O _).toLinearMap Ideal.Quotient.mk_surjective
    have _ : Module.Finite O RΨ :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ O _).toLinearMap Ideal.Quotient.mk_surjective
    exact Module.Finite.trans O RΨ
  let B0_Z : Submodule ℤ_[ℓ] (TotalFrac G) := (B0_RΨ W).restrictScalars ℤ_[ℓ]
  have hB0_fg : B0_Z.FG := by
    obtain ⟨S0, hS0⟩ := (finite_B0 W).fg_top; obtain ⟨SR, hSR⟩ := hfin_RΨ.fg_top
    refine ⟨(SR ×ˢ S0).image (fun p ↦ p.1 • (p.2 : TotalFrac G)), le_antisymm
      (Submodule.span_le.mpr fun z hz ↦ by obtain ⟨⟨r, y⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact (B0_RΨ W).smul_mem r y.2)
      fun x hx ↦ ?_⟩
    obtain ⟨c, -, hcsum⟩ := Submodule.mem_span_finset.mp (hS0 ▸ Submodule.mem_top : (⟨x, hx⟩ : B0_RΨ W) ∈ Submodule.span RΨ (S0 : Set (B0_RΨ W)))
    rw [show x = ∑ y ∈ S0, c y • (y : TotalFrac G) by simpa using (congrArg Subtype.val hcsum).symm]
    refine Submodule.sum_mem _ fun y hy ↦ ?_
    have hsm : ∀ r ∈ Submodule.span ℤ_[ℓ] (SR : Set RΨ), r • (y : TotalFrac G) ∈ Submodule.span ℤ_[ℓ]
        ((SR ×ˢ S0).image (fun p ↦ p.1 • (p.2 : TotalFrac G)) : Set (TotalFrac G)) := fun r hr ↦ by
      induction hr using Submodule.span_induction with
      | mem r₀ hr₀ => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(r₀, y), Finset.mem_product.mpr ⟨hr₀, hy⟩, rfl⟩))
      | zero => simp [zero_mem] | add _ _ _ _ ih₁ ih₂ => simpa only [add_smul] using add_mem ih₁ ih₂
      | smul a _ _ ih => rw [smul_assoc]; exact Submodule.smul_mem _ a ih
    exact hsm (c y) (hSR ▸ Submodule.mem_top)
  let embO' : (G.Mbar → G.O') →ₗ[ℤ_[ℓ]] TotalFrac G :=
    { toFun := fun y ↦ ⟨fun f ↦ algebraMap G.O' (FractionRing G.O') (y f)⟩, map_add' := fun _ _ ↦ by ext f; simp
      map_smul' := fun a y ↦ by
        ext f; change algebraMap G.O' (FractionRing G.O') (a • y f) = (TotalFrac.ofPadicIntHom G a).val f * algebraMap G.O' (FractionRing G.O') (y f)
        rw [Algebra.smul_def, map_mul]; congr 1
        change algebraMap G.O' (FractionRing G.O') (algebraMap O G.O' (algebraMap ℤ_[ℓ] O a)) =
          algebraMap G.O' (FractionRing G.O') (G.eig f (algebraMap O E.Ttilde (algebraMap ℤ_[ℓ] O a))); rw [AlgHom.commutes] }
  let L₀ : Submodule ℤ_[ℓ] (TotalFrac G) := LinearMap.range embO'
  let N : Submodule ℤ_[ℓ] (TotalFrac G) := B0_Z ⊔ L₀
  have _ : Module.Finite ℤ_[ℓ] N := Module.Finite.iff_fg.mpr (hB0_fg.sup (by rw [show L₀ = Submodule.map embO' ⊤ from LinearMap.range_eq_map embO']; exact Module.Finite.fg_top.map embO'))
  let Msat : Submodule ℤ_[ℓ] N :=
    { carrier := {z : N | ∃ a : ℕ, ((ℓ : ℤ_[ℓ]) ^ a) • (z : TotalFrac G) ∈ B0_Z}, zero_mem' := ⟨0, by simp [B0_Z.zero_mem]⟩
      add_mem' := fun {x y} ⟨ax, hx⟩ ⟨ay, hy⟩ ↦ ⟨ax + ay, by
        rw [Submodule.coe_add, smul_add]; exact B0_Z.add_mem (by rw [add_comm, pow_add, mul_smul]; exact B0_Z.smul_mem _ hx) (by rw [pow_add, mul_smul]; exact B0_Z.smul_mem _ hy)⟩
      smul_mem' := fun r {x} ⟨ax, hx⟩ ↦ ⟨ax, by rw [Submodule.coe_smul, smul_comm]; exact B0_Z.smul_mem r hx⟩ }
  obtain ⟨Ssat, hSsat⟩ := (isNoetherian_of_isNoetherianRing_of_finite ℤ_[ℓ] N).noetherian Msat
  choose aS haS using (fun s : Ssat ↦ show (s : N) ∈ Msat from hSsat ▸ Submodule.subset_span s.2 : ∀ s : Ssat, ∃ a : ℕ, ((ℓ : ℤ_[ℓ]) ^ a) • ((s : N) : TotalFrac G) ∈ B0_Z)
  let K : ℕ := Finset.univ.sup aS
  have hK' : ∀ z ∈ Submodule.span ℤ_[ℓ] (Ssat : Set N), ((ℓ : ℤ_[ℓ]) ^ K) • (z : TotalFrac G) ∈ B0_Z := fun z hz ↦ by
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := aS) (Finset.mem_univ ⟨x, hx⟩)); dsimp only [K]; rw [hd, add_comm, pow_add, mul_smul]; exact B0_Z.smul_mem _ (haS ⟨x, hx⟩)
    | zero => simp [B0_Z.zero_mem] | add _ _ _ _ ihx ihy => rw [Submodule.coe_add, smul_add]; exact B0_Z.add_mem ihx ihy
    | smul r _ _ ih => rw [Submodule.coe_smul, smul_comm]; exact B0_Z.smul_mem r ih
  have hℓ_ne0 : (ℓ : G.O') ≠ 0 := fun h ↦ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero : (ℓ : ℤ_[ℓ]) ≠ 0)
    (G.algebraMap_injective.comp algebraMap_padicInt_injective_of_dvr <| by simpa [map_natCast, map_zero] using h)
  have hℓ_nu : ¬ IsUnit (ℓ : G.O') := fun hu ↦ by
    have hℓ_nuZ : ¬ IsUnit (ℓ : ℤ_[ℓ]) := fun h ↦ not_isUnit_zero ((by rw [map_natCast, ZMod.natCast_self] : PadicInt.toZMod (ℓ : ℤ_[ℓ]) = 0) ▸ h.map PadicInt.toZMod)
    have hle : (⊤ : Submodule ℤ_[ℓ] G.O') ≤ (IsLocalRing.maximalIdeal ℤ_[ℓ]) • (⊤ : Submodule ℤ_[ℓ] G.O') := fun y _ ↦ by
      rw [show y = (ℓ : ℤ_[ℓ]) • ((hu.unit⁻¹ : G.O'ˣ) * y) from by change y = algebraMap ℤ_[ℓ] G.O' (ℓ : ℤ_[ℓ]) * ((hu.unit⁻¹ : G.O'ˣ) * y); rw [map_natCast, ← mul_assoc, IsUnit.mul_val_inv hu, one_mul]]
      exact Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal _).mpr hℓ_nuZ) Submodule.mem_top
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (IsLocalRing.maximalIdeal ℤ_[ℓ]) ⊤ Module.Finite.fg_top hle (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson _)
    rw [Submodule.eq_bot_iff] at hbot; exact one_ne_zero (hbot 1 Submodule.mem_top)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible G.O'
  have hϖ_dvd_ℓ : ϖ ∣ (ℓ : G.O') := Ideal.mem_span_singleton.mp (hϖ.maximalIdeal_eq ▸ (IsLocalRing.mem_maximalIdeal _).mpr hℓ_nu)
  obtain ⟨e, uℓ, he_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hℓ_ne0 hϖ
  have hclear_mat : ∀ M : GL (Fin 2) (TotalFrac G), ∃ D₀ : ℕ, ∀ (f : G.Mbar) (i j : Fin 2), ∃ b : G.O',
      (ℓ : FractionRing G.O') ^ D₀ * ((TotalFrac.evalGL f M : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j = algebraMap G.O' (FractionRing G.O') b := fun M ↦ by
    have h1 : ∀ (i j : Fin 2) (f : G.Mbar), ∃ d : ℕ, ∃ b : G.O',
        (ℓ : FractionRing G.O') ^ d * ((TotalFrac.evalGL f M : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j = algebraMap G.O' (FractionRing G.O') b := by
      intro i j f
      obtain ⟨x, y, hy0, heq⟩ := IsFractionRing.div_surjective (A := G.O') (((TotalFrac.evalGL f M : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j)
      obtain ⟨ky, uy, hy_eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hy0) hϖ
      obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd hϖ_dvd_ℓ ky
      have hya : algebraMap G.O' (FractionRing G.O') y ≠ 0 := by simpa using (IsFractionRing.injective G.O' (FractionRing G.O')).ne (nonZeroDivisors.ne_zero hy0)
      refine ⟨ky, (uy⁻¹ : G.O'ˣ) * q * x, ?_⟩
      rw [← heq, mul_div_assoc', div_eq_iff hya, ← map_natCast (algebraMap G.O' (FractionRing G.O')), ← map_pow, ← map_mul, ← map_mul, hq, hy_eq]
      congr 1; calc ϖ ^ ky * q * x = (uy⁻¹ : G.O'ˣ) * (uy : G.O'ˣ) * (ϖ ^ ky * q * x) := by rw [Units.inv_mul, one_mul]
        _ = ((uy⁻¹ : G.O'ˣ) * q * x) * ((uy : G.O'ˣ) * ϖ ^ ky) := by ring
    choose d b hb using h1
    refine ⟨Finset.univ.sup fun f ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ d i j f, fun f i j ↦ ?_⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (le_trans (le_trans (Finset.le_sup (Finset.mem_univ j))
      (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ d i j f) (Finset.mem_univ i)))
      (Finset.le_sup (f := fun f ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ d i j f) (Finset.mem_univ f)))
    exact ⟨(ℓ : G.O') ^ r * b i j f, by rw [map_mul, map_pow, map_natCast, ← hb i j f, ← mul_assoc, ← pow_add, add_comm r, ← hr]⟩
  obtain ⟨D₁, hD₁⟩ := hclear_mat W.Q⁻¹; obtain ⟨D₂, hD₂⟩ := hclear_mat W.Q
  let n : ℕ := e * (D₁ + D₂ + K + m)
  let Urep : Set Gal(New.Ω/F) := ⋂ f : G.Mbar, {g : Gal(New.Ω/F) | ∀ i j : Fin 2, (G.ρ f g : Matrix (Fin 2) (Fin 2) G.O') i j - (1 : Matrix (Fin 2) (Fin 2) G.O') i j ∈ IsLocalRing.maximalIdeal G.O' ^ n}
  have hsub : {σ : Gal(New.Ω/F) | AlgEquiv.restrictNormalHom H σ = 1} ∩ Urep ⊆ (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram : Set Gal(New.Ω/F)) := by
    intro σ ⟨hσH, hσrep⟩; refine ⟨hσH, ?_⟩
    have hy_ex : ∃ y : G.Mbar → G.O', W.b σ = ((ℓ : TotalFrac G) ^ (K + m)) * embO' y := by
      have hcoord : ∀ f : G.Mbar, ∃ yf : G.O', (W.b σ).val f = (ℓ : FractionRing G.O') ^ (K + m) * algebraMap G.O' (FractionRing G.O') yf := fun f ↦ by
        have hdvd_entry : ∀ i j : Fin 2, ∃ cij : G.O', (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i j - (1 : Matrix (Fin 2) (Fin 2) G.O') i j = (ℓ : G.O') ^ (D₁ + D₂ + K + m) * cij := fun i j ↦ by
          obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_pow ϖ n ▸ hϖ.maximalIdeal_eq ▸ Set.mem_iInter.mp hσrep f i j) : _ ∈ Ideal.span {ϖ ^ n})
          have hpowℓ : (ℓ : G.O') ^ (D₁ + D₂ + K + m) = ((uℓ ^ (D₁ + D₂ + K + m) : G.O'ˣ) : G.O') * ϖ ^ n := by rw [Units.val_pow_eq_pow_val, he_eq, mul_pow, ← pow_mul]
          refine ⟨((uℓ ^ (D₁ + D₂ + K + m))⁻¹ : G.O'ˣ) * t, ?_⟩
          calc (G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i j - (1 : Matrix (Fin 2) (Fin 2) G.O') i j = ϖ ^ n * t := ht
            _ = ((uℓ ^ (D₁ + D₂ + K + m) : G.O'ˣ) : G.O') * (((uℓ ^ (D₁ + D₂ + K + m))⁻¹ : G.O'ˣ) : G.O') * (ϖ ^ n * t) := by rw [Units.mul_inv, one_mul]
            _ = (ℓ : G.O') ^ (D₁ + D₂ + K + m) * ((((uℓ ^ (D₁ + D₂ + K + m))⁻¹ : G.O'ˣ) : G.O') * t) := by rw [hpowℓ]; ring
        choose cij hcij using hdvd_entry; choose qij hqij using fun i j ↦ hD₁ f i j; choose pij hpij using fun i j ↦ hD₂ f i j
        refine ⟨∑ i : Fin 2, ∑ j : Fin 2, qij 0 i * cij i j * pij j 1, ?_⟩
        have hb_mat : (W.b σ).val f = ((((TotalFrac.evalGL f W.Q⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) * ((repMatrixK (G.ρ f) σ) - 1) * ((TotalFrac.evalGL f W.Q : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O'))) 0 1) := by
          have hinv : ((TotalFrac.evalGL f W.Q⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) * ((TotalFrac.evalGL f W.Q : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) = 1 := by rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
          have hmul : (TotalFrac.evalGL f (W.ρDiag σ) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) = ((TotalFrac.evalGL f W.Q⁻¹ : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) * repMatrixK (G.ρ f) σ * ((TotalFrac.evalGL f W.Q : GL (Fin 2) (FractionRing G.O')) : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) := by
            simp only [WrenchData.ρDiag, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, Units.val_mul]; rfl
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv, ← hmul, Matrix.sub_apply, Matrix.one_apply_ne (by decide), sub_zero]; rfl
        rw [hb_mat]; simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, map_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hentry : (repMatrixK (G.ρ f) σ - 1) i j = (ℓ : FractionRing G.O') ^ (D₁ + D₂ + K + m) * algebraMap G.O' (FractionRing G.O') (cij i j) := by
          have h1ij : (1 : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j = algebraMap G.O' (FractionRing G.O') ((1 : Matrix (Fin 2) (Fin 2) G.O') i j) := by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
          change algebraMap G.O' (FractionRing G.O') ((G.ρ f σ : Matrix (Fin 2) (Fin 2) G.O') i j) - (1 : Matrix (Fin 2) (Fin 2) (FractionRing G.O')) i j = _
          rw [h1ij, ← map_sub, hcij i j, map_mul, map_pow, map_natCast]
        have hpow : (ℓ : FractionRing G.O') ^ (D₁ + D₂ + K + m) = (ℓ : FractionRing G.O') ^ (K + m) * (ℓ : FractionRing G.O') ^ D₁ * (ℓ : FractionRing G.O') ^ D₂ := by rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hentry, hpow, map_mul, map_mul, ← hqij 0 i, ← hpij j 1]; ring
      choose y hy using hcoord; exact ⟨y, TotalFrac.ext (funext fun f ↦ by simpa [embO'] using hy f)⟩
    obtain ⟨y, hy⟩ := hy_ex
    have hy_sat : (⟨embO' y, Submodule.mem_sup_right ⟨y, rfl⟩⟩ : N) ∈ Submodule.span ℤ_[ℓ] (Ssat : Set N) := hSsat.symm ▸ (⟨K + m, by
      change ((ℓ : ℤ_[ℓ]) ^ (K + m)) • embO' y ∈ B0_Z
      rw [show ((ℓ : ℤ_[ℓ]) ^ (K + m)) • embO' y = ((ℓ : TotalFrac G) ^ (K + m)) * embO' y from by rw [Algebra.smul_def, map_pow, map_natCast], ← hy]; exact b_mem_B0 W σ⟩ : (⟨embO' y, Submodule.mem_sup_right ⟨y, rfl⟩⟩ : N) ∈ Msat)
    have hb_rel : W.b σ ∈ BrelK W hSram := by
      rw [hy, show ((ℓ : TotalFrac G) ^ (K + m)) * embO' y = ((ℓ : TotalFrac G) ^ m) * (((ℓ : ℤ_[ℓ]) ^ K) • embO' y) from by rw [Algebra.smul_def, map_pow, map_natCast, ← mul_assoc, ← pow_add, add_comm m K]]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨_, B0_le_B W hSram (hK' _ hy_sat), rfl⟩)
    ext1; apply Subtype.ext
    change (Brel W hSram).mkQ ⟨((psiGal (O := O) (G' := G') (χ := χ) (θ := θ) σ)⁻¹).val • W.b σ, (B_RΨ W hSram).smul_mem _ (b_mem_B W hSram σ)⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact (BrelK W hSram).smul_mem _ hb_rel
  exact Subgroup.isOpen_of_mem_nhds (kerKappaH hG'_coprime hG'_index hχ_odd hΘ_not_unit W hSram)
    (Filter.mem_of_superset ((hopen_H.inter (isOpen_iInter_of_finite fun f ↦ G.continuous f n)).mem_nhds ⟨map_one _, Set.mem_iInter.mpr fun f i j ↦ by simp⟩) hsub)

private lemma mkQ_tsub_smul_eq (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (t : E.Tsub) (x : TotalFrac G) (hx : x ∈ B W hSram) (htx : t • x ∈ B W hSram)
    (r : trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
    (hr : t - algebraMap (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ) E.Tsub r ∈ I_sub E) :
    (Brel W hSram).mkQ ⟨t • x, htx⟩ = r • (Brel W hSram).mkQ ⟨x, hx⟩ := by
  rw [← LinearMap.map_smul, ← sub_eq_zero]
  change (Brel W hSram).mkQ ⟨t • x, htx⟩ - (Brel W hSram).mkQ ⟨r • x, (B_RΨ W hSram).smul_mem r hx⟩ = 0
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change t • x - r • x ∈ BrelK W hSram
  rw [show t • x - r • x = TotalFrac.ofTsubHom G (t - algebraMap _ E.Tsub r) * x by
    change TotalFrac.ofTsubHom G t * x - algebraMap _ (TotalFrac G) r * x = _; rw [(TotalFrac.ofTsubHom G).map_sub, sub_mul]; rfl]
  exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨_, hr, x, hx, rfl⟩))

/-- The values `{κ(σ) : σ ∈ Gal(New.Ω/F)}` generate `B⁰` over `R_Ψ` (DK `dk.txt L3946–3947`). -/
theorem span_range_kappa_eq_top (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram)
    (hG'_index : ∃ k : ℕ, G'.index = ℓ ^ k)
    (hχ_odd : ∀ g : G', (g : H ≃ₐ[F] H) = cmConjAut F H → χ g = -1) :
    Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
      (Set.range fun σ : Gal(New.Ω/F) ↦ (kappa W hSram hG'_index hχ_odd σ).val) = ⊤ := by
  rw [eq_top_iff]
  let S₀ := Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
    (Set.range fun σ : Gal(New.Ω/F) ↦ (kappa W hSram hG'_index hχ_odd σ).val)
  let psi := psiGal (O := O) (G' := G') (χ := χ) (θ := θ)
  have hb_mem : ∀ σ : Gal(New.Ω/F), (⟨(Brel W hSram).mkQ ⟨W.b σ, b_mem_B W hSram σ⟩,
      ⟨⟨W.b σ, b_mem_B W hSram σ⟩, b_mem_B0 W σ, rfl⟩⟩ : B0Quot W hSram) ∈ S₀ := fun σ ↦ by
    have hsmul : (psi σ).val • (kappa W hSram hG'_index hχ_odd σ).val =
        ⟨(Brel W hSram).mkQ ⟨W.b σ, b_mem_B W hSram σ⟩, ⟨⟨W.b σ, b_mem_B W hSram σ⟩, b_mem_B0 W σ, rfl⟩⟩ := by
      apply Subtype.ext; rw [Submodule.coe_smul]
      change (psi σ).val • (Brel W hSram).mkQ ⟨((psi σ)⁻¹).val • W.b σ, _⟩ = (Brel W hSram).mkQ ⟨W.b σ, b_mem_B W hSram σ⟩
      rw [← LinearMap.map_smul]; congr 1; apply Subtype.ext
      change (psi σ).val • (((psi σ)⁻¹).val • W.b σ) = W.b σ; rw [← mul_smul, Units.mul_inv, one_smul]
    rw [← hsmul]; exact S₀.smul_mem _ (Submodule.subset_span ⟨σ, rfl⟩)
  have hB0_mem : ∀ x (hx : x ∈ B0 W), (⟨(Brel W hSram).mkQ ⟨x, B0_le_B W hSram hx⟩,
      ⟨⟨x, B0_le_B W hSram hx⟩, hx, rfl⟩⟩ : B0Quot W hSram) ∈ S₀ := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hx' => obtain ⟨σ, rfl⟩ := hx'; exact hb_mem σ
    | zero => exact S₀.zero_mem
    | add _ _ _ _ ihx ihy => exact S₀.add_mem ihx ihy
    | smul t x hx ih =>
      obtain ⟨r, hr⟩ := exists_sub_mem_I_sub E t
      have hstep : (⟨(Brel W hSram).mkQ ⟨t • x, B0_le_B W hSram ((B0 W).smul_mem t hx)⟩,
          ⟨⟨t • x, B0_le_B W hSram ((B0 W).smul_mem t hx)⟩, (B0 W).smul_mem t hx, rfl⟩⟩ : B0Quot W hSram) =
          r • ⟨(Brel W hSram).mkQ ⟨x, B0_le_B W hSram hx⟩, ⟨⟨x, B0_le_B W hSram hx⟩, hx, rfl⟩⟩ :=
        Subtype.ext (by rw [Submodule.coe_smul]; exact mkQ_tsub_smul_eq W hSram t x _ _ r hr)
      rw [hstep]; exact S₀.smul_mem r ih
  rintro ⟨_, ⟨⟨x, _⟩, hx0, rfl⟩⟩ _; exact hB0_mem x hx0

/-- The images of `{-A_v / C_v : v ∈ Sram}` generate `B¹` over `R_Ψ` (DK `dk.txt L3951–3954`). -/
theorem span_A_over_C_B1_eq_top (W : WrenchData E G) (hSram : IsRamifiedPrimeSet F H Sram) :
    Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
      (Set.range fun v : Sram ↦
        (B0Sub W hSram).mkQ ((Brel W hSram).mkQ
          ⟨- W.A_over_C v.1 (mem_asIdeal_of_mem_Sram D hSram v.2),
            (B_RΨ W hSram).neg_mem (A_over_C_mem_B W hSram v.2)⟩)) = ⊤ := by
  rw [eq_top_iff]
  let S₁ := Submodule.span (trivialZeroFreeChiComponent O (H ≃ₐ[F] H) G' χ θ)
    (Set.range fun v : Sram ↦ (B0Sub W hSram).mkQ ((Brel W hSram).mkQ
      ⟨- W.A_over_C v.1 (mem_asIdeal_of_mem_Sram D hSram v.2), (B_RΨ W hSram).neg_mem (A_over_C_mem_B W hSram v.2)⟩))
  let B1span := Submodule.span E.Tsub (Set.range fun v : Sram ↦ W.A_over_C v.1 (mem_asIdeal_of_mem_Sram D hSram v.2))
  have hB1_le_B : B1span ≤ B W hSram := le_sup_right
  have hB1_mem : ∀ x (hx : x ∈ B1span), (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x, hB1_le_B hx⟩) ∈ S₁ := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ hx' => obtain ⟨v, rfl⟩ := hx'; convert S₁.neg_mem (Submodule.subset_span ⟨v, rfl⟩) using 1; rw [← map_neg, ← map_neg]; congr 2; ext1; simp
    | zero => convert S₁.zero_mem; rw [← map_zero (B0Sub W hSram).mkQ, ← map_zero (Brel W hSram).mkQ]; rfl
    | add _ _ _ _ ihx ihy => convert S₁.add_mem ihx ihy; rw [← map_add, ← map_add]; rfl
    | smul t x hx ih =>
      obtain ⟨r, hr⟩ := exists_sub_mem_I_sub E t
      have hstep : (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨t • x, hB1_le_B (B1span.smul_mem t hx)⟩) =
          r • (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x, hB1_le_B hx⟩) := by
        rw [← LinearMap.map_smul]; exact congrArg (B0Sub W hSram).mkQ (mkQ_tsub_smul_eq W hSram t x _ _ r hr)
      rw [hstep]; exact S₁.smul_mem r ih
  intro z _; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hx
  have hx₀_zero : (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x₀, B0_le_B W hSram hx₀⟩) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨⟨x₀, B0_le_B W hSram hx₀⟩, hx₀, rfl⟩
  change (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x₀ + x₁, hx⟩) ∈ S₁
  rw [show (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x₀ + x₁, hx⟩) =
      (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x₀, B0_le_B W hSram hx₀⟩) +
      (B0Sub W hSram).mkQ ((Brel W hSram).mkQ ⟨x₁, hB1_le_B hx₁⟩) from by rw [← map_add, ← map_add]; rfl, hx₀_zero, zero_add]
  exact hB1_mem x₁ hx₁

end CocycleLaw

end Lib.BrumerStark.Ribet
