module

public import Lib.BrumerStark.ClassNumber.Lemma56
public import Lib.BrumerStark.ClassNumber.Lemma56Defs
import Lib.BrumerStark.ClassNumber.ArtinFormalism
import Lib.BrumerStark.ClassNumber.BaseFieldAscent
import Lib.BrumerStark.ClassNumber.PadicDVR
import Lib.BrumerStark.ClassNumber.PerCharBound
import Lib.BrumerStark.ClassNumber.StickelbergerIntegral
import Lib.BrumerStark.Core.LValueUnique
import Lib.BrumerStark.Core.TrivialZeroFree
import Lib.BrumerStark.Ribet.RingBridge
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# Dasgupta–Kakde Lemma 5.6

`card_rayDual_chiComponentModNorm_eq` (Dasgupta–Kakde (2023), Lemma 5.6): assuming
`FittingInclusionProp`, when `Σ_ℓ ≠ ∅` and `I ≠ ⊥` is an `ℓ`-subgroup contained in every inertia
group above `Σ_ℓ`, `#(R_I ⊗ Cl^T(H)^∨) = #(O ⧸ (∏_{α ∈ Ψ_χ, α(I) ≠ 1} α(Θ_{Sram,T}^#)))`.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct nonZeroDivisors
  IsMulCommutative Pointwise

namespace Lib.BrumerStark.ClassNumber

section Helpers

private theorem map_charEval_int {R₁ R₂ G : Type*} [CommRing R₁] [CommRing R₂] [CommGroup G]
    (f : R₁ →+* R₂) (ρ : G →* R₁ˣ) (a : MonoidAlgebra ℤ G) :
    f (ρ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ R₁) a)) =
      ((Units.map f.toMonoidHom).comp ρ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ R₂) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp | add x y hx hy => simp only [map_add, hx, hy]
  | single g n => simp only [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, TauCeti.DiagonalizableGroup.point_single, smul_eq_mul, map_mul, eq_intCast, map_intCast, MonoidHom.comp_apply, Units.coe_map]; rfl

private theorem euler_unit_of_unramified_not_sigmaEll {ℓ : ℕ} [Fact ℓ.Prime]
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (B : CharBridge O (H ≃ₐ[F] H)) {G' : Subgroup (H ≃ₐ[F] H)}
    (hG'_cop : Nat.Coprime (Nat.card G') ℓ) (hG'_idx : ∃ k : ℕ, G'.index = ℓ ^ k)
    {χ : G' →* Oˣ} (hχ_inj : Function.Injective χ)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ Sram) (hv_not : v ∉ sigmaEll F H Sram G')
    {π : (v.adicCompletion F)ˣ}
    (hπ : TauCeti.normalizedValuation (v.adicCompletion F) π = Multiplicative.ofAdd (1 : ℤ))
    {ψ : (H ≃ₐ[F] H) →* Oˣ} (hψ : ψ.comp G'.subtype = χ) (hunr : (galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v) :
    let g_v := ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)
    (galCharToHecke F H (B.toComplex ψ)).localValue v = (B.toComplex ψ g_v : ℂ) ∧ IsUnit ((1 : O) - (ψ g_v : O)) := by
  classical
  let g_v := ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v π)
  have hπ_val : (Valued.v : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ))).IsUniformizer (π : v.adicCompletion F) := by
    have h1 : TauCeti.normalizedValuationWithZero (v.adicCompletion F) (π : v.adicCompletion F) = WithZero.exp (1 : ℤ) := by rw [TauCeti.normalizedValuationWithZero_coe, hπ]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1; have h2 : Valued.v (π : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by simpa using congrArg (·⁻¹) h1
    rwa [Valuation.IsUniformizer, Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_mem_range ⟨_, h2⟩]
  refine ⟨by rw [hunr.localValue_eq _ hπ_val]; simp [NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom, galCharToHecke], ?_⟩
  have hnot := hv_not; simp only [sigmaEll, Finset.mem_filter, hv, true_and, not_forall] at hnot
  obtain ⟨w, hw_lo, hne⟩ := hnot; obtain ⟨⟨σ, hσmem⟩, hσ1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  have hσ_stab : σ ∈ MulAction.stabilizer (H ≃ₐ[F] H) w.asIdeal := by rw [MulAction.mem_stabilizer_iff, show σ • w.asIdeal = (actPlace σ w).asIdeal from by rw [asIdeal_actPlace]; rfl, show actPlace σ w = w from hσmem.1]
  have : w.asIdeal.LiesOver v.asIdeal := hw_lo; obtain ⟨x, hx⟩ := (by rw [range_localArtinAt v w]; exact ⟨σ, hσ_stab, rfl⟩ : Group.Abelianization.of σ ∈ (localArtinAt F H v).range)
  have hart : ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x) = σ := Group.Abelianization.of_injective <| by
    have h1 := of_ideleClassArtinMap F H IsSepClosed.lift (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v x); rw [IdeleClassGroup.ofAdicCompletion_apply, globalArtinMap_local, toMul_ofMul] at h1; exact h1.trans hx
  let k : ℤ := (TauCeti.normalizedValuation (v.adicCompletion F) x).toAdd; let u : (v.adicCompletion F)ˣ := x * π ^ (-k)
  have hu_norm : TauCeti.normalizedValuation (v.adicCompletion F) u = 1 := Multiplicative.toAdd.injective (by simp [u, k, hπ])
  have hu_val : Valued.v (u : v.adicCompletion F) = 1 := by
    have h1 : TauCeti.normalizedValuationWithZero (v.adicCompletion F) (u : v.adicCompletion F) = 1 := by rw [TauCeti.normalizedValuationWithZero_coe, hu_norm]; rfl
    rw [HeightOneSpectrum.normalizedValuationWithZero_adicCompletion] at h1; simpa using congrArg (·⁻¹) h1
  let u₀ : (v.adicCompletionIntegers F)ˣ := ⟨⟨u, le_of_eq hu_val⟩, ⟨(u⁻¹ : (v.adicCompletion F)ˣ), by change Valued.v ((u⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) ≤ 1; rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val, inv_one]⟩, Subtype.ext (Units.mul_inv u), Subtype.ext (Units.inv_mul u)⟩
  have hval_C : B.toComplex ψ σ = B.toComplex ψ g_v ^ k := Units.ext <| by
    have hres_u : (B.toComplex ψ (ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v u)) : ℂ) = 1 := by simpa [u₀, NumberField.HeckeCharacter.restrict, MulChar.ofUnitHom, galCharToHecke] using (NumberField.HeckeCharacter.isUnramifiedAt_iff.mp hunr) u₀
    rw [← hart, show x = u * π ^ k by simp [u, mul_assoc]]; simp only [map_mul, map_zpow, Units.val_mul, hres_u, one_mul, Units.val_zpow_eq_zpow_val]; rfl
  have hval_O : ψ σ = ψ g_v ^ k := by
    have htoC : ∀ g, Units.map B.toC.toMonoidHom (B.liftChar ψ g) = B.toComplex ψ g := fun g ↦ Units.ext (B.toC_liftChar_apply ψ g)
    have htoO : ∀ g, Units.map B.toO.toMonoidHom (B.liftChar ψ g) = ψ g := fun g ↦ Units.ext (B.toO_liftChar_apply ψ g)
    have hb : B.liftChar ψ σ = B.liftChar ψ g_v ^ k := (Units.map_injective B.toC_injective) (by rw [map_zpow, htoC, htoC, hval_C])
    have ho := congrArg (Units.map B.toO.toMonoidHom) hb; rw [map_zpow, htoO, htoO] at ho; exact ho
  let m := G'.index; obtain ⟨j, hj⟩ := hG'_idx
  have hgv_pow_ne1 : (ψ g_v) ^ m ≠ 1 := fun h ↦ by
    let _ : Fintype G' := Fintype.ofFinite _; let σ' : G' := ⟨σ, hσmem.2⟩
    have hdvd : orderOf (χ σ') ∣ Nat.card G' := orderOf_dvd_of_pow_eq_one (by rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one])
    have hdvd2 : orderOf (χ σ') ∣ m := orderOf_dvd_of_pow_eq_one <| by change (χ σ') ^ m = 1; rw [← hψ]; change (ψ σ) ^ m = 1; rw [hval_O, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]
    have hcop : Nat.Coprime (Nat.card G') m := by dsimp only [m]; rw [hj]; exact hG'_cop.pow_right j
    exact hσ1 (Subtype.ext (congrArg (Subtype.val : G' → H ≃ₐ[F] H) (hχ_inj ((orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hdvd2))).trans (map_one χ).symm))))
  have hgv_mem : g_v ^ m ∈ G' := by let _ := Fintype.ofFinite ((H ≃ₐ[F] H) ⧸ G'); rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, show m = Nat.card ((H ≃ₐ[F] H) ⧸ G') from Subgroup.index_eq_card G', Nat.card_eq_fintype_card]; exact pow_card_eq_one
  let ζ : Oˣ := χ ⟨g_v ^ m, hgv_mem⟩; have hζ_eq : ζ = (ψ g_v) ^ m := by simpa [ζ] using (DFunLike.congr_fun hψ ⟨g_v ^ m, hgv_mem⟩).symm
  have hζ_pow : ζ ^ Nat.card G' = 1 := by let _ := Fintype.ofFinite G'; rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  obtain ⟨w_u, hw_u⟩ := isUnit_one_sub_of_coprime_order hζ_pow hG'_cop (hζ_eq ▸ hgv_pow_ne1)
  have hfac : (1 - (ψ g_v : O)) * ∑ i ∈ Finset.range m, (ψ g_v : O) ^ i = 1 - (ζ : O) := by
    rw [hζ_eq, Units.val_pow_eq_pow_val]; calc (1 - (ψ g_v : O)) * ∑ i ∈ Finset.range m, (ψ g_v : O) ^ i = -((∑ i ∈ Finset.range m, (ψ g_v : O) ^ i) * ((ψ g_v : O) - 1)) := by ring
      _ = -((ψ g_v : O) ^ m - 1) := by rw [geom_sum_mul]
      _ = 1 - (ψ g_v : O) ^ m := by ring
  exact isUnit_of_mul_isUnit_left (hfac.symm ▸ (⟨w_u, hw_u⟩ : IsUnit (1 - (ζ : O))))

private theorem euler_zero_of_mem_sigmaEll
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H] [IsAbelianGalois F H]
    {Sram : Finset (HeightOneSpectrum (𝓞 F))} {O : Type} [CommRing O] [IsDomain O]
    (B : CharBridge O (H ≃ₐ[F] H)) {G' I : Subgroup (H ≃ₐ[F] H)}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∈ sigmaEll F H Sram G')
    (hI_inertia : ∀ v ∈ sigmaEll F H Sram G', ∀ w : HeightOneSpectrum (𝓞 H),
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H))
    {α : (H ≃ₐ[F] H) →* Oˣ} (hI_not : ¬ I ≤ α.ker) :
    (open Classical in if (galCharToHecke F H (B.toComplex α)).IsUnramifiedAt v then
      (galCharToHecke F H (B.toComplex α)).localValue v else 0) = 0 := by
  classical
  obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 H)))
  let w : HeightOneSpectrum (𝓞 H) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  obtain ⟨σ, hσ⟩ := NumberField.exists_isArithFrobAt F w.asIdeal w.ne_bot
  have hnot_le : ¬ w.asIdeal.inertia (H ≃ₐ[F] H) ≤ (B.toComplex α).ker := fun hle ↦
    hI_not ((hI_inertia v hv w hQlo).trans (hle.trans (B.ker_toComplex α).le))
  have hc1 := New.Tower.alpogeCoeff_asIdeal_eq (galCharToHecke F H (B.toComplex α)) (galCharToHecke_isFiniteOrder F H (B.toComplex α)) v
  have hc2 := New.Tower.galCharToHecke_coeff_eq (B.toComplex α) v w hσ
  change (New.Tower.toAlpogeHecke (galCharToHecke F H (B.toComplex α)) _).coeff v.asIdeal = _ at hc2
  rw [← hc1, hc2, ite_eq_right_iff.mpr fun h ↦ absurd h hnot_le]

private theorem charEval_mapDomain_hom {G₁ G₂ R' : Type*} [CommGroup G₁] [CommGroup G₂] [CommRing R']
    (ι : G₂ →* G₁) (f : ℤ →+* R') (ρ : G₁ →* (R')ˣ) (ρ' : G₂ →* (R')ˣ) (hρ : ∀ σ, ρ (ι σ) = ρ' σ)
    (a : MonoidAlgebra ℤ G₂) :
    ρ.charEval (MonoidAlgebra.mapRingHom G₁ f (MonoidAlgebra.mapDomainRingHom ℤ ι a)) =
      ρ'.charEval (MonoidAlgebra.mapRingHom G₂ f a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp | add x y hx hy => simp only [map_add, hx, hy]
  | single σ n => simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapRingHom_single, MonoidHom.charEval, TauCeti.DiagonalizableGroup.point_single, hρ σ]

private theorem exists_stickelberger_baseAscent {ℓ : ℕ} [Fact ℓ.Prime]
    (F K : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    [Field K] [NumberField K] [NumberField.IsCMField K] [Algebra F K] [IsAbelianGalois F K]
    (D : DKSData ℓ F K) (Sram : Finset (HeightOneSpectrum (𝓞 F))) (hSram : IsRamifiedPrimeSet F K Sram)
    (G' : Subgroup (K ≃ₐ[F] K)) (hcG' : cmConjAut F K ∈ G') :
    letI : NumberField (IntermediateField.fixedField G') := NumberField.of_intermediateField _
    letI : NumberField.IsTotallyReal (IntermediateField.fixedField G') := isTotallyReal_fixedField G' hcG'
    letI : IsAbelianGalois (IntermediateField.fixedField G') K := IsAbelianGalois.tower_top F _ K
    ∃ Θ_p : MonoidAlgebra ℤ (K ≃ₐ[IntermediateField.fixedField G'] K),
      IsStickelbergerSharpT (IntermediateField.fixedField G') K (ramifiedPrimeSet_baseAscent Sram G')
        (primesAboveFinset F (IntermediateField.fixedField G') D.T) Θ_p := by
  let H_p := IntermediateField.fixedField G'; let _ : NumberField H_p := NumberField.of_intermediateField _
  let _ : NumberField.IsTotallyReal H_p := isTotallyReal_fixedField G' hcG'; let _ : IsAbelianGalois H_p K := IsAbelianGalois.tower_top F _ K
  let D_p := dksData_baseAscent D G' hcG'; have hSram_p := isRamifiedPrimeSet_baseAscent hSram G'
  have hT_eq : primesAboveFinset F H_p D.T = D_p.T := by
    ext w; dsimp only [D_p, dksData_baseAscent]; rw [mem_primesAboveFinset_iff, mem_primesAboveFinset]
    exact ⟨fun ⟨v, hv, hlo⟩ ↦ (under_eq_iff_liesOver F _ v w).mpr hlo ▸ hv, fun hw ↦ ⟨w.under (𝓞 F), hw, (under_eq_iff_liesOver F _ (w.under (𝓞 F)) w).mp rfl⟩⟩
  exact exists_stickelbergerSharpT H_p K (ramifiedPrimeSet_baseAscent Sram G') (primesAboveFinset F H_p D.T)
    (fun v hv ↦ by by_contra h; exact hv ((hSram_p v).mpr h))
    (Finset.disjoint_left.mpr fun v hvS hvT ↦ by
      obtain ⟨v₀, hv₀T, hlo⟩ := (mem_primesAboveFinset_iff F _ D.T v).mp hvT
      exact (hSram_p v).mp hvS (D_p.hram v fun hmem ↦ D.hT_ℓ v₀ hv₀T (by rw [hlo.over, Ideal.mem_comap, map_natCast]; exact hmem)))
    (hT_eq ▸ D_p.hT_cond1)

private theorem charBridge_symm_apply_eq_iff {O G : Type*} [CommRing O] [CommGroup G]
    (B : CharBridge O G) (ψ' : G →* ℂˣ) (ψ₀ : G →* Oˣ) (g : G) :
    B.toComplex.symm ψ' g = ψ₀ g ↔ ψ' g = B.toComplex ψ₀ g :=
  ⟨fun h ↦ Units.ext <| by have hb : (B.liftChar (B.toComplex.symm ψ') g : B.baseRing) = B.liftChar ψ₀ g := B.toO_injective (by simpa [B.toO_liftChar_apply] using congrArg Units.val h); simpa [B.toC_liftChar_apply] using congrArg B.toC hb,
   fun h ↦ Units.ext <| by have hb : (B.liftChar (B.toComplex.symm ψ') g : B.baseRing) = B.liftChar ψ₀ g := B.toC_injective (by simpa [B.toC_liftChar_apply] using congrArg Units.val h); simpa [B.toO_liftChar_apply] using congrArg B.toO hb⟩

end Helpers

section Lemma56

variable {ℓ : ℕ} [Fact ℓ.Prime]
  (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H]
  [Algebra F H] [IsAbelianGalois F H]

/-- **Dasgupta–Kakde Lemma 5.6** (Dasgupta–Kakde (2023)): assuming `FittingInclusionProp`,
when `Σ_ℓ ≠ ∅` and `I ≠ ⊥` is an `ℓ`-subgroup contained in every inertia group above `Σ_ℓ`,
every `α ∈ componentNormCharSet O G G' I χ` satisfies `α(Θ_{Sram,T}^#) ≠ 0`, and
`#(R_I ⊗ Cl^T(H)^∨) = #(O ⧸ (∏_{α ∈ Ψ_χ, α(I) ≠ 1} α(Θ_{Sram,T}^#)))`. -/
theorem card_rayDual_chiComponentModNorm_eq
    {C : BaseFieldClass} (hfit : FittingInclusionFor C) (hC : C.pred F)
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
      w.asIdeal.LiesOver v.asIdeal → I ≤ w.asIdeal.inertia (H ≃ₐ[F] H))
    (Θ_sharp : MonoidAlgebra ℤ (H ≃ₐ[F] H))
    (hΘ : IsStickelbergerSharpT F H Sram D.T Θ_sharp) :
    let Ψ_I := componentNormCharSet O (H ≃ₐ[F] H) G' I χ
    letI : Fintype Ψ_I := Fintype.ofFinite Ψ_I
    let R_I := chiComponentModNorm O (H ≃ₐ[F] H) G' χ I
    (∀ α : Ψ_I, α.1.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_sharp) ≠ 0) ∧
    Nat.card (R_I ⊗[MonoidAlgebra ℤ (H ≃ₐ[F] H)] tauCetiRayDualModuleT F H D.T) =
      Nat.card (O ⧸ Ideal.span
        {∏ α : Ψ_I, α.1.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_sharp)}) := by
  classical
  let G := H ≃ₐ[F] H; let Sig_ℓ := sigmaEll F H Sram G'; let Diff := Sram \ Sig_ℓ
  let Ψ := componentCharSet O G G' χ; let Ψ_I := componentNormCharSet O G G' I χ
  let _ : Fintype Ψ := Fintype.ofFinite Ψ; let _ : Fintype Ψ_I := Fintype.ofFinite Ψ_I
  have hcG' : cmConjAut F H ∈ G' := Ribet.cmConjAut_mem_G' D.hℓ_odd hG'_index
  have h2O : IsUnit (2 : O) := Ribet.isUnit_two_of_padicIntAlgebra D.hℓ_odd O
  have hcI : cmConjAut F H ∉ I := fun hcm ↦ by
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hI_ell) ⟨cmConjAut F H, hcm⟩
    have hd1 : orderOf (cmConjAut F H) ∣ Nat.card G' := (Subgroup.orderOf_coe (⟨cmConjAut F H, hcG'⟩ : G')).symm ▸ orderOf_dvd_natCard _
    have hd2 : orderOf (cmConjAut F H) ∣ ℓ ^ k := (Subgroup.orderOf_coe (⟨cmConjAut F H, hcm⟩ : I)).symm ▸ hk ▸ dvd_rfl
    have h1 : cmConjAut F H = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ((hG'_coprime.pow_right k).gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
    have hneg : (-1 : O) = 1 := congrArg Units.val <|
      (hχ_odd ⟨cmConjAut F H, hcG'⟩ rfl).symm.trans (by have hc1 : (⟨cmConjAut F H, hcG'⟩ : G') = 1 := Subtype.ext h1; rw [hc1, map_one])
    exact h2O.ne_zero (by linear_combination -hneg)
  obtain ⟨B⟩ := exists_charBridge (ℓ := ℓ) O G
  have hodd : ∀ ψ : G →* Oˣ, ψ.comp G'.subtype = χ → B.toComplex ψ (cmConjAut F H) = -1 := fun ψ hψ ↦
    (B.toComplex_apply_eq_neg_one_iff ψ (cmConjAut F H)).mpr ((DFunLike.congr_fun hψ ⟨cmConjAut F H, hcG'⟩).trans (hχ_odd _ rfl))
  choose π_v hπ_v using fun v : HeightOneSpectrum (𝓞 F) ↦ TauCeti.exists_isUniformizer (v.adicCompletion F)
  let g_v : HeightOneSpectrum (𝓞 F) → G := fun v ↦ ideleClassArtinMap F H (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v (π_v v))
  have heuler_diff : ∀ (ψ : G →* Oˣ) (v : HeightOneSpectrum (𝓞 F)), ψ.comp G'.subtype = χ → v ∈ Diff →
      ((galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v → (galCharToHecke F H (B.toComplex ψ)).localValue v = (B.toComplex ψ (g_v v) : ℂ)) ∧
      ((if (galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v then (galCharToHecke F H (B.toComplex ψ)).localValue v else 0) ≠ 1) ∧
      IsUnit (B.toO (if (galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v then 1 - (B.liftChar ψ (g_v v) : B.baseRing) else 1)) := fun ψ v hψ hv ↦ by
    obtain ⟨hvS, hv_not⟩ := Finset.mem_sdiff.mp hv
    by_cases hunr : (galCharToHecke F H (B.toComplex ψ)).IsUnramifiedAt v
    · obtain ⟨hloc, hu⟩ := euler_unit_of_unramified_not_sigmaEll B hG'_coprime hG'_index hχ_faithful hvS hv_not ((TauCeti.isUniformizer_def (π_v v)).mp (hπ_v v)) hψ hunr
      have hO_eq : B.toO (1 - (B.liftChar ψ (g_v v) : B.baseRing)) = (1 : O) - (ψ (g_v v) : O) := by rw [map_sub, map_one, B.toO_liftChar_apply]
      have hC_ne1 : (B.toComplex ψ (g_v v) : ℂ) ≠ 1 := fun h1 ↦ hu.ne_zero <| sub_eq_zero.mpr <| by
        have hb : (B.liftChar ψ (g_v v) : B.baseRing) = 1 := B.toC_injective (by rw [B.toC_liftChar_apply, map_one, h1])
        have ho := congrArg B.toO hb; rw [B.toO_liftChar_apply, map_one] at ho; exact ho.symm
      exact ⟨fun _ ↦ hloc, by split_ifs; rw [hloc]; exact hC_ne1, by split_ifs; rw [hO_eq]; exact hu⟩
    · simp [hunr]
  have hpart1 : ∀ α : Ψ_I, α.1.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp) ≠ 0 := fun α h0 ↦ by
    rw [B.charEval_eq_zero_iff, show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl, charEval_intCast_eq_sum, hΘ] at h0
    refine (smoothedLValueT_ne_zero_iff_of_odd Sram D.T (hodd α.1 α.2.1)).mpr (fun v hv ↦ ?_) h0
    by_cases hvS : v ∈ Sig_ℓ
    · rw [euler_zero_of_mem_sigmaEll B hvS hI_inertia α.2.2]; exact zero_ne_one
    · exact (heuler_diff α.1 v α.2.1 (Finset.mem_sdiff.mpr ⟨hv, hvS⟩)).2.1
  refine ⟨hpart1, ?_⟩
  let E_base : B.baseRing := ∏ α : Ψ_I, ∏ v ∈ Diff,
    if (galCharToHecke F H (B.toComplex α.1)).IsUnramifiedAt v then 1 - (B.liftChar α.1 (g_v v) : B.baseRing) else 1
  have hE_unit : IsUnit (B.toO E_base) := by
    dsimp only [E_base]; rw [map_prod]; exact IsUnit.prod_iff.mpr fun α _ ↦ by rw [map_prod]; exact IsUnit.prod_iff.mpr fun v hv ↦ (heuler_diff α.1 v α.2.1 hv).2.2
  have hEC : B.toC E_base = ∏ α : Ψ_I, ∏ v ∈ Diff, ((1 : ℂ) -
      if (galCharToHecke F H (B.toComplex α.1)).IsUnramifiedAt v then (galCharToHecke F H (B.toComplex α.1)).localValue v else 0) := by
    dsimp only [E_base]; simp only [map_prod]; refine Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun v hv ↦ ?_
    split_ifs with hunr
    · rw [map_sub, map_one, B.toC_liftChar_apply, (heuler_diff α.1 v α.2.1 hv).1 hunr]
    · simp
  let H_p := IntermediateField.fixedField G'; let _ : NumberField H_p := NumberField.of_intermediateField _
  let _ : NumberField.IsTotallyReal H_p := isTotallyReal_fixedField G' hcG'; let _ : IsAbelianGalois H_p H := IsAbelianGalois.tower_top F _ H
  obtain ⟨Θ_p, hΘ_p⟩ := exists_stickelberger_baseAscent F H D Sram hSram G' hcG'
  let χ_p : (H ≃ₐ[H_p] H) →* Oˣ := χ.comp (galFixedFieldEquiv G').toMonoidHom
  obtain ⟨ψ₀_val, hψ₀_rest⟩ := MonoidHom.domRestrict_surjective (M := O) G' χ
  have hψ₀ : ψ₀_val ∈ Ψ := MonoidHom.ext fun g ↦ by simpa [MonoidHom.domRestrictHom_apply] using DFunLike.congr_fun hψ₀_rest g
  let χ_pC : (H ≃ₐ[H_p] H) →* ℂˣ := (B.toComplex ψ₀_val).comp (galIncl F H_p H)
  have hχ_pC_inj : Function.Injective χ_pC := fun σ₁ σ₂ h ↦ by
    have h1 : ψ₀_val ((galFixedFieldEquiv G' (σ₁ * σ₂⁻¹) : G') : G) = 1 := by
      rw [← MonoidHom.mem_ker, ← B.ker_toComplex, MonoidHom.mem_ker]; change B.toComplex ψ₀_val (galIncl F H_p H (σ₁ * σ₂⁻¹)) = 1
      change B.toComplex ψ₀_val (galIncl F H_p H σ₁) = B.toComplex ψ₀_val (galIncl F H_p H σ₂) at h; rw [map_mul, map_mul, map_inv, map_inv, h, mul_inv_cancel]
    exact eq_of_mul_inv_eq_one ((galFixedFieldEquiv G').injective (hχ_faithful ((by rw [← hψ₀]; exact h1 : χ _ = 1).trans (map_one χ).symm)))
  let Θ_p_F := MonoidAlgebra.mapDomainRingHom ℤ (galIncl F H_p H) Θ_p
  let b_full : B.baseRing := (B.liftChar ψ₀_val).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) Θ_p_F)
  have hb_full_O : B.toO b_full = χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p) := by
    rw [B.toO_charEval]; exact charEval_mapDomain_hom (galIncl F H_p H) (algebraMap ℤ O) ψ₀_val χ_p (fun σ ↦ DFunLike.congr_fun hψ₀ (galFixedFieldEquiv G' σ)) Θ_p
  have hb_full_C : B.toC b_full = ∏ ψ ∈ Finset.univ.filter (fun ψ : G →* Oˣ ↦ ψ ∈ Ψ), smoothedLValueT F H ∅ D.T (B.toComplex ψ) := by
    have hcast : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl
    rw [B.toC_charEval, charEval_mapDomain_hom (galIncl F H_p H) (algebraMap ℤ ℂ) (B.toComplex ψ₀_val) χ_pC (fun _ ↦ rfl) Θ_p, hcast, charEval_intCast_eq_sum, hΘ_p χ_pC,
      smoothedLValueT_baseAscent_ramified_eq_empty H_p H _ _ (isRamifiedPrimeSet_baseAscent hSram G') hχ_pC_inj,
      artinFormalism_smoothedLValueT_empty F H_p H D.T (fun v hv ↦ D.hram v (D.hT_ℓ v hv)) χ_pC]
    have hfilt : ∀ ψ' : G →* ℂˣ, ψ'.comp (galIncl F H_p H) = χ_pC ↔ B.toComplex.symm ψ' ∈ Ψ := fun ψ' ↦
      ⟨fun h ↦ MonoidHom.ext fun g ↦ by obtain ⟨σ, rfl⟩ := (galFixedFieldEquiv G').surjective g; exact ((charBridge_symm_apply_eq_iff B ψ' ψ₀_val _).mpr (DFunLike.congr_fun h σ)).trans (DFunLike.congr_fun hψ₀ (galFixedFieldEquiv G' σ)),
       fun h ↦ MonoidHom.ext fun σ ↦ (charBridge_symm_apply_eq_iff B ψ' ψ₀_val _).mp <| by change (B.toComplex.symm ψ') ((galFixedFieldEquiv G' σ : G') : G) = ψ₀_val ((galFixedFieldEquiv G' σ : G') : G); exact DFunLike.congr_fun (h.trans hψ₀.symm) (galFixedFieldEquiv G' σ)⟩
    exact Finset.prod_bij (fun ψ' _ ↦ B.toComplex.symm ψ') (fun ψ' hψ' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt ψ').mp (Finset.mem_filter.mp hψ').2⟩)
      (fun _ _ _ _ h ↦ B.toComplex.symm.injective h) (fun ψ hψ ↦ ⟨B.toComplex ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt _).mpr (by rw [MulEquiv.symm_apply_apply]; exact (Finset.mem_filter.mp hψ).2)⟩, B.toComplex.symm_apply_apply ψ⟩)
      (fun ψ' _ ↦ by rw [B.toComplex.apply_symm_apply])
  let H_I := IntermediateField.fixedField I; let _ : NumberField H_I := NumberField.of_intermediateField _
  let _ : IsAbelianGalois F H_I := IsAbelianGalois.tower_bot F _ H; let _ : NumberField.IsCMField H_I := isCMField_fixedField I hcI
  let G_I := H_I ≃ₐ[F] H_I; let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) H_I
  have hπ_surj : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective H
  have hπ_ker : π.ker = I := by rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  let eG' := primeToEllMapFixedFieldEquiv F H G' hG'_coprime I hI_ell; let G'_I : Subgroup G_I := G'.map π; let χ_I : G'_I →* Oˣ := χ.comp eG'.symm.toMonoidHom
  have hG'_I_cop : Nat.Coprime (Nat.card G'_I) ℓ := (Nat.card_congr eG'.toEquiv) ▸ hG'_coprime
  have hG'_I_idx : ∃ k : ℕ, G'_I.index = ℓ ^ k := by
    let q : G ⧸ G' →* G_I ⧸ G'_I := QuotientGroup.map G' G'_I π (Subgroup.le_comap_map π G')
    have hq_surj : Function.Surjective q := fun y ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y; obtain ⟨g, rfl⟩ := hπ_surj x; exact ⟨QuotientGroup.mk g, rfl⟩
    have hdvd : G'_I.index ∣ G'.index := by rw [Subgroup.index_eq_card, Subgroup.index_eq_card, ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hq_surj).toEquiv]; exact ⟨Nat.card q.ker, (Subgroup.card_mul_index q.ker).symm.trans (mul_comm _ _)⟩
    obtain ⟨k, hk⟩ := hG'_index; obtain ⟨k', _, hk'⟩ := (Nat.dvd_prime_pow (Fact.out : ℓ.Prime)).mp (hk ▸ hdvd); exact ⟨k', hk'⟩
  have hχ_I_inj : Function.Injective χ_I := hχ_faithful.comp eG'.symm.injective
  have hχ_I_odd : ∀ g : G'_I, (g : G_I) = cmConjAut F H_I → χ_I g = -1 := fun g hg ↦ by
    have hge : g = eG' ⟨cmConjAut F H, hcG'⟩ := Subtype.ext (hg.trans (restrictNormal_cmConjAut_fixedField I hcI).symm)
    rw [hge]; change χ (eG'.symm (eG' ⟨cmConjAut F H, hcG'⟩)) = -1; rw [eG'.symm_apply_apply]; exact hχ_odd _ rfl
  have _ : HasEnoughRootsOfUnity O (Monoid.exponent G_I) := HasEnoughRootsOfUnity.of_dvd O <|
    Monoid.exponent_dvd_of_forall_pow_eq_one fun y ↦ by obtain ⟨g, rfl⟩ := hπ_surj y; rw [← map_pow, Monoid.pow_exponent_eq_one, map_one]
  let D_I := dksData_fixedField D I hcI; let Sram_I := ramifiedPrimeSet_fixedField Sram I; have hSram_I := isRamifiedPrimeSet_fixedField hSram I
  have hcG'_I : cmConjAut F H_I ∈ G'_I := (restrictNormal_cmConjAut_fixedField I hcI) ▸ Subgroup.mem_map_of_mem π hcG'
  let H_Ip := IntermediateField.fixedField G'_I; let _ : NumberField H_Ip := NumberField.of_intermediateField _
  let _ : NumberField.IsTotallyReal H_Ip := isTotallyReal_fixedField G'_I hcG'_I; let _ : IsAbelianGalois H_Ip H_I := IsAbelianGalois.tower_top F _ H_I
  obtain ⟨Θ_Ip, hΘ_Ip⟩ := exists_stickelberger_baseAscent F H_I D_I Sram_I hSram_I G'_I hcG'_I
  let χ_Ip : (H_I ≃ₐ[H_Ip] H_I) →* Oˣ := χ_I.comp (galFixedFieldEquiv G'_I).toMonoidHom
  obtain ⟨ψ₀_I, hψ₀_I_rest⟩ := MonoidHom.domRestrict_surjective (M := O) G'_I χ_I
  have hψ₀_I : ψ₀_I.comp G'_I.subtype = χ_I := MonoidHom.ext fun g ↦ by simpa [MonoidHom.domRestrictHom_apply] using DFunLike.congr_fun hψ₀_I_rest g
  let β₀ : G →* Oˣ := ψ₀_I.comp π
  have hβ₀_Ψ : β₀ ∈ Ψ := MonoidHom.ext fun g ↦ (DFunLike.congr_fun hψ₀_I (eG' g)).trans (by simp [χ_I])
  have hβ₀_ker : π.ker ≤ (B.liftChar β₀).ker := fun σ hσ ↦ by
    rw [MonoidHom.mem_ker]; apply Units.ext; apply B.toO_injective
    have hβ1 : β₀ σ = 1 := by change ψ₀_I (π σ) = 1; rw [MonoidHom.mem_ker.mp hσ, map_one]
    simp [B.toO_liftChar_apply, hβ1]
  let ρ_B : G_I →* B.baseRingˣ := π.liftOfSurjective hπ_surj ⟨B.liftChar β₀, hβ₀_ker⟩
  let ρ_C : G_I →* ℂˣ := (Units.map B.toC.toMonoidHom).comp ρ_B
  have hρ_B_comp : ρ_B.comp π = B.liftChar β₀ := MonoidHom.ext fun g ↦ π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ_surj) ⟨B.liftChar β₀, hβ₀_ker⟩ g
  have hρ_C_comp : ρ_C.comp π = B.toComplex β₀ := by rw [← B.map_toC_liftChar β₀, ← hρ_B_comp]; rfl
  have hρ_O : (Units.map B.toO.toMonoidHom).comp ρ_B = ψ₀_I := by
    apply MonoidHom.ext; intro y; obtain ⟨g, rfl⟩ := hπ_surj y; change Units.map B.toO.toMonoidHom ((ρ_B.comp π) g) = β₀ g; rw [hρ_B_comp]; exact DFunLike.congr_fun (B.map_toO_liftChar β₀) g
  let χ_IpC : (H_I ≃ₐ[H_Ip] H_I) →* ℂˣ := ρ_C.comp (galIncl F H_Ip H_I)
  have hχ_IpC_inj : Function.Injective χ_IpC := fun σ₁ σ₂ h ↦ by
    have h1 : ψ₀_I ((galFixedFieldEquiv G'_I (σ₁ * σ₂⁻¹) : G'_I) : G_I) = 1 := by
      have hc : ρ_C ((galFixedFieldEquiv G'_I (σ₁ * σ₂⁻¹) : G'_I) : G_I) = 1 := by
        change ρ_C (galIncl F H_Ip H_I (σ₁ * σ₂⁻¹)) = 1; change ρ_C (galIncl F H_Ip H_I σ₁) = ρ_C (galIncl F H_Ip H_I σ₂) at h; rw [map_mul, map_mul, map_inv, map_inv, h, mul_inv_cancel]
      have hb : ρ_B ((galFixedFieldEquiv G'_I (σ₁ * σ₂⁻¹) : G'_I) : G_I) = 1 := (Units.map_injective B.toC_injective) (by rw [map_one]; exact hc)
      rw [← hρ_O]; exact congrArg (Units.map B.toO.toMonoidHom) hb |>.trans (map_one _)
    exact eq_of_mul_inv_eq_one ((galFixedFieldEquiv G'_I).injective (hχ_I_inj ((by rw [← hψ₀_I]; exact h1 : χ_I _ = 1).trans (map_one χ_I).symm)))
  let Θ_Ip_G := MonoidAlgebra.mapDomainRingHom ℤ (galIncl F H_Ip H_I) Θ_Ip
  let b_I : B.baseRing := ρ_B.charEval (MonoidAlgebra.mapRingHom G_I (algebraMap ℤ B.baseRing) Θ_Ip_G)
  have hb_I_O : B.toO b_I = χ_Ip.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_Ip) := by
    rw [map_charEval_int B.toO ρ_B Θ_Ip_G, hρ_O]; exact charEval_mapDomain_hom (galIncl F H_Ip H_I) (algebraMap ℤ O) ψ₀_I χ_Ip (fun σ ↦ DFunLike.congr_fun hψ₀_I (galFixedFieldEquiv G'_I σ)) Θ_Ip
  have hb_I_C : B.toC b_I = ∏ β ∈ (Finset.univ.filter (fun ψ : G →* Oˣ ↦ ψ ∈ Ψ)).filter (fun ψ ↦ ¬ ¬ I ≤ ψ.ker), smoothedLValueT F H ∅ D.T (B.toComplex β) := by
    have hcast : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl
    rw [map_charEval_int B.toC ρ_B Θ_Ip_G, charEval_mapDomain_hom (galIncl F H_Ip H_I) (algebraMap ℤ ℂ) ρ_C χ_IpC (fun _ ↦ rfl) Θ_Ip, hcast, charEval_intCast_eq_sum, hΘ_Ip χ_IpC,
      smoothedLValueT_baseAscent_ramified_eq_empty H_Ip H_I _ _ (isRamifiedPrimeSet_baseAscent hSram_I G'_I) hχ_IpC_inj,
      artinFormalism_smoothedLValueT_empty F H_Ip H_I D_I.T (fun v hv ↦ D_I.hram v (D_I.hT_ℓ v hv)) χ_IpC]
    have hfilt_I : ∀ ψ_I : G_I →* ℂˣ, ψ_I.comp (galIncl F H_Ip H_I) = χ_IpC ↔ (B.toComplex.symm (ψ_I.comp π) ∈ Ψ ∧ I ≤ (B.toComplex.symm (ψ_I.comp π)).ker) := fun ψ_I ↦
      ⟨fun h ↦ ⟨MonoidHom.ext fun g ↦ by
          let σ := (galFixedFieldEquiv G'_I).symm ⟨π g.1, Subgroup.mem_map_of_mem π g.2⟩
          have hσ_eq : galIncl F H_Ip H_I σ = π g.1 := congrArg Subtype.val ((galFixedFieldEquiv G'_I).apply_symm_apply _)
          have hval : (ψ_I.comp π) g.1 = B.toComplex β₀ g.1 := by have := DFunLike.congr_fun h σ; change ψ_I (galIncl F H_Ip H_I σ) = ρ_C (galIncl F H_Ip H_I σ) at this; rw [hσ_eq] at this; exact this.trans (DFunLike.congr_fun hρ_C_comp g.1)
          exact ((charBridge_symm_apply_eq_iff B (ψ_I.comp π) β₀ g.1).mpr hval).trans (DFunLike.congr_fun hβ₀_Ψ g),
        by rw [← B.ker_toComplex (B.toComplex.symm (ψ_I.comp π)), B.toComplex.apply_symm_apply, ← hπ_ker]; exact fun x hx ↦ by simp [MonoidHom.mem_ker.mp hx]⟩,
       fun ⟨hΨ, _⟩ ↦ MonoidHom.ext fun σ ↦ by
          let g : G' := eG'.symm (galFixedFieldEquiv G'_I σ)
          have hg_eq : π g.1 = galIncl F H_Ip H_I σ := congrArg Subtype.val (eG'.apply_symm_apply (galFixedFieldEquiv G'_I σ))
          have hval := (charBridge_symm_apply_eq_iff B (ψ_I.comp π) β₀ g.1).mp ((DFunLike.congr_fun hΨ g).trans (DFunLike.congr_fun hβ₀_Ψ g).symm)
          change ψ_I (π g.1) = (B.toComplex β₀) g.1 at hval; change ψ_I (galIncl F H_Ip H_I σ) = ρ_C (galIncl F H_Ip H_I σ)
          rw [← hg_eq, hval, ← DFunLike.congr_fun hρ_C_comp g.1]; rfl⟩
    refine Finset.prod_bij (fun ψ_I _ ↦ B.toComplex.symm (ψ_I.comp π))
      (fun ψ_I hψ_I ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact (hfilt_I ψ_I).mp (Finset.mem_filter.mp hψ_I).2)
      (fun _ _ _ _ h ↦ MonoidHom.ext fun y ↦ by obtain ⟨g, rfl⟩ := hπ_surj y; simpa [B.toComplex.apply_symm_apply] using congrArg (fun f ↦ B.toComplex f g) h)
      (fun β hβ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hβ
        have hker : π.ker ≤ (B.toComplex β).ker := by rw [hπ_ker, B.ker_toComplex]; exact hβ.2
        let ψ_I : G_I →* ℂˣ := π.liftOfSurjective hπ_surj ⟨B.toComplex β, hker⟩
        have hcomp : ψ_I.comp π = B.toComplex β := MonoidHom.ext fun g ↦ π.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hπ_surj) ⟨B.toComplex β, hker⟩ g
        exact ⟨ψ_I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hfilt_I ψ_I).mpr (by simpa [hcomp, B.toComplex.symm_apply_apply] using hβ)⟩, by simp [hcomp, B.toComplex.symm_apply_apply]⟩)
      (fun ψ_I _ ↦ by rw [B.toComplex.apply_symm_apply, show D_I.T = D.T from rfl, smoothedLValueT_intermediate_eq F H H_I ∅ D.T ψ_I])
  let A_base : B.baseRing := ∏ α : Ψ_I, (B.liftChar α.1).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) Θ_sharp)
  have hC_eq : B.toC (A_base * b_I) = B.toC (b_full * E_base) := by
    have hcast : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl
    have hΘ_val : ∀ α : Ψ_I, (B.toComplex α.1).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℂ) Θ_sharp) = smoothedLValueT F H Sram D.T (B.toComplex α.1) := fun α ↦ by rw [hcast, charEval_intCast_eq_sum, hΘ (B.toComplex α.1)]
    have hA_C : B.toC A_base = (∏ α ∈ (Finset.univ.filter (fun ψ : G →* Oˣ ↦ ψ ∈ Ψ)).filter (fun ψ ↦ ¬ I ≤ ψ.ker), smoothedLValueT F H ∅ D.T (B.toComplex α)) * B.toC E_base := by
      dsimp only [A_base]; rw [map_prod, hEC]; simp_rw [B.toC_charEval, hΘ_val]
      have hsplit : (∏ α : Ψ_I, smoothedLValueT F H Sram D.T (B.toComplex α.1)) = (∏ α : Ψ_I, smoothedLValueT F H ∅ D.T (B.toComplex α.1)) *
          ∏ α : Ψ_I, ∏ v ∈ Diff, ((1 : ℂ) - if (galCharToHecke F H (B.toComplex α.1)).IsUnramifiedAt v then (galCharToHecke F H (B.toComplex α.1)).localValue v else 0) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun α _ ↦ ?_; simp only [smoothedLValueT, Finset.prod_empty, mul_one]
        rw [show Sram = Sig_ℓ ∪ Diff from (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm, Finset.prod_union disjoint_sdiff_self_right,
          Finset.prod_eq_one (fun v hv ↦ by rw [euler_zero_of_mem_sigmaEll B hv hI_inertia α.2.2, sub_zero]), one_mul]; ring
      rw [hsplit]; congr 1; refine Finset.prod_bij (fun α _ ↦ α.1)
        (fun α _ ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨α.2.1, α.2.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun α hα ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; exact ⟨⟨α, hα.1, hα.2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [map_mul, map_mul, hA_C, hb_I_C, hb_full_C, mul_assoc, mul_comm (B.toC E_base), ← mul_assoc, Finset.prod_filter_mul_prod_filter_not]
  have hprod_eq : (∏ α : Ψ_I, α.1.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp)) * χ_Ip.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_Ip) =
      χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p) * B.toO E_base := by
    have hO_eq := congrArg B.toO (B.toC_injective hC_eq); rw [map_mul, map_mul, hb_I_O, hb_full_O] at hO_eq; simpa only [A_base, map_prod, B.toO_charEval] using hO_eq
  let prod_I := ∏ α : Ψ_I, α.1.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) Θ_sharp)
  let y_sub := χ_Ip.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_Ip); let y_full := χ_p.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_p)
  have hprod_I_ne0 : prod_I ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α _ ↦ hpart1 α
  have hcard_mul_O : Nat.card (O ⧸ Ideal.span {prod_I}) * Nat.card (O ⧸ Ideal.span {y_sub}) = Nat.card (O ⧸ Ideal.span {y_full}) := by
    rw [← Ideal.natCard_quotient_span_singleton_mul (mem_nonZeroDivisors_of_ne_zero hprod_I_ne0) y_sub, hprod_eq, Ideal.span_singleton_mul_right_unit hE_unit]
  have hcard_full := card_rayDual_chiComponent_eq hfit F H hC D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd Θ_p hΘ_p
  have hcard_sub := card_rayDual_chiComponent_eq hfit F H_I hC D_I Sram_I hSram_I O G'_I hG'_I_cop hG'_I_idx χ_I hχ_I_inj hχ_I_odd Θ_Ip hΘ_Ip
  have hcard_rel := card_rayDual_chiComponentModNorm_mul_fixedField F H D Sram hSram O G' hG'_coprime hG'_index χ hχ_faithful hχ_odd I hI_ne hI_ell hSig_nonempty hI_inertia
  have _ : Finite (chiComponent O G_I G'_I χ_I ⊗[MonoidAlgebra ℤ G_I] tauCetiRayDualModuleT F H_I D_I.T) := finite_chiComponent_tensor_of_finite (ℓ := ℓ) O G'_I χ_I
  have hy_sub_pos : 0 < Nat.card (O ⧸ Ideal.span {y_sub}) := by change 0 < Nat.card (O ⧸ Ideal.span {χ_Ip.charEval (MonoidAlgebra.mapRingHom _ (algebraMap ℤ O) Θ_Ip)}); rw [← hcard_sub]; exact Nat.card_pos
  have h_eq : Nat.card (chiComponentModNorm O G G' χ I ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) * Nat.card (O ⧸ Ideal.span {y_sub}) =
      Nat.card (O ⧸ Ideal.span {prod_I}) * Nat.card (O ⧸ Ideal.span {y_sub}) := by
    have hcard_rel' : Nat.card (chiComponentModNorm O G G' χ I ⊗[MonoidAlgebra ℤ G] tauCetiRayDualModuleT F H D.T) * Nat.card (O ⧸ Ideal.span {y_sub}) = Nat.card (O ⧸ Ideal.span {y_full}) := by
      have hs : Nat.card (chiComponent O G_I G'_I χ_I ⊗[MonoidAlgebra ℤ G_I] tauCetiRayDualModuleT F H_I D.T) = Nat.card (O ⧸ Ideal.span {y_sub}) := hcard_sub
      rw [← hs]; exact hcard_rel.trans hcard_full
    exact hcard_rel'.trans hcard_mul_O.symm
  exact Nat.mul_right_cancel hy_sub_pos h_eq

end Lemma56

end Lib.BrumerStark.ClassNumber
