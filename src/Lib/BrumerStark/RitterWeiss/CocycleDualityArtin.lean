module

public import Lib.BrumerStark.Interface.RitterWeissDatum
public import Lib.BrumerStark.RitterWeiss.GlobalDiagram
public import Lib.BrumerStark.RitterWeiss.LocalGlobalFinite
public import Lib.BrumerStark.RitterWeiss.LocalGlobalLayer
public import Lib.ClassField.ClassFormationDuality.AugCoinv
public import Lib.ClassField.ClassFormationDuality.BarResolution
public import Lib.ClassField.ClassFormationDuality.CanonicalDescent
public import Lib.ClassField.ClassFormationDuality.FiniteDescent
public import Lib.ClassField.ClassFormationDuality.Functoriality
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Sylow
public import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Level
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Norm
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Compatibility
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.FinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.InfinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.UnitFiltration.ValuationSequence
public import TauCeti.NumberTheory.LocalField.Unramified.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Galois.Basic
import Lib.TateThesis.LocalFieldAtPlace
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Local–Global Artin Vanishing on Smoothed Ideles for `CocycleDuality`

* `cocycleOnAbelianization`: descent of `κ|_{Gal(L/H)}` to an additive homomorphism
  `Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N`.
* `artin_smoothSIdeles_vanishes_aux` / `artin_smoothSIdeles_vanishes`: under the local conditions
  of `RitterWeissDatum₂.cocycleHom`, `cocycleOnAbelianization ∘ globalArtinMap` vanishes on every
  `(S, T)`-smoothed idele `j ∈ smoothSIdeles F H S T`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open Lib.ClassField.ClassFormationDuality
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra AdicCompletionExtension AdeleGaloisAction Pointwise

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace Lib.BrumerStark.RitterWeiss

section LocalAux
open ValuativeRel

private lemma fixedField_zero_aux (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L] :
    let I₀ := LocalFieldsRamification.lowerRamificationGroup K L 0; let M := IntermediateField.fixedField I₀
    let := finiteIntermediateFieldValuativeRel K L M; let := finiteIntermediateFieldTopology K L M
    have := finiteIntermediateField_isNonarchimedeanLocalField K L M; have := finiteIntermediateField_valuativeExtension K L M
    IsUnramified K M ∧ Function.Surjective (algebraMap 𝓀[M] 𝓀[L]) := by
  intro I₀ M _ _ _ _
  have hsurj : Function.Surjective (algebraMap 𝓀[M] 𝓀[L]) := fun zbar ↦ by
    let := Fintype.ofFinite I₀; obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective zbar; let P : Polynomial 𝒪[L] := ∏ τ : I₀, (Polynomial.X - Polynomial.C (τ.1 • y))
    have hcoeffM (k : ℕ) : ∃ c : 𝒪[M], algebraMap 𝒪[M] 𝒪[L] c = P.coeff k := by
      have hfix (σ : I₀) : σ • ((P.coeff k : 𝒪[L]) : L) = ((P.coeff k : 𝒪[L]) : L) := by
        have hmap : P.map (MulSemiringAction.toRingHom (L ≃ₐ[K] L) 𝒪[L] σ.1) = P := by
          simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ by simp [mul_smul]
        exact congrArg Subtype.val ((Polynomial.coeff_map _ _).symm.trans (congrArg (fun q : Polynomial 𝒪[L] ↦ q.coeff k) hmap))
      refine ⟨⟨⟨_, hfix⟩, ?_⟩, Subtype.ext rfl⟩; rw [Valuation.mem_integer_iff, ← (ValuativeRel.valuation M).map_one, ← (ValuativeRel.valuation M).vle_iff_le,
        ← ValuativeExtension.vle_iff_vle (A := M) (B := L), map_one, (ValuativeRel.valuation L).vle_iff_le, (ValuativeRel.valuation L).map_one]; exact (Valuation.mem_integer_iff _ _).1 (P.coeff k).2
    choose c hc using hcoeffM; let Q : Polynomial 𝒪[M] := ∑ k ∈ Finset.range (P.natDegree + 1), Polynomial.monomial k (c k)
    have hQ : Q.map (algebraMap 𝒪[M] 𝒪[L]) = P := by simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, hc]; exact (Polynomial.as_sum_range' P _ (Nat.lt_succ_self _)).symm
    have hPred : P.map (IsLocalRing.residue 𝒪[L]) = (Polynomial.X - Polynomial.C zbar) ^ Fintype.card I₀ := by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rw [← Finset.card_univ, ← Finset.prod_const]; refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [show IsLocalRing.residue 𝒪[L] (τ.1 • y) = zbar from hy ▸ sub_eq_zero.mp (by rw [← map_sub, IsLocalRing.residue_eq_zero_iff]; exact (Ideal.mem_inertia.mp (LocalFieldsRamification.lowerRamificationGroup_zero K L ▸ τ.2)) y)]
    have hQbar_map : (Q.map (IsLocalRing.residue 𝒪[M])).map (algebraMap 𝓀[M] 𝓀[L]) = (Polynomial.X - Polynomial.C zbar) ^ Fintype.card I₀ := by
      rw [Polynomial.map_map, ← show (IsLocalRing.residue 𝒪[L]).comp (algebraMap 𝒪[M] 𝒪[L]) = (algebraMap 𝓀[M] 𝓀[L]).comp (IsLocalRing.residue 𝒪[M]) from rfl, ← Polynomial.map_map, hQ, hPred]
    have hmin_dvd : (minpoly 𝓀[M] zbar).map (algebraMap 𝓀[M] 𝓀[L]) ∣ (Polynomial.X - Polynomial.C zbar) ^ Fintype.card I₀ :=
      hQbar_map ▸ Polynomial.map_dvd _ (minpoly.dvd 𝓀[M] zbar <| by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hQbar_map]; simp [Fintype.card_pos.ne'])
    let p := Polynomial.X - Polynomial.C zbar; let f := (minpoly 𝓀[M] zbar).map (algebraMap 𝓀[M] 𝓀[L])
    have hp_irr : Irreducible p := Polynomial.irreducible_X_sub_C zbar; have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := 𝓀[M]) zbar)
    obtain ⟨g, hfg⟩ := Polynomial.dvd_iff_isRoot.mpr (show f.IsRoot zbar by rw [Polynomial.IsRoot, Polynomial.eval_map]; exact minpoly.aeval 𝓀[M] zbar)
    have hsep : f.Separable := (PerfectField.separable_of_irreducible (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := 𝓀[M]) zbar))).map
    have hndvd : ¬ p ∣ g := fun ⟨h, hh⟩ ↦ hp_irr.not_isUnit (hsep.squarefree p ⟨h, by rw [hfg, hh]; ring⟩)
    have hg_unit : IsUnit g := by obtain ⟨u, v, huv⟩ := (hp_irr.coprime_iff_not_dvd.mpr hndvd).pow_left (m := Fintype.card I₀); obtain ⟨w, hw⟩ := dvd_trans (Dvd.intro_left p hfg.symm) hmin_dvd; change p ^ Fintype.card I₀ = g * w at hw; exact isUnit_of_dvd_one ⟨u * w + v, by rw [← huv, hw]; ring⟩
    have hdeg1 : (minpoly 𝓀[M] zbar).natDegree = 1 := by rw [← hmon.natDegree_map (algebraMap 𝓀[M] 𝓀[L])]; change f.natDegree = 1; rw [hfg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero zbar) hg_unit.ne_zero, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hg_unit]
    obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_one.mp hdeg1; obtain ⟨b, hab⟩ := ha.2; have ha1 : a = 1 := by have := hmon.leadingCoeff; rw [← hab] at this; simpa [Polynomial.leadingCoeff_add_of_degree_lt, ha.1] using this
    have hev := minpoly.aeval 𝓀[M] zbar; rw [← hab, ha1, map_one, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at hev; exact ⟨-b, by rw [map_neg, neg_eq_iff_add_eq_zero, add_comm]; exact hev⟩
  have hML : inertiaDegree M L = 1 := by rw [inertiaDegree_def]; refine finrank_eq_one_iff'.mpr ⟨1, one_ne_zero, fun x ↦ ?_⟩; obtain ⟨c, rfl⟩ := hsurj x; exact ⟨c, by simp [Algebra.smul_def]⟩
  refine ⟨?_, hsurj⟩; rw [isUnramified_iff_inertiaDegree_eq_finrank]; have ht := inertiaDegree_tower K M L; rw [hML, mul_one] at ht
  have h1 := Module.finrank_mul_finrank K M L; rw [IntermediateField.finrank_fixedField_eq_card I₀, LocalFieldsRamification.natCard_lowerRamificationGroup_zero] at h1
  linarith [ht, Nat.eq_of_mul_eq_mul_right ramificationIndex_pos (h1.trans ((ramificationIndex_mul_inertiaDegree K L).symm.trans (mul_comm _ _)))]

private lemma normResidue_unitFiltration_zero (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L]
    {u : Kˣ} (hu : u ∈ unitFiltration K 0) : normResidue K L (u : Kˣ ⧸ normGroup K L) ∈ (LocalFieldsRamification.lowerRamificationGroup K L 0).map Group.Abelianization.of := by
  let I₀ := LocalFieldsRamification.lowerRamificationGroup K L 0; let M := IntermediateField.fixedField I₀; let := finiteIntermediateFieldValuativeRel K L M; let := finiteIntermediateFieldTopology K L M
  have := finiteIntermediateField_isNonarchimedeanLocalField K L M; have := finiteIntermediateField_valuativeExtension K L M; have : IsGalois K M := IsGalois.of_fixedField_normal_subgroup I₀; have : IsUnramified K M := (fixedField_zero_aux K L).1
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift; obtain ⟨τ, hτ⟩ := QuotientGroup.mk_surjective (artinMap K u); set σ : L ≃ₐ[K] L := ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K τ)
  have hres1 : M.val.restrictNormalHom σ = 1 := by
    have har := artinMap_restrict K M (ι.comp M.val) u τ hτ; rw [localArtinMap_unit_of_unramified (K := K) (L := M) (ι.comp M.val) ((mem_unitFiltration_zero u).1 hu)] at har
    have h := congrArg (Group.Abelianization.lift (MonoidHom.id (M ≃ₐ[K] M))) (show Group.Abelianization.of (M.val.restrictNormalHom σ) = 1 from by dsimp only [σ]; rw [AlgHom.restrictNormalHom_restrictNormalHom]; exact (congrArg Additive.toMul har).symm)
    rwa [Group.Abelianization.lift_apply_of, MonoidHom.id_apply, map_one] at h
  have hσI₀ : σ ∈ I₀ := by rw [← IntermediateField.fixingSubgroup_fixedField I₀, ← IntermediateField.restrictNormalHom_ker M, MonoidHom.mem_ker]; rwa [IntermediateField.restrictNormalHom_val] at hres1
  rw [normResidue_mk K L ι, artinMap_restrict K L ι u τ hτ, toMul_ofMul]; exact Subgroup.mem_map_of_mem _ hσI₀

private lemma normResidue_unitFiltration_one (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L] [IsGalois K L]
    {u : Kˣ} (hu : u ∈ unitFiltration K 1) : normResidue K L (u : Kˣ ⧸ normGroup K L) ∈ (LocalFieldsRamification.lowerRamificationGroup K L 1).map Group.Abelianization.of := by
  let I₀ := LocalFieldsRamification.lowerRamificationGroup K L 0; let I₁ := LocalFieldsRamification.lowerRamificationGroup K L 1; let M := IntermediateField.fixedField I₀
  let := finiteIntermediateFieldValuativeRel K L M; let := finiteIntermediateFieldTopology K L M; have := finiteIntermediateField_isNonarchimedeanLocalField K L M; have := finiteIntermediateField_valuativeExtension K L M
  have hsurj : Function.Surjective (algebraMap 𝓀[M] 𝓀[L]) := (fixedField_zero_aux K L).2; obtain ⟨σ, hσI₀, hσnr⟩ := Subgroup.mem_map.mp (normResidue_unitFiltration_zero K L (unitFiltration_antitone (Nat.zero_le 1) hu)); obtain ⟨n, hn⟩ := exists_unitFiltration_le_normGroup (K := K) (L := L)
  have hpow_nr : (Group.Abelianization.of σ) ^ ((Nat.card 𝓀[K]) ^ n) = 1 := by
    have hidx : (unitFiltration K (n + 1)).relIndex (unitFiltration K 1) = (Nat.card 𝓀[K]) ^ n := by simpa using relIndex_unitFiltration_add_succ_succ (K := K) 0 n
    rw [hσnr, ← map_pow, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).mpr (hn (unitFiltration_antitone (Nat.le_succ n) (hidx ▸ Subgroup.pow_relIndex_mem _ hu))), map_one]
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hsmul (g : I₀) : ∃ c : 𝒪[L]ˣ, (g : L ≃ₐ[K] L) • ϖ = ϖ * (c : 𝒪[L]) := (Ideal.span_singleton_eq_span_singleton.mp (hϖ.maximalIdeal_eq.symm.trans (hϖ.map (MulSemiringAction.toRingEquiv (L ≃ₐ[K] L) 𝒪[L] g.1)).maximalIdeal_eq)).imp fun _ h ↦ h.symm
  let cOf (g : I₀) := (hsmul g).choose; have hcOf (g : I₀) : (g : L ≃ₐ[K] L) • ϖ = ϖ * (cOf g : 𝒪[L]) := (hsmul g).choose_spec
  let tameHom : I₀ →* 𝓀[L]ˣ := { toFun := fun g ↦ Units.map (IsLocalRing.residue 𝒪[L]).toMonoidHom (cOf g), map_one' := by have h1 : cOf 1 = 1 := Units.ext (mul_left_cancel₀ hϖ.ne_zero (by rw [Units.val_one, mul_one, ← hcOf 1, Subgroup.coe_one, one_smul])).symm; simp [h1], map_mul' := fun g₁ g₂ ↦ by have heq : (cOf (g₁ * g₂) : 𝒪[L]) = (cOf g₁ : 𝒪[L]) * (g₁.1 • (cOf g₂ : 𝒪[L])) := mul_left_cancel₀ hϖ.ne_zero (by rw [← hcOf (g₁ * g₂), Subgroup.coe_mul, mul_smul, hcOf g₂, smul_mul', hcOf g₁, mul_assoc]); ext; simp only [Units.coe_map, Units.val_mul, heq, map_mul]; congr 1; exact sub_eq_zero.mp ((map_sub (IsLocalRing.residue 𝒪[L]) _ _).symm.trans ((IsLocalRing.residue_eq_zero_iff _).mpr ((Ideal.mem_inertia.mp (LocalFieldsRamification.lowerRamificationGroup_zero K L ▸ g₁.2)) _))) }
  have hker : tameHom.ker = I₁.subgroupOf I₀ := by
    ext g; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Units.ext_iff]; change IsLocalRing.residue 𝒪[L] (cOf g : 𝒪[L]) = 1 ↔ g.1 ∈ LocalFieldsRamification.lowerRamificationGroup K L (1 : ℕ)
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue 𝒪[L]), ← map_sub, IsLocalRing.residue_eq_zero_iff, LocalFieldsRamification.lowerRamificationGroup_natCast, Ideal.mem_ramificationGroup_iff]; refine ⟨fun hcm y ↦ ?_, fun hgI₁ ↦ ?_⟩
    · obtain ⟨e_bar, he_bar⟩ := hsurj (IsLocalRing.residue 𝒪[L] y); obtain ⟨e, he⟩ := IsLocalRing.residue_surjective e_bar; have hy_sub : y - algebraMap 𝒪[M] 𝒪[L] e ∈ 𝓂[L] := by rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero, ← he_bar, ← he]; rfl
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hy_sub; obtain ⟨z, hz⟩ := hy_sub; have hfix : g.1 • algebraMap 𝒪[M] 𝒪[L] e = algebraMap 𝒪[M] 𝒪[L] e := Subtype.ext (e.1.2 g)
      rw [show g.1 • y - y = (g.1 • z - z) * (g.1 • ϖ) + z * (g.1 • ϖ - ϖ) by rw [eq_add_of_sub_eq' hz, smul_add, hfix, smul_mul']; ring, show (1 + 1 : ℕ) = 2 from rfl, pow_two]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul ((Ideal.mem_inertia.mp (LocalFieldsRamification.lowerRamificationGroup_zero K L ▸ g.2)) z) (by rw [hcOf g]; exact Ideal.mul_mem_right _ _ (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl))) (Ideal.mul_mem_left _ z (by rw [hcOf g, ← mul_sub_one]; exact Ideal.mul_mem_mul (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl) hcm))
    · have hm := hgI₁ ϖ; rwa [hcOf g, ← mul_sub_one, show (1 + 1 : ℕ) = 2 from rfl, pow_two, hϖ.maximalIdeal_eq, Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton, mul_dvd_mul_iff_left hϖ.ne_zero, ← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq] at hm
  let q := I₀.map Group.Abelianization.of; let q₁ := (I₁.map Group.Abelianization.of).subgroupOf q; let proj : I₀ →* q ⧸ q₁ := ⟨⟨fun g ↦ QuotientGroup.mk ⟨Group.Abelianization.of g.1, Subgroup.mem_map_of_mem _ g.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hdvd : Nat.card (q ⧸ q₁) ∣ Nat.card 𝓀[L]ˣ := by
    have hf : Function.Surjective (QuotientGroup.lift _ proj fun g hg ↦ (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mp (hker ▸ hg)))) := fun x ↦ by induction x using QuotientGroup.induction_on with | H y => obtain ⟨g, hg, heq⟩ := Subgroup.mem_map.mp y.2; exact ⟨QuotientGroup.mk ⟨g, hg⟩, congrArg QuotientGroup.mk (Subtype.ext heq)⟩
    exact (Subgroup.card_dvd_of_surjective hf).trans (Subgroup.card_dvd_of_injective _ (QuotientGroup.kerLift_injective tameHom))
  let p := ringChar 𝓀[K]; have hp : p.Prime := (CharP.char_is_prime_or_zero 𝓀[K] p).resolve_right fun h0 ↦ have : CharP 𝓀[K] 0 := h0 ▸ ringChar.charP 𝓀[K]; have := CharP.charP_to_charZero 𝓀[K]; not_finite 𝓀[K]
  have : CharP 𝓀[K] p := ringChar.charP 𝓀[K]; have : CharP 𝓀[L] p := charP_of_injective_ringHom (algebraMap 𝓀[K] 𝓀[L]).injective p
  have hcop : Nat.Coprime ((Nat.card 𝓀[K]) ^ n) (Nat.card 𝓀[L]ˣ) := by
    refine Nat.Coprime.pow_left n (Nat.coprime_comm.mp (Nat.coprime_of_dvd fun r hr hrL hrK ↦ ?_))
    have hr_eq_p : r = p := by have := Fact.mk hr; obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' r hrK; exact ((hp.eq_one_or_self_of_dvd (addOrderOf a) (addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]))).resolve_left (ha ▸ hr.ne_one) ▸ ha).symm
    subst hr_eq_p; have hpL : p ∣ Nat.card 𝓀[L] := by
      have h1ne : addOrderOf (1 : 𝓀[L]) ≠ 1 := fun h ↦ by have hs := addOrderOf_nsmul_eq_zero (1 : 𝓀[L]); rw [h, one_smul] at hs; exact one_ne_zero hs
      exact (hp.eq_one_or_self_of_dvd _ (addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]))).resolve_left h1ne ▸ addOrderOf_dvd_natCard _
    let := Fintype.ofFinite 𝓀[L]; let := Classical.decEq 𝓀[L]; have hcard_u : Nat.card 𝓀[L]ˣ = Nat.card 𝓀[L] - 1 := by simp only [Nat.card_eq_fintype_card, Fintype.card_units]
    have := Nat.dvd_sub hpL (hcard_u ▸ hrL); rw [Nat.sub_sub_self (Finite.one_lt_card (α := 𝓀[L])).le] at this; exact hp.not_dvd_one this
  have hx1 : (proj ⟨σ, hσI₀⟩) ^ ((Nat.card 𝓀[K]) ^ n) = 1 := by rw [← map_pow]; change QuotientGroup.mk (⟨(Group.Abelianization.of σ) ^ _, _⟩ : q) = (1 : q ⧸ q₁); simp only [hpow_nr, QuotientGroup.eq_one_iff]; exact q₁.one_mem
  rw [← hσnr]; exact Subgroup.mem_subgroupOf.mp ((QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp <| Nat.eq_one_of_dvd_coprimes (hcop.coprime_dvd_right hdvd) (orderOf_dvd_iff_pow_eq_one.mpr hx1) (orderOf_dvd_natCard _)))

end LocalAux

section ArtinVanishing

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Given a `1`-cocycle `κ : Gal(L/F) → N` with values in a `ℤ[Gal(H/F)]`-module `N`, its
restriction to `Gal(L/H)` is a group homomorphism and hence factors through
`Group.Abelianization (L ≃ₐ[H] L)`. -/
def cocycleOnAbelianization
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ) :
    Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N :=
  let hres_one (τ : L ≃ₐ[H] L) : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by
    ext x
    change (AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ)) x = x
    have hcomm := AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalars F τ) H x
    have hfix : (AlgEquiv.restrictScalars F τ) (algebraMap H L x) = algebraMap H L x := τ.commutes x
    exact (algebraMap H L).injective (hcomm.trans hfix)
  let hκ1 : κ 1 = 0 := by
    have h := hκ 1 1
    rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h
    exact left_eq_add.mp h
  let hom : (L ≃ₐ[H] L) →* Multiplicative N :=
    { toFun := fun τ ↦ Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ))
      map_one' := by
        change Multiplicative.ofAdd (κ 1) = Multiplicative.ofAdd 0
        rw [hκ1]
      map_mul' := fun τ₁ τ₂ ↦ by
        change Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ₁ * AlgEquiv.restrictScalars F τ₂)) =
          Multiplicative.ofAdd (κ (AlgEquiv.restrictScalars F τ₁) + κ (AlgEquiv.restrictScalars F τ₂))
        rw [hκ, hres_one τ₁, ← MonoidAlgebra.one_def, one_smul] }
  (Group.Abelianization.lift hom).toAdditive

/-- **Local–global Artin vanishing on `smoothSIdeles F H S T`**: under the local conditions of
`RitterWeissDatum₂.cocycleHom`, any additive map `φ` on `Gal(L/H)ᵃᵇ` agreeing with `κ` on
`Gal(L/H)` vanishes on the Artin image of every `(S, T)`-smoothed idele `j`. -/
theorem artin_smoothSIdeles_vanishes_aux
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (v₀ : HeightOneSpectrum (𝓞 F)) (wt : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 L))
    (x : HeightOneSpectrum (𝓞 F) → N)
    (hv₀ : v₀ ∈ S)
    (hwt : ∀ v ∈ S, (wt v).IsPrime ∧ (wt v).LiesOver v.asIdeal)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (φ : Additive (Group.Abelianization (L ≃ₐ[H] L)) →+ N)
    (hφ : ∀ τ : L ≃ₐ[H] L,
      φ (Additive.ofMul (Group.Abelianization.of τ)) = κ (AlgEquiv.restrictScalars F τ))
    (hκ_v₀ : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v₀) → κ g = 0)
    (hκ_S : ∀ v ∈ S, v ≠ v₀ → ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v) →
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x v - x v)
    (hκ_T : ∀ v ∈ T, ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q ^ 2) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (hκ_unr : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (j : smoothSIdeles F H S T) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    φ (globalArtinMap H L ι (j.1 : IdeleClassGroup (𝓞 H) H)) = 0 := by
  let _ := ‹NumberField.IsTotallyReal F›; let _ := hv₀; let : IsGalois H L := IsGalois.tower_top_of_isGalois F H L; let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
  refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_; have hfin := apply_globalArtinMap_eq_finsum H L ι (χ.comp (φ)) j.1
  change (χ.comp (φ)) (globalArtinMap H L ι (.ofMul (j.1 : IdeleClassGroup (𝓞 H) H))) = 0
  have hinf (u : InfinitePlace H) : (χ.comp (φ)) (.ofMul (infiniteLocalArtinAt H L u (u.ideleInfiniteCoord j.1))) = 0 := by rw [infiniteLocalArtinAt_eq_one_of_isComplex (K := H) (L := L) (NumberField.IsTotallyComplex.isComplex u) _, ofMul_one, map_zero]
  have hloc (w : HeightOneSpectrum (𝓞 H)) : φ (.ofMul (localArtinAt H L w (w.ideleFiniteCoord j.1))) = 0 := by
    obtain ⟨⟨Q, hQp, hQlo⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L))); let Q₀ : HeightOneSpectrum (𝓞 L) := ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩; have : Q₀.asIdeal.IsPrime := hQp; have : Q₀.asIdeal.LiesOver w.asIdeal := hQlo
    let v : HeightOneSpectrum (𝓞 F) := w.under (𝓞 F); have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩; have : Q₀.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans Q₀.asIdeal w.asIdeal v.asIdeal
    have hkill (Ksub : Subgroup (L ≃ₐ[H] L)) (hKsub : ∀ τ ∈ Ksub, κ (AlgEquiv.restrictScalars F τ) = 0) (hmem : localArtinAt H L w (w.ideleFiniteCoord j.1) ∈ Ksub.map Group.Abelianization.of) : φ (.ofMul (localArtinAt H L w (w.ideleFiniteCoord j.1))) = 0 := by obtain ⟨τ, hτ, heq⟩ := Subgroup.mem_map.mp hmem; rw [← heq, hφ]; exact hKsub τ hτ
    by_cases hvS : v ∈ S
    · obtain ⟨hwt_p, hwt_lo⟩ := hwt v hvS; have := hwt_p; have := hwt_lo; obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq (L ≃ₐ[F] L) (⟨Q₀.asIdeal, hQp, ‹_›⟩ : v.asIdeal.primesOver (𝓞 L)) ⟨wt v, hwt_p, hwt_lo⟩
      refine hkill (MulAction.stabilizer (L ≃ₐ[H] L) Q₀.asIdeal) (fun τ hτ ↦ ?_) (by rw [← range_localArtinAt (K := H) (L := L) w Q₀]; exact ⟨w.ideleFiniteCoord j.1, rfl⟩); let g : L ≃ₐ[F] L := γ * AlgEquiv.restrictScalars F τ * γ⁻¹
      have hg_dec : IsInDecompGroup g (wt v) := by
        have hγQ : Ideal.map (RingOfIntegers.mapRingEquiv γ.toRingEquiv).toRingHom Q₀.asIdeal = wt v := by have h1 := congrArg (fun p : v.asIdeal.primesOver (𝓞 L) ↦ (p : Ideal (𝓞 L))) hγ; rw [Ideal.coe_smul_primesOver_eq_map_galRestrict] at h1; exact (congrArg (fun f ↦ Ideal.map f Q₀.asIdeal) (RingHom.ext fun z ↦ RingOfIntegers.ext ((RingOfIntegers.mapRingEquiv_apply γ.toRingEquiv z).trans (algebraMap_galRestrict_apply (𝓞 F) γ z).symm))).trans h1
        have hmap_mul (a b : L ≃ₐ[F] L) (I : Ideal (𝓞 L)) : Ideal.map (RingOfIntegers.mapRingEquiv (a * b).toRingEquiv).toRingHom I = Ideal.map (RingOfIntegers.mapRingEquiv a.toRingEquiv).toRingHom (Ideal.map (RingOfIntegers.mapRingEquiv b.toRingEquiv).toRingHom I) := by rw [Ideal.map_map]; rfl
        have hγinv : Ideal.map (RingOfIntegers.mapRingEquiv γ⁻¹.toRingEquiv).toRingHom (wt v) = Q₀.asIdeal := by rw [← hγQ, ← hmap_mul, inv_mul_cancel]; exact Ideal.map_id _
        have hτQ : Ideal.map (RingOfIntegers.mapRingEquiv (AlgEquiv.restrictScalars F τ).toRingEquiv).toRingHom Q₀.asIdeal = Q₀.asIdeal := MulAction.mem_stabilizer_iff.mp hτ; rw [IsInDecompGroup, hmap_mul, hmap_mul, hγinv, hτQ, hγQ]
      have hres1 : AlgEquiv.restrictNormalHom H (AlgEquiv.restrictScalars F τ) = 1 := by ext z; exact (algebraMap H L).injective ((AlgEquiv.restrictNormal_commutes _ H z).trans (τ.commutes z))
      have hκg : κ g = 0 := by by_cases hv0 : v = v₀; exact hκ_v₀ g (hv0 ▸ hg_dec); rw [hκ_S v hvS hv0 g hg_dec, show AlgEquiv.restrictNormalHom H g = 1 by simp [g, hres1], ← MonoidAlgebra.one_def, one_smul, sub_self]
      have h1 : κ 1 = 0 := by have h := hκ 1 1; rw [mul_one, map_one, ← MonoidAlgebra.one_def, one_smul] at h; exact left_eq_add.mp h
      have hinv : κ γ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H γ) (1 : ℤ) • κ γ⁻¹ = 0 := (h1 ▸ (mul_inv_cancel γ ▸ hκ γ γ⁻¹)).symm
      have hcomp : κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H γ) (1 : ℤ) • κ (AlgEquiv.restrictScalars F τ) := by dsimp only [g]; rw [mul_assoc, hκ, hκ, hres1, ← MonoidAlgebra.one_def, one_smul, smul_add, add_left_comm, hinv, add_zero]
      simpa [← mul_smul, MonoidAlgebra.single_mul_single, ← MonoidAlgebra.one_def] using congrArg (MonoidAlgebra.single (AlgEquiv.restrictNormalHom H γ⁻¹) (1 : ℤ) • ·) (hcomp.symm.trans hκg)
    · have hu0 : w.ideleFiniteCoord j.1 ∈ unitFiltration (w.adicCompletion H) 0 := by rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff, Nat.cast_zero, neg_zero, WithZero.exp_zero]; have hval := mem_sIdeles_iff.mp j.2.1 w (by simpa [primesOverFinset, v] using hvS); exact ⟨hval, by rw [sub_eq_add_neg]; exact (Valued.v.map_add _ _).trans (max_le hval.le (by simp))⟩
      have hram (i : ℕ) (ρ : L ≃ₐ[H] L) (hρ : ρ ∈ Subgroup.map (MulAction.stabilizer (L ≃ₐ[H] L) Q₀.asIdeal).subtype ((LocalFieldsRamification.lowerRamificationGroup (w.adicCompletion H) (Q₀.adicCompletion L) i).map (HeightOneSpectrum.decompositionEquiv w Q₀).symm.toMonoidHom)) (y : 𝓞 L) : RingOfIntegers.mapRingEquiv ρ.toRingEquiv y - y ∈ Q₀.asIdeal ^ (i + 1) := by
        obtain ⟨σ, ⟨ρ₀, hρ₀, rfl⟩, rfl⟩ := Subgroup.mem_map.mp hρ; have hdec : HeightOneSpectrum.decompositionHom w Q₀ ((HeightOneSpectrum.decompositionEquiv w Q₀).symm ρ₀) = ρ₀ := (congrFun (HeightOneSpectrum.coe_decompositionEquiv w Q₀) _).symm.trans ((HeightOneSpectrum.decompositionEquiv w Q₀).apply_symm_apply ρ₀)
        have hdy := HeightOneSpectrum.decompositionHom_algebraMap_ringOfIntegers (v := w) ((HeightOneSpectrum.decompositionEquiv w Q₀).symm ρ₀) y; rw [hdec] at hdy; rw [Q₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := L), map_sub, show (RingOfIntegers.mapRingEquiv ((MulAction.stabilizer (L ≃ₐ[H] L) Q₀.asIdeal).subtype ((HeightOneSpectrum.decompositionEquiv w Q₀).symm.toMonoidHom ρ₀)).toRingEquiv y) = ((((HeightOneSpectrum.decompositionEquiv w Q₀).symm ρ₀) : L ≃ₐ[H] L) • y) from Subtype.ext rfl]; erw [← hdy]
        let z₀ : (ValuativeRel.valuation (Q₀.adicCompletion L)).integer := ⟨algebraMap (𝓞 L) (Q₀.adicCompletion L) y, by
          have h0 : y ∈ Q₀.asIdeal ^ 0 := by simp
          rw [Q₀.mem_asIdeal_pow_iff_valued_algebraMap_le (K := L)] at h0; have hy0 : Valued.v (algebraMap (𝓞 L) (Q₀.adicCompletion L) y) ≤ 1 := by simpa using (show Valued.v (algebraMap (𝓞 L) (Q₀.adicCompletion L) y) ≤ WithZero.exp (-↑(0 : ℕ)) from by convert h0; exact Algebra.algebra_ext _ _ fun _ ↦ rfl)
          rwa [Valuation.mem_integer_iff, ← (ValuativeRel.valuation _).map_one, ← (ValuativeRel.valuation _).vle_iff_le, Valued.v.vle_iff_le, map_one]⟩
        rw [LocalFieldsRamification.lowerRamificationGroup_natCast, SetLike.mem_coe, Ideal.mem_ramificationGroup_iff] at hρ₀; obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (ValuativeRel.valuation (Q₀.adicCompletion L)).integer; obtain ⟨q, hq⟩ := by simpa [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hρ₀ z₀
        have hϖ_lt : Valued.v (ϖ : Q₀.adicCompletion L) < 1 := lt_of_le_of_ne (by have h := (Valuation.mem_integer_iff _ _).1 ϖ.2; rwa [← (ValuativeRel.valuation _).map_one, ← (ValuativeRel.valuation _).vle_iff_le, Valued.v.vle_iff_le, map_one] at h) fun heq ↦ hϖ.not_isUnit <| isUnit_iff_exists_inv.mpr ⟨⟨(ϖ : Q₀.adicCompletion L)⁻¹, by rw [Valuation.mem_integer_iff, ← (ValuativeRel.valuation _).map_one, ← (ValuativeRel.valuation _).vle_iff_le, Valued.v.vle_iff_le, map_one, map_inv₀, heq, inv_one]⟩, Subtype.ext (mul_inv_cancel₀ (Subtype.coe_injective.ne hϖ.ne_zero))⟩
        have hϖ_le : Valued.v (ϖ : Q₀.adicCompletion L) ≤ WithZero.exp (-1 : ℤ) := by rcases eq_or_ne (Valued.v (ϖ : Q₀.adicCompletion L)) 0 with h0 | hne; simp [h0]; obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.mp hne; have hlt : Multiplicative.toAdd k < 0 := WithZero.exp_lt_exp.mp (by change ((Multiplicative.ofAdd (Multiplicative.toAdd k) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < 1; rw [ofAdd_toAdd, hk]; exact hϖ_lt); exact hk.symm.trans_le (WithZero.coe_le_coe.mpr (show Multiplicative.toAdd k ≤ -1 by omega))
        have hq_le : Valued.v (q : Q₀.adicCompletion L) ≤ 1 := by have hq' := (Valuation.mem_integer_iff _ _).1 q.2; rwa [← (ValuativeRel.valuation _).map_one, ← (ValuativeRel.valuation _).vle_iff_le, Valued.v.vle_iff_le, map_one] at hq'
        have hsub : ρ₀ (z₀ : Q₀.adicCompletion L) - (z₀ : Q₀.adicCompletion L) = ((ϖ ^ (i + 1) * q : (ValuativeRel.valuation (Q₀.adicCompletion L)).integer) : Q₀.adicCompletion L) := by simpa using congrArg Subtype.val hq
        change Valued.v (ρ₀ (z₀ : Q₀.adicCompletion L) - (z₀ : Q₀.adicCompletion L)) ≤ _; rw [hsub]; push_cast; rw [map_mul, map_pow]; exact (mul_le_mul' (pow_le_pow_left' hϖ_le _) hq_le).trans_eq (by rw [mul_one, ← WithZero.exp_nsmul, smul_neg, nsmul_one]; push_cast; rfl)
      have hmem (i : ℕ) (h : normResidue (w.adicCompletion H) (Q₀.adicCompletion L) (w.ideleFiniteCoord j.1 : _ ⧸ normGroup _ _) ∈ (LocalFieldsRamification.lowerRamificationGroup (w.adicCompletion H) (Q₀.adicCompletion L) i).map Group.Abelianization.of) : localArtinAt H L w (w.ideleFiniteCoord j.1) ∈ (Subgroup.map (MulAction.stabilizer (L ≃ₐ[H] L) Q₀.asIdeal).subtype ((LocalFieldsRamification.lowerRamificationGroup (w.adicCompletion H) (Q₀.adicCompletion L) i).map (HeightOneSpectrum.decompositionEquiv w Q₀).symm.toMonoidHom)).map Group.Abelianization.of := by rw [localArtinAt_eq_map_normResidue (K := H) (L := L) w Q₀, Subgroup.map_map]; obtain ⟨ρ, hρ, heq⟩ := Subgroup.mem_map.mp h; exact Subgroup.mem_map.mpr ⟨_, Subgroup.mem_map.mpr ⟨ρ, hρ, rfl⟩, by rw [← heq]; rfl⟩
      by_cases hvT : v ∈ T
      · have hu1 : w.ideleFiniteCoord j.1 ∈ unitFiltration (w.adicCompletion H) 1 := by rw [HeightOneSpectrum.mem_unitFiltration_adicCompletion_iff]; have hdvd : w.asIdeal ∣ (smoothingModulusT F H T).finitePart := Ideal.dvd_iff_le.2 <| (Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hvT)).trans (Ideal.map_le_iff_le_comap.2 Ideal.LiesOver.over.le); have hexp : 1 ≤ (smoothingModulusT F H T).exponent w := ((smoothingModulusT F H T).pow_dvd_finitePart_iff_le_exponent w).mp (by simpa using hdvd); exact ⟨mem_sIdeles_iff.mp j.2.1 w (by simpa [primesOverFinset, v] using hvS), ((mem_ideleCongrOneSubgroup_iff.mp j.2.2).1 w hdvd).trans (WithZero.exp_le_exp.mpr (Int.neg_le_neg (Int.ofNat_le.mpr hexp : (1 : ℤ) ≤ _)))⟩
        exact hkill _ (fun τ hτ ↦ hκ_T v hvT Q₀.asIdeal τ (hram 1 τ hτ)) (hmem 1 (normResidue_unitFiltration_one (w.adicCompletion H) (Q₀.adicCompletion L) hu1))
      · exact hkill _ (fun τ hτ ↦ hκ_unr v hvS hvT Q₀.asIdeal τ (by simpa using hram 0 τ hτ)) (hmem 0 (normResidue_unitFiltration_zero (w.adicCompletion H) (Q₀.adicCompletion L) hu0))
  rw [hfin]; simp only [hinf, Finset.sum_const_zero, add_zero]; exact finsum_eq_zero_of_forall_eq_zero fun w ↦ by change χ _ = 0; rw [hloc w, map_zero]

/-- **Local–global Artin vanishing on `smoothSIdeles F H S T`**: under the local conditions of
`RitterWeissDatum₂.cocycleHom`, `cocycleOnAbelianization ∘ globalArtinMap` vanishes on every
`(S, T)`-smoothed idele `j ∈ smoothSIdeles F H S T`. -/
theorem artin_smoothSIdeles_vanishes
    (S T : Finset (HeightOneSpectrum (𝓞 F)))
    (N : Type) [AddCommGroup N] [Module (MonoidAlgebra ℤ (H ≃ₐ[F] H)) N] [Finite N]
    (L : Type) [Field L] [NumberField L] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [IsGalois F L] (κ : (L ≃ₐ[F] L) → N)
    (v₀ : HeightOneSpectrum (𝓞 F)) (wt : HeightOneSpectrum (𝓞 F) → Ideal (𝓞 L))
    (x : HeightOneSpectrum (𝓞 F) → N)
    (hv₀ : v₀ ∈ S)
    (hwt : ∀ v ∈ S, (wt v).IsPrime ∧ (wt v).LiesOver v.asIdeal)
    (hκ : ∀ σ τ : L ≃ₐ[F] L, κ (σ * τ) =
      κ σ + MonoidAlgebra.single (AlgEquiv.restrictNormalHom H σ) (1 : ℤ) • κ τ)
    (hκ_v₀ : ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v₀) → κ g = 0)
    (hκ_S : ∀ v ∈ S, v ≠ v₀ → ∀ g : L ≃ₐ[F] L, IsInDecompGroup g (wt v) →
      κ g = MonoidAlgebra.single (AlgEquiv.restrictNormalHom H g) (1 : ℤ) • x v - x v)
    (hκ_T : ∀ v ∈ T, ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q ^ 2) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (hκ_unr : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v ∉ T →
      ∀ (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal], ∀ τ : L ≃ₐ[H] L,
      (∀ y : 𝓞 L, RingOfIntegers.mapRingEquiv τ.toRingEquiv y - y ∈ Q) →
      κ (AlgEquiv.restrictScalars F τ) = 0)
    (j : smoothSIdeles F H S T) :
    letI : IsGalois H L := IsGalois.tower_top_of_isGalois F H L
    let ι : L →ₐ[H] SeparableClosure H := IsSepClosed.lift
    cocycleOnAbelianization F H N L κ hκ
      (globalArtinMap H L ι (j.1 : IdeleClassGroup (𝓞 H) H)) = 0 :=
  artin_smoothSIdeles_vanishes_aux F H S T N L κ v₀ wt x hv₀ hwt hκ
    (cocycleOnAbelianization F H N L κ hκ) (fun _ ↦ rfl) hκ_v₀ hκ_S hκ_T hκ_unr j

end ArtinVanishing

end Lib.BrumerStark.RitterWeiss
