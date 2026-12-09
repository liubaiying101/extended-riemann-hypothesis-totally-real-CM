module

public import Lib.BrumerStark.ClassNumber.UnitsCM
public import Lib.BrumerStark.DyadicEq.InertiaNorm
import Mathlib.Algebra.Order.Star.Int
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField

/-!
# Cyclic High-Level CM Subfields `K_j = H^{⟨c γ^{2^{j-1}}⟩}` (BS2 Lemma 1.2(3), `L115–116`)

For `D : DyadicData F H` and `j ∈ D.hiRange` (`r < j ≤ N`):

* `D.compSubgroup j = ⟨cmConjAut F H * D.γ ^ (2 ^ (j - 1))⟩ ≤ Gal(H/F)` and its fixed field
  `D.compField j` (`K_j`), proved to be a CM abelian Galois extension of `F` of degree `2^j`
  with `[K_j⁺ : ℚ] = [F : ℚ] * 2^{j - 1}`.
* On `K_j`, `cmConjAut F K_j = (D.γ ^ (2 ^ (j - 1)))|_{K_j}` lies in the inertia group of
  **every** prime of `K_j` above `2` (hence every prime above `D.S`).
* The canonical `ℤ_2`-algebra isomorphism `D.compMinusEquiv hj : twoMinusGroupRing F K_j ≃ₐ[ℤ_2]
  dyadicCompRing j`, compatible with `groupRingRestrict F H K_j` and `D.dyadicHiRingToComp j hj`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra IsMulCommutative

namespace Lib.BrumerStark

section CompField

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- The subgroup `N_j = ⟨c · γ^{2^{j-1}}⟩ ≤ Gal(H/F)` cutting out `K_j = H_{\Phi_j}`. -/
def DyadicData.compSubgroup (D : DyadicData F H) (j : ℕ) : Subgroup (H ≃ₐ[F] H) :=
  Subgroup.zpowers (cmConjAut F H * D.γ ^ (2 ^ (j - 1)))

/-- The cyclic intermediate field `K_j = H^{N_j}` for `j ∈ D.hiRange`. -/
def DyadicData.compField (D : DyadicData F H) (j : ℕ) : IntermediateField F H :=
  IntermediateField.fixedField (D.compSubgroup j)

instance instNumberFieldCompField (D : DyadicData F H) (j : ℕ) :
    NumberField (D.compField j) :=
  NumberField.of_intermediateField (D.compField j)

instance instIsAbelianGaloisCompField (D : DyadicData F H) (j : ℕ) :
    IsAbelianGalois F (D.compField j) :=
  IsAbelianGalois.tower_bot F (D.compField j) H

private theorem ker_restrictNormalHom_compField (D : DyadicData F H) (j : ℕ) :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)).ker = D.compSubgroup j := by
  rw [IntermediateField.restrictNormalHom_ker]; exact IntermediateField.fixingSubgroup_fixedField _

private theorem compMonoidHom_eq_one_of_mem_compSubgroup (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) {σ : H ≃ₐ[F] H} (hσ : σ ∈ D.compSubgroup j) :
    D.compMonoidHom j hj σ = 1 := by
  let g := cmConjAut F H * D.γ ^ (2 ^ (j - 1))
  have hgen : D.compMonoidHom j hj g = 1 := by
    rw [map_mul, map_pow, D.compMonoidHom_cmConjAut, D.compMonoidHom_gamma, root_pow_half_eq_neg_one, neg_one_mul, neg_neg]
  have hinv : D.compMonoidHom j hj g⁻¹ = 1 := by
    have hm := map_mul (D.compMonoidHom j hj) g⁻¹ g; rwa [inv_mul_cancel, map_one, hgen, mul_one, eq_comm] at hm
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ; cases k with
  | ofNat n => rw [show Int.ofNat n = (n : ℤ) from rfl, zpow_natCast, map_pow, hgen, one_pow]
  | negSucc n => rw [zpow_negSucc, ← inv_pow, map_pow, hinv, one_pow]

private theorem cmConjAut_notMem_compSubgroup (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    cmConjAut F H ∉ D.compSubgroup j := by
  intro hmem; have h1 := compMonoidHom_eq_one_of_mem_compSubgroup D hj hmem; rw [D.compMonoidHom_cmConjAut] at h1
  refine two_ne_zero (AdjoinRoot.of.injective_of_monic_of_degree_pos (dyadicCyclotomicPoly_monic j)
    (by rw [Polynomial.degree_eq_natDegree (dyadicCyclotomicPoly_monic j).ne_zero, dyadicCyclotomicPoly_natDegree]
        exact_mod_cast Nat.two_pow_pos (j - 1))
    (by rw [map_ofNat, map_zero]; linear_combination -h1))

private theorem isCMField_of_conj_aut {K : Type} [Field K] [NumberField K] (c : K ≃+* K)
    (hc1 : c ≠ RingEquiv.refl K) (hc : ∀ (φ : K →+* ℂ) (x : K), φ (c x) = star (φ x)) :
    NumberField.IsCMField K :=
  TauCeti.NumberField.isCMField_of_forall_isConj (σ := c.toRatAlgEquiv)
    (fun h ↦ hc1 (RingEquiv.ext fun x ↦ AlgEquiv.congr_fun h x)) (fun φ ↦ RingHom.ext fun x ↦ (hc φ x).symm)

/-- For `j ∈ D.hiRange`, `c ∉ D.compSubgroup j`, so `D.compField j` is a CM field. -/
theorem DyadicData.isCMField_compField (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    NumberField.IsCMField (D.compField j) := by
  let K := D.compField j; let cK := AlgEquiv.restrictNormalHom K (cmConjAut F H)
  refine isCMField_of_conj_aut cK.toRingEquiv (fun h1 ↦ ?_) fun φ x ↦ ?_
  · exact cmConjAut_notMem_compSubgroup D hj ((ker_restrictNormalHom_compField D j) ▸ (MonoidHom.mem_ker.mpr <|
      AlgEquiv.ext fun x ↦ RingEquiv.congr_fun h1 x))
  · have h1 := congrArg (NumberField.ComplexEmbedding.lift H φ) (AlgEquiv.restrictNormal_commutes (cmConjAut F H) K x)
    erw [NumberField.ComplexEmbedding.lift_algebraMap_apply, NumberField.IsCMField.complexEmbedding_complexConj,
      NumberField.ComplexEmbedding.lift_algebraMap_apply] at h1; exact h1

private theorem restrictNormal_cmConjAut (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    AlgEquiv.restrictNormalHom (D.compField j) (cmConjAut F H) = cmConjAut F (D.compField j) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  obtain ⟨φ⟩ := (inferInstance : Nonempty (D.compField j →+* ℂ)); refine AlgEquiv.ext fun x ↦ φ.injective ?_
  have hx := congrArg (NumberField.ComplexEmbedding.lift H φ) (AlgEquiv.restrictNormal_commutes (cmConjAut F H) (D.compField j) x)
  erw [NumberField.ComplexEmbedding.lift_algebraMap_apply, NumberField.IsCMField.complexEmbedding_complexConj,
    NumberField.ComplexEmbedding.lift_algebraMap_apply] at hx
  exact hx.trans (NumberField.IsCMField.complexEmbedding_complexConj (D.compField j) φ x).symm

/-- For `j ∈ D.hiRange`, `|Gal(K_j / F)| = 2 ^ j`. -/
theorem DyadicData.card_gal_compField (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    Nat.card (D.compField j ≃ₐ[F] D.compField j) = 2 ^ j := by
  let N := D.gammaExp; let k := j - 1; let d := N - k
  have hj_lo := (Finset.mem_Ioc.mp hj).1; have hjN := (Finset.mem_Ioc.mp hj).2; have hkd : k + d = N := by omega
  have hord : orderOf (cmConjAut F H * D.γ ^ (2 ^ k)) = 2 ^ d := by
    rw [orderOf_eq_iff (Nat.two_pow_pos d)]; refine ⟨?_, fun m hm hmd hgm ↦ ?_⟩
    · obtain ⟨t, ht⟩ : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
      rw [mul_pow, show (cmConjAut F H) ^ (2 ^ d) = 1 by rw [ht, pow_mul, sq, cmConjAut_mul_self, one_pow],
        one_mul, ← pow_mul, ← pow_add, hkd, D.gamma_pow_two_pow_gammaExp]
    · rw [mul_pow, ← pow_mul] at hgm; rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [show (cmConjAut F H) ^ (t + t) = 1 by rw [← two_mul, pow_mul, sq, cmConjAut_mul_self, one_pow],
          one_mul] at hgm
        have hdvd := D.orderOf_gamma_eq_two_pow ▸ orderOf_dvd_of_pow_eq_one hgm
        rw [← show k + d = D.gammaExp from hkd, pow_add] at hdvd
        exact absurd (Nat.le_of_dvd hmd (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos k) hdvd)) (not_le.mpr hm)
      · rw [show (cmConjAut F H) ^ (2 * t + 1) = cmConjAut F H by
          rw [pow_add, pow_mul, sq, cmConjAut_mul_self, one_pow, one_mul, pow_one]] at hgm
        let s := 2 ^ k * (2 * t + 1); let r := 2 ^ N * s - s
        have hmul : D.γ ^ s * D.γ ^ r = 1 := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_mul_of_pos_left s (Nat.two_pow_pos N)), pow_mul,
            D.gamma_pow_two_pow_gammaExp, one_pow]
        exact D.hc r (by rw [← one_mul (D.γ ^ r), ← hgm, mul_assoc, hmul, mul_one])
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)
  have hcard_eq : Nat.card (D.compField j ≃ₐ[F] D.compField j) * Nat.card φ.ker = Nat.card (H ≃ₐ[F] H) := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ (AlgEquiv.restrictNormalHom_surjective _)).toEquiv]
    exact φ.ker.index_mul_card
  have hcard_H : Nat.card (H ≃ₐ[F] H) = 2 * 2 ^ N := by
    rw [Nat.card_congr D.galEquivProd.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simp [ZMod.card, N]
  rw [ker_restrictNormalHom_compField, DyadicData.compSubgroup, Nat.card_zpowers, hord, hcard_H,
    show 2 * 2 ^ N = 2 ^ j * 2 ^ d by rw [← pow_succ', ← pow_add]; congr 1; omega] at hcard_eq
  exact mul_right_cancel₀ (Nat.two_pow_pos d).ne' hcard_eq

/-- For `j ∈ D.hiRange`, `[K_j⁺ : ℚ] = [F : ℚ] * 2 ^ (j - 1)`. -/
theorem DyadicData.finrank_cmMaximalReal_compField (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    Module.finrank ℚ (ClassNumber.cmMaximalReal F (D.compField j)) =
      Module.finrank ℚ F * 2 ^ (j - 1) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
  have h1 : 2 * Module.finrank ℚ (NumberField.maximalRealSubfield (D.compField j)) = Module.finrank ℚ (D.compField j) := by
    rw [NumberField.IsTotallyReal.finrank, ← zero_add (NumberField.InfinitePlace.nrRealPlaces _),
      ← NumberField.IsTotallyReal.nrComplexPlaces_eq_zero (K := NumberField.maximalRealSubfield (D.compField j)),
      add_comm, ← NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsCMField.card_infinitePlace_eq_card_infinitePlace, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyComplex.nrRealPlaces_eq_zero, zero_add, ← NumberField.IsTotallyComplex.finrank]
  have h2 : Module.finrank ℚ (D.compField j) = Module.finrank ℚ F * 2 ^ j := by
    rw [← Module.finrank_mul_finrank ℚ F (D.compField j), ← IsGalois.card_aut_eq_finrank F (D.compField j), D.card_gal_compField hj]
  rw [← h1, show 2 ^ j = 2 * 2 ^ (j - 1) by conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_add, pow_one, mul_comm]] at h2
  rw [ClassNumber.finrank_cmMaximalReal]; exact mul_left_cancel₀ two_ne_zero (by linarith)

/-- On `K_j`, `D.γ ^ (2 ^ (j - 1))` restricts to `cmConjAut F K_j` (BS2 Lemma 1.2(3), `L116`). -/
theorem DyadicData.restrictNormal_gamma_pow_eq_cmConjAut (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    AlgEquiv.restrictNormalHom (D.compField j) (D.γ ^ (2 ^ (j - 1))) =
      cmConjAut F (D.compField j) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  have hker : cmConjAut F H * D.γ ^ (2 ^ (j - 1)) ∈ (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)).ker :=
    (ker_restrictNormalHom_compField D j).symm ▸ Subgroup.mem_zpowers _
  rw [MonoidHom.mem_ker, map_mul, restrictNormal_cmConjAut D hj] at hker
  simpa [← mul_assoc] using congrArg (cmConjAut F (D.compField j) * ·) hker

/-- On `K_j`, `cmConjAut F K_j` lies in the inertia group of every prime of `K_j` above `D.S`
(BS2 Lemma 1.2(3), `L116`). -/
theorem DyadicData.cmConjAut_mem_inertia_compField (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    ∀ v ∈ D.S, ∀ Q : Ideal (𝓞 (D.compField j)), Q.IsPrime → Q.LiesOver v.asIdeal →
      ∀ a : 𝓞 (D.compField j),
        RingOfIntegers.mapRingEquiv (cmConjAut F (D.compField j)).toRingEquiv a - a ∈ Q := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  intro v hv Q hQp hQl a; have hj_lo : D.inertiaLevel < j := (Finset.mem_Ioc.mp hj).1
  obtain ⟨m, hm⟩ := Nat.pow_dvd_pow 2 (show D.inertiaLevel ≤ j - 1 by omega)
  have hmem_zpow : D.γ ^ (2 ^ (j - 1)) ∈ Subgroup.zpowers D.τ := by
    rw [D.zpowers_tau_eq_zpowers_gamma_pow, hm, pow_mul]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) m
  obtain ⟨P⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 H)))
  have hP2 : (2 : 𝓞 H) ∈ P.val := by
    rw [← map_ofNat (algebraMap (𝓞 F) (𝓞 H)) 2, ← Ideal.mem_comap, ← Ideal.under_def,
      ← (Ideal.LiesOver.trans P.val Q v.asIdeal).over]; exact D.hS_two v hv
  have hτ_inert : D.τ ∈ P.val.inertia (H ≃ₐ[F] H) := Ideal.mem_inertia.mpr fun x ↦ by
    rw [show D.τ • x = RingOfIntegers.mapRingEquiv D.τ.toRingEquiv x from
      RingOfIntegers.coe_injective (NumberField.algebraMap_smul_eq_apply D.τ x)]; exact D.hτ P.val P.prop.1 hP2 x
  have hmemP := Ideal.mem_inertia.mp ((Subgroup.zpowers_le.mpr hτ_inert) hmem_zpow) (algebraMap (𝓞 (D.compField j)) (𝓞 H) a)
  rw [← D.restrictNormal_gamma_pow_eq_cmConjAut hj, P.prop.2.over, Ideal.under_def, Ideal.mem_comap, map_sub]
  have hcoe : (D.γ ^ (2 ^ (j - 1))) • algebraMap (𝓞 (D.compField j)) (𝓞 H) a =
      algebraMap (𝓞 (D.compField j)) (𝓞 H) (RingOfIntegers.mapRingEquiv
        (AlgEquiv.restrictNormalHom (D.compField j) (D.γ ^ (2 ^ (j - 1)))).toRingEquiv a) := by
    apply RingOfIntegers.coe_injective; rw [NumberField.algebraMap_smul_eq_apply]
    change (D.γ ^ (2 ^ (j - 1))) (algebraMap (D.compField j) H (a : D.compField j)) = algebraMap (D.compField j) H
      ((RingOfIntegers.mapRingEquiv (AlgEquiv.restrictNormalHom (D.compField j) (D.γ ^ (2 ^ (j - 1)))).toRingEquiv a : 𝓞 _) : _)
    rw [RingOfIntegers.mapRingEquiv_apply, AlgEquiv.coe_toRingEquiv]; erw [AlgEquiv.restrictNormal_commutes]
  rwa [← hcoe]

/-- Condition (1) (`NoRootsOfUnityCongOne`) descends from `H` to `K_j`. -/
theorem DyadicData.noRootsOfUnityCongOne_compField (D : DyadicData F H) (j : ℕ) :
    NoRootsOfUnityCongOne F (D.compField j) D.T := by
  intro ζ hfin hcong; let ιU := Units.map (algebraMap (𝓞 (D.compField j)) (𝓞 H)).toMonoidHom
  refine Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 (D.compField j)) (𝓞 H))
    (D.hT_cond1 (ιU ζ) (ιU.isOfFinOrder hfin) fun v hv W hW ↦ ?_)
  have hw : (W.under (𝓞 (D.compField j))).under (𝓞 F) = v := by
    ext x; simp only [HeightOneSpectrum.under_asIdeal, Ideal.under_def, Ideal.mem_comap, ← IsScalarTower.algebraMap_apply]
    rw [← Ideal.mem_comap, ← Ideal.under_def, ← HeightOneSpectrum.under_asIdeal, hW]
  simpa [ιU] using hcong v hv (W.under (𝓞 (D.compField j))) hw

/-- Every `v ∈ D.T` is unramified in `K_j / F`. -/
theorem DyadicData.isUnramifiedIn_compField_T (D : DyadicData F H) (j : ℕ) :
    ∀ v ∈ D.T, Algebra.IsUnramifiedIn (𝓞 (D.compField j)) v.asIdeal := by
  intro v hv q hqp hql; obtain ⟨Q⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 H)))
  have := Q.prop.1; have := Q.prop.2; have := Ideal.LiesOver.trans Q.val q v.asIdeal
  have : Algebra.IsUnramifiedAt (𝓞 F) Q.val := D.hS_ram v (Finset.disjoint_right.mp D.hST hv) Q.val Q.prop.1 this
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) q Q.val

/-- `D.compMonoidHom j hj` kills `ker(restrictNormalHom (D.compField j)) = D.compSubgroup j`. -/
theorem DyadicData.compMonoidHom_eq_one_of_mem_ker_restrict (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) {σ : H ≃ₐ[F] H}
    (hσ : σ ∈ (AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)).ker) :
    D.compMonoidHom j hj σ = 1 :=
  compMonoidHom_eq_one_of_mem_compSubgroup D hj ((ker_restrictNormalHom_compField D j) ▸ hσ)

/-- The factored monoid hom `Gal(K_j / F) →* dyadicCompRing j`. -/
def DyadicData.compFieldMonoidHom (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    (D.compField j ≃ₐ[F] D.compField j) →* dyadicCompRing j :=
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)
  let e := QuotientGroup.quotientKerEquivOfSurjective φ (AlgEquiv.restrictNormalHom_surjective _)
  (QuotientGroup.lift φ.ker (D.compMonoidHom j hj) fun _ h ↦
    D.compMonoidHom_eq_one_of_mem_ker_restrict hj h).comp e.symm.toMonoidHom

private theorem compFieldMonoidHom_restrictNormalHom (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) (σ : H ≃ₐ[F] H) :
    D.compFieldMonoidHom hj (AlgEquiv.restrictNormalHom (D.compField j) σ) =
      D.compMonoidHom j hj σ := by
  let φ := AlgEquiv.restrictNormalHom (F := F) (K₁ := H) (D.compField j)
  let e := QuotientGroup.quotientKerEquivOfSurjective φ (AlgEquiv.restrictNormalHom_surjective _)
  dsimp only [DyadicData.compFieldMonoidHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [← show e (QuotientGroup.mk σ) = φ σ from rfl, e.symm_apply_apply]; rfl

/-- `compFieldMonoidHom` kills `1 + cmConjAut F K_j`. -/
theorem DyadicData.lift_compFieldMonoidHom_one_add_conj (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (D.compField j ≃ₐ[F] D.compField j)
      (D.compFieldMonoidHom hj)
      (MonoidAlgebra.single (1 : D.compField j ≃ₐ[F] D.compField j) (1 : ℤ_[2]) +
        MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])) = 0 := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  simp [← restrictNormal_cmConjAut D hj, compFieldMonoidHom_restrictNormalHom,
    D.compMonoidHom_cmConjAut]

/-- Forward `ℤ_2`-algebra hom `twoMinusGroupRing F K_j →ₐ[ℤ_2] dyadicCompRing j`. -/
def DyadicData.compMinusToComp (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    twoMinusGroupRing F (D.compField j) →ₐ[ℤ_[2]] dyadicCompRing j :=
  letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  Ideal.Quotient.liftₐ _
    (MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (D.compField j ≃ₐ[F] D.compField j)
      (D.compFieldMonoidHom hj))
    (fun a ha ↦ by
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      rw [map_mul, D.lift_compFieldMonoidHom_one_add_conj hj, zero_mul])

/-- `dyadicCyclotomicPoly j` vanishes at the image of `γ|_{K_j}` in `twoMinusGroupRing F K_j`. -/
theorem DyadicData.aeval_comp_gamma_eq_zero (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    Polynomial.aeval
      (Ideal.Quotient.mk
        (Ideal.span {MonoidAlgebra.single (1 : D.compField j ≃ₐ[F] D.compField j) (1 : ℤ_[2]) +
          MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])})
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])))
      (dyadicCyclotomicPoly j) = 0 := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  rw [dyadicCyclotomicPoly, map_add, map_pow, map_one, Polynomial.aeval_X, ← map_pow]
  let ofK := MonoidAlgebra.of ℤ_[2] (D.compField j ≃ₐ[F] D.compField j)
  have hpow : ofK (AlgEquiv.restrictNormalHom (D.compField j) D.γ) ^ (2 ^ (j - 1)) = ofK (cmConjAut F (D.compField j)) := by
    rw [← map_pow, ← map_pow, D.restrictNormal_gamma_pow_eq_cmConjAut hj]
  rw [show MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2]) ^ (2 ^ (j - 1)) =
      ofK (AlgEquiv.restrictNormalHom (D.compField j) D.γ) ^ (2 ^ (j - 1)) from rfl,
    hpow, show (1 : twoMinusGroupRing F (D.compField j)) = Ideal.Quotient.mk _ (ofK 1) from rfl, ← map_add, add_comm]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Inverse `ℤ_2`-algebra hom `dyadicCompRing j →ₐ[ℤ_2] twoMinusGroupRing F K_j`. -/
def DyadicData.compToCompMinus (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    dyadicCompRing j →ₐ[ℤ_[2]] twoMinusGroupRing F (D.compField j) :=
  letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  AdjoinRoot.liftAlgHom (dyadicCyclotomicPoly j)
    (Algebra.ofId ℤ_[2] (twoMinusGroupRing F (D.compField j)))
    (Ideal.Quotient.mk _
      (MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])))
    (D.aeval_comp_gamma_eq_zero hj)

private theorem compMinusToComp_single (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange)
    (σ : H ≃ₐ[F] H) :
    let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    D.compMinusToComp hj (Ideal.Quotient.mk _ (MonoidAlgebra.single
      (AlgEquiv.restrictNormalHom (D.compField j) σ) (1 : ℤ_[2]))) = D.compMonoidHom j hj σ := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  change MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (D.compField j ≃ₐ[F] D.compField j)
    (D.compFieldMonoidHom hj) (MonoidAlgebra.single _ (1 : ℤ_[2])) = _
  rw [MonoidAlgebra.lift_single, one_smul, compFieldMonoidHom_restrictNormalHom]

theorem DyadicData.compMinusToComp_comp_compToCompMinus (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    (D.compMinusToComp hj).comp (D.compToCompMinus hj) = AlgHom.id ℤ_[2] (dyadicCompRing j) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  apply AdjoinRoot.algHom_ext
  rw [AlgHom.comp_apply, AlgHom.id_apply, show (D.compToCompMinus hj)
    (AdjoinRoot.root (dyadicCyclotomicPoly j)) = Ideal.Quotient.mk _ (MonoidAlgebra.single
      (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])) from
    AdjoinRoot.liftAlgHom_root _ _ _ _, compMinusToComp_single, D.compMonoidHom_gamma]

theorem DyadicData.compToCompMinus_comp_compMinusToComp (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    (D.compToCompMinus hj).comp (D.compMinusToComp hj) =
      AlgHom.id ℤ_[2] (twoMinusGroupRing F (D.compField j)) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  apply Ideal.Quotient.algHom_ext; apply MonoidAlgebra.algHom_ext
  · intro σ; obtain ⟨σH, rfl⟩ := AlgEquiv.restrictNormalHom_surjective H σ; obtain ⟨ε, k, rfl⟩ := D.hγ σH
    have hγ_rt : (D.compToCompMinus hj) ((D.compMinusToComp hj) (Ideal.Quotient.mk _
        (MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])))) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])) := by
      rw [compMinusToComp_single, D.compMonoidHom_gamma]; exact AdjoinRoot.liftAlgHom_root _ _ _ _
    have hc_eq : (Ideal.Quotient.mk _ (MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])) :
        twoMinusGroupRing F (D.compField j)) = -1 := eq_neg_of_add_eq_zero_right <| by
      have h0 : (Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : D.compField j ≃ₐ[F] D.compField j) (1 : ℤ_[2]) +
          MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])) : twoMinusGroupRing F (D.compField j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rwa [map_add, show (Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : D.compField j ≃ₐ[F] D.compField j)
        (1 : ℤ_[2])) : twoMinusGroupRing F (D.compField j)) = 1 from rfl] at h0
    have hc_rt : (D.compToCompMinus hj) ((D.compMinusToComp hj) (Ideal.Quotient.mk _
        (MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])))) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single (cmConjAut F (D.compField j)) (1 : ℤ_[2])) := by
      rw [hc_eq, map_neg, map_neg, map_one, map_one]
    have hsplit : MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j)
        ((if ε then cmConjAut F H else 1) * D.γ ^ k)) (1 : ℤ_[2]) =
        MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) (if ε then cmConjAut F H else 1)) (1 : ℤ_[2]) *
          (MonoidAlgebra.single (AlgEquiv.restrictNormalHom (D.compField j) D.γ) (1 : ℤ_[2])) ^ k := by
      let ofK := MonoidAlgebra.of ℤ_[2] (D.compField j ≃ₐ[F] D.compField j)
      change ofK _ = ofK _ * (ofK _) ^ k; rw [map_mul, map_pow, map_mul, map_pow]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply]
    rw [hsplit, map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
    cases ε <;> simp [restrictNormal_cmConjAut D hj, hc_rt, hγ_rt,
      show (MonoidAlgebra.single (1 : D.compField j ≃ₐ[F] D.compField j) (1 : ℤ_[2])) = 1 from rfl]
  · exact Subsingleton.elim _ _

/-- Canonical `ℤ_2`-algebra isomorphism `twoMinusGroupRing F K_j ≃ₐ[ℤ_2] dyadicCompRing j`. -/
def DyadicData.compMinusEquiv (D : DyadicData F H) {j : ℕ} (hj : j ∈ D.hiRange) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    twoMinusGroupRing F (D.compField j) ≃ₐ[ℤ_[2]] dyadicCompRing j :=
  letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  AlgEquiv.ofAlgHom (D.compMinusToComp hj) (D.compToCompMinus hj)
    (D.compMinusToComp_comp_compToCompMinus hj)
    (D.compToCompMinus_comp_compMinusToComp hj)

/-- Compatibility of `compMinusEquiv` with `groupRingRestrict` and `dyadicHiRingToComp`. -/
theorem DyadicData.compMinusEquiv_algebraMap_restrict (D : DyadicData F H) {j : ℕ}
    (hj : j ∈ D.hiRange) (x : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    letI : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
    D.compMinusEquiv hj
      (algebraMap (MonoidAlgebra ℤ (D.compField j ≃ₐ[F] D.compField j))
        (twoMinusGroupRing F (D.compField j)) (groupRingRestrict F H (D.compField j) x)) =
      D.dyadicHiRingToComp j hj
        (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) x) := by
  let : NumberField.IsCMField (D.compField j) := D.isCMField_compField hj
  have hcoe (y) : D.compMinusEquiv hj y = D.compMinusToComp hj y := rfl; rw [hcoe]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    rw [show MonoidAlgebra.single σ n = n • MonoidAlgebra.single σ (1 : ℤ) by simp,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
    simp only [groupRingRestrict, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
    have hmap {G : Type} [CommGroup G] (c g : G) :
        algebraMap (MonoidAlgebra ℤ G) (minusGroupRing ℤ_[2] G c) (MonoidAlgebra.single g 1) =
          Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : ℤ_[2])) := by
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ_[2] G), Ideal.Quotient.algebraMap_eq]
      congr 1; change MonoidAlgebra.mapRingHom G (algebraMap ℤ ℤ_[2]) _ = _; simp
    have hrhs0 : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRing F H D.τ) (MonoidAlgebra.single σ (1 : ℤ)) =
        Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.single σ (1 : ℤ_[2]))) := by
      rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ _) (twoMinusGroupRing F H), hmap]; rfl
    rw [hmap, compMinusToComp_single, hrhs0]
    change _ = MonoidAlgebra.lift ℤ_[2] (dyadicCompRing j) (H ≃ₐ[F] H) (D.compMonoidHom j hj) (MonoidAlgebra.single σ (1 : ℤ_[2]))
    rw [MonoidAlgebra.lift_single, one_smul]

end CompField

end Lib.BrumerStark
