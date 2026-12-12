module

public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.Interface.Rank1ColmezFontaine
import Lib.BrumerStark.Galois.ArtinRecipChar
import Lib.BrumerStark.Galois.DetCyclotomic
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ArtinReciprocity
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Global.NormTheorems
import Lib.ClassField.Local.ArtinMap
import Lib.HilbertGalois.Carayol.EvenDegreeLimit
import Lib.HilbertGalois.Local.CrystallineChar
import Lib.HilbertGalois.Rational.GlueDvrHelpers
import Lib.PadicComparison.Descent.TestCategory
import Lib.PadicHodge.Characters
import Lib.PadicHodge.Crystalline.Regularity
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.TotallySplit
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Determinant Frobenius-polynomial annihilation at an unramified place

Proves `detMatrixRep_isKilledBy_of_unramified`: global Artin reciprocity + Chebotarev yield
`IsKilledBy (detMatrixRep (dualDecompRepK ρ A)) s₀ fL (X - C (c_v * v.q^{k-1}))`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
  Lib.HilbertGalois Lib.BrumerStark Lib.BrumerStark.Galois Lib.HilbertGalois.Rational
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section Helpers

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

private def locIntUnitOfValOne {v : New.FinPlace F} (x : (New.LocField v)ˣ) (hx : Valued.v x.val = 1) : (New.LocInt v)ˣ :=
  ⟨⟨x.val, New.mem_LocInt.mpr hx.le⟩, ⟨x⁻¹.val, New.mem_LocInt.mpr (by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])⟩,
   Subtype.ext (by simp), Subtype.ext (by simp)⟩

private lemma exists_sq_eq_neg_nat_padicInt (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ d : ℕ, 0 < d ∧ ∃ r : ℤ_[ℓ], r ^ 2 = -(d : ℤ_[ℓ]) := by
  let d : ℕ := if ℓ = 2 then 7 else ℓ - 1
  have hd_pos : 0 < d := by by_cases h : ℓ = 2 <;> simp [d, h]; have := (Fact.out : ℓ.Prime).two_le; omega
  let P : ℤ_[ℓ][X] := X ^ 2 + C (d : ℤ_[ℓ])
  have hnorm : ‖P.aeval (1 : ℤ_[ℓ])‖ < ‖P.derivative.aeval (1 : ℤ_[ℓ])‖ ^ 2 := by
    rw [show P.aeval (1 : ℤ_[ℓ]) = 1 + (d : ℤ_[ℓ]) by simp [P], show P.derivative.aeval (1 : ℤ_[ℓ]) = 2 by simp [P]; norm_num]
    by_cases hℓ : ℓ = 2
    · subst hℓ; rw [show (1 + (d : ℤ_[2])) = ((2 : ℕ) : ℤ_[2]) ^ 3 by norm_num [d], norm_pow,
        show (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) from rfl, PadicInt.norm_p]; norm_num
    · have h1d : (1 + (d : ℤ_[ℓ])) = ((ℓ : ℕ) : ℤ_[ℓ]) := by
        simp only [d, hℓ, ↓reduceIte]; rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' (Fact.out : ℓ.Prime).pos]
      have h2_norm : ‖(2 : ℤ_[ℓ])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ hℓ <| by
        have hmem : ((2 : ℕ) : ℤ_[ℓ]) ∈ RingHom.ker PadicInt.toZMod := by
          rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]; exact PadicInt.not_isUnit_iff.mpr hlt
        exact ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 ℓ).mp
          (by rw [← map_natCast PadicInt.toZMod]; exact RingHom.mem_ker.mp hmem))).resolve_left (Fact.out : ℓ.Prime).ne_one)
      rw [h1d, PadicInt.norm_p, h2_norm, one_pow]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : ℓ.Prime).one_lt)
  obtain ⟨r, hr, -⟩ := hensels_lemma (p := ℓ) (F := P) (a := (1 : ℤ_[ℓ])) hnorm
  exact ⟨d, hd_pos, r, by simpa [P, eq_neg_iff_add_eq_zero] using hr⟩

private lemma exists_totallyComplex_extension_decomp_le {ℓ : ℕ} [New.ThePrime ℓ] {A : New.ClosurePlace}
    [L : New.GaloisRep.PadicPlaceEmbedding F A ℓ] :
    ∃ (E : IntermediateField F New.Ω) (_ : NumberField E) (_ : NumberField.IsTotallyComplex E),
      New.decompGroup Gal(New.Ω/F) A ≤ E.fixingSubgroup ∧ ∀ z : Eˣ, New.IsTotallyPositive (Algebra.norm F z.1) := by
  classical
  obtain ⟨d, hd_pos, r, hr⟩ := exists_sq_eq_neg_nat_padicInt ℓ
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (X ^ 2 + C (d : New.Ω)) (by rw [degree_X_pow_add_C two_pos]; simp)
  have hα_sq : α ^ 2 = -(d : New.Ω) := by simpa [eq_neg_iff_add_eq_zero] using hα
  let E : IntermediateField F New.Ω := IntermediateField.adjoin F {α}; let αE : E := ⟨α, IntermediateField.mem_adjoin_simple_self F α⟩
  have hαE_sq : αE ^ 2 = -(d : E) := Subtype.ext (by simpa [αE] using hα_sq)
  have hα_int : IsIntegral F α := ⟨X ^ 2 + C (d : F), monic_X_pow_add_C _ two_ne_zero, by simp [hα_sq]⟩
  let : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hα_int
  let : FiniteDimensional ℚ E := Module.Finite.trans F E; let : NumberField E := NumberField.mk
  have hnotReal : ∀ σ : E →+* ℂ, ¬ ComplexEmbedding.IsReal σ := fun σ hσ ↦ by
    have him : (σ αE).im = 0 := Complex.conj_eq_iff_im.mp (congrArg (fun f : E →+* ℂ ↦ f αE) (ComplexEmbedding.isReal_iff.mp hσ))
    have h1 : ((σ αE) ^ 2).re = (σ αE).re ^ 2 - (σ αE).im ^ 2 := by simp [sq, Complex.mul_re]
    have hsq : (σ αE) ^ 2 = -(d : ℂ) := by simpa [map_pow, map_neg, map_natCast] using congrArg σ hαE_sq
    rw [him, zero_pow two_ne_zero, sub_zero] at h1
    nlinarith [sq_nonneg (σ αE).re, show (0 : ℝ) < d by exact_mod_cast hd_pos, show ((σ αE) ^ 2).re = -(d : ℝ) by rw [hsq]; simp]
  have hdec : New.decompGroup Gal(New.Ω/F) A ≤ E.fixingSubgroup := fun g hg ↦ by
    have hgα : g • α = α := by
      have he_sq : (L.e α) ^ 2 = (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] r)) ^ 2 := by
        rw [← IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ), ← map_pow, hα_sq, map_neg, map_natCast, ← map_pow, hr, map_neg, map_natCast]
      have hfix : L.toGp ⟨g, hg⟩ (L.e α) = L.e α := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp he_sq with h1 | h1 <;> simp [h1]
      exact L.e.injective ((L.inducesPlace.1.2 ⟨g, hg⟩ α).symm.trans hfix)
    rw [IntermediateField.mem_fixingSubgroup_iff]; intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem y hy => subst hy; exact hgα | algebraMap q => exact g.commutes q
    | add _ _ _ _ a b => exact (map_add g _ _).trans (congrArg₂ (· + ·) a b)
    | mul _ _ _ _ a b => exact (map_mul g _ _).trans (congrArg₂ (· * ·) a b) | inv _ _ a => exact (map_inv₀ g _).trans (congrArg Inv.inv a)
  have hnorm_pos : ∀ z : Eˣ, New.IsTotallyPositive (Algebra.norm F z.1) := fun z φ ↦ by
    let : Algebra F ℂ := (Complex.ofRealHom.comp φ).toAlgebra
    have hfin_le : Module.finrank F E ≤ 2 := by
      rw [IntermediateField.adjoin.finrank hα_int]
      have hdvd := minpoly.dvd F α (show aeval α (X ^ 2 + C (d : F)) = 0 by simp [hα_sq])
      exact (Polynomial.natDegree_le_of_dvd hdvd (monic_X_pow_add_C _ two_ne_zero).ne_zero).trans (by rw [natDegree_X_pow_add_C])
    let σ₀ : E →ₐ[F] ℂ := IsAlgClosed.lift
    let σ₁ : E →ₐ[F] ℂ :=
      { toRingHom := (starRingEnd ℂ).comp σ₀.toRingHom
        commutes' := fun c ↦ by change (starRingEnd ℂ) (σ₀ (algebraMap F E c)) = _; rw [σ₀.commutes]; simp [RingHom.algebraMap_toAlgebra] }
    have hne : σ₀ ≠ σ₁ := fun heq ↦ hnotReal σ₀.toRingHom (ComplexEmbedding.isReal_iff.mpr (by ext x; exact (congrArg (fun f : E →ₐ[F] ℂ ↦ f x) heq).symm))
    have huniv : (Finset.univ : Finset (E →ₐ[F] ℂ)) = {σ₀, σ₁} :=
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_pair hne, Finset.card_univ, AlgHom.card]; exact hfin_le)).symm
    have hprod := Algebra.norm_eq_prod_embeddings F ℂ z.1
    rw [huniv, Finset.prod_pair hne, show σ₀ z.1 * σ₁ z.1 = Complex.ofRealHom (Complex.normSq (σ₀ z.1)) from by
      change σ₀ z.1 * starRingEnd ℂ (σ₀ z.1) = _; rw [Complex.mul_conj]; rfl] at hprod
    have hre := congrArg Complex.re hprod; simp [RingHom.algebraMap_toAlgebra] at hre
    rw [hre]; exact Complex.normSq_pos.mpr ((_root_.map_ne_zero σ₀).mpr z.ne_zero)
  exact ⟨E, inferInstance, ⟨fun v ↦ InfinitePlace.not_isReal_iff_isComplex.1 fun hr ↦ hnotReal v.embedding (by simpa [InfinitePlace.isReal_iff] using hr)⟩, hdec, hnorm_pos⟩

private lemma isAdicContinuousChar_det_inv_mul_cyc {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ) :
    IsAdicContinuousChar
      { toFun := fun g ↦ (Matrix.GeneralLinearGroup.det (ρ g))⁻¹ *
          (Units.map (algebraMap ℤ_[ℓ] O').toMonoidHom (New.cyclotomicChar New.Ω ℓ g)) ^ (k - 1)
        map_one' := by simp
        map_mul' := fun a b ↦ by simp only [map_mul, mul_inv_rev, mul_pow]; ac_rfl } := by
  let χ : Gal(New.Ω/F) →* O'ˣ :=
    { toFun := fun g ↦ (Matrix.GeneralLinearGroup.det (ρ g))⁻¹ *
        (Units.map (algebraMap ℤ_[ℓ] O').toMonoidHom (New.cyclotomicChar New.Ω ℓ g)) ^ (k - 1)
      map_one' := by simp
      map_mul' := fun a b ↦ by simp only [map_mul, mul_inv_rev, mul_pow]; ac_rfl }
  intro n; let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ n)
  let Ucyc : Set Gal(New.Ω/F) := {h | (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1 ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ n}}
  have hUcyc_open : IsOpen Ucyc := by
    have hEq : Ucyc = (fun h : Gal(New.Ω/F) ↦ (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1) ⁻¹' Metric.closedBall (0 : ℤ_[ℓ]) ((ℓ : ℝ) ^ (-(n : ℤ))) := by
      ext h; rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, PadicInt.norm_le_pow_iff_mem_span_pow]; rfl
    rw [hEq]; exact (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[ℓ]) (zpow_pos (Nat.cast_pos.mpr (Fact.out : ℓ.Prime).pos) _).ne').preimage
      ((Units.continuous_val.comp (New.continuous_cyclotomicChar ℓ)).sub continuous_const)
  have hU_sub : {h | ∀ i j : Fin 2, (ρ h : Matrix (Fin 2) (Fin 2) O') i j - (1 : Matrix (Fin 2) (Fin 2) O') i j ∈ IsLocalRing.maximalIdeal O' ^ n} ∩ Ucyc ⊆ (charModHom χ n).ker := by
    rintro h ⟨hρh, hcyh⟩; rw [SetLike.mem_coe, mem_ker_charModHom_iff, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    have hdet_h : (ρ h : Matrix (Fin 2) (Fin 2) O').det - 1 ∈ IsLocalRing.maximalIdeal O' ^ n := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, Matrix.det_fin_two, map_sub, map_mul, map_mul]
      have hm (i j : Fin 2) : π ((ρ h : Matrix (Fin 2) (Fin 2) O') i j) = π ((1 : Matrix (Fin 2) (Fin 2) O') i j) := Ideal.Quotient.eq.mpr (hρh i j)
      rw [hm 0 0, hm 1 1, hm 0 1, hm 1 0]; simp
    have hcyc_h : algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ]) - 1) ∈ IsLocalRing.maximalIdeal O' ^ n := by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hcyh; rw [hq, map_mul, map_pow, map_natCast]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (ell_mem_maximalIdeal_of_finite_padicInt ℓ O') n)
    have h1 : π ((ρ h).det : O') = 1 := by simpa [π] using Ideal.Quotient.eq.mpr hdet_h
    have h1_inv : π (((ρ h).det⁻¹ : O'ˣ) : O') = 1 := by
      have hmul : π (((ρ h).det⁻¹ : O'ˣ) : O') * π ((ρ h).det : O') = 1 := by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rwa [h1, mul_one] at hmul
    have h2 : π ((algebraMap ℤ_[ℓ] O').toMonoidHom (New.cyclotomicChar New.Ω ℓ h : ℤ_[ℓ])) = 1 :=
      Ideal.Quotient.eq.mpr (by simpa [map_sub, map_one] using hcyc_h)
    change π (χ h : O') - 1 = 0
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, map_mul, map_pow, h1_inv, h2]; norm_num
  have hker_open : ((charModHom χ n).ker : Subgroup Gal(New.Ω/F)).IsOpen := Subgroup.isOpen_of_mem_nhds _
    (Filter.mem_of_superset (((hρ_cont n).inter hUcyc_open).mem_nhds (x := (1 : Gal(New.Ω/F))) ⟨fun _ _ ↦ by simp, by simp [Ucyc]⟩) hU_sub)
  convert hker_open using 1; ext g; exact (mem_ker_charModHom_iff χ n g).symm

section Helpers2
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma omega_locIdele_unit_eq_one_off_S {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {ι : O' →+* ℂ} {v u : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v) (hu : u ∉ Q.S)
    {x : (New.LocField u)ˣ} (hx : Valued.v x.val = 1) : Q.ω (New.locIdele u x) = 1 := by
  let y : (Q.D.atFinPlace u)ˣ := Units.map (Q.φ u).symm.toMonoidHom
    (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u)) (Matrix.GeneralLinearGroup.scalar (Fin 2) (locIntUnitOfValOne x hx)))
  have hdiag : (Matrix.GeneralLinearGroup.map (algebraMap (New.LocInt u) (New.LocField u))
      (Matrix.GeneralLinearGroup.scalar (Fin 2) (locIntUnitOfValOne x hx)) : Matrix (Fin 2) (Fin 2) (New.LocField u)) =
      algebraMap (New.LocField u) (Matrix (Fin 2) (Fin 2) (New.LocField u)) x.val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [locIntUnitOfValOne, Matrix.algebraMap_eq_diagonal]
  have hφ : (y : Q.D.atFinPlace u) = algebraMap (New.LocField u) (Q.D.atFinPlace u) x.val := by change (Q.φ u).symm _ = _; rw [hdiag, (Q.φ u).symm.commutes]
  have h_eq : Q.D.singleQuatUnit u y = Q.D.scalarAdelic (New.locIdele u x) := by
    apply Units.ext; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
    · ext1 w; change (1 + New.singleAdele u ((y : Q.D.atFinPlace u).re - 1) : New.𝔸f F) w = (New.locIdele u x).val w
      rw [hφ]; by_cases hw : w = u
      · subst hw; simp
      · simp [New.singleAdele_of_ne hw, New.locIdele_apply_of_ne hw]
    all_goals ext1 w; change (New.singleAdele u _ : New.𝔸f F) w = 0; rw [hφ]; simp [New.singleAdele]
  obtain ⟨g, hg⟩ := Function.ne_iff.mp Q.f_D_ne
  have hK_eq : Q.f_D (g * Q.D.scalarAdelic (New.locIdele u x)) = Q.f_D g := Q.f_D_mem.1.2.2 _ (h_eq ▸ (Q.maxCompact_off u hu).1 _) g
  have hω_eq := Q.f_D_mem.2 (New.locIdele u x) g; rw [hK_eq] at hω_eq
  exact Units.ext (smul_left_injective ℂ hg (by simpa [one_smul] using hω_eq.symm))

end Helpers2
end Helpers

section UnramifiedDetKill
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- When `localUnitChar Q.ω v = 1`, global Artin reciprocity + Chebotarev identify the finite-order
character `det(ρ)⁻¹ * ε_ℓ^{k-1}` on `D_A` as unramified with geometric-Frobenius eigenvalue `c_v`,
giving `IsKilledBy (detMatrixRep (dualDecompRepK ρ A)) s₀ fL (X - C (c_v * v.q^{k-1}))`. -/
theorem detMatrixRep_isKilledBy_of_unramified {ℓ : ℕ} [New.ThePrime ℓ]
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    [Algebra ℚ_[ℓ] (FractionRing O')] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (FractionRing O')]
    [Module.Finite ℚ_[ℓ] (FractionRing O')]
    {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v : New.FinPlace F} (hv : (ℓ : 𝓞 F) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    [New.GaloisRep.PadicPlaceEmbedding F A ℓ]
    {fL : ℕ} (hfL : v.q = ℓ ^ fL)
    (Q : QuatOrdinaryData ℓ F k O' ι v) (hω_unram : localUnitChar Q.ω v = 1)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (hdet : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ B : New.ClosurePlace, New.IsPlaceOver B u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob B u.q τ →
          ι ((ρ τ : Matrix (Fin 2) (Fin 2) O').det) = (u.q : ℂ) * Q.a_S u)
    {c_v : O'ˣ}
    (hc_v : (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) = ι (c_v : O') * (v.q : ℂ) ^ (k - 2))
    (s₀ : New.decompGroup Gal(New.Ω/F) A) (hs₀ : New.IsFrob A v.q s₀.val⁻¹) :
    New.Period.IsKilledBy (detMatrixRep (dualDecompRepK ρ A)) s₀ fL
      (X - C (algebraMap O' (FractionRing O') ((c_v : O') * (v.q : O') ^ (k - 1)))) := by
  classical
  let L : New.GaloisRep.PadicPlaceEmbedding F A ℓ := inferInstance
  let _ := hk_odd
  let χ : Gal(New.Ω/F) →* O'ˣ :=
    { toFun := fun g ↦ (Matrix.GeneralLinearGroup.det (ρ g))⁻¹ * (Units.map (algebraMap ℤ_[ℓ] O').toMonoidHom (New.cyclotomicChar New.Ω ℓ g)) ^ (k - 1)
      map_one' := by simp, map_mul' := fun a b ↦ by simp only [map_mul, mul_inv_rev, mul_pow]; ac_rfl }
  have hχ_cont : IsAdicContinuousChar χ := isAdicContinuousChar_det_inv_mul_cyc hρ_cont
  let absUnit : (New.𝔸f F)ˣ →* ℂˣ :=
    { toFun := fun a ↦ Units.mk0 (New.finIdeleAbs a : ℂ) (by exact_mod_cast (New.ideleAbs_pos (x := _)).ne')
      map_one' := by apply Units.ext; simp, map_mul' := fun a b ↦ by apply Units.ext; simp }
  let Ψ : (New.𝔸f F)ˣ →* ℂˣ := Q.ω * absUnit ^ (k - 2)
  have hΨ_open : Ψ.ker.IsOpen := Subgroup.isOpen_mono (H₁ := Q.ω.ker ⊓ New.idelesUnitOff ∅)
    (fun a ⟨haω, ha_unit⟩ ↦ by
      have h1 : absUnit a = 1 := Units.ext (by simpa [absUnit, New.finIdeleAbs] using New.ideleAbs_finIdeleIncl_eq_one ha_unit)
      change Q.ω a * absUnit a ^ (k - 2) = 1; rw [show Q.ω a = 1 from haω, h1, one_pow, mul_one]) (Q.ω_open.inter (New.isOpen_idelesUnitOff ∅))
  have hΨ_pos : ∀ z : Fˣ, New.IsTotallyPositive z.1 → Ψ (New.principalIdele z) = 1 := fun z hz ↦ Units.ext <| by
    change (Q.ω (New.principalIdele z) : ℂ) * ((New.finIdeleAbs (New.principalIdele z) : ℂ) ^ (k - 2)) = 1
    rw [Q.ω_principal z, New.finIdeleAbs_principalIdele z]
    have hnorm_pos : 0 < Algebra.norm ℚ z.1 := NumberField.norm_pos_of_isTotallyPositive z.ne_zero
      (NumberField.isTotallyPositive_iff.mpr fun _ hw ↦ hz (InfinitePlace.embedding_of_isReal hw))
    rw [abs_of_pos hnorm_pos]; push_cast; rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hnorm_pos.ne'), one_pow]
  obtain ⟨E, _, _, hdec, hE_norm_pos⟩ := exists_totallyComplex_extension_decomp_le (F := F) (A := A)
  let Ψ_E : (New.𝔸f E)ˣ →* ℂˣ := Ψ.comp (Units.map (New.adeleNorm F E))
  have hΨ_E_rat : ∀ z : Eˣ, Ψ_E (New.principalIdele z) = 1 := fun z ↦ by
    change Ψ ((New.principalIdele z).map (New.adeleNorm F E)) = 1; rw [New.map_adeleNorm_principalIdele]; exact hΨ_pos _ (hE_norm_pos z)
  obtain ⟨ψ_E, hψ_E_cont, hψ_E_art⟩ := New.exists_comp_artinMap Gal(New.Ω/E) Ψ_E
    (MonoidHom.continuous_of_isOpen_ker Ψ_E (hΨ_open.preimage ((New.continuous_adeleNorm F E).units_map _))) hΨ_E_rat
  have hΨ_fin : Ψ.ker.FiniteIndex := New.finiteIndex_idele_subgroup_of_isOpen Ψ.ker hΨ_open hΨ_pos
  let M : ℕ := Ψ.ker.index; have hM_pos : 0 < M := Nat.pos_of_ne_zero hΨ_fin.index_ne_zero
  have hψ_E_open : ψ_E.ker.IsOpen := by
    have hψ_E_pow : ∀ g : Gal(New.Ω/E), ψ_E g ^ M = 1 := fun g ↦ by
      obtain ⟨y, hy⟩ := New.artinMap_surjective Gal(New.Ω/E) (g : TopologicalAbelianization Gal(New.Ω/E))
      rw [hψ_E_art y g hy]; change Ψ (Units.map (New.adeleNorm F E) y) ^ M = 1; rw [← map_pow]; exact Ψ.ker.pow_index_mem _
    let S_roots : Set ℂˣ := {z : ℂˣ | z ^ M = 1 ∧ z ≠ 1}
    have hfin : S_roots.Finite := by
      have hne0 : (X ^ M - 1 : ℂ[X]) ≠ 0 := by simpa using Polynomial.X_pow_sub_C_ne_zero hM_pos (1 : ℂ)
      refine Set.Finite.of_finite_image (f := fun z : ℂˣ ↦ z.1) (((Polynomial.roots (X ^ M - 1 : ℂ[X])).toFinset.finite_toSet).subset ?_) (fun _ _ _ _ h ↦ Units.ext h)
      rintro _ ⟨z, ⟨hzM, -⟩, rfl⟩; rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne0]; simp [← Units.val_pow_eq_pow_val, hzM]
    have hpre : (ψ_E.ker : Set Gal(New.Ω/E)) = ψ_E ⁻¹' S_rootsᶜ := by
      ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_compl_iff, S_roots]
      exact ⟨fun h hm ↦ hm.2 h, fun h ↦ by_contra fun hne ↦ h ⟨hψ_E_pow g, hne⟩⟩
    change IsOpen (ψ_E.ker : Set Gal(New.Ω/E)); rw [hpre]; exact hfin.isClosed.isOpen_compl.preimage hψ_E_cont
  let incl : Gal(New.Ω/E) →* Gal(New.Ω/F) := E.fixingSubgroup.subtype.comp E.fixingSubgroupEquiv.symm.toMonoidHom
  have incl_smul : ∀ (g : Gal(New.Ω/E)) (x : New.Ω), incl g • x = g • x := fun _ _ ↦ rfl
  have hχ_E_cont : IsAdicContinuousChar (χ.comp incl) := fun n ↦ (hχ_cont n).preimage (New.isOpenEmbedding_galois_restrict incl fun _ _ ↦ rfl).continuous
  have habs_unif (u : New.FinPlace F) : (absUnit (New.locIdele u (New.uniformizer u)) : ℂ) = (u.q : ℂ)⁻¹ := by
    change (New.finIdeleAbs (New.locIdele u (New.uniformizer u)) : ℂ) = _; rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (Units.ne_zero _)]; simp [New.v_uniformizer]
  have hPsi_unit_eq : ∀ (u : New.FinPlace F) (x : (New.LocField u)ˣ), Valued.v x.val = 1 → Q.ω (New.locIdele u x) = 1 → Ψ (New.locIdele u x) = 1 := fun u x hx hω1 ↦ by
    have habs1 : absUnit (New.locIdele u x) = 1 := Units.ext <| by
      change (New.finIdeleAbs (New.locIdele u x) : ℂ) = 1; rw [New.finIdeleAbs_locIdele, New.norm_locField_eq_q_zpow (Units.ne_zero _), hx]; simp
    change Q.ω (New.locIdele u x) * absUnit (New.locIdele u x) ^ (k - 2) = 1; rw [hω1, habs1, one_pow, mul_one]
  have hagree : ∀ g : Gal(New.Ω/E), ι (χ (incl g) : O') = (ψ_E g : ℂ) := fun g ↦ by
    have hstep : ∀ n : ℕ, ∃ τ : Gal(New.Ω/E), (χ (incl (g⁻¹ * τ)) : O') - 1 ∈ IsLocalRing.maximalIdeal O' ^ n ∧
        ψ_E τ = ψ_E g ∧ ι (χ (incl τ) : O') = (ψ_E τ : ℂ) := by
      intro n; let U_n : Set Gal(New.Ω/E) := {h | (χ (incl h) : O') - 1 ∈ IsLocalRing.maximalIdeal O' ^ n} ∩ (ψ_E.ker : Set Gal(New.Ω/E))
      have hS_F_fin : ((S_bad : Set (New.FinPlace F)) ∪ {u | (ℓ : 𝓞 F) ∈ u.asIdeal}).Finite := S_bad.finite_toSet.union (New.finite_natCast_mem ℓ)
      have hS_E_fin : (New.FinPlace.below F ⁻¹' ((S_bad : Set (New.FinPlace F)) ∪ {u | (ℓ : 𝓞 F) ∈ u.asIdeal}) : Set (New.FinPlace E)).Finite := by
        simpa [Set.preimage_compl] using New.tendsto_place_comap_cofinite (algebraMap F E) hS_F_fin.compl_mem_cofinite
      obtain ⟨w, hwS, hw_pr, B, hB, σ, hσW, hσ_frob, -⟩ := New.chebotarev
        ((Homeomorph.mulLeft g).isOpenMap U_n ((hχ_E_cont n).inter hψ_E_open)) ⟨g, 1, ⟨by simp, one_mem _⟩, mul_one g⟩ hS_E_fin
      obtain ⟨h, ⟨hh_mod, hh_ker⟩, rfl⟩ := hσW
      have hu_not : w.below F ∉ S_bad := fun hm ↦ hwS (Or.inl hm); have hu_ell : (ℓ : 𝓞 F) ∉ (w.below F).asIdeal := fun hm ↦ hwS (Or.inr hm)
      have hq_eq : w.q = (w.below F).q := (hw_pr.pow_eq_iff.mp ((w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal)).1.symm; have hB_below : New.IsPlaceOver B (w.below F) := hB.isPlaceOver_below
      have hσ_frob_F : New.IsFrob B (w.below F).q (incl (g * h)) := ⟨hσ_frob.1, fun x hx ↦ hq_eq ▸ hσ_frob.2 x hx⟩
      obtain ⟨π_w, hπ_w_val, hπ_w_art⟩ := hB.exists_localArtin_eq_of_isFrob (g := (g * h)⁻¹) (by simpa using hσ_frob)
      have hψ_σinv : ψ_E (g * h)⁻¹ = Ψ_E (New.locIdele w π_w) := hψ_E_art _ _ (by simp [hB.artinAt_eq_of_localArtin_eq hπ_w_art])
      have hnorm_val : Valued.v (New.localNorm F w π_w).val = WithZero.exp (-1) := by rw [New.v_localNorm (f := 1) (by simp [hq_eq]), pow_one, hπ_w_val]
      let unit_u := New.localNorm F w π_w * (New.uniformizer (w.below F))⁻¹
      have hunit_val : Valued.v unit_u.val = 1 := by simp [unit_u, hnorm_val, New.v_uniformizer, ← WithZero.exp_add]
      have hΨ_val : (Ψ_E (New.locIdele w π_w) : ℂ) = Q.a_S (w.below F) * ((w.below F).q : ℂ)⁻¹ ^ (k - 2) := by
        change (Ψ ((New.locIdele w π_w).map (New.adeleNorm F E)) : ℂ) = _
        rw [New.adeleNorm_locIdele, show New.localNorm F w π_w = unit_u * New.uniformizer (w.below F) by simp [unit_u], map_mul, map_mul,
          hPsi_unit_eq (w.below F) unit_u hunit_val (omega_locIdele_unit_eq_one_off_S Q (fun hm ↦ hu_not (hS_le hm)) hunit_val), one_mul]
        change (Q.ω (New.locIdele (w.below F) (New.uniformizer (w.below F))) : ℂ) * ((absUnit (New.locIdele (w.below F) (New.uniformizer (w.below F))) : ℂ) ^ (k - 2)) = _
        rw [Q.a_S_eq_ω (w.below F) (fun hm ↦ hu_not (hS_le hm)), habs_unif]
      have hdet_σ := hdet (w.below F) hu_not (hq_eq ▸ hw_pr) hu_ell B hB_below (incl (g * h)) hσ_frob_F
      have hcyc_σ : (New.cyclotomicChar New.Ω ℓ (incl (g * h)) : ℤ_[ℓ]) = (w.below F).q := hσ_frob_F.cyclotomicChar_eq ℓ (hB_below.valuation_natCast_eq_one_iff.mpr hu_ell)
      have hdet_inv : ι (((Matrix.GeneralLinearGroup.det (ρ (incl (g * h))))⁻¹ : O'ˣ) : O') = (((w.below F).q : ℂ) * Q.a_S (w.below F))⁻¹ :=
        (inv_eq_of_mul_eq_one_left (by
          rw [← hdet_σ, ← map_mul]
          change ι (((Matrix.GeneralLinearGroup.det (ρ (incl (g * h))))⁻¹ * Matrix.GeneralLinearGroup.det (ρ (incl (g * h))) : O'ˣ) : O') = 1
          rw [inv_mul_cancel, Units.val_one, map_one])).symm
      have hχ_σ : ι (χ (incl (g * h)) : O') = (Q.a_S (w.below F))⁻¹ * ((w.below F).q : ℂ) ^ (k - 2) := by
        change ι ((((Matrix.GeneralLinearGroup.det (ρ (incl (g * h))))⁻¹ : O'ˣ) : O') * (algebraMap ℤ_[ℓ] O' (New.cyclotomicChar New.Ω ℓ (incl (g * h)) : ℤ_[ℓ])) ^ (k - 1)) = _
        rw [map_mul, map_pow, hdet_inv, hcyc_σ, map_natCast, map_natCast, show k - 1 = (k - 2) + 1 by omega, pow_succ]
        field_simp [Nat.cast_ne_zero.mpr (New.FinPlace.q_pos _).ne']
      have hψ_σ : (ψ_E (g * h) : ℂ) = ι (χ (incl (g * h)) : O') := inv_injective <| by
        rw [← Units.val_inv_eq_inv_val, ← map_inv, hψ_σinv, hΨ_val, hχ_σ, mul_inv, inv_inv, inv_pow, mul_comm]
      exact ⟨g * h, by simpa [mul_assoc] using hh_mod, by rw [map_mul, MonoidHom.mem_ker.mp hh_ker, mul_one], hψ_σ.symm⟩
    obtain ⟨τ₀, -, hψ_τ₀, hι_τ₀⟩ := hstep 0
    suffices h_eq : χ (incl g) = χ (incl τ₀) by rw [h_eq, hι_τ₀, hψ_τ₀]
    apply Units.ext; rw [← sub_eq_zero]; refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O') O').haus _ fun n ↦ ?_
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]; obtain ⟨τₙ, hmod, hψ_τₙ, hι_τₙ⟩ := hstep n
    have hτ_eq : χ (incl τₙ) = χ (incl τ₀) := Units.ext (hι (by rw [hι_τₙ, hι_τ₀, hψ_τₙ, hψ_τ₀]))
    have hinv : (χ (incl g) : O') - (χ (incl τₙ) : O') = -(χ (incl g) : O') * ((χ (incl (g⁻¹ * τₙ)) : O') - 1) := by
      have hm : χ (incl g)⁻¹ * χ (incl τₙ) = χ (incl (g⁻¹ * τₙ)) := by simp [map_mul, map_inv]
      have h1 : (χ (incl g) : O') * ((χ (incl g)⁻¹ : O'ˣ) : O') = 1 := by simp
      rw [← hm, Units.val_mul]; linear_combination (χ (incl τₙ) : O') * h1
    rw [← hτ_eq, hinv]; exact Ideal.mul_mem_left _ _ hmod
  obtain ⟨w, hwA, hw_below⟩ := hA.exists_above (L := E)
  have hw_q : w.q = v.q := by
    let U := E.fixingSubgroup
    have hU_open : U.IsOpen := (show incl.range = U from by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
      E.fixingSubgroupEquiv.symm.surjective, ← MonoidHom.range_eq_map, Subgroup.range_subtype]) ▸ (New.isOpenEmbedding_galois_restrict incl fun _ _ ↦ rfl).isOpen_range
    let : Fact U.IsOpen := ⟨hU_open⟩
    let : New.IsProGalois U E New.Ω := { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv E.fixingSubgroupEquiv fun _ _ ↦ rfl
                                         toCompactSpace := isCompact_iff_compactSpace.mp (U.isClosed_of_isOpen hU_open).isCompact
                                         isOpen_stabilizer := fun x ↦ (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) x).preimage continuous_subtypeVal }
    exact ((hA.ramification_in_tower U hwA).1 hdec).1
  have hlocal_v : ∀ (x : (New.LocField w)ˣ), Valued.v (localNormAt hw_below x).val = Valued.v x.val ∧
      Units.map (New.adeleNorm F E) (New.locIdele w x) = New.locIdele v (localNormAt hw_below x) := by
    have hq1 : (w.below F).q ^ 1 = w.q := by rw [hw_below, pow_one, hw_q]
    intro x; subst hw_below; exact ⟨by simpa [localNormAt] using New.v_localNorm hq1 x, New.adeleNorm_locIdele w x⟩
  have hω_unit_v (x : (New.LocField v)ˣ) (hx : Valued.v x.val = 1) : Q.ω (New.locIdele v x) = 1 := by
    simpa [localUnitChar, locIntUnitOfValOne] using congrFun (congrArg DFunLike.coe hω_unram) (locIntUnitOfValOne _ hx)
  have hχ_inert : ∀ g : New.decompGroup Gal(New.Ω/F) A, g.val ∈ New.inertiaGroup Gal(New.Ω/F) A → χ g.val = 1 := fun g hg ↦ by
    let g_E : Gal(New.Ω/E) := E.fixingSubgroupEquiv ⟨g.val, hdec g.2⟩
    have hg_incl : incl g_E = g.val := congrArg Subtype.val (E.fixingSubgroupEquiv.symm_apply_apply _)
    obtain ⟨u_E, hu_E_val, hu_E_art⟩ := hwA.exists_localArtin_eq_of_mem_inertiaGroup (Γ := Gal(New.Ω/E)) (g := g_E)
      (by rcases hg with ⟨h1, h2⟩; rw [← hg_incl] at h1 h2; exact ⟨h1, fun x hx ↦ by simpa [incl_smul] using h2 x hx⟩)
    have h_norm_val : Valued.v (localNormAt hw_below u_E).val = 1 := (hlocal_v u_E).1.trans hu_E_val
    have hΨ1 : Ψ_E (New.locIdele w u_E) = 1 := by
      change Ψ ((New.locIdele w u_E).map (New.adeleNorm F E)) = 1; rw [(hlocal_v u_E).2]; exact hPsi_unit_eq v _ h_norm_val (hω_unit_v _ h_norm_val)
    have h_art : New.artinMap Gal(New.Ω/E) (New.locIdele w u_E) = g_E := by simpa using hwA.artinAt_eq_of_localArtin_eq (Γ := Gal(New.Ω/E)) hu_E_art
    apply Units.ext; apply hι; rw [← hg_incl, hagree g_E, hψ_E_art _ _ h_art, hΨ1]; simp
  have hχ_s₀ : χ s₀.val = c_v := by
    let s₀_E : Gal(New.Ω/E) := E.fixingSubgroupEquiv ⟨s₀.val, hdec s₀.2⟩
    have hs₀_incl : incl s₀_E = s₀.val := congrArg Subtype.val (E.fixingSubgroupEquiv.symm_apply_apply _)
    obtain ⟨π_E, hπ_E_val, hπ_E_art⟩ := hwA.exists_localArtin_eq_of_isFrob (Γ := Gal(New.Ω/E)) (g := s₀_E)
      (by rcases hs₀ with ⟨h1, h2⟩; rw [← hs₀_incl] at h1 h2; refine ⟨h1, fun x hx ↦ ?_⟩; rw [hw_q]; exact h2 x hx)
    have h_norm_val : Valued.v (localNormAt hw_below π_E).val = WithZero.exp (-1) := (hlocal_v π_E).1.trans hπ_E_val
    let u_v := localNormAt hw_below π_E * (New.uniformizer v)⁻¹
    have hu_v_val : Valued.v u_v.val = 1 := by simp [u_v, h_norm_val, New.v_uniformizer, ← WithZero.exp_add]
    have hΨ_π : (Ψ_E (New.locIdele w π_E) : ℂ) = ι (c_v : O') := by
      change (Ψ ((New.locIdele w π_E).map (New.adeleNorm F E)) : ℂ) = _
      rw [(hlocal_v π_E).2, show localNormAt hw_below π_E = u_v * New.uniformizer v by simp [u_v], map_mul, map_mul,
        hPsi_unit_eq v u_v hu_v_val (hω_unit_v u_v hu_v_val), one_mul]
      change (Q.ω (New.locIdele v (New.uniformizer v)) : ℂ) * ((absUnit (New.locIdele v (New.uniformizer v)) : ℂ) ^ (k - 2)) = _
      rw [hc_v, habs_unif, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (New.FinPlace.q_pos v).ne')), mul_one]
    have h_art : New.artinMap Gal(New.Ω/E) (New.locIdele w π_E) = s₀_E := by simpa using hwA.artinAt_eq_of_localArtin_eq (Γ := Gal(New.Ω/E)) hπ_E_art
    apply Units.ext; apply hι; rw [← hs₀_incl, hagree s₀_E, hψ_E_art _ _ h_art, hΨ_π]
  let K' := FractionRing O'; have : Algebra.IsAlgebraic ℚ_[ℓ] K' := Algebra.IsAlgebraic.of_finite ℚ_[ℓ] K'
  let ιK : K' →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := IsAlgClosed.lift
  let η : New.decompGroup Gal(New.Ω/F) A →* K'ˣ := (Units.map (algebraMap O' K').toMonoidHom).comp (χ.comp (New.decompGroup Gal(New.Ω/F) A).subtype)
  let jO' : O' →ₐ[ℤ_[ℓ]] PadicAlgCl ℓ := (ιK.restrictScalars ℤ_[ℓ]).comp (IsScalarTower.toAlgHom ℤ_[ℓ] O' K')
  have hη_cont : Continuous ((Units.map ιK.toMonoidHom).comp η) := by
    let ρχ : Gal(New.Ω/F) →* GL (Fin 2) O' := (Matrix.GeneralLinearGroup.scalar (Fin 2)).comp χ
    have hρχ_adic : IsAdicContinuousRep ρχ := fun n ↦ by
      convert hχ_cont n using 1; ext g
      exact ⟨fun hg ↦ by simpa [ρχ] using hg 0 0, fun hg i j ↦ by fin_cases i <;> fin_cases j <;> simp [ρχ] <;> exact hg⟩
    have hmat : Continuous fun g : Gal(New.Ω/F) ↦ ((Matrix.GeneralLinearGroup.map jO'.toRingHom (ρχ g) : GL (Fin 2) (PadicAlgCl ℓ)) :
        Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)) := Units.continuous_val.comp (continuous_of_isAdicContinuousRep jO' hρχ_adic)
    have hval_cont : Continuous fun g : New.decompGroup Gal(New.Ω/F) A ↦ (ιK (η g : K') : PadicAlgCl ℓ) :=
      ((hmat.matrix_elem 0 0).comp continuous_subtypeVal).congr fun g ↦ by simp [η, ρχ, jO']
    exact Units.continuous_iff.mpr ⟨hval_cont, hval_cont.comp continuous_inv |>.congr fun g ↦ by simp [← map_inv]⟩
  have hs₀_weil : New.Period.IsWeilPair (L.toGp s₀) fL := by rw [New.Period.IsWeilPair, ← map_inv, L.isFrob_iff, ← hfL]; exact hs₀
  have h_kill_η := Lib.HilbertGalois.Local.isKilledBy_of_unramifiedChar (F := F) (A := A) (K' := K') ιK hη_cont (fun g hg ↦ by simp [η, hχ_inert g hg]) hs₀_weil
  have h_twist : ∀ (g : New.decompGroup Gal(New.Ω/F) A) (x : Fin 1 → K'),
      detMatrixRep (dualDecompRepK ρ A) g x = ((New.Period.χ g ^ (-(k - 1 : ℕ) : ℤ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
        New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η) g x := fun g x ↦ by
    ext i; have hcyc_eq := New.GaloisRep.PadicPlaceEmbedding.cyclotomicGp_eq_cyclotomicChar g
    simp [detMatrixRep, dualDecompRepK, dualGL2, η, χ, zpow_neg, zpow_natCast, hcyc_eq,
      IsScalarTower.algebraMap_apply ℤ_[ℓ] O' K', Algebra.smul_def, Matrix.diagonal_pow, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    have hcyc1 : (algebraMap O' K' (algebraMap ℤ_[ℓ] O' ((New.cyclotomicChar New.Ω ℓ g.val)⁻¹ : ℤ_[ℓ]ˣ)) : K') ^ (k - 1) *
        (algebraMap O' K' (algebraMap ℤ_[ℓ] O' (New.cyclotomicChar New.Ω ℓ g.val : ℤ_[ℓ])) : K') ^ (k - 1) = 1 := by
      rw [← mul_pow, ← map_mul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, map_one, one_pow]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    linear_combination (((algebraMap O' K') (ρ g.val : Matrix (Fin 2) (Fin 2) O').det)⁻¹ * x i) * hcyc1.symm
  refine ⟨h_kill_η.1.tate_twist (-(k - 1 : ℕ) : ℤ) h_twist, ?_⟩
  have h_frob_eq := New.Period.linearFrob_twist_cyclotomicGp h_kill_η.1 hs₀_weil (k - 1) h_twist
  have h_frob_η : New.Period.linearFrob (New.Period.matrixRep ((Matrix.GeneralLinearGroup.scalar (Fin 1)).comp η)) s₀ fL =
      New.Period.coeffEnd K' (Fin 1 → K') (η s₀ : K') := by simpa [sub_eq_zero] using h_kill_η.2
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, h_frob_eq, h_frob_η, sub_eq_zero]
  refine LinearMap.ext fun z ↦ ?_; rw [show (η s₀ : K') = algebraMap O' K' (c_v : O') from by simp [η, hχ_s₀]]
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    have hl : ((ℓ : ℕ) : New.Period.Bmax) ^ (fL * (k - 1)) = algebraMap ℤ_[ℓ] New.Period.Bmax (((ℓ : ℕ) : ℤ_[ℓ]) ^ (fL * (k - 1))) := by simp
    simp only [LinearMap.smul_apply, New.Period.coeffEnd_tmul, hfL]
    rw [hl, algebraMap_smul, ← TensorProduct.tmul_smul, ← algebraMap_smul K', smul_smul]; congr 2; push_cast; rw [pow_mul]; ring
  | add x y hx hy => simp only [map_add, hx, hy]
end UnramifiedDetKill
end Lib.HilbertGalois.BaseChange
