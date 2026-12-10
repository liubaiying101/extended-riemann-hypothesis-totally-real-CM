module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.Basic
public import TauCeti.RingTheory.IsHenselization
public import TauCeti.RingTheory.StrictHenselization.Algebra
public import TauCeti.RingTheory.StrictHenselization.Etale
public import TauCeti.RingTheory.StrictHenselization.IsHenselization
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateCover
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.AdjoinRoot.StandardTameCover.KummerSplit
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.RegularLocalRing.Normal
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Strict-Henselian Kummer Descent

Assembles `component_etale_of_moduli` across generic fiber factors to show that the integral
closure over a strictly henselian local base is a finite product of standard tame covers,
and identifies `StrictHenselization.algebra R Ω` with `StrictHenselization.algebra R_𝔭 Ω`.
-/

@[expose] public section

noncomputable section

open IsLocalRing Polynomial TauCeti
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma isFractionRing_of_domain_away {A' A'f : Type} [CommRing A'] [IsDomain A']
    [CommRing A'f] [Algebra A' A'f] {g : A'} (hg : g ≠ 0) [IsLocalization.Away g A'f] :
    IsFractionRing A' (FractionRing A'f) := by
  have hsub : Submonoid.powers g ≤ nonZeroDivisors A' :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg)
  have _ : IsDomain A'f := IsLocalization.isDomain_of_le_nonZeroDivisors A'f hsub
  have hinj : Function.Injective (algebraMap A' (FractionRing A'f)) :=
    (IsFractionRing.injective A'f (FractionRing A'f)).comp (IsLocalization.injective A'f hsub)
  have _ : FaithfulSMul A' (FractionRing A'f) := (faithfulSMul_iff_algebraMap_injective A' _).mpr hinj
  refine IsFractionRing.of_field A' (FractionRing A'f) fun z ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A'f) z
  obtain ⟨r, ⟨_, m, rfl⟩, ha⟩ := IsLocalization.exists_mk'_eq (.powers g) a
  obtain ⟨s, ⟨_, n, rfl⟩, hb⟩ := IsLocalization.exists_mk'_eq (.powers g) (b : A'f)
  refine ⟨r * g ^ n, s * g ^ m, ?_⟩
  change IsLocalization.mk' (FractionRing A'f) a b = _
  rw [IsFractionRing.mk'_eq_div, map_mul, map_mul, map_pow, map_pow,
    IsScalarTower.algebraMap_apply A' A'f (FractionRing A'f) r,
    IsScalarTower.algebraMap_apply A' A'f (FractionRing A'f) s,
    IsScalarTower.algebraMap_apply A' A'f (FractionRing A'f) g]
  have hga : algebraMap A'f (FractionRing A'f) a *
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f g) ^ m =
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f r) := by
    rw [← map_pow, ← map_pow (algebraMap A' A'f) g m, ← map_mul]
    exact congrArg (algebraMap A'f _) ((IsLocalization.mk'_eq_iff_eq_mul).mp ha).symm
  have hgb : algebraMap A'f (FractionRing A'f) b *
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f g) ^ n =
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f s) := by
    rw [← map_pow, ← map_pow (algebraMap A' A'f) g n, ← map_mul]
    exact congrArg (algebraMap A'f _) ((IsLocalization.mk'_eq_iff_eq_mul).mp hb).symm
  have hg0 : algebraMap A'f (FractionRing A'f) (algebraMap A' A'f g) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply A' A'f]; exact (map_ne_zero_iff _ hinj).mpr hg
  have hb0 : algebraMap A'f (FractionRing A'f) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective A'f _)).mpr (nonZeroDivisors.ne_zero b.2)
  have hs0 : algebraMap A'f (FractionRing A'f) (algebraMap A' A'f s) *
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f g) ^ m ≠ 0 := by
    apply mul_ne_zero _ (pow_ne_zero _ hg0)
    rw [← hgb]; exact mul_ne_zero hb0 (pow_ne_zero n hg0)
  rw [div_eq_div_iff hb0 hs0]
  linear_combination (norm := ring)
    algebraMap A'f (FractionRing A'f) (algebraMap A' A'f s) * hga -
      algebraMap A'f (FractionRing A'f) (algebraMap A' A'f r) * hgb

/-- Full strictly henselian Kummer descent: if `Sf` over `A_f` satisfies the moduli-rationality
criterion for a Tate-form elliptic curve `E`, then the integral closure `C` of `A` in `Sf` is a
finite product of standard tame covers along `f`. -/
theorem isFiniteProductOfStandardTameCovers_of_cusp_tate (A : Type) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (ResidueField A)] [IsRegularLocalRing A]
    (hdim1 : 1 ≤ ringKrullDim A) (hdim2 : ringKrullDim A ≤ 2)
    {f : A} (hf_mem : f ∈ maximalIdeal A) (hf₀ : f ∈ nonZeroDivisors A)
    [IsRegularRing (A ⧸ Ideal.span {f})] (hchar_quot : CharZero (A ⧸ Ideal.span {f}))
    (M' : ℕ) (hM' : 5 ≤ M') (hM'_unit : IsUnit (M' : A))
    (E : WeierstrassCurve A) (hc4 : IsUnit E.c₄) (hc6 : IsUnit E.c₆)
    (u_Δ : Aˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : A) * f ^ w)
    (Af Sf : Type) [CommRing Af] [Algebra A Af] [IsLocalization.Away f Af]
    [CommRing Sf] [Algebra Af Sf] [Algebra A Sf] [IsScalarTower A Af Sf]
    [Algebra.Etale Af Sf] [Module.Finite Af Sf]
    {C : Type} [CommRing C] [Algebra A C] [Algebra C Sf] [IsScalarTower A C Sf]
    [IsIntegralClosure C A Sf]
    (hmod : ∀ (K : Type) [Field K] [Algebra A K] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] (g : Sf →ₐ[A] Ω),
      (letI := Classical.decEq K; letI := Classical.decEq Ω;
        ∀ P : Submodule.torsionBy ℤ ((E.baseChange Ω).toAffine.Point) (M' : ℤ),
          ∃ Q : Submodule.torsionBy ℤ ((E.baseChange K).toAffine.Point) (M' : ℤ),
            WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q.1 = P.1) →
      ∀ s : Sf, g s ∈ Set.range (algebraMap K Ω)) :
    IsFiniteProductOfStandardTameCovers A C f := by
  have hfe : ¬ f ∣ (M' : A) := fun hd ↦ notMem_maximalIdeal.mpr (isUnit_of_dvd_unit hd hM'_unit) hf_mem
  let A' : Type := standardTameCover A f M'
  have hM'0 : M' ≠ 0 := by omega
  have _ : IsRegularLocalRing A' := standardTameCover_isRegularLocalRing hf_mem hf₀ hM'0
  have _ : IsDomain A' := inferInstance
  have hA_inj : Function.Injective (algebraMap A A') :=
    let _ : Module.Free A A' := (monic_X_pow_sub_C f hM'0).free_adjoinRoot
    FaithfulSMul.algebraMap_injective A A'
  let f_root : A' := AdjoinRoot.root (X ^ M' - Polynomial.C f)
  have hf_pow : f_root ^ M' = algebraMap A A' f := by
    have h := AdjoinRoot.eval₂_root (X ^ M' - Polynomial.C f)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at h
    rw [AdjoinRoot.algebraMap_eq]
    exact h
  have hfA' : algebraMap A A' f ∈ nonZeroDivisors A' :=
    mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hA_inj).mpr (nonZeroDivisors.ne_zero hf₀))
  have hf_root0 : f_root ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hfA' <| by
    rw [← hf_pow, h0, zero_pow hM'0]
  let A'f : Type := Localization.Away (algebraMap A A' f)
  have _ : IsLocalization.Away ((Algebra.ofId A A') f) A'f :=
    inferInstanceAs (IsLocalization.Away (algebraMap A A' f) A'f)
  have _ : IsLocalization.Away (f_root ^ M') A'f := by rw [hf_pow]; infer_instance
  let fₐ : Af →ₐ[A] A'f := IsLocalization.Away.mapₐ Af A'f (Algebra.ofId A A') f
  let _ : Algebra Af A'f := fₐ.toRingHom.toAlgebra
  have _ : IsScalarTower A Af A'f := .of_algHom fₐ
  have _ : IsDomain A'f := IsLocalization.isDomain_of_le_nonZeroDivisors A'f
    (Submonoid.powers_le.mpr hfA')
  have _ : IsFractionRing A' (FractionRing A'f) :=
    isFractionRing_of_domain_away (g := algebraMap A A' f) (nonZeroDivisors.ne_zero hfA')
  let Sf' : Type := A'f ⊗[Af] Sf
  let T : Type := ↥(integralClosure A' Sf')
  have _ : IsIntegrallyClosed A'f := isIntegrallyClosed_of_isLocalization A'f (.powers (algebraMap A A' f))
    (Submonoid.powers_le.mpr hfA')
  let K' : Type := FractionRing A'f
  have _ : IsArtinian K' (K' ⊗[A'f] Sf') := inferInstance
  have _ : IsArtinianRing (K' ⊗[A'f] Sf') := isArtinian_of_tower K' inferInstance
  let e_pi : T ≃ₐ[A'] (m : MaximalSpectrum (K' ⊗[A'f] Sf')) →
      ↥(integralClosure A' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)) :=
    TauCeti.IsIntegralClosure.equivPiIntegralClosureQuotient A' A'f K' Sf' T
  let _ (m : MaximalSpectrum (K' ⊗[A'f] Sf')) : Field ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) :=
    Ideal.Quotient.field m.asIdeal
  have het_m (m : MaximalSpectrum (K' ⊗[A'f] Sf')) :
      Algebra.Etale A' ↥(integralClosure A' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)) := by
    exact component_etale_of_moduli A hdim1 hdim2 hf_mem hf₀ hchar_quot M' hM' hM'_unit
      E hc4 hc6 u_Δ hw hΔ Af Sf hmod A'f ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)
      (Ideal.Quotient.mkₐ K' m.asIdeal) Ideal.Quotient.mk_surjective
  have _ : Algebra.Etale A' T := Algebra.Etale.of_equiv e_pi.symm
  have hfin_m (m : MaximalSpectrum (K' ⊗[A'f] Sf')) :
      Module.Finite A' ↥(integralClosure A' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)) := by
    have _ : Nontrivial ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr m.isMaximal.ne_top
    have _ : Module.Finite K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) := Module.Finite.of_surjective
      (Ideal.Quotient.mkₐ K' m.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
    have _ : Algebra.FormallyUnramified K' (K' ⊗[A'f] Sf') := inferInstance
    have _ : Algebra.FormallyUnramified K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) :=
      Algebra.FormallyUnramified.comp K' (K' ⊗[A'f] Sf') ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)
    have _ : Algebra.IsSeparable K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) := inferInstance
    have _ : FaithfulSMul K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) :=
      (faithfulSMul_iff_algebraMap_injective K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)).mpr
        (RingHom.injective (algebraMap K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)))
    have _ : FaithfulSMul A' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal) :=
      FaithfulSMul.trans A' K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)
    exact IsIntegralClosure.finite A' K' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal)
      ↥(integralClosure A' ((K' ⊗[A'f] Sf') ⧸ m.asIdeal))
  have _ : Finite (MaximalSpectrum (K' ⊗[A'f] Sf')) := inferInstance
  have _ : Module.Finite A' T := Module.Finite.equiv e_pi.symm.toLinearEquiv
  have _ : IsIntegralClosure Sf' A'f Sf' :=
    ⟨Function.injective_id, fun {x} ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ Algebra.IsIntegral.isIntegral x⟩⟩
  have _ : IsLocalization (Algebra.algebraMapSubmonoid T (.powers (algebraMap A A' f))) Sf' :=
    @TauCeti.isLocalization_algebraMapSubmonoid_of_isIntegralClosure A' A'f T Sf' Sf'
      _ _ _ _ _ (.powers (algebraMap A A' f)) _ _ _ _ _ _ _ _ _ _ _ _
      (inferInstanceAs (IsLocalization.Away ((algebraMap A A') f) A'f))
  let _ : Algebra.IsPushout A' A'f T Sf' :=
    (Algebra.isPushout_of_isLocalization (.powers (algebraMap A A' f)) A'f T Sf').symm
  have φ : A'f ⊗[A'] T ≃ₐ[A'f] Sf' := Algebra.IsPushout.equiv A' A'f T Sf'
  exact isFiniteProductOfStandardTameCovers_of_etale_standardTameCover hf₀ Af Sf hfe A'f φ

lemma toTarget_surjective_of_maximal {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
    (𝔭 : Ideal R) [𝔭.IsMaximal] [Algebra (R ⧸ 𝔭) Ω] [IsScalarTower R (R ⧸ 𝔭) Ω]
    [Algebra.IsSeparable (R ⧸ 𝔭) Ω] :
    Function.Surjective (StrictHenselization.toTarget R Ω) := by
  intro ω
  let k := R ⧸ 𝔭
  have hω_int : IsIntegral k ω := Algebra.IsSeparable.isIntegral k ω
  let p : k[X] := minpoly k ω
  have hp_monic : p.Monic := minpoly.monic hω_int
  have hp_sep : p.Separable := Algebra.IsSeparable.isSeparable k ω
  let d := p.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos hω_int
  let liftC (i : ℕ) : R := Classical.choose (Ideal.Quotient.mk_surjective (p.coeff i))
  have hliftC (i : ℕ) : Ideal.Quotient.mk 𝔭 (liftC i) = p.coeff i :=
    Classical.choose_spec (Ideal.Quotient.mk_surjective (p.coeff i))
  let Q : R[X] := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (liftC i) * Polynomial.X ^ (i : ℕ)
  have hQ_deg : (∑ i : Fin d, Polynomial.C (liftC i) * Polynomial.X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine Finset.sup_lt_iff (WithBot.bot_lt_coe d) |>.mpr fun i _ ↦ ?_
    exact (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (liftC i)).trans_lt (WithBot.coe_lt_coe.mpr i.isLt)
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add hQ_deg
  have hQ_map : Q.map (Ideal.Quotient.mk 𝔭) = p := by
    ext n
    simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < d
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn.ne h)), zero_add, Finset.sum_eq_single ⟨n, hn⟩]
      · simp [hliftC]
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hj (Fin.ext h.symm))
      · intro h; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin d)) h
    · have hge : d ≤ n := le_of_not_gt hn
      have hsum0 : (∑ x : Fin d, if n = (x : ℕ) then Ideal.Quotient.mk 𝔭 (liftC x) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
          False.elim ((Nat.ne_of_gt (lt_of_lt_of_le j.isLt hge)) h)
      rw [hsum0, add_zero]
      by_cases hnd : n = d
      · subst hnd; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; exact hp_monic.coeff_natDegree.symm
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnd h)),
          (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hge (Ne.symm hnd))).symm]
  let pair : StandardEtalePair R := ⟨Q, hQ_monic, Q.derivative, 1, 0, 1, by simp⟩
  have hmap_k : Q.map (algebraMap R k) = p := by
    convert hQ_map using 2
  have haeval_Q : Polynomial.aeval ω Q = 0 := by
    rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq R k Ω, ← Polynomial.eval₂_map,
      hmap_k, ← Polynomial.aeval_def]
    exact minpoly.aeval k ω
  have hderiv_ne : Polynomial.aeval ω Q.derivative ≠ 0 := by
    have hmap : Q.derivative.map (algebraMap R k) = p.derivative := by
      rw [← Polynomial.derivative_map, hmap_k]
    rw [Polynomial.aeval_def, IsScalarTower.algebraMap_eq R k Ω, ← Polynomial.eval₂_map,
      hmap, ← Polynomial.aeval_def]
    exact hp_sep.aeval_derivative_ne_zero (minpoly.aeval k ω)
  have haeval_Q' : Polynomial.eval₂ (Algebra.ofId R Ω) ω Q = 0 := by
    simpa [Polynomial.aeval_def] using haeval_Q
  let adj : AdjoinRoot Q →ₐ[R] Ω := AdjoinRoot.liftAlgHom Q (Algebra.ofId R Ω) ω haeval_Q'
  have hunit : IsUnit (adj (AdjoinRoot.mk pair.f pair.g)) := by
    refine IsUnit.mk0 _ ?_
    change AdjoinRoot.liftAlgHom Q (Algebra.ofId R Ω) ω haeval_Q' (AdjoinRoot.mk Q Q.derivative) ≠ 0
    rw [AdjoinRoot.liftAlgHom_mk]
    simpa [Polynomial.aeval_def] using hderiv_ne
  let loc : Localization.Away (AdjoinRoot.mk pair.f pair.g) →ₐ[R] Ω :=
    { toRingHom := IsLocalization.Away.lift (AdjoinRoot.mk pair.f pair.g) hunit
      commutes' := fun r ↦ by
        change IsLocalization.Away.lift _ hunit (algebraMap (AdjoinRoot Q) _ (algebraMap R _ r)) = _
        rw [IsLocalization.Away.lift_eq]; exact adj.commutes r }
  let pt : pair.Ring →ₐ[R] Ω := loc.comp pair.equivAwayAdjoinRoot.toAlgHom
  let B₀ := StrictHenselization.Neighbourhood.mk' pair.Ring pt
  let x₀ : B₀.obj.left := pair.equivAwayAdjoinRoot.symm
    (algebraMap (AdjoinRoot Q) _ (AdjoinRoot.root Q))
  refine ⟨StrictHenselization.stage R Ω B₀ x₀, ?_⟩
  rw [StrictHenselization.toTarget_stage_apply R Ω B₀ x₀]
  dsimp only [B₀, x₀]; rw [StrictHenselization.Neighbourhood.point_mk']
  change pt (pair.equivAwayAdjoinRoot.symm (algebraMap (AdjoinRoot Q) _ (AdjoinRoot.root Q))) = ω
  dsimp only [pt, AlgHom.comp_apply]
  rw [AlgEquiv.coe_toAlgHom, pair.equivAwayAdjoinRoot.apply_symm_apply]
  change IsLocalization.Away.lift (AdjoinRoot.mk pair.f pair.g) hunit (algebraMap _ _ (AdjoinRoot.root Q)) = ω
  rw [IsLocalization.Away.lift_eq]
  exact AdjoinRoot.liftAlgHom_root Q (Algebra.ofId R Ω) ω haeval_Q'

/-- Over a maximal ideal `𝔭` with separable algebraic residue extension `Ω`, the strict
henselization `StrictHenselization.algebra R Ω` is canonically `R`-isomorphic to
`StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω`. -/
def strictHenselization_equiv_atPrime {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]
    (𝔭 : Ideal R) [𝔭.IsMaximal] [Algebra (R ⧸ 𝔭) Ω] [IsScalarTower R (R ⧸ 𝔭) Ω]
    [Algebra.IsSeparable (R ⧸ 𝔭) Ω]
    [Algebra (Localization.AtPrime 𝔭) Ω] [IsScalarTower R (Localization.AtPrime 𝔭) Ω]
    [Algebra (ResidueField (Localization.AtPrime 𝔭)) Ω]
    [IsScalarTower (Localization.AtPrime 𝔭) (ResidueField (Localization.AtPrime 𝔭)) Ω]
    [Algebra.IsSeparable (ResidueField (Localization.AtPrime 𝔭)) Ω]
    [Algebra R (StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)]
    [IsScalarTower R (Localization.AtPrime 𝔭)
      (StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)] :
    StrictHenselization.algebra R Ω ≃ₐ[R] StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω :=
  let _ : IsHenselization (StrictHenselization.toTarget R Ω) :=
    StrictHenselization.isHenselization_of_surjective (toTarget_surjective_of_maximal 𝔭)
  have _ : TauCeti.Algebra.IndEtale R (Localization.AtPrime 𝔭) :=
    TauCeti.Algebra.IndEtale.of_isLocalization 𝔭.primeCompl
  have _ : TauCeti.Algebra.IndEtale R (StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω) :=
    TauCeti.Algebra.IndEtale.comp (R := R) (S := Localization.AtPrime 𝔭)
      (StrictHenselization.algebra (Localization.AtPrime 𝔭) Ω)
  have _ : IsHenselization ((StrictHenselization.toTarget (Localization.AtPrime 𝔭) Ω).restrictScalars R) :=
    ⟨inferInstance, inferInstance, StrictHenselization.toTarget_surjective _ _⟩
  TauCeti.IsHenselization.algEquiv (StrictHenselization.toTarget R Ω)
    ((StrictHenselization.toTarget (Localization.AtPrime 𝔭) Ω).restrictScalars R)

end Lib.HilbertModularForms.Geometry.Classical.X1
