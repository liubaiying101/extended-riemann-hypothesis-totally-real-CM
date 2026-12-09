module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.BaseChangeProperties
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Model
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Normality of `FormalRingQ0` over Dedekind Domains & Extended Cusp Lattice

1. Proves `isIntegrallyClosed_formalQSeries_of_dedekind` and
   `isIntegrallyClosed_formalRingQ0_of_dedekind` for any `[IsDedekindDomain O]`.
2. Defines `rmEvenQLattice ep`, `rmExtQLattice ep` (containing `rmAugQLattice`, `rmEvenQLattice ep`,
   and `P.t cl`), and `rmExtCuspUnitSubgroup ep`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DedekindNormality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma isIntegrallyClosed_formalQSeries_of_field (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (K : Type) [Field K] : IsIntegrallyClosed (FormalQSeries F M K) := by
  let S := FormalRingQ0 M (⊥ : Subgroup (𝓞 F)ˣ) bot_le K
  have : IsDomain S := isDomain_formalRingQ0
  have : IsIntegrallyClosed S := isIntegrallyClosed_formalRingQ0_of_field M ⊥ bot_le K
  let f : FormalQSeries F M K →+* S :=
    { toFun := fun g ↦ ⟨g, fun ⟨u, hu⟩ ↦ by
        rw [Subgroup.mem_bot] at hu; subst hu; ext ν
        change g.coeff ⟨((1⁻¹ : (𝓞 F)ˣ) : F) * ν.1, _⟩ = g.coeff ν
        exact congrArg g.coeff (Subtype.ext (by simp))⟩
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
  rw [isIntegrallyClosed_iff (FractionRing (FormalQSeries F M K))]
  intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (FormalQSeries F M K)⁰ z
  have hzab : algebraMap (FormalQSeries F M K) (FractionRing (FormalQSeries F M K)) b.1 *
      IsLocalization.mk' (FractionRing (FormalQSeries F M K)) a b =
      algebraMap (FormalQSeries F M K) (FractionRing (FormalQSeries F M K)) a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing (FormalQSeries F M K)) a b
  let emb : FormalQSeries F M K →+* FractionRing S := (algebraMap S (FractionRing S)).comp f
  have hemb : Function.Injective emb :=
    (IsFractionRing.injective S (FractionRing S)).comp fun _ _ h ↦ congrArg Subtype.val h
  let ψ : FractionRing (FormalQSeries F M K) →+* FractionRing S := IsFractionRing.lift hemb
  have hψ (r) : ψ (algebraMap _ _ r) = emb r := IsFractionRing.lift_algebraMap hemb r
  have hzS : IsIntegral S (ψ (IsLocalization.mk' (FractionRing _) a b)) := by
    obtain ⟨p, hp, hpe⟩ := hz; refine ⟨p.map f, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hpe' := congrArg ψ hpe
    rw [map_zero, Polynomial.hom_eval₂] at hpe'
    convert hpe' using 1
    exact congrArg (fun φ ↦ Polynomial.eval₂ φ (ψ _) p) (RingHom.ext fun r ↦ (hψ r).symm)
  obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff (FractionRing S)).mp inferInstance hzS
  have hby_S : f b.1 * y = f a := by
    apply IsFractionRing.injective S (FractionRing S)
    have h1 := congrArg ψ hzab
    rw [map_mul, hψ, hψ] at h1
    change algebraMap S _ (f b.1) * ψ _ = algebraMap S _ (f a) at h1
    rwa [← hy, ← map_mul] at h1
  have hby : b.1 * y.1 = a := congrArg Subtype.val hby_S
  refine ⟨y.1, ?_⟩
  have hbF : algebraMap (FormalQSeries F M K) (FractionRing (FormalQSeries F M K)) b.1 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (nonZeroDivisors.ne_zero b.2)
  exact mul_left_cancel₀ hbF (by rw [← map_mul, hby, hzab])

/-- For any Dedekind domain `O`, `FormalQSeries F M O` is integrally closed. -/
theorem isIntegrallyClosed_formalQSeries_of_dedekind {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDedekindDomain O] :
    IsIntegrallyClosed (FormalQSeries F M O) := by
  classical
  by_cases hfield : IsField O
  · let : Field O := hfield.toField
    exact isIntegrallyClosed_formalQSeries_of_field M O
  let K := FractionRing O
  let R := FormalQSeries F M O
  let RK := FormalQSeries F M K
  have : IsDomain R := isDomain_formalQSeries
  have : IsDomain RK := isDomain_formalQSeries
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ z
  have hb0 : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hzab : algebraMap R (FractionRing R) (b : R) * IsLocalization.mk' (FractionRing R) a b =
      algebraMap R (FractionRing R) a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing R) a b
  let mapK : R →+* RK := TateCuspData.mapFormalQSeries (algebraMap O K)
  have hinjK : Function.Injective mapK := fun x y hxy ↦
    FormalQSeries.ext (funext fun ν ↦ IsFractionRing.injective O K
      (congrArg (fun f : RK ↦ f.coeff ν) hxy))
  let gK : R →+* FractionRing RK := (algebraMap RK (FractionRing RK)).comp mapK
  have hgK_inj : Function.Injective gK := (IsFractionRing.injective RK _).comp hinjK
  let φK : FractionRing R →+* FractionRing RK := IsFractionRing.lift hgK_inj
  have hφK_map (r : R) : φK (algebraMap R (FractionRing R) r) = gK r :=
    IsFractionRing.lift_algebraMap hgK_inj r
  have hzK_int : IsIntegral RK (φK (IsLocalization.mk' (FractionRing R) a b)) := by
    obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map mapK, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : gK = φK.comp (algebraMap R (FractionRing R)) :=
      RingHom.ext fun r ↦ (hφK_map r).symm
    change Polynomial.eval₂ gK _ p = 0
    rw [hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  have hICK : IsIntegrallyClosed RK := isIntegrallyClosed_formalQSeries_of_field M K
  obtain ⟨yK, hyK⟩ := (isIntegrallyClosed_iff (FractionRing RK)).mp hICK hzK_int
  have hmulK : mapK (b : R) * yK = mapK a := by
    apply IsFractionRing.injective RK (FractionRing RK)
    have h1 := congrArg φK hzab
    rw [map_mul, hφK_map, hφK_map] at h1
    change algebraMap RK _ (mapK (b : R)) * φK _ = algebraMap RK _ (mapK a) at h1
    rwa [← hyK, ← map_mul] at h1
  have hy_mem (ν : PosSupport M) : ∃ c : O, algebraMap O K c = yK.coeff ν := by
    let I : Ideal O :=
      { carrier := {r : O | algebraMap O K r * yK.coeff ν ∈ Set.range (algebraMap O K)}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ ↦ ⟨c₁ + c₂, by
          rw [map_add, hc₁, hc₂, map_add, add_mul]⟩
        smul_mem' := fun r x ⟨c, hc⟩ ↦ ⟨r * c, by
          rw [smul_eq_mul, map_mul, hc, map_mul, mul_assoc]⟩ }
    by_contra hnot
    have hne_top : I ≠ ⊤ := fun htop ↦ hnot <| by
      obtain ⟨c, hc⟩ := (htop ▸ Submodule.mem_top : (1 : O) ∈ I)
      exact ⟨c, by simpa using hc⟩
    obtain ⟨𝔪, h𝔪_max, hI_le⟩ := Ideal.exists_le_maximal I hne_top
    have h𝔪_ne : 𝔪 ≠ ⊥ := fun hbot ↦ hfield <|
      { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
        mul_comm := mul_comm
        mul_inv_cancel := fun {x} hx ↦ by
          obtain ⟨y, i, hi, hy⟩ := h𝔪_max.exists_inv (by rw [hbot]; exact hx)
          have hi0 : i = 0 := Ideal.mem_bot.mp (hbot ▸ hi)
          exact ⟨y, by rw [mul_comm, hi0, add_zero] at hy; exact hy⟩ }
    have : 𝔪.IsPrime := h𝔪_max.isPrime
    let Om := Localization.AtPrime 𝔪
    let Rm := FormalQSeries F M Om
    have : IsDomain Om := IsLocalization.isDomain_localization 𝔪.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing Om :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain O h𝔪_ne _
    have : IsDomain Rm := isDomain_formalQSeries
    have : IsIntegrallyClosed Rm := isIntegrallyClosed_formalQSeries_of_dvr
    let map_m : R →+* Rm := TateCuspData.mapFormalQSeries (algebraMap O Om)
    have hinj_m : Function.Injective map_m := fun x y hxy ↦
      FormalQSeries.ext (funext fun μ ↦ IsLocalization.injective Om
        𝔪.primeCompl_le_nonZeroDivisors (congrArg (fun f : Rm ↦ f.coeff μ) hxy))
    let g_m : R →+* FractionRing Rm := (algebraMap Rm (FractionRing Rm)).comp map_m
    have hg_m_inj : Function.Injective g_m := (IsFractionRing.injective Rm _).comp hinj_m
    let φ_m : FractionRing R →+* FractionRing Rm := IsFractionRing.lift hg_m_inj
    have hφ_m_map (r : R) : φ_m (algebraMap R (FractionRing R) r) = g_m r :=
      IsFractionRing.lift_algebraMap hg_m_inj r
    have hz_m_int : IsIntegral Rm (φ_m (IsLocalization.mk' (FractionRing R) a b)) := by
      obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map map_m, hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : g_m = φ_m.comp (algebraMap R (FractionRing R)) :=
        RingHom.ext fun r ↦ (hφ_m_map r).symm
      change Polynomial.eval₂ g_m _ p = 0
      rw [hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
    obtain ⟨ym, hym⟩ := (isIntegrallyClosed_iff (FractionRing Rm)).mp inferInstance hz_m_int
    have hmul_m : map_m (b : R) * ym = map_m a := by
      apply IsFractionRing.injective Rm (FractionRing Rm)
      have h1 := congrArg φ_m hzab
      rw [map_mul, hφ_m_map, hφ_m_map] at h1
      change algebraMap Rm _ (map_m (b : R)) * φ_m _ = algebraMap Rm _ (map_m a) at h1
      rwa [← hym, ← map_mul] at h1
    let lift_m : Om →+* K := IsLocalization.lift (g := algebraMap O K) fun s ↦
      IsLocalization.map_units K ⟨s.1, 𝔪.primeCompl_le_nonZeroDivisors s.2⟩
    let map_lift : Rm →+* RK := TateCuspData.mapFormalQSeries lift_m
    have hcomp_m : map_lift.comp map_m = mapK := by
      ext x μ
      change lift_m (algebraMap O Om (x.coeff μ)) = algebraMap O K (x.coeff μ)
      exact IsLocalization.lift_eq _ _
    have hmul_lift : mapK (b : R) * map_lift ym = mapK a := by
      have h := congrArg map_lift hmul_m
      rw [map_mul] at h
      rwa [← RingHom.comp_apply, ← RingHom.comp_apply, hcomp_m] at h
    have hy_eq : map_lift ym = yK :=
      mul_left_cancel₀ (fun h0 ↦ hb0 (hinjK (h0.trans (map_zero mapK).symm)))
        (hmul_lift.trans hmulK.symm)
    have hcoeff : yK.coeff ν = lift_m (ym.coeff ν) :=
      congrArg (fun f : RK ↦ f.coeff ν) hy_eq.symm
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.mk'_surjective 𝔪.primeCompl (ym.coeff ν)
    have hden_mem : den.1 ∈ I := by
      change algebraMap O K den.1 * yK.coeff ν ∈ Set.range (algebraMap O K)
      refine ⟨num, ?_⟩
      rw [hcoeff, ← hden]
      have hl : lift_m (IsLocalization.mk' Om num den) * algebraMap O K den.1 =
          algebraMap O K num := by
        calc lift_m (IsLocalization.mk' Om num den) * algebraMap O K den.1
            = lift_m (IsLocalization.mk' Om num den) * lift_m (algebraMap O Om den.1) := by
                rw [IsLocalization.lift_eq]
          _ = lift_m (algebraMap O Om den.1 * IsLocalization.mk' Om num den) := by
                rw [mul_comm, map_mul]
          _ = lift_m (algebraMap O Om num) := by rw [IsLocalization.mk'_spec']
          _ = algebraMap O K num := IsLocalization.lift_eq _ _
      rw [mul_comm, ← hl]
    exact den.2 (hI_le hden_mem)
  choose c hc using hy_mem
  let y : R := ⟨c⟩
  have hy_map : mapK y = yK := FormalQSeries.ext (funext fun ν ↦ hc ν)
  have hby : (b : R) * y = a := hinjK (by rw [map_mul, hy_map, hmulK])
  refine ⟨y, ?_⟩
  have hbF : algebraMap R (FractionRing R) (b : R) ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective R (FractionRing R))]
  exact mul_left_cancel₀ hbF (by rw [← map_mul, hby, hzab])

/-- For any Dedekind domain `O`, `FormalRingQ0 M U hU O` is integrally closed. -/
theorem isIntegrallyClosed_formalRingQ0_of_dedekind {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {O : Type} [CommRing O] [IsDedekindDomain O] :
    IsIntegrallyClosed (FormalRingQ0 M U hU O) := by
  let Q0 := FormalRingQ0 M U hU O
  let QS := FormalQSeries F M O
  have : IsDomain Q0 := isDomain_formalRingQ0
  have : IsDomain QS := isDomain_formalQSeries
  have : IsIntegrallyClosed QS := isIntegrallyClosed_formalQSeries_of_dedekind
  rw [isIntegrallyClosed_iff (FractionRing Q0)]
  intro z hz
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q0⁰ z
  have hb0 : (b : Q0) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have hzab : algebraMap Q0 (FractionRing Q0) (b : Q0) * IsLocalization.mk' (FractionRing Q0) a b =
      algebraMap Q0 (FractionRing Q0) a := by
    rw [mul_comm]; exact IsLocalization.mk'_spec (FractionRing Q0) a b
  let g_emb : Q0 →+* FractionRing QS := (algebraMap QS (FractionRing QS)).comp Q0.subtype
  have hg_inj : Function.Injective g_emb :=
    (IsFractionRing.injective QS (FractionRing QS)).comp Subtype.coe_injective
  let ψ : FractionRing Q0 →+* FractionRing QS := IsFractionRing.lift hg_inj
  have hψ_map : ∀ r : Q0, ψ (algebraMap Q0 (FractionRing Q0) r) = g_emb r :=
    fun r ↦ IsFractionRing.lift_algebraMap hg_inj r
  have hz_int : IsIntegral QS (ψ (IsLocalization.mk' (FractionRing Q0) a b)) := by
    obtain ⟨p, hp, hpeval⟩ := hz; refine ⟨p.map Q0.subtype, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : g_emb = ψ.comp (algebraMap Q0 (FractionRing Q0)) :=
      RingHom.ext fun r ↦ (hψ_map r).symm
    change Polynomial.eval₂ g_emb (ψ (IsLocalization.mk' (FractionRing Q0) a b)) p = 0
    rw [hcomp, ← Polynomial.hom_eval₂, hpeval, map_zero]
  obtain ⟨x, hx⟩ := (isIntegrallyClosed_iff (FractionRing QS)).mp inferInstance hz_int
  have hmul : (b : Q0).1 * x = a.1 := by
    apply IsFractionRing.injective QS (FractionRing QS)
    have h1 := congrArg ψ hzab
    rw [map_mul, hψ_map, hψ_map] at h1
    change algebraMap QS _ (b : Q0).1 * ψ _ = algebraMap QS _ a.1 at h1
    rwa [← hx, ← map_mul] at h1
  have hx_mem : x ∈ Q0 := fun u ↦ by
    have h1 := congrArg (FormalQSeries.smulUnit u.1 (hU u.2)) hmul
    rw [map_mul, (b : Q0).2 u, a.2 u, ← hmul] at h1
    exact mul_left_cancel₀ (Subtype.coe_injective.ne hb0) h1
  refine ⟨⟨x, hx_mem⟩, ?_⟩
  have hbK : algebraMap Q0 (FractionRing Q0) (b : Q0) ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (IsFractionRing.injective Q0 (FractionRing Q0))]
  apply mul_left_cancel₀ hbK
  rw [← map_mul, show (b : Q0) * ⟨x, hx_mem⟩ = a from Subtype.ext hmul, hzab]

end DedekindNormality

section ExtQLatticeAndUnits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Ambient `q`-lattice `(N₂^2 e)⁻¹ · (span(N₂ e) ⊔ P.t cl)^2` containing all quadratic
exponents `2 * e * (x + u₀)^2` of `rmThetaAb e 4 u₀ u₁` at level `N₂`. -/
def rmEvenQLattice (ep : ExtParams P 𝔫 cl) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let N2 := extEvenLevel F 𝔫
  Units.mk0
    ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (((N2 ^ 2 : ℕ) : F) * ep.e))⁻¹ *
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N2 : F) * ep.e) ⊔
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) ^ 2))
    (mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr (pow_ne_zero 2 (extEvenLevel_ne_zero F 𝔫)))
        (ne_zero_of_isTotallyPositive ep.he.2.1))))
      (pow_ne_zero 2 fun hzero ↦ (P.t cl).ne_zero (le_bot_iff.mp (le_sup_right.trans hzero.le))))

/-- Ambient `q`-lattice `((2 * (2 * ep.r')^2 * e)⁻¹ · (span(2 * ep.r' * e) ⊔ P.t cl)^2)` containing
all quadratic exponents `(1/2) * e * (x + a_c)^2` of `rmLevelAbFun` (`n = 1`). -/
def rmSepQLattice (ep : ExtParams P 𝔫 cl) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let N_sep := 2 * ep.r'
  have hN_sep : N_sep ≠ 0 := mul_ne_zero two_ne_zero ep.hr'.pos.ne'
  Units.mk0
    ((FractionalIdeal.spanSingleton (𝓞 F)⁰ (((2 * N_sep ^ 2 : ℕ) : F) * ep.e))⁻¹ *
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((N_sep : F) * ep.e) ⊔
        (P.t cl : FractionalIdeal (𝓞 F)⁰ F)) ^ 2))
    (mul_ne_zero (inv_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      (mul_ne_zero (Nat.cast_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 2 hN_sep)))
        (ne_zero_of_isTotallyPositive ep.he.2.1))))
      (pow_ne_zero 2 fun hzero ↦ (P.t cl).ne_zero (le_bot_iff.mp (le_sup_right.trans hzero.le))))

/-- Unified ambient `q`-lattice containing `rmAugQLattice`, `rmEvenQLattice`, `rmSepQLattice`,
and `P.t cl`. -/
def rmExtQLattice (ep : ExtParams P 𝔫 cl) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    ((rmAugQLattice (P.t cl) ep.he odd_one ep.hr' : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (rmEvenQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (rmSepQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F))
    (fun h ↦ (P.t cl).ne_zero (le_bot_iff.mp (le_sup_right.trans h.le)))

theorem rmAugQLattice_le_rmExtQLattice (ep : ExtParams P 𝔫 cl) :
    (rmAugQLattice (P.t cl) ep.he odd_one ep.hr' : FractionalIdeal (𝓞 F)⁰ F) ≤ rmExtQLattice ep :=
  (le_sup_left.trans le_sup_left).trans le_sup_left

theorem rmEvenQLattice_le_rmExtQLattice (ep : ExtParams P 𝔫 cl) :
    (rmEvenQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ≤ rmExtQLattice ep :=
  (le_sup_right.trans le_sup_left).trans le_sup_left

theorem rmSepQLattice_le_rmExtQLattice (ep : ExtParams P 𝔫 cl) :
    (rmSepQLattice ep : FractionalIdeal (𝓞 F)⁰ F) ≤ rmExtQLattice ep :=
  le_sup_right.trans le_sup_left

theorem polarization_le_rmExtQLattice (ep : ExtParams P 𝔫 cl) :
    (P.t cl : FractionalIdeal (𝓞 F)⁰ F) ≤ rmExtQLattice ep :=
  le_sup_right

/-- Phase denominator `M_ev := N₂^2 * polDegree (P.t cl) ep.e` clearing `Tr(4 e (x + u₀) u₁)`. -/
def extEvenPhaseOrder (ep : ExtParams P 𝔫 cl) : ℕ :=
  extEvenLevel F 𝔫 ^ 2 * polDegree (P.t cl) ep.e

lemma extEvenPhaseOrder_ne_zero (ep : ExtParams P 𝔫 cl) : extEvenPhaseOrder ep ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (extEvenLevel_ne_zero F 𝔫))
    (odd_polDegree_of_isOddPolChoice ep.he).pos.ne'

/-- Phase denominator `M_sep := 4 * r'^2 * polDegree (P.t cl) ep.e` clearing `Tr(e (x + a_c) b_c)`. -/
def extSepPhaseOrder (ep : ExtParams P 𝔫 cl) : ℕ :=
  4 * ep.r' * ep.r' * polDegree (P.t cl) ep.e

lemma extSepPhaseOrder_ne_zero (ep : ExtParams P 𝔫 cl) : extSepPhaseOrder ep ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ep.hr'.pos.ne') ep.hr'.pos.ne')
    (odd_polDegree_of_isOddPolChoice ep.he).pos.ne'

/-- Totally positive unit subgroup `{u = v^2 | v ≡ 1 (mod M_U)}` stabilizing all `C_ext` series. -/
def rmExtCuspUnitSubgroup (ep : ExtParams P 𝔫 cl) : Subgroup (𝓞 F)ˣ :=
  let M_base := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1))
  let M_cut := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1)))
  let M_U : ℕ := 4 * ep.r' * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) *
    Nat.card (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) * extEvenPhaseOrder ep *
    M_base * M_cut * extSepPhaseOrder ep
  let I : Ideal (𝓞 F) := Ideal.span {(M_U : 𝓞 F)}
  Subgroup.map (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ)
    ({ carrier := {v : (𝓞 F)ˣ | (v : 𝓞 F) - 1 ∈ I}
       one_mem' := by simp
       mul_mem' := fun {a b} ha hb ↦ by
         show (a : 𝓞 F) * b - 1 ∈ I
         rw [show (a : 𝓞 F) * b - 1 = a * ((b : 𝓞 F) - 1) + ((a : 𝓞 F) - 1) by ring]
         exact I.add_mem (I.mul_mem_left _ hb) ha
       inv_mem' := fun {a} ha ↦ by
         show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ I
         rw [show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -(((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((a : 𝓞 F) - 1)) by
           rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring]
         exact I.neg_mem (I.mul_mem_left _ ha) } : Subgroup (𝓞 F)ˣ)

theorem rmExtCuspUnitSubgroup_le_totPos (ep : ExtParams P 𝔫 cl) :
    rmExtCuspUnitSubgroup ep ≤ NumberField.totallyPositiveIntegerUnits (K := F) := by
  rintro u ⟨v, _, rfl⟩
  rw [NumberField.mem_totallyPositiveIntegerUnits, powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]
  exact NumberField.isTotallyPositive_sq
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero v))

theorem rmExtCuspUnitSubgroup_le_aug (ep : ExtParams P 𝔫 cl) :
    rmExtCuspUnitSubgroup ep ≤ rmAugCuspUnitSubgroup (P.t cl) ep.e 1 ep.r' := by
  rintro u ⟨v, hv, rfl⟩
  refine ⟨v, ?_, rfl⟩
  change (v : 𝓞 F) - 1 ∈ Ideal.span {(4 * ep.r' * Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) : 𝓞 F)}
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  rw [Ideal.mem_span_singleton]
  let N_ev := Nat.card (RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
  let M_base := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r * ep.r * 1))
  let M_cut := Nat.card (RMLevelIndex (P.t cl) ep.e (ep.r ^ ep.i * (ep.r * ep.r * 1)))
  refine ⟨(N_ev * extEvenPhaseOrder ep * M_base * M_cut * extSepPhaseOrder ep : 𝓞 F) * w, ?_⟩
  rw [hw]; push_cast; ring

end ExtQLatticeAndUnits

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
