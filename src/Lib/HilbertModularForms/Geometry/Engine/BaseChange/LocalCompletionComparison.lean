module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
public import TauCeti.RingTheory.AdicCompletion.LocalRing
public import TauCeti.RingTheory.AdicCompletion.ResidueField
public import TauCeti.RingTheory.CohenMacaulay.Ring
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Coherent.Basic

/-!
# Local Completion Comparison `R_loc → O_unr ≃+* 𝓞_{K_v}` and Finite `ℤ_[p]`-Structure

Given `S : LocalCompletionSetup N D p hpD` (`p ∤ D`), defines:
- `S.RLoc := Localization.AtPrime S.𝔭` (a DVR of char 0),
- `S.OUnr := AdicCompletion (maximalIdeal S.RLoc) S.RLoc` (a complete DVR of char 0),
- `S.oUnrEquivIntegers : S.OUnr ≃+* S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)`,
- finite `ℤ_[p]`-algebra structure on `S.OUnr` and `S.v.1.adicCompletionIntegers`,
- residue-field equivalence `κ(R_loc) ≃ₐ[R_loc] κ(O_unr)` (`TauCeti.AdicCompletion.residueFieldEquiv`),
- injective flat base-change map `S.toUnr : CycAway N D →+* S.OUnr`.
-/

@[expose] public section

noncomputable section

open NumberField IsLocalRing
open TauCeti.GlobalNumberFields Lib.HilbertModularForms.Geometry.DelignePappas
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange

private lemma ringHom_eq_of_isHausdorff_padicInt {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommRing A] (I : Ideal A) (hp : (p : A) ∈ I) [IsHausdorff I A] (f g : ℤ_[p] →+* A) :
    f = g := by
  ext z
  refine (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n ↦ ?_
  rw [SModEq.sub_mem]
  let r : ℤ := (PadicInt.toZModPow n z).cast
  have hmem : z - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast, ZMod.intCast_cast,
      ZMod.cast_id, sub_self]
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hmem
  have hsub : f z - g z = (p : A) ^ n * (f w - g w) := by
    have hz : z = (r : ℤ_[p]) + (p : ℤ_[p]) ^ n * w := eq_add_of_sub_eq' hw
    rw [hz, map_add, map_add, map_intCast, map_intCast, map_mul, map_mul, map_pow, map_pow,
      map_natCast, map_natCast]
    ring
  rw [hsub]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hp n) trivial

section CompletionComparison

variable {N D p : ℕ} [NeZero D] [Fact p.Prime] {hpD : ¬ p ∣ D}
  (S : LocalCompletionSetup N D p hpD)

/-- Localization `R_loc := Localization.AtPrime S.𝔭`. -/
abbrev LocalCompletionSetup.RLoc : Type := Localization.AtPrime S.𝔭

/-- `𝔭`-adic completion `O_unr := AdicCompletion (maximalIdeal R_loc) R_loc`. -/
abbrev LocalCompletionSetup.OUnr : Type := AdicCompletion (maximalIdeal S.RLoc) S.RLoc

instance : IsDiscreteValuationRing S.RLoc :=
  let _ : IsDomain (CycAway N D) := isDomain_cycAway N D
  let _ : IsDedekindDomain (CycAway N D) := isDedekindDomain_cycAway N D
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (CycAway N D)
    S.h𝔭_ne_bot S.RLoc

instance : IsDiscreteValuationRing S.OUnr := inferInstance

/-- Canonical homomorphism `O_glob →+* O_unr`. -/
def LocalCompletionSetup.toUnr : CycAway N D →+* S.OUnr :=
  (algebraMap S.RLoc S.OUnr).comp (algebraMap (CycAway N D) S.RLoc)

theorem LocalCompletionSetup.toUnr_injective : Function.Injective S.toUnr := by
  let _ : IsDomain (CycAway N D) := isDomain_cycAway N D
  have h1 : Function.Injective (algebraMap (CycAway N D) S.RLoc) :=
    IsLocalization.injective S.RLoc S.𝔭.primeCompl_le_nonZeroDivisors
  have h2 : Function.Injective (algebraMap S.RLoc S.OUnr) :=
    AdicCompletion.of_injective (maximalIdeal S.RLoc) S.RLoc
  exact h2.comp h1

theorem LocalCompletionSetup.charZero_rLoc : CharZero S.RLoc :=
  let _ : IsDomain (CycAway N D) := isDomain_cycAway N D
  have _ : CharZero (CycAway N D) := charZero_cycAway N D (NeZero.ne D)
  charZero_of_injective_ringHom (IsLocalization.injective S.RLoc S.𝔭.primeCompl_le_nonZeroDivisors)

theorem LocalCompletionSetup.charZero_oUnr : CharZero S.OUnr :=
  have _ : CharZero S.RLoc := S.charZero_rLoc
  ⟨fun a b hab ↦ Nat.cast_injective (R := S.RLoc)
    (AdicCompletion.of_injective (maximalIdeal S.RLoc) S.RLoc
      (show algebraMap S.RLoc S.OUnr (a : S.RLoc) = algebraMap S.RLoc S.OUnr (b : S.RLoc) by
        simpa only [map_natCast] using hab))⟩

theorem LocalCompletionSetup.isAdicComplete_oUnr :
    IsAdicComplete (maximalIdeal S.OUnr) S.OUnr := by
  rw [AdicCompletion.maximalIdeal_eq_map (R := S.RLoc)]
  exact AdicCompletion.isAdicComplete_self (maximalIdeal S.RLoc) (IsNoetherian.noetherian _)

/-- Residue field isomorphism `κ(R_loc) ≃ₐ[R_loc] κ(O_unr)`. -/
def LocalCompletionSetup.residueFieldEquiv :
    ResidueField S.RLoc ≃ₐ[S.RLoc] ResidueField S.OUnr :=
  TauCeti.AdicCompletion.residueFieldEquiv S.RLoc

lemma LocalCompletionSetup.D_notMem_v :
    (D : 𝓞 (CyclotomicField N ℚ)) ∉ S.v.1.asIdeal := by
  intro hmem
  have hD : (D : CycAway N D) ∈ S.𝔭 := by
    rw [S.h𝔭_eq]
    simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 (CyclotomicField N ℚ)) (CycAway N D)) hmem
  exact S.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem S.𝔭 hD
    (isUnit_natCast_cycAway_of_dvd N D D dvd_rfl))

lemma LocalCompletionSetup.notMem_v_of_notMem_p {s : CycAway N D} (hs : s ∉ S.𝔭)
    {k : ℕ} {b : 𝓞 (CyclotomicField N ℚ)}
    (hxb : s * (algebraMap _ (CycAway N D) (D : 𝓞 (CyclotomicField N ℚ))) ^ k =
      algebraMap _ (CycAway N D) b) :
    b ∉ S.v.1.asIdeal := by
  intro hb
  have hbm : algebraMap (𝓞 _) (CycAway N D) b ∈ S.𝔭 := by
    rw [S.h𝔭_eq]; exact Ideal.mem_map_of_mem _ hb
  rw [← hxb] at hbm
  rcases S.h𝔭_prime.mem_or_mem hbm with h | hpow
  · exact hs h
  · have hu : IsUnit ((algebraMap (𝓞 (CyclotomicField N ℚ)) (CycAway N D)
        (D : 𝓞 (CyclotomicField N ℚ))) ^ k) := by
      simpa using (isUnit_natCast_cycAway_of_dvd N D D dvd_rfl).pow k
    exact S.h𝔭_prime.ne_top (Ideal.eq_top_of_isUnit_mem S.𝔭 hpow hu)

def cycAwayToIntegers :
    CycAway N D →+* S.v.1.adicCompletionIntegers (CyclotomicField N ℚ) :=
  IsLocalization.Away.lift (D : 𝓞 (CyclotomicField N ℚ))
    ((S.v.1.isUnit_algebraMap_adicCompletionIntegers_iff D).mpr S.D_notMem_v)

lemma cycAwayToIntegers_algebraMap (a : 𝓞 (CyclotomicField N ℚ)) :
    cycAwayToIntegers S (algebraMap _ (CycAway N D) a) = algebraMap _ _ a :=
  IsLocalization.lift_eq _ a

lemma cycAwayToIntegers_isUnit_of_notMem {s : CycAway N D} (hs : s ∉ S.𝔭) :
    IsUnit (cycAwayToIntegers S s) := by
  obtain ⟨k, a, hxa⟩ := IsLocalization.Away.surj (D : 𝓞 (CyclotomicField N ℚ)) s
  have ha_not : a ∉ S.v.1.asIdeal := S.notMem_v_of_notMem_p hs hxa
  have h1 := congrArg (cycAwayToIntegers S) hxa
  simp only [map_mul, map_pow, cycAwayToIntegers_algebraMap] at h1
  exact isUnit_of_mul_isUnit_left
    (h1 ▸ (S.v.1.isUnit_algebraMap_adicCompletionIntegers_iff a).mpr ha_not)

def rLocToIntegers :
    S.RLoc →+* S.v.1.adicCompletionIntegers (CyclotomicField N ℚ) :=
  IsLocalization.lift (M := S.𝔭.primeCompl) (g := cycAwayToIntegers S) fun ⟨_, hs⟩ ↦
    cycAwayToIntegers_isUnit_of_notMem S hs

lemma maximalIdeal_rLoc_le_comap :
    maximalIdeal S.RLoc ≤ (maximalIdeal (S.v.1.adicCompletionIntegers
      (CyclotomicField N ℚ))).comap (rLocToIntegers S) := by
  intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S.𝔭.primeCompl x
  have ha_mem : a ∈ S.𝔭 := (IsLocalization.AtPrime.mk'_mem_maximal_iff S.RLoc S.𝔭 a s).mp hx
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  have hmul : rLocToIntegers S (IsLocalization.mk' S.RLoc a s) * cycAwayToIntegers S s.1 =
      cycAwayToIntegers S a := by
    have hs_eq : rLocToIntegers S (algebraMap (CycAway N D) S.RLoc s.1) = cycAwayToIntegers S s.1 :=
      IsLocalization.lift_eq _ s.1
    have ha_eq : rLocToIntegers S (algebraMap (CycAway N D) S.RLoc a) = cycAwayToIntegers S a :=
      IsLocalization.lift_eq _ a
    rw [← hs_eq, ← map_mul, IsLocalization.mk'_spec, ha_eq]
  have ha_unit : IsUnit (cycAwayToIntegers S a) :=
    hmul ▸ hunit.mul (cycAwayToIntegers_isUnit_of_notMem S s.2)
  obtain ⟨r, c, hrc⟩ := IsLocalization.Away.surj (D : 𝓞 (CyclotomicField N ℚ)) a
  have hdisj : Disjoint (Submonoid.powers (D : 𝓞 (CyclotomicField N ℚ)) :
      Set (𝓞 (CyclotomicField N ℚ))) (S.v.1.asIdeal : Set (𝓞 (CyclotomicField N ℚ))) :=
    Set.disjoint_left.mpr fun _ ⟨j, hj⟩ hm ↦
      S.D_notMem_v (S.v.1.isPrime.mem_of_pow_mem j (by dsimp at hj; rw [hj]; exact hm))
  have hc : c ∈ S.v.1.asIdeal := by
    have hcm : algebraMap (𝓞 _) (CycAway N D) c ∈ S.𝔭 := by
      rw [← hrc]; exact S.𝔭.mul_mem_right _ ha_mem
    have hc' : c ∈ (Ideal.map (algebraMap (𝓞 (CyclotomicField N ℚ)) (CycAway N D))
        S.v.1.asIdeal).under (𝓞 (CyclotomicField N ℚ)) := by
      rw [← S.h𝔭_eq]; exact hcm
    rwa [IsLocalization.under_map_of_isPrime_disjoint _ _ S.v.1.isPrime hdisj] at hc'
  have hc_m : algebraMap (𝓞 (CyclotomicField N ℚ))
      (S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) c ∈
      maximalIdeal (S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) := by
    rw [← S.v.1.under_maximalIdeal_adicCompletionIntegers (K := CyclotomicField N ℚ),
      Ideal.under_def, Ideal.mem_comap] at hc
    exact hc
  have h1 := congrArg (cycAwayToIntegers S) hrc
  simp only [map_mul, map_pow, cycAwayToIntegers_algebraMap] at h1
  have hmem_mul : cycAwayToIntegers S a *
      (algebraMap _ _ (D : 𝓞 (CyclotomicField N ℚ))) ^ r ∈
      maximalIdeal (S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) := h1 ▸ hc_m
  rcases (maximalIdeal.isMaximal _).isPrime.mem_or_mem hmem_mul with h | hpow
  · exact ((mem_maximalIdeal _).mp h) ha_unit
  · exact (maximalIdeal.isMaximal _).isPrime.ne_top <| Ideal.eq_top_of_isUnit_mem _ hpow
      (((S.v.1.isUnit_algebraMap_adicCompletionIntegers_iff D).mpr S.D_notMem_v).pow r)

lemma pow_le_comap_pow_of_le {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    {I : Ideal A} {J : Ideal B} (h : I ≤ J.comap f) (n : ℕ) :
    I ^ n ≤ (J ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) n

lemma rLoc_quotientMap_bijective (n : ℕ) :
    Function.Bijective (Ideal.quotientMap
      (maximalIdeal (S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)) ^ n)
      (rLocToIntegers S)
      (pow_le_comap_pow_of_le (rLocToIntegers S) (maximalIdeal_rLoc_le_comap S) n)) := by
  let K := CyclotomicField N ℚ
  let algK : 𝓞 K →+* CycAway N D := algebraMap (𝓞 K) (CycAway N D)
  let algO : 𝓞 K →+* S.RLoc := (algebraMap (CycAway N D) S.RLoc).comp algK
  have hleO : S.v.1.asIdeal ≤ (maximalIdeal S.RLoc).comap algO := fun x hx ↦ by
    rw [Ideal.mem_comap]
    change (algebraMap (CycAway N D) S.RLoc) (algK x) ∈ maximalIdeal S.RLoc
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff S.RLoc S.𝔭, S.h𝔭_eq]
    exact Ideal.mem_map_of_mem _ hx
  let g₁ := Ideal.quotientMap (maximalIdeal S.RLoc ^ n) algO (pow_le_comap_pow_of_le algO hleO n)
  let g₂ := Ideal.quotientMap (maximalIdeal (S.v.1.adicCompletionIntegers K) ^ n) (rLocToIntegers S)
    (pow_le_comap_pow_of_le (rLocToIntegers S) (maximalIdeal_rLoc_le_comap S) n)
  have hg₁_surj : Function.Surjective g₁ := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S.𝔭.primeCompl x
    obtain ⟨k₁, a', ha'⟩ := IsLocalization.Away.surj (D : 𝓞 K) a
    obtain ⟨k₂, s', hs'⟩ := IsLocalization.Away.surj (D : 𝓞 K) s.1
    have hs'_not : s' ∉ S.v.1.asIdeal := S.notMem_v_of_notMem_p s.2 hs'
    let t : 𝓞 K := s' * (D : 𝓞 K) ^ k₁
    have ht_not : t ∉ S.v.1.asIdeal := fun hm ↦ by
      rcases S.v.1.isPrime.mem_or_mem hm with h | hpow
      · exact hs'_not h
      · exact S.D_notMem_v (S.v.1.isPrime.mem_of_pow_mem k₁ hpow)
    have hmax : S.v.1.asIdeal.IsMaximal := S.v.1.isPrime.isMaximal S.v.1.ne_bot
    have hsup : Ideal.span {t} ⊔ S.v.1.asIdeal = ⊤ := by
      by_contra hne
      have hle : Ideal.span {t} ≤ S.v.1.asIdeal :=
        le_sup_left.trans (hmax.eq_of_le hne le_sup_right).symm.le
      exact ht_not (hle (Ideal.subset_span rfl))
    have hcop : IsCoprime (Ideal.span {t}) (S.v.1.asIdeal ^ n) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_right
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have h1_mem : (1 : 𝓞 K) ∈ Ideal.span {t} ⊔ S.v.1.asIdeal ^ n := by
      rw [hcop]; exact Submodule.mem_top
    obtain ⟨u_elem, hu_mem, v_elem, hv_mem, huv⟩ := Submodule.mem_sup.mp h1_mem
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hu_mem
    have hsub_mem : 1 - t * u ∈ S.v.1.asIdeal ^ n := by
      have : 1 - t * u = v_elem := by rw [← huv, hu]; ring
      exact this ▸ hv_mem
    have h_alg_sub : 1 - algO t * algO u ∈ maximalIdeal S.RLoc ^ n := by
      have := pow_le_comap_pow_of_le algO hleO n hsub_mem
      simpa [Ideal.mem_comap] using this
    let x0 := IsLocalization.mk' S.RLoc a s
    have hx_alg : x0 * algO t = algO (a' * (D : 𝓞 K) ^ k₂) := by
      apply (IsLocalization.map_units S.RLoc s).mul_left_cancel
      have hspec : algebraMap (CycAway N D) S.RLoc s.1 * x0 =
          algebraMap (CycAway N D) S.RLoc a := by
        rw [mul_comm, IsLocalization.mk'_spec]
      have h1 : a * algK (s' * (D : 𝓞 K) ^ k₁) =
          algK (a' * (D : 𝓞 K) ^ k₂) * s.1 := by
        calc a * algK (s' * (D : 𝓞 K) ^ k₁)
            = (a * algK (D : 𝓞 K) ^ k₁) * algK s' := by
              rw [map_mul, map_pow]; ring
          _ = algK a' * (s.1 * algK (D : 𝓞 K) ^ k₂) := by
              rw [ha', ← hs']
          _ = algK (a' * (D : 𝓞 K) ^ k₂) * s.1 := by
              rw [map_mul, map_pow]; ring
      calc algebraMap (CycAway N D) S.RLoc s.1 * (x0 * algO t)
          = (algebraMap (CycAway N D) S.RLoc s.1 * x0) * algO t := by ring
        _ = algebraMap (CycAway N D) S.RLoc (a * algK t) := by
            rw [hspec]; simp [algO, map_mul]
        _ = algebraMap (CycAway N D) S.RLoc (algK (a' * (D : 𝓞 K) ^ k₂) * s.1) := by
            rw [h1]
        _ = algebraMap (CycAway N D) S.RLoc s.1 * algO (a' * (D : 𝓞 K) ^ k₂) := by
            simp [algO, map_mul]; ring
    refine ⟨Ideal.Quotient.mk _ (u * (a' * (D : 𝓞 K) ^ k₂)), Ideal.Quotient.eq.mpr ?_⟩
    have hdiff : algO (u * (a' * (D : 𝓞 K) ^ k₂)) - x0 =
        -(x0 * (1 - algO t * algO u)) := by
      rw [map_mul, ← hx_alg]; ring
    rw [hdiff]
    exact neg_mem (Ideal.mul_mem_left _ x0 h_alg_sub)
  have hcomp_eq : g₂.comp g₁ = Ideal.quotientMap (maximalIdeal (S.v.1.adicCompletionIntegers K) ^ n)
      (algebraMap (𝓞 K) _) (S.v.1.under_maximalIdeal_pow_adicCompletionIntegers (K := K) n).ge := by
    ext z
    simp only [g₁, g₂, RingHom.comp_apply]
    change Ideal.Quotient.mk _ (rLocToIntegers S (algebraMap (CycAway N D) S.RLoc
      (algebraMap (𝓞 K) (CycAway N D) z))) = Ideal.Quotient.mk _ (algebraMap (𝓞 K) _ z)
    rw [rLocToIntegers, IsLocalization.lift_eq, cycAwayToIntegers_algebraMap]
  have hcomp_bij := hcomp_eq ▸ S.v.1.quotientMap_maximalIdeal_pow_bijective (K := K) n
  refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := hg₁_surj y₁
    obtain ⟨x₂, rfl⟩ := hg₁_surj y₂
    exact congrArg g₁ (hcomp_bij.1 hy)
  · obtain ⟨x, rfl⟩ := hcomp_bij.2 z
    exact ⟨g₁ x, rfl⟩

/-- Ring equivalence `O_unr ≃+* 𝓞_{K_v}` identifying `AdicCompletion 𝔪_{R_loc} R_loc` with
`S.v.1.adicCompletionIntegers (CyclotomicField N ℚ)`. -/
def LocalCompletionSetup.oUnrEquivIntegers :
    S.OUnr ≃+* S.v.1.adicCompletionIntegers (CyclotomicField N ℚ) :=
  let K := CyclotomicField N ℚ
  let O_v := S.v.1.adicCompletionIntegers K
  letI : Algebra S.RLoc O_v := (rLocToIntegers S).toAlgebra
  let hle : maximalIdeal S.RLoc ≤ (maximalIdeal O_v).comap (algebraMap S.RLoc O_v) :=
    maximalIdeal_rLoc_le_comap S
  let e1 : S.OUnr ≃ₐ[S.RLoc] AdicCompletion (maximalIdeal O_v) O_v :=
    AlgEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId S.RLoc O_v) hle)
      (AdicCompletion.mapₐ_bijective _ _ (rLoc_quotientMap_bijective S))
  let e2 : AdicCompletion (maximalIdeal O_v) O_v ≃ₐ[O_v] O_v :=
    (AdicCompletion.ofAlgEquiv (maximalIdeal O_v)).symm
  e1.toRingEquiv.trans e2.toRingEquiv

private lemma finite_padicInt_adicCompletionIntegers (K : Type) [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (v : PrimesAbove K p) :
    let pZ := intPrimeSpectrum p
    have : v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum v.2
    letI : Algebra ℤ_[p] (v.1.adicCompletionIntegers K) :=
      ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension ℚ K pZ v.1).comp
        (padicIntEquivCompletion p).toRingHom).toAlgebra
    Module.Finite ℤ_[p] (v.1.adicCompletionIntegers K) := by
  classical
  have : Finite (PrimesAbove K p) := finite_primesAbove K p
  let : Fintype (PrimesAbove K p) := Fintype.ofFinite _
  obtain ⟨e, _⟩ := exists_localDecompEquiv K p
  let pZ := intPrimeSpectrum p
  let : ∀ w : PrimesAbove K p, Algebra ℤ_[p] (w.1.adicCompletionIntegers K) := fun w ↦
    have : w.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum w.2
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension ℚ K pZ w.1).comp
      (padicIntEquivCompletion p).toRingHom).toAlgebra
  let eₐ : (ℤ_[p] ⊗[ℤ] 𝓞 K) ≃ₐ[ℤ_[p]] ∀ w : PrimesAbove K p, w.1.adicCompletionIntegers K :=
    AlgEquiv.ofRingEquiv (f := e) fun z ↦ by
      funext w
      have hp : (p : w.1.adicCompletionIntegers K) ∈
          maximalIdeal (w.1.adicCompletionIntegers K) := by
        have h1 : (p : 𝓞 K) ∈ w.1.asIdeal := w.2
        rw [← w.1.under_maximalIdeal_adicCompletionIntegers (K := K), Ideal.under_def,
          Ideal.mem_comap] at h1
        simpa using h1
      let f₁ : ℤ_[p] →+* w.1.adicCompletionIntegers K :=
        (Pi.evalRingHom _ w).comp (e.toRingHom.comp
          (Algebra.TensorProduct.includeLeftRingHom : ℤ_[p] →+* ℤ_[p] ⊗[ℤ] 𝓞 K))
      exact congrArg (fun φ : ℤ_[p] →+* w.1.adicCompletionIntegers K ↦ φ z)
        (ringHom_eq_of_isHausdorff_padicInt _ hp f₁
          (algebraMap ℤ_[p] (w.1.adicCompletionIntegers K)))
  have hfin_prod : Module.Finite ℤ_[p] (∀ w : PrimesAbove K p, w.1.adicCompletionIntegers K) :=
    Module.Finite.equiv eₐ.toLinearEquiv
  exact Module.Finite.of_surjective
    (LinearMap.proj (R := ℤ_[p]) (φ := fun w : PrimesAbove K p ↦ w.1.adicCompletionIntegers K) v)
    (Function.surjective_eval v)

/-- `ℤ_[p]`-algebra structure on `O_unr` transferred from `𝓞_{K_v}`. -/
@[instance_reducible]
def LocalCompletionSetup.algebraPadicInt : Algebra ℤ_[p] S.OUnr :=
  let K := CyclotomicField N ℚ
  let pZ := intPrimeSpectrum p
  have : S.v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum S.v.2
  (S.oUnrEquivIntegers.symm.toRingHom.comp
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension ℚ K pZ S.v.1).comp
      (padicIntEquivCompletion p).toRingHom)).toAlgebra

/-- `O_unr` is finite over `ℤ_[p]`. -/
theorem LocalCompletionSetup.moduleFinite_padicInt :
    letI : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
    Module.Finite ℤ_[p] S.OUnr := by
  let K := CyclotomicField N ℚ
  let pZ := intPrimeSpectrum p
  have : S.v.1.asIdeal.LiesOver pZ.asIdeal := liesOver_intPrimeSpectrum S.v.2
  let algOv : Algebra ℤ_[p] (S.v.1.adicCompletionIntegers K) :=
    ((IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersExtension ℚ K pZ S.v.1).comp
      (padicIntEquivCompletion p).toRingHom).toAlgebra
  have hfinOv : @Module.Finite ℤ_[p] (S.v.1.adicCompletionIntegers K) _ _ algOv.toModule :=
    finite_padicInt_adicCompletionIntegers K p S.v
  let : Algebra ℤ_[p] S.OUnr := S.algebraPadicInt
  let e : S.v.1.adicCompletionIntegers K ≃ₗ[ℤ_[p]] S.OUnr :=
    { toFun := S.oUnrEquivIntegers.symm
      invFun := S.oUnrEquivIntegers
      left_inv := S.oUnrEquivIntegers.apply_symm_apply
      right_inv := S.oUnrEquivIntegers.symm_apply_apply
      map_add' := S.oUnrEquivIntegers.symm.map_add
      map_smul' := fun r x ↦ by
        change S.oUnrEquivIntegers.symm (algOv.algebraMap r * x) =
          S.algebraPadicInt.algebraMap r * S.oUnrEquivIntegers.symm x
        rw [map_mul]
        rfl }
  exact Module.Finite.equiv e

end CompletionComparison

end Lib.HilbertModularForms.Geometry.Engine.BaseChange
