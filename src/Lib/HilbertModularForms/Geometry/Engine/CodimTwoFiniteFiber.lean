module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.ZariskisMainTheorem
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Codimension ≥ 2 for Fibrewise-Closed Points over a Dedekind Base (No Catenarity Needed)

Implements `r1_r2_opus_spec.md` §2.3 without universal catenarity:
1. `two_le_height_of_closed_in_fiber_over_dedekind`: for a finite-type domain `S` over a Dedekind
   domain `O` (`FaithfulSMul O S`) with `2 ≤ ringKrullDim (Localization (O⁰.map (algebraMap O S)))`,
   every prime `P` of `S` closed in its fibre over `O` has `2 ≤ P.height`;
2. `two_le_coheight_of_closed_in_fiber_over_dedekind`: scheme-level version giving
   `2 ≤ Order.coheight x` for every point `x : M` closed in its fibre of a dominant finite-type
   morphism `f : M ⟶ Spec O` from an integral scheme `M` with generic fibre of dimension `≥ 2`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

private lemma isDomain_localization_nonZeroDivisors_map {O S : Type*} [CommRing O] [IsDomain O]
    [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S] :
    (nonZeroDivisors O).map (algebraMap O S) ≤ nonZeroDivisors S := by
  rintro _ ⟨a, ha, rfl⟩
  simp only [SetLike.mem_coe, mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
  exact fun h ↦ ha ((FaithfulSMul.algebraMap_injective O S) (h.trans (map_zero _).symm))

private noncomputable def fractionRingToLocalizationAlg {O S : Type*} [CommRing O] [IsDomain O]
    [CommRing S] [Algebra O S] :
    FractionRing O →+* Localization ((nonZeroDivisors O).map (algebraMap O S)) :=
  IsLocalization.lift (M := nonZeroDivisors O)
    (g := (algebraMap S _).comp (algebraMap O S)) fun d ↦
      IsLocalization.map_units _ ⟨algebraMap O S d.1, Submonoid.mem_map_of_mem _ d.2⟩

private lemma finiteType_localization_fractionRing {O S : Type*} [CommRing O] [IsDomain O]
    [CommRing S] [Algebra O S] [Algebra.FiniteType O S] :
    letI := (fractionRingToLocalizationAlg (O := O) (S := S)).toAlgebra
    Algebra.FiniteType (FractionRing O)
      (Localization ((nonZeroDivisors O).map (algebraMap O S))) := by
  classical
  let M := (nonZeroDivisors O).map (algebraMap O S)
  let S₀ := Localization M
  let φ := fractionRingToLocalizationAlg (O := O) (S := S)
  let : Algebra (FractionRing O) S₀ := φ.toAlgebra
  have hcomp : ∀ x : O, φ (algebraMap O (FractionRing O) x) = algebraMap O S₀ x := fun x ↦
    IsLocalization.lift_eq _ x
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := O) (A := S)
  refine ⟨⟨s.image (algebraMap S S₀), eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
  obtain ⟨a, ⟨_, d, hd, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq M x
  have hmk : IsLocalization.mk' S₀ a ⟨algebraMap O S d, Submonoid.mem_map_of_mem _ hd⟩ =
      (algebraMap O (FractionRing O) d)⁻¹ • algebraMap S S₀ a := by
    rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    apply (IsLocalization.map_units S₀ ⟨algebraMap O S d, Submonoid.mem_map_of_mem _ hd⟩).mul_right_cancel
    rw [mul_comm (IsLocalization.mk' ..), IsLocalization.mk'_spec']; dsimp only
    have hmul : algebraMap S S₀ (algebraMap O S d) = φ (algebraMap O (FractionRing O) d) := (hcomp d).symm
    have hd0 : algebraMap O (FractionRing O) d ≠ 0 := by
      simpa using (IsFractionRing.injective O (FractionRing O)).ne (mem_nonZeroDivisors_iff_ne_zero.mp hd)
    rw [mul_assoc, mul_comm (algebraMap S S₀ a), ← mul_assoc, hmul, ← map_mul, inv_mul_cancel₀ hd0,
      map_one, one_mul]
  rw [hmk]
  refine Subalgebra.smul_mem _ ?_ _
  have ha : a ∈ Algebra.adjoin O (s : Set S) := hs ▸ Algebra.mem_top
  refine Algebra.adjoin_induction (fun y hy ↦ Algebra.subset_adjoin ?_) (fun r ↦ ?_)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) ha
  · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy))
  · rw [← IsScalarTower.algebraMap_apply O S S₀, ← hcomp r]; exact Subalgebra.algebraMap_mem _ _

/-- **Ring-level codimension ≥ 2 without catenarity**: for a finite-type domain `S` over a
Dedekind domain `O` (`FaithfulSMul O S`) whose generic fibre has Krull dimension `≥ 2`,
every prime ideal `P` of `S` maximal in its fibre over `p := P.comap (algebraMap O S)`
satisfies `2 ≤ P.height`. -/
theorem two_le_height_of_closed_in_fiber_over_dedekind {O S : Type u} [CommRing O]
    [IsDedekindDomain O] [CommRing S] [IsDomain S] [Algebra O S] [FaithfulSMul O S]
    [Algebra.FiniteType O S]
    (hdim : 2 ≤ ringKrullDim (Localization ((nonZeroDivisors O).map (algebraMap O S))))
    (P : Ideal S) [P.IsPrime]
    (hfiber_max : ∀ Q : Ideal S, Q.IsPrime → P ≤ Q →
      Q.comap (algebraMap O S) = P.comap (algebraMap O S) → Q = P) :
    2 ≤ P.height := by
  classical
  let M : Submonoid S := (nonZeroDivisors O).map (algebraMap O S)
  let S₀ := Localization M
  let p := P.comap (algebraMap O S)
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap (algebraMap O S)
  have hM : M ≤ nonZeroDivisors S := isDomain_localization_nonZeroDivisors_map
  have hS₀_dom : IsDomain S₀ := IsLocalization.isDomain_localization hM
  let : Algebra (FractionRing O) S₀ := (fractionRingToLocalizationAlg (O := O) (S := S)).toAlgebra
  have hFT₀ : Algebra.FiniteType (FractionRing O) S₀ := finiteType_localization_fractionRing
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing O S
  by_cases hp : p = ⊥
  · -- Case 1: `P` lies in the generic fibre (`p = ⊥`).
    have hdisj : Disjoint (M : Set S) P := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨a, ha, rfl⟩, hxP⟩
      have ha0 : a ∈ p := hxP
      rw [hp, Ideal.mem_bot] at ha0
      exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ha0
    let P₀ : Ideal S₀ := P.map (algebraMap S S₀)
    have hP₀_prime : P₀.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M S₀ P inferInstance hdisj
    have hP₀_comap : P₀.comap (algebraMap S S₀) = P :=
      IsLocalization.under_map_of_isPrime_disjoint M S₀ inferInstance hdisj
    have hP₀_max : P₀.IsMaximal := by
      obtain ⟨Q₀, hQ₀, hPQ₀⟩ := P₀.exists_le_maximal Ideal.IsPrime.ne_top'
      let Q := Q₀.comap (algebraMap S S₀)
      have hQ_disj : Disjoint (M : Set S) Q :=
        ((IsLocalization.isPrime_iff_isPrime_disjoint M S₀ Q₀).mp hQ₀.isPrime).2
      have hQp : Q.comap (algebraMap O S) = p := by
        rw [hp, eq_bot_iff]
        intro a ha
        by_contra ha0
        exact hQ_disj.notMem_of_mem_right ha ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0, rfl⟩
      have hQP : Q = P :=
        hfiber_max Q (Ideal.IsPrime.comap _) (hP₀_comap ▸ Ideal.comap_mono hPQ₀) hQp
      have hQ₀P₀ : Q₀ = P₀ := by
        rw [← IsLocalization.map_under M S₀ Q₀]
        exact congrArg (Ideal.map (algebraMap S S₀)) hQP
      exact hQ₀P₀ ▸ hQ₀
    have h2₀ : (2 : ℕ∞) ≤ P₀.height := by
      rw [← WithBot.coe_le_coe, TauCeti.height_eq_ringKrullDim_of_isMaximal (FractionRing O) P₀]
      exact hdim
    have hht_eq : P.height = P₀.height := by
      rw [← hP₀_comap, ← Ideal.under_def]; exact IsLocalization.height_under M P₀
    exact hht_eq ▸ h2₀
  · -- Case 2: `p ≠ ⊥`. Suppose for contradiction `P.height < 2`.
    by_contra! hlt
    have hP1 : P.height = 1 := by
      have hne0 : P.height ≠ 0 := fun h0 ↦ hp <| by
        rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
          Set.mem_singleton_iff] at h0
        rw [← Ideal.comap_bot_of_injective (algebraMap O S)
          (FaithfulSMul.algebraMap_injective O S)]
        exact congrArg (Ideal.comap (algebraMap O S)) h0
      obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (P.height_ne_top Ideal.IsPrime.ne_top')
      rw [← hn] at hlt hne0 ⊢; norm_cast at hlt hne0 ⊢; omega
    -- `P` is both minimal and maximal in the fibre over `p`, hence `{P}` is open in the fibre.
    let e := PrimeSpectrum.preimageHomeomorphFiber O S ⟨p, hp_prime⟩
    let q : PrimeSpectrum (p.Fiber S) := e ⟨⟨P, ‹_›⟩, PrimeSpectrum.ext rfl⟩
    have h_iso (r : PrimeSpectrum (p.Fiber S)) : (r ≤ q → r = q) ∧ (q ≤ r → r = q) := by
      have hle_back (a b : PrimeSpectrum (p.Fiber S)) (hab : a ≤ b) :
          (e.symm a).val ≤ (e.symm b).val :=
        (PrimeSpectrum.preimageOrderIsoFiber O S ⟨p, hp_prime⟩).symm.monotone hab
      have hq_symm : (e.symm q).val = ⟨P, ‹_›⟩ := congrArg Subtype.val (e.symm_apply_apply _)
      constructor
      · intro hrq
        have hle : (e.symm r).val ≤ ⟨P, ‹_›⟩ := hq_symm ▸ hle_back r q hrq
        have h_eq : (e.symm r).val = ⟨P, ‹_›⟩ := by
          by_contra hne
          have hht_lt := Ideal.height_strict_mono_of_isPrime_of_isPrime
            (lt_of_le_of_ne hle fun h ↦ hne (PrimeSpectrum.ext h))
          rw [hP1] at hht_lt
          obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
            ((e.symm r).val.asIdeal.height_ne_top (e.symm r).val.isPrime.ne_top')
          rw [← hm] at hht_lt; norm_cast at hht_lt
          have h0 : (e.symm r).val.asIdeal.height = 0 := by rw [← hm]; norm_cast; omega
          rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot,
            Set.mem_singleton_iff] at h0
          have hr_comap : (e.symm r).val.asIdeal.comap (algebraMap O S) = p :=
            congrArg PrimeSpectrum.asIdeal (e.symm r).property
          exact hp <| by
            rw [← hr_comap, h0, Ideal.comap_bot_of_injective (algebraMap O S)
              (FaithfulSMul.algebraMap_injective O S)]
        exact e.symm.injective (Subtype.ext (h_eq.trans hq_symm.symm))
      · intro hqr
        have hle : ⟨P, ‹_›⟩ ≤ (e.symm r).val := hq_symm ▸ hle_back q r hqr
        have hr_comap : (e.symm r).val.asIdeal.comap (algebraMap O S) = p :=
          congrArg PrimeSpectrum.asIdeal (e.symm r).property
        exact e.symm.injective (Subtype.ext ((PrimeSpectrum.ext
          (hfiber_max _ (e.symm r).val.isPrime hle hr_comap)).trans hq_symm.symm))
    have : IsNoetherianRing (p.Fiber S) :=
      Algebra.FiniteType.isNoetherianRing p.ResidueField (p.Fiber S)
    let Z : Set (PrimeSpectrum (p.Fiber S)) :=
      ⋃ m ∈ (minimalPrimes (p.Fiber S) \ {q.asIdeal}), PrimeSpectrum.zeroLocus (m : Set (p.Fiber S))
    have hZ_closed : IsClosed Z :=
      ((Ideal.finite_minimalPrimes_of_isNoetherianRing (p.Fiber S) ⊥).subset
        Set.sdiff_subset).isClosed_biUnion fun _ _ ↦ PrimeSpectrum.isClosed_zeroLocus _
    have hZ_compl : Zᶜ = {q} := by
      ext r
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff,
        not_exists, Z]
      constructor
      · intro hr
        obtain ⟨m, hm, hmr⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal (p.Fiber S)) ≤ r.asIdeal)
        have hm_eq : m = q.asIdeal := by
          by_contra hm_ne
          exact hr m ⟨hm, hm_ne⟩ ((PrimeSpectrum.mem_zeroLocus _ _).2 hmr)
        exact (h_iso r).2 ((PrimeSpectrum.asIdeal_le_asIdeal q r).mp (by rw [← hm_eq]; exact hmr))
      · rintro rfl m ⟨hm, hm_ne⟩ hmq
        have := hm.1.1
        exact hm_ne (congrArg PrimeSpectrum.asIdeal ((h_iso ⟨m, this⟩).1 hmq))
    have hopen_fiber : IsOpen (X := PrimeSpectrum.comap (algebraMap O S) ⁻¹' {⟨p, hp_prime⟩})
        {⟨⟨P, ‹_›⟩, PrimeSpectrum.ext rfl⟩} := by
      have hopen_q : IsOpen ({q} : Set (PrimeSpectrum (p.Fiber S))) :=
        hZ_compl ▸ hZ_closed.isOpen_compl
      rwa [← Set.image_singleton, e.isOpen_image] at hopen_q
    have : Algebra.QuasiFiniteAt O P :=
      Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber ⟨P, ‹_›⟩ hopen_fiber
    obtain ⟨r, hrP, hr_int, hmul_int⟩ :=
      Algebra.zariskisMainProperty_iff.mp (Algebra.ZariskisMainProperty.of_finiteType (R := O) P)
    have hr0 : r ≠ 0 := fun h ↦ hrP (h ▸ P.zero_mem)
    -- Every element of `FractionRing S` is algebraic over `FractionRing O`.
    let F := FractionRing S
    let ψ : FractionRing O →+* F :=
      IsLocalization.lift (R := O) (M := nonZeroDivisors O) (S := FractionRing O)
        (g := (algebraMap S F).comp (algebraMap O S)) fun d ↦
          IsLocalization.map_units (R := S) F ⟨algebraMap O S d.1, hM (Submonoid.mem_map_of_mem _ d.2)⟩
    let : Algebra (FractionRing O) F := ψ.toAlgebra
    have htower : IsScalarTower O (FractionRing O) F :=
      IsScalarTower.of_algebraMap_eq' (by
        ext a
        exact (IsLocalization.lift_eq (S := FractionRing O) _ a).symm)
    have halg_S : ∀ x : S, IsAlgebraic (FractionRing O) (algebraMap S F x) := by
      intro x
      obtain ⟨m, hm⟩ := hmul_int x
      have hr_intF : IsIntegral (FractionRing O) (algebraMap S F r) :=
        IsIntegral.tower_top (hr_int.map (IsScalarTower.toAlgHom O S F))
      have hrx_intF : IsIntegral (FractionRing O) (algebraMap S F (r ^ m * x)) :=
        IsIntegral.tower_top (hm.map (IsScalarTower.toAlgHom O S F))
      have hr_ne : algebraMap S F r ≠ 0 := by
        simpa using (IsFractionRing.injective S F).ne hr0
      have hdiv : algebraMap S F x =
          algebraMap S F (r ^ m * x) * ((algebraMap S F r) ^ m)⁻¹ := by
        rw [map_mul, map_pow, mul_comm ((algebraMap S F r) ^ m),
          mul_inv_cancel_right₀ (pow_ne_zero m hr_ne)]
      rw [hdiv]
      exact (hrx_intF.mul
        ((IsAlgebraic.inv_iff.mpr (hr_intF.pow m).isAlgebraic).isIntegral)).isAlgebraic
    have halg_F : Algebra.IsAlgebraic (FractionRing O) F := by
      refine ⟨fun z ↦ ?_⟩
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S) z
      rw [div_eq_mul_inv]
      exact ((halg_S a).isIntegral.mul
        ((IsAlgebraic.inv_iff.mpr (halg_S b)).isIntegral)).isAlgebraic
    -- Embed `S₀` into `F` as `(FractionRing O)`-algebras, so `S₀` is algebraic over `FractionRing O`.
    let ι₀ : S₀ →+* F :=
      IsLocalization.lift (R := S) (M := M) (S := S₀) (g := algebraMap S F) fun m ↦
        IsLocalization.map_units (R := S) F ⟨m.1, hM m.2⟩
    have hι₀_inj : Function.Injective ι₀ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨a, m, rfl⟩ := IsLocalization.exists_mk'_eq M x
      simp only [ι₀, IsLocalization.lift_mk'] at hx
      have ha0 : algebraMap S F a = 0 := (mul_eq_zero.mp hx).resolve_right (Units.ne_zero _)
      have ha : a = 0 := IsFractionRing.injective S F (ha0.trans (map_zero _).symm)
      simp [ha]
    have hcomp_alg : ι₀.comp (fractionRingToLocalizationAlg (O := O) (S := S)) = ψ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors O) ?_
      ext a
      dsimp only [RingHom.comp_apply, fractionRingToLocalizationAlg, ψ, ι₀]
      rw [IsLocalization.lift_eq (S := FractionRing O), RingHom.comp_apply,
        IsLocalization.lift_eq (S := S₀), IsLocalization.lift_eq (S := FractionRing O),
        RingHom.comp_apply]
    let ι₀_alg : S₀ →ₐ[FractionRing O] F := ⟨ι₀, fun k ↦ RingHom.congr_fun hcomp_alg k⟩
    have halg_S₀ : Algebra.IsAlgebraic (FractionRing O) S₀ := ⟨fun x ↦ by
      obtain ⟨p₀, hp₀, hpa⟩ := halg_F.isAlgebraic (ι₀_alg x)
      refine ⟨p₀, hp₀, hι₀_inj ?_⟩
      rw [Polynomial.aeval_algHom_apply] at hpa
      simpa [ι₀_alg] using hpa⟩
    have hle0 : ringKrullDim S₀ ≤ 0 := by
      simpa [_root_.trdeg_eq_zero] using TauCeti.ringKrullDim_le_toENat_trdeg (FractionRing O) S₀
    exact absurd (hdim.trans hle0) (by decide)

/-- **Scheme-level codimension ≥ 2 without catenarity**: for an integral scheme `M` locally of
finite type over a Dedekind domain `O`, dominating `Spec O`, with generic fibre of Krull dimension
`≥ 2`, every point `x : M` closed in its fibre `f ⁻¹' {f x}` has `2 ≤ Order.coheight x`. -/
theorem two_le_coheight_of_closed_in_fiber_over_dedekind {O : Type u} [CommRing O]
    [IsDedekindDomain O] {M : Scheme.{u}} [AlgebraicGeometry.IsIntegral M]
    (f : M ⟶ Spec (.of O)) [LocallyOfFiniteType f]
    (hdom : f (genericPoint M) = genericPoint (Spec (.of O)))
    (hdim : 2 ≤ topologicalKrullDim
      (pullback f ((Spec (.of O)).fromSpecStalk (genericPoint (Spec (.of O)))) : Scheme.{u}))
    {x : M} (hx_closed : ∀ y : M, x ⤳ y → f y = f x → y = x) :
    2 ≤ Order.coheight x := by
  classical
  -- Pass to an affine chart `g : Spec S ⟶ M` around `x`.
  obtain ⟨S, g, _, ⟨P, rfl⟩, -⟩ :=
    M.exists_affine_mem_range_and_range_subset (x := x) (U := ⊤) (by simp)
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ f := ⟨_, Spec.map_preimage _⟩
  let : Algebra O S := φ.hom.toAlgebra
  have hFT : Algebra.FiniteType O S :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  have hSpec_nonempty : Nonempty (Spec S) := ⟨P⟩
  have hSpec_int : AlgebraicGeometry.IsIntegral (Spec S) :=
    isIntegral_of_isOpenImmersion g
  have hS_dom : IsDomain S := (affine_isIntegral_iff S).mp hSpec_int
  have hgen_g : g (genericPoint (Spec S)) = genericPoint M :=
    genericPoint_eq_of_isOpenImmersion g
  have : FaithfulSMul O S := (faithfulSMul_iff_algebraMap_injective O S).mpr <| by
    have hgf : Spec.map φ (genericPoint (Spec S)) = genericPoint (Spec (.of O)) := by
      rw [hφ, Scheme.Hom.comp_apply, hgen_g, hdom]
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine] at hgf
    exact (RingHom.injective_iff_ker_eq_bot _).mpr (congrArg PrimeSpectrum.asIdeal hgf)
  -- Show the generic fibre of `Spec S ⟶ Spec O` has Krull dimension ≥ 2.
  let η := genericPoint (Spec (.of O)); let ι := (Spec (.of O)).fromSpecStalk η
  let Xη : Scheme.{u} := pullback f ι
  have hι_range : Set.range ι = {η} := by
    ext y; rw [Scheme.range_fromSpecStalk]
    exact ⟨fun hy ↦ (Specializes.antisymm (genericPoint_specializes y) hy).eq.symm,
      fun hy ↦ hy ▸ specializes_rfl⟩
  have hfst_range : Set.range (pullback.fst f ι) = f ⁻¹' {η} := by rw [Scheme.Pullback.range_fst, hι_range]
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : Xη, pullback.fst f ι ξ₀ = genericPoint M := by
    rw [← Set.mem_range, hfst_range, Set.mem_preimage, Set.mem_singleton_iff]; exact hdom
  have : Nonempty Xη := ⟨ξ₀⟩
  have hXη_irred : IrreducibleSpace Xη := by
    refine { isPreirreducible_univ := ?_, toNonempty := ⟨ξ₀⟩ }
    have hcl : closure {ξ₀} = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
      rw [← specializes_iff_mem_closure,
        ← (pullback.fst f ι).isEmbedding.isInducing.specializes_iff, hξ₀]
      exact genericPoint_specializes _
    rw [← hcl]; exact isPreirreducible_singleton.closure
  let Uη : Scheme.{u} := pullback (pullback.fst f ι) g
  have hUη_nonempty : Nonempty Uη := by
    have hmem : ξ₀ ∈ Set.range (pullback.fst (pullback.fst f ι) g) := by
      rw [Scheme.Pullback.range_fst]; exact ⟨genericPoint (Spec S), hgen_g.trans hξ₀.symm⟩
    obtain ⟨u, -⟩ := hmem; exact ⟨u⟩
  let : Algebra O (Spec (.of O)).functionField :=
    (StructureSheaf.toStalk (CommRingCat.of O) _).hom.toAlgebra
  have : IsFractionRing O (Spec (.of O)).functionField :=
    functionField_isFractionRing_of_affine (.of O)
  let eK_alg : (Spec (.of O)).functionField ≃ₐ[O] FractionRing O :=
    IsLocalization.algEquiv (nonZeroDivisors O) (Spec (.of O)).functionField (FractionRing O)
  let fXη : Xη ⟶ Spec (.of (FractionRing O)) :=
    pullback.snd f ι ≫ Spec.map (RingEquiv.toCommRingCatIso eK_alg.toRingEquiv).inv
  have : LocallyOfFiniteType fXη := inferInstance
  have hdim_Uη : 2 ≤ topologicalKrullDim Uη := by
    have heq := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType
      fXη (pullback.fst (pullback.fst f ι) g).isOpenEmbedding
    exact hdim.trans_eq heq.symm
  let Mloc : Submonoid S := (nonZeroDivisors O).map (algebraMap O S)
  let η₀ : PrimeSpectrum (CommRingCat.of O) := η
  have hsnd_range : Set.range (pullback.snd (pullback.fst f ι) g : Uη → PrimeSpectrum (S : Type u)) =
      PrimeSpectrum.comap φ.hom ⁻¹' {η₀} := by
    have hr := Scheme.Pullback.range_snd (pullback.fst f ι) g
    rw [hfst_range] at hr
    ext (Q : Spec S)
    have hQ := Set.ext_iff.mp hr Q
    change Q ∈ Set.range _ ↔ (Spec.map φ) Q = η
    rw [hφ, Scheme.Hom.comp_apply]
    exact hQ
  have hloc_range : Set.range (PrimeSpectrum.comap (algebraMap (S : Type u) (Localization Mloc))) =
      PrimeSpectrum.comap φ.hom ⁻¹' {η₀} := by
    ext (Q : PrimeSpectrum (S : Type u))
    rw [PrimeSpectrum.localization_comap_range (Localization Mloc) Mloc]
    change Disjoint (Mloc : Set S) Q.asIdeal ↔ PrimeSpectrum.comap φ.hom Q = η₀
    have hη₀ : η₀.asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of O))
    constructor
    · intro hdisj; apply PrimeSpectrum.ext; rw [hη₀, eq_bot_iff]
      intro a ha; by_contra ha0
      exact hdisj.notMem_of_mem_left ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha0, rfl⟩ ha
    · intro hQ; rw [Set.disjoint_iff]
      rintro _ ⟨⟨a, ha, rfl⟩, hxQ⟩
      have ha' : a ∈ Ideal.comap φ.hom Q.asIdeal := hxQ
      have hQbot : Ideal.comap φ.hom Q.asIdeal = ⊥ := (congrArg PrimeSpectrum.asIdeal hQ).trans hη₀
      rw [hQbot, Ideal.mem_bot] at ha'
      exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) ha'
  have hdim_loc : 2 ≤ ringKrullDim (Localization Mloc) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    have h1 := (pullback.snd (pullback.fst f ι) g).isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    have h2 := (PrimeSpectrum.localization_comap_isEmbedding (R := (S : Type u)) (Localization Mloc) Mloc).toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    have h3 := (Homeomorph.setCongr (hsnd_range.trans hloc_range.symm)).isHomeomorph.topologicalKrullDim_eq
    exact hdim_Uη.trans_eq (h1.trans (h3.trans h2.symm))
  have hP_max : ∀ Q : Ideal S, Q.IsPrime → P.asIdeal ≤ Q →
      Q.comap (algebraMap O S) = P.asIdeal.comap (algebraMap O S) → Q = P.asIdeal := by
    intro Q hQ hPQ hQp
    let q : Spec S := ⟨Q, hQ⟩
    have hspec_M : g P ⤳ g q := ((PrimeSpectrum.le_iff_specializes P q).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal P q).mp hPQ)).map g.continuous
    have hfg : f (g q) = f (g P) := by
      change (g ≫ f) q = (g ≫ f) P; rw [← hφ]; exact PrimeSpectrum.ext hQp
    exact congrArg PrimeSpectrum.asIdeal (g.isOpenEmbedding.injective (hx_closed (g q) hspec_M hfg))
  have : P.asIdeal.IsPrime := P.isPrime
  rw [coheight_eq_of_isOpenImmersion g, ← idealHeight_eq_coheight]
  exact two_le_height_of_closed_in_fiber_over_dedekind hdim_loc P.asIdeal hP_max

end Lib.HilbertModularForms.Geometry.Engine
