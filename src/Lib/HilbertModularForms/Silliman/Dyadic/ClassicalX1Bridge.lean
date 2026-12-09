module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1Input
import Lib.HilbertModularForms.Silliman.Dyadic.CurvePrimeContradiction
import Lib.HilbertModularForms.Silliman.Dyadic.FrobVerschiebungEisenstein
import Lib.HilbertModularForms.Silliman.Dyadic.IgusaCoverIrred
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Classical `X₁(M')_O` and `Ig(2^b)` Irreducibility and Cusp Prime Equality

From `ClassicalX1Datum`, proves:
1. `integralClosure_properties`: `A = integralClosure A₀ L` is a Noetherian integrally closed
   domain with fraction field `L`.
2. `height_eq_one_of_comap_span_ϖ`: any prime `𝔓` of `A` lying over `(ϖ) A₀` has `𝔓.height = 1`.
3. `cusp_primes_eq_of_classicalX1`: via `FrobVerschiebungEisenstein` + `IgusaCoverIrred`, `Ig` and
   `U_Ig` are irreducible, forcing `𝔓_∞ = 𝔓_{γ·∞}` in `A`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open AlgebraicGeometry CategoryTheory Complex IsLocalRing PrimeSpectrum TopologicalSpace
open scoped nonZeroDivisors TensorProduct

section BridgeProof

theorem integralClosure_properties
    (O A₀ L : Type) [CommRing O] [IsDomain O] (ιK : FractionRing O →+* ℂ)
    [CommRing A₀] [IsDomain A₀] [IsNoetherianRing A₀] [IsIntegrallyClosed A₀]
    [Algebra O A₀] [FaithfulSMul O A₀] [Field L] [Algebra A₀ L] [Algebra (FractionRing A₀) L]
    [IsScalarTower A₀ (FractionRing A₀) L] [FiniteDimensional (FractionRing A₀) L] :
    IsNoetherianRing (integralClosure A₀ L) ∧
    IsIntegrallyClosed (integralClosure A₀ L) ∧
    IsFractionRing (integralClosure A₀ L) L := by
  have hcharO : CharZero O := ⟨fun a b h ↦ Nat.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg (ιK.comp (algebraMap O (FractionRing O))) h)⟩
  have hcharK : CharZero (FractionRing O) :=
    ⟨fun a b h ↦ Nat.cast_injective (R := ℂ) (by simpa only [map_natCast] using congrArg ιK h)⟩
  have : CharZero A₀ := ⟨fun a b h ↦ Nat.cast_injective (R := O) <|
    FaithfulSMul.algebraMap_injective O A₀ <| by simpa only [map_natCast] using h⟩
  have : CharZero (FractionRing A₀) := ⟨fun a b h ↦ Nat.cast_injective (R := A₀) <|
    IsFractionRing.injective A₀ (FractionRing A₀) <| by simpa only [map_natCast] using h⟩
  have hN : IsNoetherianRing (integralClosure A₀ L) :=
    integralClosure.isNoetherianRing (A := A₀) (K := FractionRing A₀) (L := L)
  have hF : IsFractionRing (integralClosure A₀ L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension A₀ (FractionRing A₀) L
      (integralClosure A₀ L)
  have hIC : IsIntegrallyClosed (integralClosure A₀ L) :=
    (isIntegrallyClosed_iff L).mpr fun {x} hx ↦
      ⟨IsIntegralClosure.mk' (integralClosure A₀ L) x (isIntegral_trans (R := A₀) _ hx),
        IsIntegralClosure.algebraMap_mk' _ _ _⟩
  exact ⟨hN, hIC, hF⟩

theorem height_eq_one_of_comap_span_ϖ
    {O A₀ L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    [CommRing A₀] [IsDomain A₀] [IsNoetherianRing A₀] [Algebra O A₀] [FaithfulSMul O A₀]
    (hA₀_dom : IsDomain (A₀ ⧸ Ideal.span {algebraMap O A₀ ϖ}))
    [Field L] [Algebra A₀ L] [FaithfulSMul A₀ L]
    {𝔓 : Ideal (integralClosure A₀ L)} (h𝔓 : 𝔓.IsPrime)
    (hcomap : 𝔓.comap (algebraMap A₀ (integralClosure A₀ L)) = Ideal.span {algebraMap O A₀ ϖ}) :
    𝔓.height = 1 := by
  let A := integralClosure A₀ L
  let p₀ : Ideal A₀ := Ideal.span {algebraMap O A₀ ϖ}
  have hp₀_prime : p₀.IsPrime := by
    let _ := hA₀_dom
    rw [← Ideal.mk_ker (I := p₀)]
    exact RingHom.ker_isPrime (Ideal.Quotient.mk p₀)
  have hϖA₀_ne : algebraMap O A₀ ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (FaithfulSMul.algebraMap_injective O A₀ (h0.trans (map_zero _).symm))
  have hp₀_min : p₀ ∈ p₀.minimalPrimes :=
    ⟨⟨hp₀_prime, le_rfl⟩, fun _ hq _ ↦ hq.2⟩
  have hp₀_le1 : p₀.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes p₀ p₀ hp₀_min
  have hA₀A_inj : Function.Injective (algebraMap A₀ A) := fun x y h ↦
    FaithfulSMul.algebraMap_injective A₀ L <| by
      rw [IsScalarTower.algebraMap_apply A₀ A L x, IsScalarTower.algebraMap_apply A₀ A L y, h]
  have h𝔓_ne : 𝔓 ≠ ⊥ := by
    intro hbot
    have hmem : algebraMap A₀ A (algebraMap O A₀ ϖ) ∈ 𝔓 :=
      Ideal.mem_comap.mp (hcomap ▸ Ideal.subset_span rfl)
    have h0 : algebraMap A₀ A (algebraMap O A₀ ϖ) = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    exact hϖA₀_ne (hA₀A_inj (h0.trans (map_zero _).symm))
  have hle1 : 𝔓.height ≤ 1 := by
    refine Ideal.height_le_iff.mpr fun 𝔔 h𝔔 hlt ↦ ?_
    have hlt0 : 𝔔.under A₀ < p₀ := by
      have hp0_eq : p₀ = 𝔓.under A₀ := hcomap.symm
      rw [hp0_eq]
      exact Ideal.IsIntegral.under_lt_under hlt
    have h𝔔0_prime : (𝔔.under A₀).IsPrime := h𝔔.under A₀
    have hadd1 : (𝔔.under A₀).height + 1 ≤ 1 :=
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt0).trans hp₀_le1
    have h𝔔0_bot : 𝔔.under A₀ = ⊥ := by
      by_contra hne
      have hpos := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal A₀)) (J := 𝔔.under A₀)
        (bot_lt_iff_ne_bot.mpr hne)
      rw [Ideal.height_bot, zero_add] at hpos
      have h2 : (2 : ℕ∞) ≤ 1 := by
        calc (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ (𝔔.under A₀).height + 1 := add_le_add_left hpos 1
          _ ≤ 1 := hadd1
      exact absurd h2 (by decide)
    have h𝔔_bot : 𝔔 = ⊥ := Ideal.eq_bot_of_under_eq_bot h𝔔0_bot
    rw [h𝔔_bot]; simp
  have hge1 : 1 ≤ 𝔓.height := by
    have hpos := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal A)) (J := 𝔓)
      (bot_lt_iff_ne_bot.mpr h𝔓_ne)
    rw [Ideal.height_bot, zero_add] at hpos
    exact hpos
  exact le_antisymm hle1 hge1

private lemma specializes_genericPoint' {X : Type*} [TopologicalSpace X] [QuasiSober X]
    [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (IsIrreducible.isGenericPoint_genericPoint
    (IrreducibleSpace.isIrreducible_univ (X := X)) isClosed_univ).specializes (Set.mem_univ x)

private lemma primeSpectrum_le_of_specializes {R : Type*} [CommRing R]
    {p q : PrimeSpectrum R} (hsp : p ⤳ q) : p.asIdeal ≤ q.asIdeal := by
  intro x hx
  by_contra hxnot
  have hmem : q ∈ (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum R)) := hxnot
  exact (hsp.mem_open (PrimeSpectrum.basicOpen x).isOpen hmem) hx

private lemma minimalPrime_eq_of_isDomain_localization
    {R : Type*} [CommRing R] {P Q₁ Q₂ : Ideal R}
    [P.IsPrime] [Q₁.IsPrime] [Q₂.IsPrime]
    (hQ₁P : Q₁ ≤ P) (hQ₂P : Q₂ ≤ P)
    (hQ₁_min : Q₁ ∈ minimalPrimes R) (hQ₂_min : Q₂ ∈ minimalPrimes R)
    (hdom : IsDomain (Localization.AtPrime P)) :
    Q₁ = Q₂ := by
  let Q₀ : Ideal R := Ideal.comap (algebraMap R (Localization.AtPrime P)) ⊥
  have hQ₀_prime : Q₀.IsPrime := (inferInstance : (⊥ : Ideal (Localization.AtPrime P)).IsPrime).comap _
  have hQ₀_le : ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → Q₀ ≤ Q := by
    intro Q hQ hQP x hx
    obtain ⟨⟨s, hs⟩, hsx⟩ :=
      (IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) x).mp
        (Ideal.mem_bot.mp hx)
    have hmem : s * x ∈ Q := by rw [hsx]; exact Q.zero_mem
    rcases hQ.mem_or_mem hmem with hsQ | hxQ
    · exact absurd (hQP hsQ) hs
    · exact hxQ
  have h1 : Q₀ = Q₁ :=
    le_antisymm (hQ₀_le Q₁ inferInstance hQ₁P)
      (hQ₁_min.2 ⟨hQ₀_prime, bot_le⟩ (hQ₀_le Q₁ inferInstance hQ₁P))
  have h2 : Q₀ = Q₂ :=
    le_antisymm (hQ₀_le Q₂ inferInstance hQ₂P)
      (hQ₂_min.2 ⟨hQ₀_prime, bot_le⟩ (hQ₀_le Q₂ inferInstance hQ₂P))
  exact h1.symm.trans h2

/-- From `ClassicalX1Datum`, proves `𝔓_∞ = 𝔓_{γ·∞}` in `A = integralClosure A₀ L` via
`FrobVerschiebungEisenstein` + `IgusaCoverIrred`. -/
theorem cusp_primes_eq_of_classicalX1
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
    [Module.Finite ℤ_[2] O] [IsAdicComplete (maximalIdeal O) O]
    {ϖ : O} {hϖ : Irreducible ϖ} {ιK : FractionRing O →+* ℂ}
    {b M' : ℕ} {hb : 1 ≤ b} {hM'5 : 5 ≤ M'} {hM'odd : Odd M'}
    {ζN : O} {hζN : IsPrimitiveRoot ζN (2 ^ b * M')}
    (Dcl : ClassicalX1Datum O ϖ hϖ ιK b M' hb hM'5 hM'odd ζN hζN) :
    Ideal.comap Dcl.qInf (Ideal.span {PowerSeries.C ϖ}) =
      Ideal.comap Dcl.qGam (Ideal.span {PowerSeries.C ϖ}) := by
  classical
  let A := integralClosure Dcl.A₀ Dcl.L
  have _ : FaithfulSMul Dcl.A₀ Dcl.L := FaithfulSMul.trans Dcl.A₀ (FractionRing Dcl.A₀) Dcl.L
  have hHb := frob_twisted_verschiebung_eisenstein Dcl.h_ss Dcl.hh0 Dcl.hh1 Dcl.V_seq
    Dcl.hV0 Dcl.hV1 Dcl.hV2 (b - 1)
  have h1d : 1 ≤ 2 ^ (b - 1) := Nat.one_le_two_pow
  obtain ⟨huniq_ss, hdom_ss⟩ :=
    unique_fiber_and_isDomain_stalk_of_affine_chart Dcl.π_Ig Dcl.V_ss Dcl.W_ss
      Dcl.hcomm_ss Dcl.hpre_ss Dcl.x₀ Dcl.hx₀ Dcl.k_ss h1d
      (frobTwistSeries Dcl.h_ss Dcl.V_seq (b - 1)) hHb.1 hHb.2.1 hHb.2.2 Dcl.e_ss
  have hstalks : ∀ y : Dcl.Ig, IsDomain (Dcl.Ig.presheaf.stalk y) := fun y ↦ by
    by_cases hy : Dcl.π_Ig.base y = Dcl.x_ss
    · exact hdom_ss y hy
    · exact Dcl.hstalks_away y hy
  have hirr_Ig : IrreducibleSpace Dcl.Ig :=
    irreducibleSpace_of_domain_stalks_and_unique_fiber Dcl.π_Ig Dcl.x_ss huniq_ss hstalks Dcl.hdom
  have hirr_U : IrreducibleSpace ↥(Dcl.U_Ig : Scheme.{0}) := by
    have hU_pre : IsPreirreducible (Dcl.U_Ig : Set Dcl.Ig) := fun u v hu hv hnu hnv ↦ by
      obtain ⟨x, -, hxu, hxv⟩ := (IrreducibleSpace.isIrreducible_univ (X := Dcl.Ig)).isPreirreducible
        (u ∩ Dcl.U_Ig) (v ∩ Dcl.U_Ig) (hu.inter Dcl.U_Ig.is_open') (hv.inter Dcl.U_Ig.is_open')
        (by obtain ⟨x, hxU, hxu⟩ := hnu; exact ⟨x, trivial, hxu, hxU⟩)
        (by obtain ⟨x, hxU, hxv⟩ := hnv; exact ⟨x, trivial, hxv, hxU⟩)
      exact ⟨x, hxu.2, hxu.1, hxv.1⟩
    have hpre_U : PreirreducibleSpace ↥(Dcl.U_Ig : Scheme.{0}) :=
      ⟨fun u v hu hv hnu hnv ↦ by
        obtain ⟨_, -, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩ := hU_pre
          (Subtype.val '' u) (Subtype.val '' v)
          (Dcl.U_Ig.isOpenEmbedding.isOpen_iff_image_isOpen.mp hu)
          (Dcl.U_Ig.isOpenEmbedding.isOpen_iff_image_isOpen.mp hv)
          (by obtain ⟨a, ha⟩ := hnu; exact ⟨a.1, a.2, a, ha.2, rfl⟩)
          (by obtain ⟨b, hb⟩ := hnv; exact ⟨b.1, b.2, b, hb.2, rfl⟩)
        exact ⟨a, trivial, ha, Subtype.ext hab.symm ▸ hb⟩⟩
    exact @IrreducibleSpace.mk _ _ hpre_U ⟨Dcl.yInf⟩
  let η_U : ↥(Dcl.U_Ig : Scheme.{0}) := genericPoint ↥(Dcl.U_Ig : Scheme.{0})
  have hη_eq : Dcl.U_Ig.ι.base η_U = genericPoint Dcl.Ig := by
    have hmem_U : genericPoint Dcl.Ig ∈ (Dcl.U_Ig : Set Dcl.Ig) := by
      by_contra hnot
      have hcl : closure {genericPoint Dcl.Ig} ⊆ (Dcl.U_Ig : Set Dcl.Ig)ᶜ :=
        (isClosed_compl_iff.mpr Dcl.U_Ig.is_open').closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hnot)
      have huniv : closure {genericPoint Dcl.Ig} = Set.univ :=
        IsIrreducible.isGenericPoint_genericPoint
          (IrreducibleSpace.isIrreducible_univ (X := Dcl.Ig)) isClosed_univ
      rw [huniv] at hcl
      exact absurd (hcl (Set.mem_univ Dcl.yInf.1)) (not_not.mpr Dcl.yInf.2)
    let z : ↥(Dcl.U_Ig : Scheme.{0}) := ⟨genericPoint Dcl.Ig, hmem_U⟩
    have hz_eq : Dcl.U_Ig.ι.base z = genericPoint Dcl.Ig := rfl
    have hsp1 : Dcl.U_Ig.ι.base η_U ⤳ Dcl.U_Ig.ι.base z :=
      (specializes_genericPoint' z).map Dcl.U_Ig.ι.continuous
    rw [hz_eq] at hsp1
    have hsp2 : genericPoint Dcl.Ig ⤳ Dcl.U_Ig.ι.base η_U :=
      specializes_genericPoint' _
    exact (hsp1.antisymm hsp2).eq
  let Iϖ : Ideal A := Ideal.span {algebraMap Dcl.A₀ A (algebraMap O Dcl.A₀ ϖ)}
  let A_k := A ⧸ Iϖ
  let A₀_k := Dcl.A₀ ⧸ Ideal.span {algebraMap O Dcl.A₀ ϖ}
  let f₀_k : A₀_k →+* A_k := Ideal.quotientMap _ (algebraMap Dcl.A₀ A) fun x hx ↦ by
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [Ideal.mem_comap, map_mul, Ideal.mem_span_singleton]
    exact ⟨algebraMap Dcl.A₀ A r, rfl⟩
  let _ : Algebra A₀_k A_k := f₀_k.toAlgebra
  have _ : IsDomain A₀_k := Dcl.A₀_k_dom
  have hint_k : Algebra.IsIntegral A₀_k A_k := by
    constructor
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨p, hp_monic, hpx⟩ := (Algebra.IsIntegral.isIntegral (R := Dcl.A₀) x)
    refine ⟨p.map (Ideal.Quotient.mk _), hp_monic.map _, ?_⟩
    change Polynomial.eval₂ f₀_k (Ideal.Quotient.mk Iϖ x) (p.map (Ideal.Quotient.mk _)) = 0
    rw [Polynomial.eval₂_map, Ideal.quotientMap_comp_mk, ← Polynomial.hom_eval₂, hpx, map_zero]
  let P_Ig : Ideal A_k := (Dcl.ι_Ig.base η_U).asIdeal
  have hP_Ig_prime : P_Ig.IsPrime := (Dcl.ι_Ig.base η_U).isPrime
  have hP_Ig_comap : P_Ig.comap f₀_k = ⊥ := by
    have hη_Ig : (Dcl.U_Ig.ι ≫ Dcl.π_Ig).base η_U = genericPoint Dcl.X₀_k := by
      change Dcl.π_Ig.base (Dcl.U_Ig.ι.base η_U) = genericPoint Dcl.X₀_k
      rw [hη_eq]
      have huniv_mem : (Set.univ : Set Dcl.Ig) ∈ irreducibleComponents (Dcl.Ig : Type _) :=
        ⟨IrreducibleSpace.isIrreducible_univ (X := Dcl.Ig), fun _ _ _ ↦ Set.subset_univ _⟩
      obtain ⟨η', -, hη'eq⟩ := Dcl.hdom Set.univ huniv_mem
      have hsp1 : Dcl.π_Ig.base (genericPoint Dcl.Ig) ⤳ Dcl.π_Ig.base η' :=
        (specializes_genericPoint' η').map Dcl.π_Ig.continuous
      rw [hη'eq] at hsp1
      have hsp2 : genericPoint Dcl.X₀_k ⤳ Dcl.π_Ig.base (genericPoint Dcl.Ig) :=
        specializes_genericPoint' _
      exact (hsp1.antisymm hsp2).eq
    have h1 := congrArg (fun φ : (Dcl.U_Ig : Scheme.{0}) ⟶ Dcl.X₀_k ↦ φ.base η_U) Dcl.hcomm_Ig
    rw [hη_Ig] at h1
    let q : Spec (.of A₀_k) :=
      (Spec.map (CommRingCat.ofHom f₀_k)).base (Dcl.ι_Ig.base η_U)
    have hq_eq : Dcl.V₀_k.base q = genericPoint Dcl.X₀_k := by
      simpa [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.comp_apply, q] using h1
    let η₀ : Spec (.of A₀_k) := genericPoint ↥(Spec (.of A₀_k))
    have hsp_r : η₀ ⤳ q := specializes_genericPoint' q
    have hsp1 : Dcl.V₀_k.base η₀ ⤳ Dcl.V₀_k.base q := hsp_r.map Dcl.V₀_k.continuous
    rw [hq_eq] at hsp1
    have hsp2 : genericPoint Dcl.X₀_k ⤳ Dcl.V₀_k.base η₀ :=
      specializes_genericPoint' _
    have hVη₀ : Dcl.V₀_k.base η₀ = genericPoint Dcl.X₀_k := (hsp1.antisymm hsp2).eq
    have hqη₀ : q = η₀ := Dcl.V₀_k_open.base_open.injective (hq_eq.trans hVη₀.symm)
    have hη₀_bot : η₀.asIdeal = ⊥ := congrArg PrimeSpectrum.asIdeal (genericPoint_eq_bot_of_affine (.of A₀_k))
    exact (congrArg PrimeSpectrum.asIdeal hqη₀).trans hη₀_bot
  have hP_Ig_min : P_Ig ∈ minimalPrimes A_k := by
    refine ⟨⟨hP_Ig_prime, bot_le⟩, fun Q ⟨hQ_prime, _⟩ hQP ↦ ?_⟩
    by_contra hnot
    have hlt : Q < P_Ig := lt_of_le_of_ne hQP fun heq ↦ hnot (heq ▸ le_rfl)
    have hlt_comap : Q.under A₀_k < P_Ig.under A₀_k := Ideal.IsIntegral.under_lt_under hlt
    change Q.comap f₀_k < P_Ig.comap f₀_k at hlt_comap
    rw [hP_Ig_comap] at hlt_comap
    exact not_lt_of_ge bot_le hlt_comap
  have hCϖ_prime : (Ideal.span {PowerSeries.C ϖ} : Ideal (PowerSeries O)).IsPrime :=
    isPrime_span_C_uniformizer hϖ
  let 𝔓Inf : Ideal A := Ideal.comap Dcl.qInf (Ideal.span {PowerSeries.C ϖ})
  let 𝔓Gam : Ideal A := Ideal.comap Dcl.qGam (Ideal.span {PowerSeries.C ϖ})
  have h𝔓Inf_prime : 𝔓Inf.IsPrime := hCϖ_prime.comap Dcl.qInf
  have h𝔓Gam_prime : 𝔓Gam.IsPrime := hCϖ_prime.comap Dcl.qGam
  have h𝔓Inf_ht1 : 𝔓Inf.height = 1 :=
    height_eq_one_of_comap_span_ϖ hϖ Dcl.A₀_k_dom h𝔓Inf_prime Dcl.h𝔓Inf_comap
  have h𝔓Gam_ht1 : 𝔓Gam.height = 1 :=
    height_eq_one_of_comap_span_ϖ hϖ Dcl.A₀_k_dom h𝔓Gam_prime Dcl.h𝔓Gam_comap
  have hIϖ_Inf : Iϖ ≤ 𝔓Inf := by
    rw [Ideal.span_singleton_le_iff_mem]
    change Dcl.qInf (algebraMap Dcl.A₀ A (algebraMap O Dcl.A₀ ϖ)) ∈ Ideal.span {PowerSeries.C ϖ}
    rw [Dcl.hqInf_ϖ]; exact Ideal.subset_span rfl
  have hIϖ_Gam : Iϖ ≤ 𝔓Gam := by
    rw [Ideal.span_singleton_le_iff_mem]
    change Dcl.qGam (algebraMap Dcl.A₀ A (algebraMap O Dcl.A₀ ϖ)) ∈ Ideal.span {PowerSeries.C ϖ}
    rw [Dcl.hqGam_ϖ]; exact Ideal.subset_span rfl
  have hmk_min (𝔓 : Ideal A) (h𝔓_prime : 𝔓.IsPrime) (hIϖ_le : Iϖ ≤ 𝔓)
      (hht1 : 𝔓.height = 1) :
      (𝔓.map (Ideal.Quotient.mk Iϖ)).IsPrime ∧
        𝔓.map (Ideal.Quotient.mk Iϖ) ∈ minimalPrimes A_k := by
    have hP_prime : (𝔓.map (Ideal.Quotient.mk Iϖ)).IsPrime := by
      refine ⟨fun htop ↦ h𝔓_prime.ne_top ?_, fun {x y} hxy ↦ ?_⟩
      · have h1 : (1 : A_k) ∈ 𝔓.map (Ideal.Quotient.mk Iϖ) := htop ▸ Submodule.mem_top
        obtain ⟨a, ha, ha1⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp h1
        have hsub : (1 : A) - a ∈ Iϖ := Ideal.Quotient.eq.mp (by simpa using ha1.symm)
        exact eq_top_iff.mpr fun x _ ↦ by
          rw [← mul_one x]; exact 𝔓.mul_mem_left x (by simpa using 𝔓.add_mem (hIϖ_le hsub) ha)
      · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        obtain ⟨c, hc, hcab⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hxy
        have hsub : a * b - c ∈ Iϖ := Ideal.Quotient.eq.mp (by simpa using hcab.symm)
        have hab_mem : a * b ∈ 𝔓 := by simpa using 𝔓.add_mem (hIϖ_le hsub) hc
        rcases h𝔓_prime.mem_or_mem hab_mem with ha | hb
        · exact Or.inl (Ideal.mem_map_of_mem _ ha)
        · exact Or.inr (Ideal.mem_map_of_mem _ hb)
    refine ⟨hP_prime, ⟨⟨hP_prime, bot_le⟩, fun Q ⟨hQ_prime, _⟩ hQP ↦ ?_⟩⟩
    let Q' : Ideal A := Q.comap (Ideal.Quotient.mk Iϖ)
    have hQ'_prime : Q'.IsPrime := hQ_prime.comap _
    have hIϖ_Q' : Iϖ ≤ Q' := fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]; exact Q.zero_mem
    have hQ'_le : Q' ≤ 𝔓 := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp (hQP hx)
      have hsub : x - y ∈ Iϖ := Ideal.Quotient.eq.mp hyx.symm
      simpa using 𝔓.add_mem (hIϖ_le hsub) hy
    have hϖA_ne : algebraMap Dcl.A₀ A (algebraMap O Dcl.A₀ ϖ) ≠ 0 := fun h0 ↦ by
      have h0L := congrArg (algebraMap A Dcl.L) h0
      rw [← IsScalarTower.algebraMap_apply Dcl.A₀ A Dcl.L, map_zero] at h0L
      exact hϖ.ne_zero (FaithfulSMul.algebraMap_injective O Dcl.A₀
        (FaithfulSMul.algebraMap_injective Dcl.A₀ Dcl.L
          ((h0L.trans (map_zero (algebraMap Dcl.A₀ Dcl.L)).symm).trans
            (congrArg (algebraMap Dcl.A₀ Dcl.L) (map_zero (algebraMap O Dcl.A₀)).symm))))
    have hQ'_ne : Q' ≠ ⊥ := fun hbot ↦
      hϖA_ne (Ideal.mem_bot.mp (hbot ▸ hIϖ_Q' (Ideal.subset_span rfl)))
    have hQ'_eq : Q' = 𝔓 := by
      by_contra hne
      have hlt : Q' < 𝔓 := lt_of_le_of_ne hQ'_le hne
      have h1 : Q'.height + 1 ≤ 1 := hht1 ▸ Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have hpos := Ideal.height_add_one_le_of_lt_of_isPrime (I := (⊥ : Ideal A)) (J := Q')
        (bot_lt_iff_ne_bot.mpr hQ'_ne)
      rw [Ideal.height_bot, zero_add] at hpos
      have h2 : (2 : ℕ∞) ≤ 1 := by
        calc (2 : ℕ∞) = 1 + 1 := rfl
          _ ≤ Q'.height + 1 := add_le_add_left hpos 1
          _ ≤ 1 := h1
      exact absurd h2 (by decide)
    have hmap : Q'.map (Ideal.Quotient.mk Iϖ) = 𝔓.map (Ideal.Quotient.mk Iϖ) := by rw [hQ'_eq]
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
    exact hmap.symm.le
  obtain ⟨hInf_k_prime, hInf_k_min⟩ := hmk_min 𝔓Inf h𝔓Inf_prime hIϖ_Inf h𝔓Inf_ht1
  obtain ⟨hGam_k_prime, hGam_k_min⟩ := hmk_min 𝔓Gam h𝔓Gam_prime hIϖ_Gam h𝔓Gam_ht1
  have hP_le_yInf : P_Ig ≤ (Dcl.ι_Ig.base Dcl.yInf).asIdeal :=
    primeSpectrum_le_of_specializes
      ((@specializes_genericPoint' ↥(Dcl.U_Ig : Scheme.{0}) _ _ hirr_U Dcl.yInf).map
        Dcl.ι_Ig.continuous)
  have hP_le_yGam : P_Ig ≤ (Dcl.ι_Ig.base Dcl.yGam).asIdeal :=
    primeSpectrum_le_of_specializes
      ((@specializes_genericPoint' ↥(Dcl.U_Ig : Scheme.{0}) _ _ hirr_U Dcl.yGam).map
        Dcl.ι_Ig.continuous)
  have heq_Inf : P_Ig = 𝔓Inf.map (Ideal.Quotient.mk Iϖ) := by
    let _ := (Dcl.ι_Ig.base Dcl.yInf).isPrime
    exact minimalPrime_eq_of_isDomain_localization hP_le_yInf Dcl.hyInf_le hP_Ig_min hInf_k_min
      Dcl.hyInf_dom
  have heq_Gam : P_Ig = 𝔓Gam.map (Ideal.Quotient.mk Iϖ) := by
    let _ := (Dcl.ι_Ig.base Dcl.yGam).isPrime
    exact minimalPrime_eq_of_isDomain_localization hP_le_yGam Dcl.hyGam_le hP_Ig_min hGam_k_min
      Dcl.hyGam_dom
  have hmap_eq : 𝔓Inf.map (Ideal.Quotient.mk Iϖ) = 𝔓Gam.map (Ideal.Quotient.mk Iϖ) :=
    heq_Inf.symm.trans heq_Gam
  have hcomap_eq := congrArg (Ideal.comap (Ideal.Quotient.mk Iϖ)) hmap_eq
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    sup_eq_left.mpr hIϖ_Inf, sup_eq_left.mpr hIϖ_Gam] at hcomap_eq
  exact hcomap_eq

end BridgeProof

end Lib.HilbertModularForms.Silliman.Dyadic
