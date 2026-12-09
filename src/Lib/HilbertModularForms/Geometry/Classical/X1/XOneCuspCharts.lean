module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateNormalForm
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.Smooth.Regular

/-!
# Cusp Charts on `X₁(M')_O`: Regularity and Weierstrass Invariants

Defines the three polynomial cusp bases `cuspBase₁`, `cuspBase₂`, `cuspBase₃` and curves
`cuspCurve₁`, `cuspCurve₂`, `cuspCurve₃`, and proves local regularity, Krull dimension `∈ [1, 2]`,
`IsRegularRing` & `CharZero` for the cusp divisor quotients, and `c₄`, `c₆`, `Δ` unit conditions.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti Polynomial

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- First cusp chart polynomial base `O[t][1 / (t² + 11t - 1)]` (for `t = 0`, width `5`). -/
abbrev cuspBase₁ (O : Type) [CommRing O] : Type :=
  Localization.Away (Polynomial.X ^ 2 + 11 * Polynomial.X - 1 : Polynomial O)

/-- Second cusp chart polynomial base `O[t][1 / t]` (for `t² + 11t - 1 = 0`, width `1`). -/
abbrev cuspBase₂ (O : Type) [CommRing O] : Type :=
  Localization.Away (Polynomial.X : Polynomial O)

/-- Third cusp chart polynomial base `O[s][1 / (1 + 11s - s²)]` (for `s = t⁻¹ = 0`, width `5`). -/
abbrev cuspBase₃ (O : Type) [CommRing O] : Type :=
  Localization.Away (1 + 11 * Polynomial.X - Polynomial.X ^ 2 : Polynomial O)

def cuspParam₁ (O : Type) [CommRing O] : cuspBase₁ O := algebraMap (Polynomial O) (cuspBase₁ O) Polynomial.X

def cuspParam₂ (O : Type) [CommRing O] : cuspBase₂ O :=
  algebraMap (Polynomial O) (cuspBase₂ O) (Polynomial.X ^ 2 + 11 * Polynomial.X - 1)

def cuspParam₃ (O : Type) [CommRing O] : cuspBase₃ O := algebraMap (Polynomial O) (cuspBase₃ O) Polynomial.X

def cuspCurve₁ (O : Type) [CommRing O] : WeierstrassCurve (cuspBase₁ O) :=
  WeierstrassCurve.tateNormalForm (1 + cuspParam₁ O) (cuspParam₁ O)

def cuspCurve₂ (O : Type) [CommRing O] : WeierstrassCurve (cuspBase₂ O) :=
  WeierstrassCurve.tateNormalForm (1 + algebraMap (Polynomial O) (cuspBase₂ O) Polynomial.X)
    (algebraMap (Polynomial O) (cuspBase₂ O) Polynomial.X)

def cuspCurve₃ (O : Type) [CommRing O] : WeierstrassCurve (cuspBase₃ O) :=
  ⟨cuspParam₃ O + 1, cuspParam₃ O, cuspParam₃ O ^ 2, 0, 0⟩

lemma isRegularRing_polynomial {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] :
    IsRegularRing (Polynomial O) := by
  have hsm : Algebra.IsStandardSmoothOfRelativeDimension 1 O (Polynomial O) := by
    have hmv : Algebra.IsStandardSmoothOfRelativeDimension 1 O (MvPolynomial (Fin 1) O) :=
      Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin
    exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv 1
      ((MvPolynomial.finSuccEquiv O 0).trans
        (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv O (Fin 0))))
  have _ : Algebra.IsStandardSmooth O (Polynomial O) := hsm.isStandardSmooth
  have _ : Algebra.Smooth O (Polynomial O) := inferInstance
  exact @TauCeti.IsRegularRing.of_smooth O (Polynomial O) _ _ _ _ inferInstance

lemma ringKrullDim_polynomial_le_two {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : ringKrullDim (Polynomial O) ≤ 2 := by
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, IsDiscreteValuationRing.ringKrullDim_eq_one O]
  norm_num

lemma cusp_atPrime_regular_dim {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing R] [IsDomain R] [Algebra (Polynomial O) R] (r : Polynomial O) [IsLocalization.Away r R]
    (𝔭 : Ideal R) [𝔭.IsPrime] {f : R} (hf_mem : f ∈ 𝔭) (hf0 : f ≠ 0) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧ ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 := by
  have _ : IsRegularRing (Polynomial O) := isRegularRing_polynomial
  have _ : IsRegularRing R := TauCeti.IsRegularRing.of_isLocalization (.powers r) R
  refine ⟨IsRegularRing.isRegularLocalRing_localization 𝔭, ?_, ?_⟩
  · let A := Localization.AtPrime 𝔭
    have _ : IsDomain A := IsLocalization.isDomain_localization 𝔭.primeCompl_le_nonZeroDivisors
    let p₀ : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    let p₁ : PrimeSpectrum A := ⟨IsLocalRing.maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
    have hlt : p₀ < p₁ := by
      change (⊥ : Ideal A) < IsLocalRing.maximalIdeal A
      rw [bot_lt_iff_ne_bot]; intro hbot
      have hfA : algebraMap R A f ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 f).mpr hf_mem
      rw [hbot, Ideal.mem_bot] at hfA
      exact hf0 (IsLocalization.injective A 𝔭.primeCompl_le_nonZeroDivisors (hfA.trans (map_zero _).symm))
    exact Order.one_le_krullDim_iff.mpr ⟨p₀, p₁, hlt⟩
  · have hm1 : StrictMono (PrimeSpectrum.comap (algebraMap R (Localization.AtPrime 𝔭))) :=
      fun p q hpq ↦ lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun h ↦ hpq.ne <| by
        have hsub : (⟨p.asIdeal, p.isPrime⟩ : {I : Ideal _ // I.IsPrime}) = ⟨q.asIdeal, q.isPrime⟩ :=
          (IsLocalization.orderIsoOfPrime 𝔭.primeCompl (Localization.AtPrime 𝔭)).injective
            (Subtype.ext (congrArg PrimeSpectrum.asIdeal h))
        exact PrimeSpectrum.ext (Subtype.ext_iff.mp hsub)
    have hm2 : StrictMono (PrimeSpectrum.comap (algebraMap (Polynomial O) R)) :=
      fun p q hpq ↦ lt_of_le_of_ne (Ideal.comap_mono hpq.le) fun h ↦ hpq.ne <| by
        have hsub : (⟨p.asIdeal, p.isPrime⟩ : {I : Ideal _ // I.IsPrime}) = ⟨q.asIdeal, q.isPrime⟩ :=
          (IsLocalization.orderIsoOfPrime (Submonoid.powers r) R).injective
            (Subtype.ext (congrArg PrimeSpectrum.asIdeal h))
        exact PrimeSpectrum.ext (Subtype.ext_iff.mp hsub)
    exact (Order.krullDim_le_of_strictMono _ hm1).trans
      ((Order.krullDim_le_of_strictMono _ hm2).trans ringKrullDim_polynomial_le_two)

lemma ideal_map_isPrime_of_ker_le {R Q : Type} [CommRing R] [CommRing Q] (𝔭 : Ideal R)
    [𝔭.IsPrime] {f : R} (hf : f ∈ 𝔭) (φ : R →+* Q) (hsurj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {f}) : (Ideal.map φ 𝔭).IsPrime := by
  have hker_le : RingHom.ker φ ≤ 𝔭 := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hf
  have hcomap : Ideal.comap φ (Ideal.map φ 𝔭) = 𝔭 := by
    rw [Ideal.comap_map_of_surjective φ hsurj 𝔭]
    exact sup_eq_left.mpr hker_le
  refine ⟨fun htop ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : R) ∈ 𝔭 := by rw [← hcomap]; change φ 1 ∈ Ideal.map φ 𝔭; rw [map_one, htop]; trivial
    exact (inferInstance : 𝔭.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1 isUnit_one)
  · obtain ⟨x, rfl⟩ := hsurj a; obtain ⟨y, rfl⟩ := hsurj b
    have hxy : x * y ∈ 𝔭 := by rw [← hcomap]; change φ (x * y) ∈ Ideal.map φ 𝔭; rw [map_mul]; exact hab
    rcases (inferInstance : 𝔭.IsPrime).mem_or_mem hxy with hx | hy
    · exact Or.inl (Ideal.mem_map_of_mem φ hx)
    · exact Or.inr (Ideal.mem_map_of_mem φ hy)

lemma localization_quotient_span_ringEquiv {R Q : Type} [CommRing R] [CommRing Q] (𝔭 : Ideal R)
    [𝔭.IsPrime] {f : R} (hf : f ∈ 𝔭) (φ : R →+* Q) (hsurj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {f})
    [hq : (Ideal.map φ 𝔭).IsPrime] :
    Nonempty ((Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap R (Localization.AtPrime 𝔭) f}) ≃+*
      Localization.AtPrime (Ideal.map φ 𝔭)) := by
  let q := Ideal.map φ 𝔭
  have hker_le : RingHom.ker φ ≤ 𝔭 := by
    rw [hker, Ideal.span_le, Set.singleton_subset_iff]; exact hf
  have hcomap : Ideal.comap φ q = 𝔭 := by
    rw [Ideal.comap_map_of_surjective φ hsurj 𝔭]
    exact sup_eq_left.mpr hker_le
  let A := Localization.AtPrime 𝔭
  let B := Localization.AtPrime q
  let I : Ideal A := Ideal.span {algebraMap R A f}
  have hf_ker : φ f = 0 := by rw [← RingHom.mem_ker, hker]; exact Ideal.subset_span rfl
  let fwd_loc : A →+* B := IsLocalization.lift (M := 𝔭.primeCompl)
    (g := (algebraMap Q B).comp φ) fun s ↦ by
      have hs' : φ s.1 ∉ q := fun hs ↦ by
        let r : R := s.1
        have hr_comap : r ∈ Ideal.comap φ q := hs
        have hr_p : r ∈ 𝔭 := by rwa [← hcomap]
        exact s.2 hr_p
      exact IsLocalization.map_units (M := q.primeCompl) B ⟨φ s.1, hs'⟩
  have hfwd_I : ∀ a ∈ I, fwd_loc a = 0 := fun a ha ↦ by
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    have h_f : fwd_loc (algebraMap R A f) = algebraMap Q B (φ f) := IsLocalization.lift_eq _ f
    rw [map_mul, h_f, hf_ker, map_zero, zero_mul]
  let fwd : (A ⧸ I) →+* B := Ideal.Quotient.lift I fwd_loc hfwd_I
  let toQuot : R →+* (A ⧸ I) := (Ideal.Quotient.mk I).comp (algebraMap R A)
  have hker_toQuot : ∀ a ∈ RingHom.ker φ, toQuot a = 0 := fun a ha ↦ by
    rw [RingHom.mem_ker] at ha
    rw [← RingHom.mem_ker, hker, Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    change Ideal.Quotient.mk I (algebraMap R A (f * c)) = 0
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ I (Ideal.subset_span rfl)
  let toQuotQ : Q →+* (A ⧸ I) := (Ideal.Quotient.lift (RingHom.ker φ) toQuot hker_toQuot).comp
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
  have htoQuotQ (r : R) : toQuotQ (φ r) = toQuot r := by
    dsimp only [toQuotQ]
    have hinv : (RingHom.quotientKerEquivOfSurjective hsurj).symm (φ r) = Ideal.Quotient.mk _ r := by
      apply (RingHom.quotientKerEquivOfSurjective hsurj).injective
      rw [RingEquiv.apply_symm_apply]; rfl
    change (Ideal.Quotient.lift (RingHom.ker φ) toQuot hker_toQuot)
      ((RingHom.quotientKerEquivOfSurjective hsurj).symm (φ r)) = toQuot r
    rw [hinv]; rfl
  let bwd : B →+* (A ⧸ I) := IsLocalization.lift (M := q.primeCompl) (g := toQuotQ) fun t ↦ by
    obtain ⟨r, hr⟩ := hsurj t.1
    have hrp : r ∉ 𝔭 := fun hp ↦ t.2 (hr ▸ Ideal.mem_map_of_mem φ hp)
    rw [← hr, htoQuotQ]
    exact (IsLocalization.map_units (M := 𝔭.primeCompl) A ⟨r, hrp⟩).map (Ideal.Quotient.mk I)
  refine ⟨RingEquiv.ofRingHom fwd bwd ?_ ?_⟩
  · apply IsLocalization.ringHom_ext q.primeCompl
    ext y
    obtain ⟨r, rfl⟩ := hsurj y
    change fwd (bwd (algebraMap Q B (φ r))) = algebraMap Q B (φ r)
    rw [IsLocalization.lift_eq, htoQuotQ]
    change fwd_loc (algebraMap R A r) = algebraMap Q B (φ r)
    rw [IsLocalization.lift_eq]; rfl
  · apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext 𝔭.primeCompl
    ext r
    change bwd (fwd_loc (algebraMap R A r)) = Ideal.Quotient.mk I (algebraMap R A r)
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq, htoQuotQ]; rfl

private lemma quot_regular_of_evalZero {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (g : Polynomial O) (hg0 : IsUnit (g.eval 0)) (𝔭 : Ideal (Localization.Away g))
    [𝔭.IsPrime] (hx : algebraMap (Polynomial O) (Localization.Away g) Polynomial.X ∈ 𝔭) :
    IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span (Set.singleton (algebraMap (Localization.Away g) (Localization.AtPrime 𝔭)
          (algebraMap (Polynomial O) (Localization.Away g) Polynomial.X)))) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span (Set.singleton (algebraMap (Localization.Away g) (Localization.AtPrime 𝔭)
          (algebraMap (Polynomial O) (Localization.Away g) Polynomial.X)))) := by
  let R := Localization.Away g
  let φ : R →+* O := IsLocalization.Away.lift (x := g) (g := Polynomial.evalRingHom 0)
    (by simpa [Polynomial.coe_evalRingHom] using hg0)
  have hsurj : Function.Surjective φ := fun o ↦ ⟨algebraMap (Polynomial O) R (Polynomial.C o), by
    change IsLocalization.Away.lift g _ (algebraMap (Polynomial O) R (Polynomial.C o)) = o
    rw [IsLocalization.Away.lift_eq]; simp⟩
  have hker : RingHom.ker φ = Ideal.span {algebraMap (Polynomial O) R Polynomial.X} := by
    apply le_antisymm
    · intro x hx_ker
      rw [RingHom.mem_ker] at hx_ker
      obtain ⟨⟨p, s⟩, hxp⟩ := IsLocalization.mk'_surjective (.powers g) x
      dsimp only at hxp
      rcases s with ⟨_, n, rfl⟩
      let sgn : Submonoid.powers g := ⟨g ^ n, n, rfl⟩
      change IsLocalization.mk' R p sgn = x at hxp
      rw [← hxp] at hx_ker ⊢
      have hpe0 : p.eval 0 = 0 := by
        have hx0 := congrArg (fun z ↦ z * (g.eval 0) ^ n) hx_ker
        rw [zero_mul] at hx0
        have heq : φ (IsLocalization.mk' R p sgn) * (g.eval 0) ^ n = p.eval 0 := by
          have hg_pow : (g.eval 0) ^ n = φ (algebraMap (Polynomial O) R (g ^ n)) := by
            dsimp only [φ]; rw [IsLocalization.Away.lift_eq, map_pow]; simp
          rw [hg_pow, ← map_mul, show IsLocalization.mk' R p sgn * algebraMap (Polynomial O) R (g ^ n) =
            algebraMap (Polynomial O) R p from by rw [mul_comm]; exact IsLocalization.mk'_spec' R p sgn]
          dsimp only [φ]; rw [IsLocalization.Away.lift_eq]; rfl
        exact heq.symm.trans hx0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hpe0)
      have hmul : IsLocalization.mk' R p sgn =
          algebraMap (Polynomial O) R Polynomial.X * IsLocalization.mk' R q sgn := by
        apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
        rw [hq, map_mul, mul_comm (algebraMap (Polynomial O) R Polynomial.X), mul_assoc]
        change _ = algebraMap (Polynomial O) R Polynomial.X *
          (IsLocalization.mk' R q sgn * algebraMap (Polynomial O) R (sgn : Polynomial O))
        rw [IsLocalization.mk'_spec, mul_comm]
      rw [hmul, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap (Polynomial O) R Polynomial.X ∈ RingHom.ker φ
      rw [RingHom.mem_ker]
      dsimp only [φ]; rw [IsLocalization.Away.lift_eq]; simp
  have hq : (Ideal.map φ 𝔭).IsPrime := ideal_map_isPrime_of_ker_le 𝔭 hx φ hsurj hker
  obtain ⟨e⟩ := localization_quotient_span_ringEquiv 𝔭 hx φ hsurj hker
  have _ : IsRegularRing O := inferInstance
  have _ : IsRegularRing (Localization.AtPrime (Ideal.map φ 𝔭)) :=
    TauCeti.IsRegularRing.of_isLocalization (Ideal.map φ 𝔭).primeCompl _
  have _ : CharZero (Localization.AtPrime (Ideal.map φ 𝔭)) := by
    have hinj : Function.Injective (algebraMap O (Localization.AtPrime (Ideal.map φ 𝔭))) :=
      IsLocalization.injective _ (Ideal.map φ 𝔭).primeCompl_le_nonZeroDivisors
    exact ⟨fun a b hab ↦ Nat.cast_injective (R := O) (hinj (by simpa using hab))⟩
  refine ⟨IsRegularRing.of_ringEquiv e.symm, ⟨fun a b hab ↦ ?_⟩⟩
  have he := congrArg e hab
  rw [map_natCast, map_natCast] at he
  exact Nat.cast_injective he

lemma isUnit_of_sub_mem_maximalIdeal {A : Type} [CommRing A] [IsLocalRing A]
    {x r : A} (hr : IsUnit r) (hx : x - r ∈ IsLocalRing.maximalIdeal A) : IsUnit x := by
  by_contra hnx
  have hx_mem : x ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal x).mpr hnx
  have hr_mem : r ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ hx_mem hx
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (Ideal.eq_top_of_isUnit_mem _ hr_mem hr)

lemma cusp₁_atPrime_props {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (𝔭 : Ideal (cuspBase₁ O)) [𝔭.IsPrime] (hf : cuspParam₁ O ∈ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧ ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
      IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspParam₁ O)}) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspParam₁ O)}) ∧
      IsUnit (algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspCurve₁ O).c₄) ∧
      IsUnit (algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspCurve₁ O).c₆) ∧
      ∃ u : (Localization.AtPrime 𝔭)ˣ,
        algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspCurve₁ O).Δ =
          (u : Localization.AtPrime 𝔭) * (algebraMap (cuspBase₁ O) (Localization.AtPrime 𝔭) (cuspParam₁ O)) ^ 5 := by
  have hg_ne : (Polynomial.X ^ 2 + 11 * Polynomial.X - 1 : Polynomial O) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial O ↦ p.eval 0) h0; simp at hc
  have _ : IsDomain (cuspBase₁ O) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  have hf0 : cuspParam₁ O ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (IsLocalization.injective (cuspBase₁ O)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne)) (h.trans (map_zero _).symm))
  have hreg := cusp_atPrime_regular_dim (O := O) (Polynomial.X ^ 2 + 11 * Polynomial.X - 1) 𝔭 hf hf0
  have hg0 : IsUnit ((Polynomial.X ^ 2 + 11 * Polynomial.X - 1 : Polynomial O).eval 0) := by
    simp
  have hquot := quot_regular_of_evalZero (O := O) (Polynomial.X ^ 2 + 11 * Polynomial.X - 1) hg0 𝔭 hf
  let A := Localization.AtPrime 𝔭
  let tA := algebraMap (cuspBase₁ O) A (cuspParam₁ O)
  have htA_mem : tA ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 (cuspParam₁ O)).mpr hf
  have hc4 : IsUnit (algebraMap (cuspBase₁ O) A (cuspCurve₁ O).c₄) := by
    have hdiff : ∃ q, (cuspCurve₁ O).c₄ - 1 = q * cuspParam₁ O := by
      refine ⟨cuspParam₁ O ^ 3 + 12 * cuspParam₁ O ^ 2 + 14 * cuspParam₁ O - 12, ?_⟩
      simp [cuspCurve₁, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rcases hdiff with ⟨q, hq⟩
    have hm : algebraMap (cuspBase₁ O) A (cuspCurve₁ O).c₄ - 1 ∈ IsLocalRing.maximalIdeal A := by
      rw [← map_one (algebraMap (cuspBase₁ O) A), ← map_sub, hq, map_mul]
      exact Ideal.mul_mem_left _ _ htA_mem
    exact isUnit_of_sub_mem_maximalIdeal isUnit_one hm
  have hc6 : IsUnit (algebraMap (cuspBase₁ O) A (cuspCurve₁ O).c₆) := by
    have hdiff : ∃ q, (cuspCurve₁ O).c₆ + 1 = q * cuspParam₁ O := by
      refine ⟨-(cuspParam₁ O ^ 5 + 18 * cuspParam₁ O ^ 4 + 75 * cuspParam₁ O ^ 3 +
        75 * cuspParam₁ O - 18), ?_⟩
      simp [cuspCurve₁, WeierstrassCurve.c₆,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; ring
    rcases hdiff with ⟨q, hq⟩
    have hm : algebraMap (cuspBase₁ O) A (cuspCurve₁ O).c₆ - (-1) ∈ IsLocalRing.maximalIdeal A := by
      rw [sub_neg_eq_add, ← map_one (algebraMap (cuspBase₁ O) A), ← map_add, hq, map_mul]
      exact Ideal.mul_mem_left _ _ htA_mem
    exact isUnit_of_sub_mem_maximalIdeal isUnit_one.neg hm
  have hu_base : IsUnit (-(algebraMap (Polynomial O) (cuspBase₁ O) (Polynomial.X ^ 2 + 11 * Polynomial.X - 1))) :=
    (IsLocalization.Away.algebraMap_isUnit (S := cuspBase₁ O)
      (Polynomial.X ^ 2 + 11 * Polynomial.X - 1)).neg
  let uA := (hu_base.map (algebraMap (cuspBase₁ O) A)).unit
  have hΔ : algebraMap (cuspBase₁ O) A (cuspCurve₁ O).Δ = (uA : A) * tA ^ 5 := by
    have hΔ₀ : (cuspCurve₁ O).Δ = -(cuspParam₁ O ^ 5 * (cuspParam₁ O ^ 2 + 11 * cuspParam₁ O - 1)) := by
      simp [cuspCurve₁, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ₀, map_neg, map_mul, map_pow]
    change -(tA ^ 5 * algebraMap (cuspBase₁ O) A (cuspParam₁ O ^ 2 + 11 * cuspParam₁ O - 1)) = _
    rw [show algebraMap (cuspBase₁ O) A (cuspParam₁ O ^ 2 + 11 * cuspParam₁ O - 1) = -(uA : A) from by
      simp [uA, cuspParam₁, map_ofNat]]
    ring
  exact ⟨hreg.1, hreg.2.1, hreg.2.2, hquot.1, hquot.2, hc4, hc6, uA, hΔ⟩

lemma cusp₃_atPrime_props {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (𝔭 : Ideal (cuspBase₃ O)) [𝔭.IsPrime] (hf : cuspParam₃ O ∈ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧ ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
      IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspParam₃ O)}) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspParam₃ O)}) ∧
      IsUnit (algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspCurve₃ O).c₄) ∧
      IsUnit (algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspCurve₃ O).c₆) ∧
      ∃ u : (Localization.AtPrime 𝔭)ˣ,
        algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspCurve₃ O).Δ =
          (u : Localization.AtPrime 𝔭) * (algebraMap (cuspBase₃ O) (Localization.AtPrime 𝔭) (cuspParam₃ O)) ^ 5 := by
  have hg_ne : (1 + 11 * Polynomial.X - Polynomial.X ^ 2 : Polynomial O) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial O ↦ p.eval 0) h0; simp at hc
  have _ : IsDomain (cuspBase₃ O) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  have hf0 : cuspParam₃ O ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (IsLocalization.injective (cuspBase₃ O)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne)) (h.trans (map_zero _).symm))
  have hreg := cusp_atPrime_regular_dim (O := O) (1 + 11 * Polynomial.X - Polynomial.X ^ 2) 𝔭 hf hf0
  have hg0 : IsUnit ((1 + 11 * Polynomial.X - Polynomial.X ^ 2 : Polynomial O).eval 0) := by
    simp
  have hquot := quot_regular_of_evalZero (O := O) (1 + 11 * Polynomial.X - Polynomial.X ^ 2) hg0 𝔭 hf
  let A := Localization.AtPrime 𝔭
  let sA := algebraMap (cuspBase₃ O) A (cuspParam₃ O)
  have hsA_mem : sA ∈ IsLocalRing.maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A 𝔭 (cuspParam₃ O)).mpr hf
  have hc4 : IsUnit (algebraMap (cuspBase₃ O) A (cuspCurve₃ O).c₄) := by
    have hdiff : ∃ q, (cuspCurve₃ O).c₄ - 1 = q * cuspParam₃ O := by
      refine ⟨cuspParam₃ O ^ 3 - 12 * cuspParam₃ O ^ 2 + 14 * cuspParam₃ O + 12, ?_⟩
      simp [cuspCurve₃, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    rcases hdiff with ⟨q, hq⟩
    have hm : algebraMap (cuspBase₃ O) A (cuspCurve₃ O).c₄ - 1 ∈ IsLocalRing.maximalIdeal A := by
      rw [← map_one (algebraMap (cuspBase₃ O) A), ← map_sub, hq, map_mul]
      exact Ideal.mul_mem_left _ _ hsA_mem
    exact isUnit_of_sub_mem_maximalIdeal isUnit_one hm
  have hc6 : IsUnit (algebraMap (cuspBase₃ O) A (cuspCurve₃ O).c₆) := by
    have hdiff : ∃ q, (cuspCurve₃ O).c₆ + 1 = q * cuspParam₃ O := by
      refine ⟨-(cuspParam₃ O ^ 5 - 18 * cuspParam₃ O ^ 4 + 75 * cuspParam₃ O ^ 3 +
        75 * cuspParam₃ O + 18), ?_⟩
      simp [cuspCurve₃, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]; ring
    rcases hdiff with ⟨q, hq⟩
    have hm : algebraMap (cuspBase₃ O) A (cuspCurve₃ O).c₆ - (-1) ∈ IsLocalRing.maximalIdeal A := by
      rw [sub_neg_eq_add, ← map_one (algebraMap (cuspBase₃ O) A), ← map_add, hq, map_mul]
      exact Ideal.mul_mem_left _ _ hsA_mem
    exact isUnit_of_sub_mem_maximalIdeal isUnit_one.neg hm
  have hu_base : IsUnit (-(algebraMap (Polynomial O) (cuspBase₃ O) (1 + 11 * Polynomial.X - Polynomial.X ^ 2))) :=
    (IsLocalization.Away.algebraMap_isUnit (S := cuspBase₃ O)
      (1 + 11 * Polynomial.X - Polynomial.X ^ 2)).neg
  let uA := (hu_base.map (algebraMap (cuspBase₃ O) A)).unit
  have hΔ : algebraMap (cuspBase₃ O) A (cuspCurve₃ O).Δ = (uA : A) * sA ^ 5 := by
    have hΔ₀ : (cuspCurve₃ O).Δ = -(cuspParam₃ O ^ 5 * (1 + 11 * cuspParam₃ O - cuspParam₃ O ^ 2)) := by
      simp [cuspCurve₃, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [hΔ₀, map_neg, map_mul, map_pow]
    change -(sA ^ 5 * algebraMap (cuspBase₃ O) A (1 + 11 * cuspParam₃ O - cuspParam₃ O ^ 2)) = _
    rw [show algebraMap (cuspBase₃ O) A (1 + 11 * cuspParam₃ O - cuspParam₃ O ^ 2) = -(uA : A) from by
      simp [uA, cuspParam₃, map_ofNat]]
    ring
  exact ⟨hreg.1, hreg.2.1, hreg.2.2, hquot.1, hquot.2, hc4, hc6, uA, hΔ⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
