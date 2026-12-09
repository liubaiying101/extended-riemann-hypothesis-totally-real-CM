module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenModuliBase
public import TauCeti.RingTheory.StrictHenselization.Algebra
import Lib.HilbertModularForms.Geometry.Classical.X1.XOneCuspCharts
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.RegularLocalRing.StrictHenselization
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.Quotient

/-!
# Local Regularity and Strict Henselization Input on `cuspBaseJ O`

Proves `cuspJ_atPrime_props` and transfers regularity, Krull dimension (`1 ≤ dim ≤ 2`),
and quotient regularity/characteristic zero to `StrictHenselization.algebra (cuspBaseJ O) Ω`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial TauCeti

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CuspJAtPrime

private lemma quot_regular_cuspBaseJ {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (𝔭 : Ideal (cuspBaseJ O)) [𝔭.IsPrime]
    (hf : cuspParamJ O ∈ 𝔭) :
    IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (cuspParamJ O)}) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (cuspParamJ O)}) := by
  let g : O[X] := 1 + 1728 * X
  let R := cuspBaseJ O
  let φ : R →+* O := IsLocalization.Away.lift (x := g) (g := Polynomial.evalRingHom 0)
    (by simp [g, Polynomial.coe_evalRingHom])
  have hsurj : Function.Surjective φ := fun o ↦ ⟨algebraMap O[X] R (Polynomial.C o), by
    change IsLocalization.Away.lift g _ (algebraMap O[X] R (Polynomial.C o)) = o
    rw [IsLocalization.Away.lift_eq]; simp⟩
  have hker : RingHom.ker φ = Ideal.span {cuspParamJ O} := by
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
          have hg_pow : (g.eval 0) ^ n = φ (algebraMap O[X] R (g ^ n)) := by
            dsimp only [φ]; rw [IsLocalization.Away.lift_eq, map_pow]; simp [g]
          rw [hg_pow, ← map_mul, show IsLocalization.mk' R p sgn * algebraMap O[X] R (g ^ n) =
            algebraMap O[X] R p from by rw [mul_comm]; exact IsLocalization.mk'_spec' R p sgn]
          dsimp only [φ]; rw [IsLocalization.Away.lift_eq]; rfl
        exact heq.symm.trans hx0
      obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hpe0)
      have hmul : IsLocalization.mk' R p sgn =
          cuspParamJ O * IsLocalization.mk' R q sgn := by
        apply (IsLocalization.mk'_eq_iff_eq_mul).mpr
        change algebraMap O[X] R p = cuspParamJ O * IsLocalization.mk' R q sgn *
          algebraMap O[X] R (sgn : O[X])
        rw [hq, map_mul, mul_assoc]
        change algebraMap O[X] R X * algebraMap O[X] R q =
          cuspParamJ O * (IsLocalization.mk' R q sgn * algebraMap O[X] R (sgn : O[X]))
        rw [IsLocalization.mk'_spec]; rfl
      rw [hmul, Ideal.mem_span_singleton]; exact dvd_mul_right _ _
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change cuspParamJ O ∈ RingHom.ker φ
      rw [RingHom.mem_ker]
      dsimp only [φ, cuspParamJ]; rw [IsLocalization.Away.lift_eq]; simp
  have hq : (Ideal.map φ 𝔭).IsPrime := ideal_map_isPrime_of_ker_le 𝔭 hf φ hsurj hker
  obtain ⟨e⟩ := localization_quotient_span_ringEquiv 𝔭 hf φ hsurj hker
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

lemma cuspJ_atPrime_props {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CharZero O] (𝔭 : Ideal (cuspBaseJ O)) [𝔭.IsPrime] (hf : cuspParamJ O ∈ 𝔭) :
    IsRegularLocalRing (Localization.AtPrime 𝔭) ∧
      1 ≤ ringKrullDim (Localization.AtPrime 𝔭) ∧ ringKrullDim (Localization.AtPrime 𝔭) ≤ 2 ∧
      IsRegularRing (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (cuspParamJ O)}) ∧
      CharZero (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (cuspParamJ O)}) ∧
      IsUnit (algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (tateJCurve O).c₄) ∧
      IsUnit (algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (tateJCurve O).c₆) ∧
      ∃ u : (Localization.AtPrime 𝔭)ˣ,
        algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (tateJCurve O).Δ =
          (u : Localization.AtPrime 𝔭) *
            algebraMap (cuspBaseJ O) (Localization.AtPrime 𝔭) (cuspParamJ O) ^ 1 := by
  have hg_ne : (1 + 1728 * Polynomial.X : O[X]) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : O[X] ↦ p.eval 0) h0; simp at hc
  have _ : IsDomain (cuspBaseJ O) := IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne))
  have hf0 : cuspParamJ O ≠ 0 := fun h ↦
    Polynomial.X_ne_zero (IsLocalization.injective (cuspBaseJ O)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hg_ne)) (h.trans (map_zero _).symm))
  have hreg := cusp_atPrime_regular_dim (O := O) (1 + 1728 * Polynomial.X) 𝔭 hf hf0
  have hquot := quot_regular_cuspBaseJ 𝔭 hf
  let A := Localization.AtPrime 𝔭
  have hc4 : IsUnit (algebraMap (cuspBaseJ O) A (tateJCurve O).c₄) :=
    (isUnit_tateJCurve_c4 O).map _
  have hc6 : IsUnit (algebraMap (cuspBaseJ O) A (tateJCurve O).c₆) :=
    (isUnit_tateJCurve_c6 O).map _
  let uA := (((isUnit_one_add_1728_cuspParamJ O).pow 2).map (algebraMap (cuspBaseJ O) A)).unit
  have hΔ : algebraMap (cuspBaseJ O) A (tateJCurve O).Δ =
      (uA : A) * algebraMap (cuspBaseJ O) A (cuspParamJ O) ^ 1 := by
    rw [tateJCurve_delta, map_mul, pow_one]; rfl
  exact ⟨hreg.1, hreg.2.1, hreg.2.2, hquot.1, hquot.2, hc4, hc6, uA, hΔ⟩

end CuspJAtPrime

section StrictHenselizationProps

private lemma strictHenselization_toTarget_surjective_of_maximal
    {R : Type} [CommRing R] (𝔭 : Ideal R) [𝔭.IsMaximal]
    {Ω : Type} [Field Ω] [Algebra (R ⧸ 𝔭) Ω] [Algebra R Ω] [IsScalarTower R (R ⧸ 𝔭) Ω]
    [Algebra.IsSeparable (R ⧸ 𝔭) Ω] :
    Function.Surjective (StrictHenselization.toTarget R Ω) := by
  intro α
  let κ := R ⧸ 𝔭
  let _ : Field κ := Ideal.Quotient.field 𝔭
  have hsep := Algebra.IsSeparable.isSeparable κ α
  obtain ⟨p, hp, -, hmonic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts (f := Ideal.Quotient.mk 𝔭)
      (minpoly κ α)).mpr fun _ ↦ Ideal.Quotient.mk_surjective _)
    (minpoly.monic (Algebra.IsSeparable.isIntegral κ α))
  have hcompat : ∀ q : R[X], Polynomial.aeval α q =
      Polynomial.aeval α (q.map (Ideal.Quotient.mk 𝔭)) := fun q ↦ by
    change Polynomial.aeval α q = Polynomial.aeval α (q.map (algebraMap R κ))
    rw [Polynomial.aeval_map_algebraMap κ]
  have hroot : Polynomial.aeval α p = 0 := by rw [hcompat, hp, minpoly.aeval]
  have hderiv : Polynomial.aeval α (Polynomial.derivative p) ≠ 0 := by
    rw [hcompat, ← Polynomial.derivative_map, hp]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  let P : StandardEtalePair R :=
    { f := p, monic_f := hmonic, g := Polynomial.derivative p, cond := ⟨1, 0, 1, by simp⟩ }
  have hP : P.HasMap α := ⟨hroot, isUnit_iff_ne_zero.mpr hderiv⟩
  obtain ⟨f, hf⟩ := (StrictHenselization.toTarget_comp_bijective R Ω P.Ring).2 (P.lift α hP)
  exact ⟨f P.X, by rw [← AlgHom.comp_apply, hf, P.lift_X]⟩

lemma strictHenselization_regular_dim_quot {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] (𝔭 : Ideal (cuspBaseJ O)) [𝔭.IsMaximal]
    (hf : cuspParamJ O ∈ 𝔭) {Ω : Type} [Field Ω]
    [Algebra (cuspBaseJ O ⧸ 𝔭) Ω] [Algebra (cuspBaseJ O) Ω]
    [IsScalarTower (cuspBaseJ O) (cuspBaseJ O ⧸ 𝔭) Ω]
    [Algebra.IsSeparable (cuspBaseJ O ⧸ 𝔭) Ω] :
    let R := cuspBaseJ O
    let D := StrictHenselization.algebra R Ω
    IsRegularLocalRing D ∧ 1 ≤ ringKrullDim D ∧ ringKrullDim D ≤ 2 ∧
      IsRegularRing (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) ∧
      CharZero (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) := by
  intro R D
  let _ : Field (R ⧸ 𝔭) := Ideal.Quotient.field 𝔭
  let A₀ := Localization.AtPrime 𝔭
  have hprops := cuspJ_atPrime_props 𝔭 hf
  have _ : IsRegularLocalRing A₀ := hprops.1
  have _ : IsRegularRing (A₀ ⧸ Ideal.span {algebraMap R A₀ (cuspParamJ O)}) := hprops.2.2.2.1
  have _ : CharZero (A₀ ⧸ Ideal.span {algebraMap R A₀ (cuspParamJ O)}) := hprops.2.2.2.2.1
  have htoT_surj : Function.Surjective (StrictHenselization.toTarget R Ω) :=
    strictHenselization_toTarget_surjective_of_maximal 𝔭
  have hprime_ne_zero (s : 𝔭.primeCompl) : algebraMap R Ω s ≠ 0 := fun h0 ↦ by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ 𝔭) Ω] at h0
    have hmk : (Ideal.Quotient.mk 𝔭 (s : R) : R ⧸ 𝔭) = 0 :=
      (RingHom.injective (algebraMap (R ⧸ 𝔭) Ω)) (h0.trans (map_zero _).symm)
    exact s.2 (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  have hunits : ∀ s : 𝔭.primeCompl, IsUnit (algebraMap R D s) := fun s ↦ by
    apply (StrictHenselization.isUnit_iff_isUnit_toTarget R Ω _).mpr
    rw [(StrictHenselization.toTarget R Ω).commutes]
    exact isUnit_iff_ne_zero.mpr (hprime_ne_zero s)
  let _ : Algebra A₀ D := (IsLocalization.lift hunits).toAlgebra
  have hRA₀D : IsScalarTower R A₀ D := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq hunits r).symm
  let _ : Algebra A₀ Ω :=
    (IsLocalization.lift (fun s : 𝔭.primeCompl ↦ isUnit_iff_ne_zero.mpr (hprime_ne_zero s))).toAlgebra
  have hRA₀Ω : IsScalarTower R A₀ Ω := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsLocalization.lift_eq _ r).symm
  let D₀ := StrictHenselization.algebra A₀ Ω
  let _ : HenselianLocalRing D := StrictHenselization.henselianLocalRing R Ω
  let toT_A₀ : D →ₐ[A₀] Ω :=
    { toRingHom := (StrictHenselization.toTarget R Ω).toRingHom
      commutes' := fun a ↦ by
        obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
        dsimp only
        apply mul_right_cancel₀ (show algebraMap A₀ Ω (algebraMap R A₀ s) ≠ 0 by
          rw [← IsScalarTower.algebraMap_apply R A₀ Ω]; exact hprime_ne_zero s)
        calc (StrictHenselization.toTarget R Ω) (algebraMap A₀ D (IsLocalization.mk' A₀ r s)) *
              algebraMap A₀ Ω (algebraMap R A₀ s)
            = (StrictHenselization.toTarget R Ω)
                (algebraMap A₀ D (IsLocalization.mk' A₀ r s) * algebraMap R D s) := by
              rw [← IsScalarTower.algebraMap_apply R A₀ Ω s,
                ← (StrictHenselization.toTarget R Ω).commutes (s : R), map_mul]
          _ = algebraMap R Ω r := by
              rw [IsScalarTower.algebraMap_apply R A₀ D s, ← map_mul, IsLocalization.mk'_spec,
                ← IsScalarTower.algebraMap_apply R A₀ D r, (StrictHenselization.toTarget R Ω).commutes]
          _ = algebraMap A₀ Ω (IsLocalization.mk' A₀ r s) * algebraMap A₀ Ω (algebraMap R A₀ s) := by
              rw [← map_mul, IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply R A₀ Ω] }
  have _ : IsLocalHom toT_A₀.toRingHom := isLocalHom_toRingHom (StrictHenselization.toTarget R Ω)
  let resToΩ : ResidueField D →ₐ[A₀] Ω :=
    { toRingHom := IsLocalRing.ResidueField.lift toT_A₀.toRingHom
      commutes' := fun a ↦ by
        change IsLocalRing.ResidueField.lift toT_A₀.toRingHom (residue D (algebraMap A₀ D a)) = _
        rw [IsLocalRing.ResidueField.lift_residue_apply]; exact toT_A₀.commutes a }
  let eκD : ResidueField D ≃ₐ[A₀] Ω := AlgEquiv.ofBijective resToΩ
    ⟨RingHom.injective resToΩ.toRingHom, fun α ↦ by
      obtain ⟨d, hd⟩ := htoT_surj α
      exact ⟨residue D d, by
        change IsLocalRing.ResidueField.lift toT_A₀.toRingHom (residue D d) = α
        rw [IsLocalRing.ResidueField.lift_residue_apply]; exact hd⟩⟩
  let pointMap : Ω →ₐ[A₀] ResidueField D := eκD.symm.toAlgHom
  let _ : Algebra R D₀ := ((algebraMap A₀ D₀).comp (algebraMap R A₀)).toAlgebra
  have _ : IsScalarTower R A₀ D₀ := .of_algebraMap_eq fun _ ↦ rfl
  let fwd : D →+* D₀ := StrictHenselization.map (algebraMap R A₀) (RingHom.id Ω) (by
    ext r; simp [IsScalarTower.algebraMap_apply R A₀ Ω])
  let bwd : D₀ →ₐ[A₀] D := StrictHenselization.lift A₀ Ω pointMap
  have hpoint_bwd (x : D₀) : (StrictHenselization.toTarget R Ω) (bwd x) =
      (StrictHenselization.toTarget A₀ Ω) x := by
    have hres := StrictHenselization.residue_lift A₀ Ω pointMap x
    have happ := congrArg eκD hres
    rw [show eκD (pointMap ((StrictHenselization.toTarget A₀ Ω) x)) =
      (StrictHenselization.toTarget A₀ Ω) x from eκD.apply_symm_apply _] at happ
    rw [← happ]
    change (IsLocalRing.ResidueField.lift toT_A₀.toRingHom (residue D (bwd x))) = _
    rw [IsLocalRing.ResidueField.lift_residue_apply]; rfl
  have hbf : bwd.toRingHom.comp fwd = RingHom.id D := by
    refine (StrictHenselization.map_unique (RingHom.id R) (RingHom.id Ω) rfl
      (bwd.toRingHom.comp fwd) ?_ ?_).trans StrictHenselization.map_id
    · ext r
      change bwd (fwd (algebraMap R D r)) = algebraMap R D r
      rw [StrictHenselization.map_algebraMap]
      change bwd (algebraMap A₀ D₀ (algebraMap R A₀ r)) = algebraMap R D r
      rw [bwd.commutes, ← IsScalarTower.algebraMap_apply R A₀ D]
    · ext d
      change (StrictHenselization.toTarget R Ω) (bwd (fwd d)) = (StrictHenselization.toTarget R Ω) d
      rw [hpoint_bwd, StrictHenselization.toTarget_map]; rfl
  have hfwd_alg (a : A₀) : fwd (algebraMap A₀ D a) = algebraMap A₀ D₀ a := by
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
    have hu : IsUnit (algebraMap A₀ D₀ (algebraMap R A₀ s)) := by
      rw [← IsScalarTower.algebraMap_apply R A₀ D₀]
      exact (IsLocalization.map_units A₀ s).map (algebraMap A₀ D₀)
    refine hu.mul_right_cancel ?_
    have hfwd_s : fwd (algebraMap R D s) = algebraMap A₀ D₀ (algebraMap R A₀ s) :=
      StrictHenselization.map_algebraMap (algebraMap R A₀) (RingHom.id Ω)
        (by ext x; simp [IsScalarTower.algebraMap_apply R A₀ Ω]) s
    calc fwd (algebraMap A₀ D (IsLocalization.mk' A₀ r s)) * algebraMap A₀ D₀ (algebraMap R A₀ s)
        = fwd (algebraMap A₀ D (IsLocalization.mk' A₀ r s) * algebraMap R D s) := by
          rw [← hfwd_s, ← map_mul]
      _ = fwd (algebraMap R D r) := by
          rw [IsScalarTower.algebraMap_apply R A₀ D s, ← map_mul, IsLocalization.mk'_spec A₀ r s,
            ← IsScalarTower.algebraMap_apply R A₀ D]
      _ = algebraMap R D₀ r :=
          StrictHenselization.map_algebraMap (algebraMap R A₀) (RingHom.id Ω)
            (by ext x; simp [IsScalarTower.algebraMap_apply R A₀ Ω]) r
      _ = algebraMap A₀ D₀ (IsLocalization.mk' A₀ r s) * algebraMap A₀ D₀ (algebraMap R A₀ s) := by
          rw [← map_mul, IsLocalization.mk'_spec A₀ r s, ← IsScalarTower.algebraMap_apply R A₀ D₀]
  have hfb : fwd.comp bwd.toRingHom = RingHom.id D₀ := by
    refine (StrictHenselization.map_unique (RingHom.id A₀) (RingHom.id Ω) rfl
      (fwd.comp bwd.toRingHom) ?_ ?_).trans StrictHenselization.map_id
    · ext a; change fwd (bwd (algebraMap A₀ D₀ a)) = algebraMap A₀ D₀ a
      rw [bwd.commutes]; exact hfwd_alg a
    · ext x
      change (StrictHenselization.toTarget A₀ Ω) (fwd (bwd x)) =
        (StrictHenselization.toTarget A₀ Ω) x
      rw [StrictHenselization.toTarget_map]; exact hpoint_bwd x
  let eD : D ≃ₐ[A₀] D₀ := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom fwd bwd.toRingHom hfb hbf)
    (fun a ↦ hfwd_alg a)
  have _ : IsLocalHom (algebraMap A₀ Ω) := ⟨fun a ha ↦ by
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
    have hmk : IsLocalization.mk' A₀ r s * algebraMap R A₀ s = algebraMap R A₀ r :=
      IsLocalization.mk'_spec A₀ r s
    have hr_u : IsUnit (algebraMap R Ω r) := by
      have hm : algebraMap A₀ Ω (IsLocalization.mk' A₀ r s) * algebraMap R Ω s = algebraMap R Ω r := by
        rw [IsScalarTower.algebraMap_apply R A₀ Ω s, ← map_mul, hmk,
          ← IsScalarTower.algebraMap_apply R A₀ Ω]
      rw [← hm]
      exact ha.mul (isUnit_iff_ne_zero.mpr (hprime_ne_zero s))
    have hr_not : r ∉ 𝔭 := fun hp ↦ hr_u.ne_zero (by
      rw [IsScalarTower.algebraMap_apply R (R ⧸ 𝔭) Ω]
      change algebraMap (R ⧸ 𝔭) Ω (Ideal.Quotient.mk 𝔭 r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero])
    have hr_unit : IsUnit (algebraMap R A₀ r) := IsLocalization.map_units A₀ (⟨r, hr_not⟩ : 𝔭.primeCompl)
    exact isUnit_of_mul_isUnit_left (hmk.symm ▸ hr_unit)⟩
  have hD₀_reg : IsRegularLocalRing D₀ := StrictHenselization.isRegularLocalRing A₀ Ω
  have hD_reg : IsRegularLocalRing D := IsRegularLocalRing.of_ringEquiv eD.symm.toRingEquiv
  have hD₀_dim : ringKrullDim D₀ = ringKrullDim A₀ :=
    TauCeti.ringKrullDim_eq_of_hasGoingDown_of_map_maximalIdeal_eq
      (StrictHenselization.maximalIdeal_eq_map A₀ Ω).symm
  have hD_dim : ringKrullDim D = ringKrullDim A₀ :=
    (ringKrullDim_eq_of_ringEquiv eD.toRingEquiv).trans hD₀_dim
  let f₀ := algebraMap R A₀ (cuspParamJ O)
  let I₀ := Ideal.span {f₀}
  let Q₀ := A₀ ⧸ I₀
  have hf₀_mem : f₀ ∈ maximalIdeal A₀ :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A₀ 𝔭 (cuspParamJ O)).mpr hf
  have hI₀_le : I₀ ≤ maximalIdeal A₀ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hf₀_mem)
  have hI₀_ne : I₀ ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A₀).ne_top hI₀_le
  have _ : Nontrivial Q₀ := Ideal.Quotient.nontrivial_iff.mpr hI₀_ne
  have _ : IsLocalRing Q₀ :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I₀) Ideal.Quotient.mk_surjective
  let _ : Algebra Q₀ Ω := (Ideal.Quotient.lift I₀ (algebraMap A₀ Ω) fun x hx ↦ by
    have hx_m : x ∈ maximalIdeal A₀ := hI₀_le hx
    by_contra hx0
    have hxu : IsUnit (algebraMap A₀ Ω x) := isUnit_iff_ne_zero.mpr hx0
    exact (mem_nonunits_iff.mp hx_m) (isUnit_of_map_unit (algebraMap A₀ Ω) x hxu)).toAlgebra
  have _ : IsScalarTower A₀ Q₀ Ω := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsLocalHom (algebraMap Q₀ Ω) := ⟨fun x hx ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (isUnit_of_map_unit (algebraMap A₀ Ω) a hx).map (Ideal.Quotient.mk I₀)⟩
  have _ : IsRegularLocalRing Q₀ := IsRegularLocalRing.of_isRegularRing_of_isLocalRing Q₀
  let Q := StrictHenselization.algebra Q₀ Ω
  have hQ_regLocal : IsRegularLocalRing Q := StrictHenselization.isRegularLocalRing Q₀ Ω
  have hQ_reg : IsRegularRing Q := inferInstance
  have _ : IsLocalHom (algebraMap Q₀ Q) := StrictHenselization.isLocalHom_algebraMap Q₀ Ω
  have _ : Module.FaithfullyFlat Q₀ Q := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have _ : FaithfulSMul Q₀ Q := inferInstance
  have hQ_char : CharZero Q := by
    have hinj : Function.Injective (algebraMap Q₀ Q) :=
      FaithfulSMul.algebraMap_injective Q₀ Q
    exact ⟨fun a b hab ↦ Nat.cast_injective (R := Q₀) (hinj (by simpa using hab))⟩
  let eκ : (R ⧸ 𝔭) ≃+* ResidueField A₀ :=
    (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔭 A₀).toRingEquiv
  let _ : Algebra (ResidueField A₀) Ω :=
    ((algebraMap (R ⧸ 𝔭) Ω).comp eκ.symm.toRingHom).toAlgebra
  have _ : IsScalarTower A₀ (ResidueField A₀) Ω := .of_algebraMap_eq fun a ↦ by
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective 𝔭.primeCompl a
    dsimp only
    apply mul_right_cancel₀ (show algebraMap A₀ Ω (algebraMap R A₀ s) ≠ 0 by
      rw [← IsScalarTower.algebraMap_apply R A₀ Ω]; exact hprime_ne_zero s)
    have hmk : IsLocalization.mk' A₀ r s * algebraMap R A₀ s = algebraMap R A₀ r :=
      IsLocalization.mk'_spec A₀ r s
    have hres (x : R) : (algebraMap (R ⧸ 𝔭) Ω) (eκ.symm (residue A₀ (algebraMap R A₀ x))) =
        algebraMap R Ω x := by
      have heκ : eκ.symm (residue A₀ (algebraMap R A₀ x)) = Ideal.Quotient.mk 𝔭 x := by
        apply eκ.injective; rw [eκ.apply_symm_apply]; rfl
      rw [heκ]
      exact (IsScalarTower.algebraMap_apply R (R ⧸ 𝔭) Ω x).symm
    calc algebraMap A₀ Ω (IsLocalization.mk' A₀ r s) * algebraMap A₀ Ω (algebraMap R A₀ s)
        = algebraMap R Ω r := by rw [← map_mul, hmk, ← IsScalarTower.algebraMap_apply R A₀ Ω]
      _ = (algebraMap (R ⧸ 𝔭) Ω) (eκ.symm (residue A₀ (IsLocalization.mk' A₀ r s * algebraMap R A₀ s))) := by
          rw [hmk, hres r]
      _ = (algebraMap (ResidueField A₀) Ω) (algebraMap A₀ (ResidueField A₀) (IsLocalization.mk' A₀ r s)) *
            algebraMap A₀ Ω (algebraMap R A₀ s) := by
          rw [map_mul, map_mul, map_mul, hres s, ← IsScalarTower.algebraMap_apply R A₀ Ω s]; rfl
  have _ : Algebra.IsSeparable (ResidueField A₀) Ω := ⟨fun α ↦ by
    have hsep : (minpoly (R ⧸ 𝔭) α).Separable := Algebra.IsSeparable.isSeparable (R ⧸ 𝔭) α
    have hmap : ((minpoly (R ⧸ 𝔭) α).map eκ.toRingHom).Separable := hsep.map
    refine Polynomial.Separable.of_dvd hmap (minpoly.dvd (ResidueField A₀) α ?_)
    change Polynomial.eval₂ (algebraMap (ResidueField A₀) Ω) α
      ((minpoly (R ⧸ 𝔭) α).map eκ.toRingHom) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField A₀) Ω).comp eκ.toRingHom = algebraMap (R ⧸ 𝔭) Ω := by
      ext x; simp [RingHom.algebraMap_toAlgebra]
    rw [hcomp]
    exact minpoly.aeval (R ⧸ 𝔭) α⟩
  let eQ₁ : (D₀ ⧸ I₀.map (algebraMap A₀ D₀)) ≃ₐ[Q₀] Q :=
    StrictHenselization.quotientAlgEquiv A₀ I₀ Ω
  have hmap_span : I₀.map (algebraMap A₀ D₀) =
      (Ideal.span {algebraMap R D (cuspParamJ O)}).map eD.toRingEquiv.toRingHom := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    have heq : eD (algebraMap R D (cuspParamJ O)) = algebraMap A₀ D₀ f₀ := by
      rw [IsScalarTower.algebraMap_apply R A₀ D]; exact eD.commutes f₀
    change Ideal.span {(algebraMap A₀ D₀) f₀} = Ideal.span {eD (algebraMap R D (cuspParamJ O))}
    rw [heq]
  let eQ₂ : (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) ≃+* (D₀ ⧸ I₀.map (algebraMap A₀ D₀)) :=
    Ideal.quotientEquiv (Ideal.span {algebraMap R D (cuspParamJ O)}) (I₀.map (algebraMap A₀ D₀))
      eD.toRingEquiv hmap_span
  let eQ : (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) ≃+* Q := eQ₂.trans eQ₁.toRingEquiv
  have hquot_reg : IsRegularRing (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) :=
    IsRegularRing.of_ringEquiv eQ.symm
  have hquot_char : CharZero (D ⧸ Ideal.span {algebraMap R D (cuspParamJ O)}) := ⟨fun a b hab ↦ by
    have he := congrArg eQ hab
    rw [map_natCast, map_natCast] at he
    exact Nat.cast_injective he⟩
  exact ⟨hD_reg, hD_dim ▸ hprops.2.1, hD_dim ▸ hprops.2.2.1, hquot_reg, hquot_char⟩

end StrictHenselizationProps

end Lib.HilbertModularForms.Geometry.Classical.X1
