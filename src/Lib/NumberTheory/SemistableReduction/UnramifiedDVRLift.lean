module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.NumberTheory.SemistableReduction.LocalFieldDVR
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
public import TauCeti.AlgebraicGeometry.Neron.BaseChange
public import TauCeti.CategoryTheory.Comma.Over.Pullback
public import TauCeti.RingTheory.Henselian.Etale
public import TauCeti.RingTheory.StrictHenselization.Lift
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.TypeStar

/-!
# Unramified DVR Lifts and Base Change for Néron Models and Split Tori
Lifts finite residue-field extensions of a DVR `V` to finite étale local DVR extensions `V'`,
identifies strict henselizations along finite étale local DVR extensions, transfers the Néron
mapping property along such base changes, and identifies base change of split tori.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry.Neron
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.NumberTheory.SemistableReduction

/-! ### 1. Lifting finite residue-field extensions to finite étale DVRs -/

/-- Lift a finite extension `k' / ResidueField V` of the residue field of a DVR `V` to a finite
étale local DVR extension `V' / V` with residue field `≃ₐ[ResidueField V] k'`. -/
theorem exists_finite_etale_dvr_of_finite_field_ext
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Finite (IsLocalRing.ResidueField V)]
    (k' : Type) [Field k'] [Algebra (IsLocalRing.ResidueField V) k'] [Finite k'] :
    ∃ (V' : Type) (_ : CommRing V') (_ : IsDomain V') (_ : IsDiscreteValuationRing V')
      (_ : Finite (IsLocalRing.ResidueField V')) (_ : Algebra V V') (_ : Module.Finite V V')
      (_ : Algebra.Etale V V') (_ : IsLocalHom (algebraMap V V')),
      Nonempty (IsLocalRing.ResidueField V' ≃ₐ[IsLocalRing.ResidueField V] k') := by
  let k := IsLocalRing.ResidueField V
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k k'
  let f₀ : k[X] := minpoly k α
  have hf₀_monic : f₀.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral α)
  have hf₀_irr : Irreducible f₀ := minpoly.irreducible (Algebra.IsIntegral.isIntegral α)
  have hf₀_sep : f₀.Separable := Algebra.IsSeparable.isSeparable k α
  have : Fact (Irreducible f₀) := ⟨hf₀_irr⟩
  let e₀ : AdjoinRoot f₀ ≃ₐ[k] k' :=
    (IntermediateField.adjoinRootEquivAdjoin k (Algebra.IsIntegral.isIntegral α)).trans
      ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)
  have hderiv₀_ne : AdjoinRoot.mk f₀ f₀.derivative ≠ 0 := by
    intro hzero; rw [AdjoinRoot.mk_eq_zero] at hzero
    obtain ⟨a, b, hab⟩ := hf₀_sep
    exact hf₀_irr.not_isUnit (isUnit_of_dvd_one
      (hab ▸ dvd_add (dvd_mul_of_dvd_right dvd_rfl a) (dvd_mul_of_dvd_right hzero b)))
  obtain ⟨f, hf_map, hf_deg, hf_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (residue_surjective (R := V)) f₀) hf₀_monic
  let V' := AdjoinRoot f
  have hfin : Module.Finite V V' := hf_monic.finite_adjoinRoot
  have hnoeth : IsNoetherianRing V' := isNoetherianRing_of_surjective V[X] V' (AdjoinRoot.mk f) AdjoinRoot.mk_surjective
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  let π' : V' := algebraMap V V' ϖ
  let ψ₀ : V →+* AdjoinRoot f₀ := (algebraMap k (AdjoinRoot f₀)).comp (residue V)
  have heval_f : f.eval₂ ψ₀ (AdjoinRoot.root f₀) = 0 := by
    rw [← Polynomial.eval₂_map, hf_map]; simp
  let φ : V' →+* AdjoinRoot f₀ := AdjoinRoot.lift ψ₀ (AdjoinRoot.root f₀) heval_f
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨g₀, rfl⟩ := AdjoinRoot.mk_surjective y
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective (residue V) residue_surjective g₀
    exact ⟨AdjoinRoot.mk f g, by rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]; exact AdjoinRoot.aeval_eq _⟩
  have hφ_alg (r : V) (x : V') : φ (r • x) = residue V r • φ x := by
    rw [Algebra.smul_def, map_mul, Algebra.smul_def]; congr 1
    change φ (AdjoinRoot.mk f (C r)) = _; rw [AdjoinRoot.lift_mk, eval₂_C]; rfl
  let pb := AdjoinRoot.powerBasis' hf_monic; let pb₀ := AdjoinRoot.powerBasis' hf₀_monic
  have hdim : pb.dim = pb₀.dim := hf_deg
  have hφ_ker : RingHom.ker φ = Ideal.span {π'} := by
    refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    · intro x hx; rw [RingHom.mem_ker] at hx
      have hlin : ∑ j : Fin pb₀.dim, residue V (pb.basis.repr x (j.cast hdim.symm)) • pb₀.basis j = 0 := by
        have hxsum := congrArg φ (pb.basis.sum_repr x); rw [hx, map_sum] at hxsum
        rw [← (finCongr hdim).sum_comp]
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hxsum
        rw [hφ_alg, pb.basis_eq_pow, pb₀.basis_eq_pow, finCongr_apply, Fin.cast_cast, Fin.cast_refl]
        congr 1; change _ = φ (AdjoinRoot.root f ^ (i : ℕ))
        rw [map_pow, AdjoinRoot.lift_root, AdjoinRoot.powerBasis'_gen, Fin.val_cast]
      have hdiv : ∀ i : Fin pb.dim, ∃ b : V, pb.basis.repr x i = ϖ * b := fun i ↦ by
        have h0 := (Fintype.linearIndependent_iff.mp pb₀.basis.linearIndependent) _ hlin (i.cast hdim)
        simp only [Fin.cast_cast, Fin.cast_refl, id_eq] at h0
        have hm : pb.basis.repr x i ∈ maximalIdeal V := (residue_eq_zero_iff (pb.basis.repr x i)).mp h0
        rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
      choose b hb using hdiv; rw [Ideal.mem_span_singleton]
      refine ⟨∑ i : Fin pb.dim, b i • pb.basis i, ?_⟩
      calc
        x = ∑ i : Fin pb.dim, pb.basis.repr x i • pb.basis i := (pb.basis.sum_repr x).symm
        _ = ∑ i : Fin pb.dim, π' * (b i • pb.basis i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [hb i, ← smul_eq_mul, smul_assoc, Algebra.smul_def]
        _ = π' * ∑ i : Fin pb.dim, b i • pb.basis i := (Finset.mul_sum _ _ _).symm
    · change φ (AdjoinRoot.mk f (C ϖ)) = 0; rw [AdjoinRoot.lift_mk, eval₂_C]
      change algebraMap k (AdjoinRoot f₀) (residue V ϖ) = 0
      rw [(residue_eq_zero_iff ϖ).mpr (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl), map_zero]
  have hker_max : (RingHom.ker φ).IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have : Algebra.IsIntegral V V' := Algebra.IsIntegral.of_finite V V'
  have hloc : IsLocalRing V' := IsLocalRing.of_unique_max_ideal ⟨RingHom.ker φ, hker_max, fun I hI ↦ by
    have hcomap : I.comap (algebraMap V V') = maximalIdeal V :=
      IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := V) I)
    have hle : RingHom.ker φ ≤ I := by
      rw [hφ_ker, Ideal.span_le, Set.singleton_subset_iff]
      change algebraMap V V' ϖ ∈ I; rw [← Ideal.mem_comap, hcomap, hϖ.maximalIdeal_eq]
      exact Ideal.subset_span rfl
    exact (hker_max.eq_of_le hI.ne_top hle).symm⟩
  have hmax_eq_ker : maximalIdeal V' = RingHom.ker φ := (IsLocalRing.eq_maximalIdeal hker_max).symm
  have hmax_eq : maximalIdeal V' = Ideal.span {π'} := hmax_eq_ker.trans hφ_ker
  have hloc_hom : IsLocalHom (algebraMap V V') := ⟨fun a ha ↦ by_contra fun hnu ↦ by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hϖ.maximalIdeal_eq ▸ (mem_maximalIdeal a).mpr hnu)
    have ha_max : algebraMap V V' a ∈ maximalIdeal V' := by
      rw [hmax_eq, Ideal.mem_span_singleton]; exact ⟨algebraMap V V' b, by rw [hb, map_mul]⟩
    exact (maximalIdeal.isMaximal V').ne_top (Ideal.eq_top_of_isUnit_mem _ ha_max ha)⟩
  have hres_equiv : IsLocalRing.ResidueField V' ≃ₐ[k] k' := by
    let e1 : IsLocalRing.ResidueField V' ≃+* AdjoinRoot f₀ :=
      (Ideal.quotEquivOfEq hmax_eq_ker).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
    have e1_mk (x : V') : e1 (residue V' x) = φ x := rfl
    refine AlgEquiv.trans { e1 with commutes' := fun c ↦ ?_ } e₀
    obtain ⟨r, rfl⟩ := residue_surjective c; rw [ResidueField.algebraMap_residue]
    change e1 (residue V' (algebraMap V V' r)) = _; rw [e1_mk]
    change φ (AdjoinRoot.mk f (C r)) = _; rw [AdjoinRoot.lift_mk, eval₂_C]; rfl
  have hfin_res : Finite (IsLocalRing.ResidueField V') := Finite.of_equiv k' hres_equiv.symm.toEquiv
  have hetale : Algebra.Etale V V' := by
    have hderiv_unit : IsUnit (AdjoinRoot.mk f f.derivative) := by
      rw [← notMem_maximalIdeal, hmax_eq_ker, RingHom.mem_ker]; intro h0; apply hderiv₀_ne
      rw [← h0, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← Polynomial.derivative_map, hf_map]
      exact (AdjoinRoot.aeval_eq f₀.derivative).symm
    obtain ⟨p₁, hp₁⟩ := AdjoinRoot.mk_surjective (↑hderiv_unit.unit⁻¹ : V')
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_eq_zero.mp (show AdjoinRoot.mk f (f.derivative * p₁ - 1) = 0 by
      rw [map_sub, map_mul, map_one, hp₁, IsUnit.mul_val_inv, sub_self])
    let P : StandardEtalePair V := ⟨f, hf_monic, 1, p₁, -q, 0, by rw [pow_zero]; linear_combination hq⟩
    have hP : P.HasMap (AdjoinRoot.root f) := ⟨by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self], by simp [P]⟩
    have hPX : Polynomial.eval₂ (↑(Algebra.ofId V P.Ring)) P.X f = 0 := P.hasMap_X.1
    let eEt : P.Ring ≃ₐ[V] V' := AlgEquiv.ofAlgHom (P.lift (AdjoinRoot.root f) hP)
      (AdjoinRoot.liftAlgHom f _ P.X hPX)
      (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, P.lift_X, AlgHom.id_apply]))
      (P.hom_ext (by rw [AlgHom.comp_apply, P.lift_X, AdjoinRoot.liftAlgHom_root, AlgHom.id_apply]))
    have : Algebra.IsStandardEtale V V' := Algebra.IsStandardEtale.of_equiv eEt
    infer_instance
  have hπ'_nz : ∀ x : V', π' * x = 0 → x = 0 := fun x hx ↦ by
    have hsum : ∑ i : Fin pb.dim, (ϖ * pb.basis.repr x i) • pb.basis i = 0 := by
      simp_rw [← smul_eq_mul, smul_assoc]; rw [← Finset.smul_sum, pb.basis.sum_repr, Algebra.smul_def]; exact hx
    have hcoeff := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent _ hsum
    rw [← pb.basis.sum_repr x]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [(mul_eq_zero.mp (hcoeff i)).resolve_left hϖ.ne_zero, zero_smul]
  have hπ'_pow_nz : ∀ (n : ℕ) (x : V'), π' ^ n * x = 0 → x = 0 := fun n ↦ by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; exact ih x (hπ'_nz _ (by rwa [pow_succ', mul_assoc] at hx))
  have hπ'_ne : π' ≠ 0 := fun h0 ↦ one_ne_zero (hπ'_nz 1 (by rw [h0, zero_mul]))
  have : Nontrivial V' := ⟨⟨π', 0, hπ'_ne⟩⟩
  have : NoZeroDivisors V' := ⟨fun {x y} hxy ↦ by_contra fun hne ↦ by
    obtain ⟨hx0, hy0⟩ := not_or.mp hne
    have hpow_repr : ∀ z : V', z ≠ 0 → ∃ (n : ℕ) (u : V'), IsUnit u ∧ z = u * π' ^ n := fun z hz ↦ by
      have hinf := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal V') (maximalIdeal.isMaximal V').ne_top
      have hex : ∃ n : ℕ, z ∉ maximalIdeal V' ^ (n + 1) := by
        by_contra hall; push Not at hall
        have hzbot : z ∈ (⨅ n, maximalIdeal V' ^ n : Ideal V') :=
          Ideal.mem_iInf.mpr fun n ↦ match n with | 0 => by simp | k + 1 => hall k
        rw [hinf, Ideal.mem_bot] at hzbot; exact hz hzbot
      classical
      let n := Nat.find hex
      have hzn : z ∈ maximalIdeal V' ^ n := by cases h : n with
        | zero => simp
        | succ k => exact by_contra fun hm ↦
            Nat.find_min hex (show k < Nat.find hex by rw [show Nat.find hex = k + 1 from h]; exact Nat.lt_succ_self k) hm
      rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hzn
      obtain ⟨u, hu⟩ := hzn; refine ⟨n, u, ?_, hu.trans (mul_comm _ _)⟩
      rw [← notMem_maximalIdeal, hmax_eq, Ideal.mem_span_singleton]; rintro ⟨v, rfl⟩
      have hn : z ∉ maximalIdeal V' ^ (n + 1) := Nat.find_spec hex
      apply hn; rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨v, by rw [hu, pow_succ']; ring⟩
    obtain ⟨n, u, hu, rfl⟩ := hpow_repr x hx0; obtain ⟨m, v, hv, rfl⟩ := hpow_repr y hy0
    exact (hu.mul hv).ne_zero (hπ'_pow_nz (n + m) (u * v) (by linear_combination hxy))⟩
  have hdom : IsDomain V' := NoZeroDivisors.to_isDomain V'
  have hnot_field : ¬ IsField V' := by
    rw [isField_iff_maximalIdeal_eq, hmax_eq]; exact mt Ideal.span_singleton_eq_bot.mp hπ'_ne
  have hprin : (maximalIdeal V').IsPrincipal := ⟨⟨π', hmax_eq⟩⟩
  have hdvr : IsDiscreteValuationRing V' := ((IsDiscreteValuationRing.TFAE V' hnot_field).out 1 5).mpr hprin
  exact ⟨V', inferInstance, hdom, hdvr, hfin_res, inferInstance, hfin, hetale, hloc_hom, ⟨hres_equiv⟩⟩

/-! ### 2. Strict henselization equivalence for finite étale DVR extensions -/

private instance isLocalHom_algebraMap_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    IsLocalHom (algebraMap V (strictHenselizationDVR V)) := by
  let : Algebra V (AlgebraicClosure (ResidueField V)) := Algebra.compHom _ (algebraMap V (ResidueField V))
  have : IsLocalHom (algebraMap V (AlgebraicClosure (ResidueField V))) := isLocalHom_toAlgClosureRes V
  exact TauCeti.StrictHenselization.isLocalHom_algebraMap V _

private instance henselianLocalRing_strictHenselizationDVR (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    HenselianLocalRing (strictHenselizationDVR V) := by
  let : Algebra V (AlgebraicClosure (ResidueField V)) := Algebra.compHom _ (algebraMap V (ResidueField V))
  exact TauCeti.StrictHenselization.henselianLocalRing V _

private lemma strictHenselizationResidueEquiv_algebraMap (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] (r : R) :
    strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) (algebraMap R (strictHenselizationDVR R) r)) =
      algebraMap (ResidueField R) (AlgebraicClosure (ResidueField R)) (residue R r) := by
  let instAlg : Algebra R (AlgebraicClosure (ResidueField R)) := Algebra.compHom _ (algebraMap R (ResidueField R))
  let instTower : IsScalarTower R (ResidueField R) (AlgebraicClosure (ResidueField R)) := ⟨fun a x y ↦ smul_assoc (algebraMap R (ResidueField R) a) x y⟩
  change (@TauCeti.StrictHenselization.residueFieldEquiv R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _) (residue _ (algebraMap R _ r)) = _
  rw [@TauCeti.StrictHenselization.residueFieldEquiv_residue R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _, AlgHom.commutes]; rfl

private lemma strictHenselizationDVR_existsUnique_lift (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    {S : Type} [CommRing S] [HenselianLocalRing S] [Algebra R S] (φ : AlgebraicClosure (ResidueField R) →+* ResidueField S)
    (hφ : ∀ r : R, φ (algebraMap (ResidueField R) _ (residue R r)) = residue S (algebraMap R S r)) :
    ∃! f : strictHenselizationDVR R →ₐ[R] S, ∀ x, residue S (f x) = φ (strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) x)) := by
  let instAlg : Algebra R (AlgebraicClosure (ResidueField R)) := Algebra.compHom _ (algebraMap R (ResidueField R))
  let instTower : IsScalarTower R (ResidueField R) (AlgebraicClosure (ResidueField R)) := ⟨fun a x y ↦ smul_assoc (algebraMap R (ResidueField R) a) x y⟩
  have hres (x : strictHenselizationDVR R) : strictHenselizationResidueEquiv R (residue (strictHenselizationDVR R) x) =
      @TauCeti.StrictHenselization.toTarget R (AlgebraicClosure (ResidueField R)) _ _ instAlg x :=
    @TauCeti.StrictHenselization.residueFieldEquiv_residue R (AlgebraicClosure (ResidueField R)) _ _ _ instAlg _ instTower _ x
  obtain ⟨f, hf, huniq⟩ := @TauCeti.StrictHenselization.existsUnique_lift R (AlgebraicClosure (ResidueField R)) S _ _ instAlg _ _ _ φ hφ
  exact ⟨f, fun x ↦ by rw [hres x]; exact hf x, fun g hg ↦ huniq g fun x ↦ by rw [← hres x]; exact hg x⟩

private lemma strictHenselizationDVR_eq_id (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
    (f : strictHenselizationDVR R →ₐ[R] strictHenselizationDVR R)
    (hf : ∀ x, residue (strictHenselizationDVR R) (f x) = residue (strictHenselizationDVR R) x) : f = AlgHom.id R (strictHenselizationDVR R) := by
  obtain ⟨_, _, huniq⟩ := strictHenselizationDVR_existsUnique_lift R (S := strictHenselizationDVR R) (strictHenselizationResidueEquiv R).symm.toRingHom
    fun a ↦ by rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, ← strictHenselizationResidueEquiv_algebraMap R a, RingEquiv.symm_apply_apply]
  exact (huniq f fun x ↦ by rw [hf x]; exact (RingEquiv.symm_apply_apply _ _).symm).trans (huniq (AlgHom.id R _) fun x ↦ (RingEquiv.symm_apply_apply _ _).symm).symm

private lemma ringHom_surjective_of_isAlgClosed_isAlgebraic {A B : Type*} [Field A] [IsAlgClosed A] [Field B] (f : A →+* B)
    (halg : letI : Algebra A B := f.toAlgebra; Algebra.IsAlgebraic A B) : Function.Surjective f := by
  let : Algebra A B := f.toAlgebra; have : Algebra.IsAlgebraic A B := halg; intro b; have hint : IsIntegral A b := Algebra.IsIntegral.isIntegral b
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (minpoly A b) (minpoly.degree_pos hint).ne'; obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha
  have hu : IsUnit q := ((minpoly.irreducible hint).isUnit_or_isUnit hq).resolve_left fun h ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit h; simp at this
  have heq : minpoly A b = Polynomial.X - Polynomial.C a := Polynomial.eq_of_monic_of_associated (minpoly.monic hint) (Polynomial.monic_X_sub_C a) (Associated.symm ⟨hu.unit, hq.symm⟩)
  have h0 := minpoly.aeval A b; rw [heq] at h0; have h1 : b - algebraMap A B a = 0 := by simpa using h0
  exact ⟨a, (sub_eq_zero.mp h1).symm⟩

/-- Embed a finite étale local DVR extension `V' / V₁` locally into `strictHenselizationDVR V₁`
and identify their strict henselizations over `V'`. -/
theorem strictHenselizationDVR_equiv_of_finite_etale
    (V₁ V' : Type) [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    [Finite (IsLocalRing.ResidueField V₁)]
    [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Finite (IsLocalRing.ResidueField V')]
    [Algebra V₁ V'] [Module.Finite V₁ V'] [Algebra.Etale V₁ V']
    [IsLocalHom (algebraMap V₁ V')] :
    ∃ (ι : V' →ₐ[V₁] strictHenselizationDVR V₁) (_ : IsLocalHom ι.toRingHom),
      letI : Algebra V' (strictHenselizationDVR V₁) := ι.toRingHom.toAlgebra
      Nonempty (strictHenselizationDVR V' ≃ₐ[V'] strictHenselizationDVR V₁) := by
  have : IsAlgClosed (ResidueField (strictHenselizationDVR V₁)) := IsAlgClosed.of_ringEquiv _ _ (strictHenselizationResidueEquiv V₁).symm
  have : Algebra.IsAlgebraic (ResidueField V₁) (ResidueField V') := Algebra.IsIntegral.isAlgebraic
  let jRes : ResidueField V' →ₐ[ResidueField V₁] ResidueField (strictHenselizationDVR V₁) := IsAlgClosed.lift
  let ψ : V' →ₐ[V₁] ResidueField (strictHenselizationDVR V₁) :=
    { (jRes.toRingHom.comp (residue V')) with
      commutes' := fun a ↦ by change jRes (residue V' (algebraMap V₁ V' a)) = residue _ (algebraMap V₁ _ a); rw [← ResidueField.algebraMap_residue a, jRes.commutes, ResidueField.algebraMap_residue] }
  obtain ⟨ι, hι, _⟩ := (TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V₁) (S := strictHenselizationDVR V₁) (A := V')).existsUnique ψ
  have hι_res (v : V') : residue (strictHenselizationDVR V₁) (ι v) = jRes (residue V' v) := AlgHom.congr_fun hι v
  have hι_loc : IsLocalHom ι.toRingHom := ⟨fun v hv ↦ (residue_ne_zero_iff_isUnit v).mp fun h0 ↦ (residue_ne_zero_iff_isUnit (ι v)).mpr hv (by rw [hι_res, h0, map_zero])⟩
  let : Algebra V' (strictHenselizationDVR V₁) := ι.toRingHom.toAlgebra
  have : IsScalarTower V₁ V' (strictHenselizationDVR V₁) := IsScalarTower.of_algebraMap_eq fun a ↦ (ι.commutes a).symm
  have : IsLocalHom (algebraMap V' (strictHenselizationDVR V₁)) := hι_loc
  have hksh_alg : Algebra.IsAlgebraic (ResidueField V₁) (ResidueField (strictHenselizationDVR V₁)) := ⟨fun w ↦ by
    let eResV := strictHenselizationResidueEquiv V₁; obtain ⟨p, hp0, hpw⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ResidueField V₁) (eResV w)
    refine ⟨p, hp0, eResV.injective ?_⟩; rw [map_zero, ← hpw, Polynomial.aeval_def, Polynomial.aeval_def, ← RingEquiv.coe_toRingHom, Polynomial.hom_eval₂]
    congr 1; exact RingHom.ext fun z ↦ by obtain ⟨a, rfl⟩ := residue_surjective z; exact strictHenselizationResidueEquiv_algebraMap V₁ a⟩
  have : Algebra.IsAlgebraic (ResidueField V') (ResidueField (strictHenselizationDVR V₁)) := Algebra.IsAlgebraic.tower_top (K := ResidueField V₁) (L := ResidueField V')
  let eLift : AlgebraicClosure (ResidueField V') →ₐ[ResidueField V'] ResidueField (strictHenselizationDVR V₁) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (ResidueField V')) (ResidueField (strictHenselizationDVR V₁)) := eLift.toRingHom.toAlgebra
  have : IsScalarTower (ResidueField V') (AlgebraicClosure (ResidueField V')) (ResidueField (strictHenselizationDVR V₁)) := IsScalarTower.of_algebraMap_eq fun z ↦ (eLift.commutes z).symm
  have : Algebra.IsAlgebraic (AlgebraicClosure (ResidueField V')) (ResidueField (strictHenselizationDVR V₁)) := Algebra.IsAlgebraic.tower_top (K := ResidueField V') (L := AlgebraicClosure (ResidueField V'))
  let eRes' : AlgebraicClosure (ResidueField V') ≃+* ResidueField (strictHenselizationDVR V₁) :=
    RingEquiv.ofBijective eLift.toRingHom ⟨RingHom.injective _, ringHom_surjective_of_isAlgClosed_isAlgebraic _ inferInstance⟩
  have heRes'_res (w : V') : eRes' (algebraMap (ResidueField V') _ (residue V' w)) = residue (strictHenselizationDVR V₁) (ι w) :=
    (eLift.commutes (residue V' w)).trans (ResidueField.algebraMap_residue w)
  obtain ⟨fwd, hfwd_res, _⟩ := strictHenselizationDVR_existsUnique_lift V' (S := strictHenselizationDVR V₁) eRes'.toRingHom heRes'_res
  let : Algebra V₁ (strictHenselizationDVR V') := ((algebraMap V' (strictHenselizationDVR V')).comp (algebraMap V₁ V')).toAlgebra
  have : IsScalarTower V₁ V' (strictHenselizationDVR V') := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let φ₀ : AlgebraicClosure (ResidueField V₁) ≃+* ResidueField (strictHenselizationDVR V') :=
    (strictHenselizationResidueEquiv V₁).symm.trans (eRes'.symm.trans (strictHenselizationResidueEquiv V').symm)
  obtain ⟨bwd, hbwd_res, _⟩ := strictHenselizationDVR_existsUnique_lift V₁ (S := strictHenselizationDVR V') φ₀.toRingHom fun a ↦ by
    change (strictHenselizationResidueEquiv V').symm (eRes'.symm ((strictHenselizationResidueEquiv V₁).symm _)) = _
    rw [← strictHenselizationResidueEquiv_algebraMap V₁ a, RingEquiv.symm_apply_apply, ← ι.commutes a,
      ← heRes'_res (algebraMap V₁ V' a), RingEquiv.symm_apply_apply, ← strictHenselizationResidueEquiv_algebraMap V', RingEquiv.symm_apply_apply]; rfl
  have hbwd_comm (v : V') : bwd (ι v) = algebraMap V' (strictHenselizationDVR V') v := AlgHom.congr_fun
    ((TauCeti.HenselianLocalRing.comp_bijective_of_algebra (R := V₁) (S := strictHenselizationDVR V') (A := V')).1 (a₁ := bwd.comp ι)
      (a₂ := IsScalarTower.toAlgHom V₁ V' (strictHenselizationDVR V')) (AlgHom.ext fun w ↦ by
        change residue _ (bwd (ι w)) = residue _ (algebraMap V' _ w); rw [hbwd_res]
        simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
        rw [← heRes'_res w, RingEquiv.symm_apply_apply, ← strictHenselizationResidueEquiv_algebraMap V' w, RingEquiv.symm_apply_apply])) v
  let bwd₁ : strictHenselizationDVR V₁ →ₐ[V'] strictHenselizationDVR V' := { bwd.toRingHom with commutes' := hbwd_comm }
  have hfb : (fwd.restrictScalars V₁).comp bwd = AlgHom.id V₁ (strictHenselizationDVR V₁) := strictHenselizationDVR_eq_id V₁ _ fun x ↦ by
    change residue _ (fwd (bwd x)) = _; rw [hfwd_res, hbwd_res]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply]
  have hbf : bwd₁.comp fwd = AlgHom.id V' (strictHenselizationDVR V') := strictHenselizationDVR_eq_id V' _ fun y ↦ by
    change residue _ (bwd (fwd y)) = _; rw [hbwd_res, hfwd_res]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, φ₀, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  exact ⟨ι, hι_loc, ⟨AlgEquiv.ofAlgHom fwd bwd₁ (AlgHom.ext fun x ↦ AlgHom.congr_fun hfb x) hbf⟩⟩

/-! ### 3. Transfer of the Néron mapping property and split-torus base change -/

private lemma isIso_specMap_of_ringEquiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom),
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id B from RingHom.ext fun _ ↦ by simp, CommRingCat.ofHom_id, Spec.map_id],
    by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from RingHom.ext fun _ ↦ by simp, CommRingCat.ofHom_id, Spec.map_id]⟩

/-- Transfer the Néron mapping property along a `V`-algebra equivalence `Vsh₁ ≃ₐ[V] Vsh₂`. -/
theorem neronMappingProperty_of_algEquiv
    {V Vsh₁ Vsh₂ : Type} [CommRing V] [CommRing Vsh₁] [IsDomain Vsh₁] [CommRing Vsh₂] [IsDomain Vsh₂]
    [Algebra V Vsh₁] [Algebra V Vsh₂]
    (e : Vsh₁ ≃ₐ[V] Vsh₂)
    (𝒜 : Over (Spec (CommRingCat.of V)))
    (hN : NeronMappingProperty
      (Spec.algebraMap Vsh₁ (FractionRing Vsh₁))
      ((Over.pullback (Spec.algebraMap V Vsh₁)).obj 𝒜)) :
    NeronMappingProperty
      (Spec.algebraMap Vsh₂ (FractionRing Vsh₂))
      ((Over.pullback (Spec.algebraMap V Vsh₂)).obj 𝒜) := by
  let g := Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  let eFrac : FractionRing Vsh₁ ≃+* FractionRing Vsh₂ := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  let g' := Spec.map (CommRingCat.ofHom eFrac.toRingHom)
  have : IsIso g := isIso_specMap_of_ringEquiv e.toRingEquiv
  have : IsIso g' := isIso_specMap_of_ringEquiv eFrac
  have hsq_w : Spec.algebraMap Vsh₂ (FractionRing Vsh₂) ≫ g = g' ≫ Spec.algebraMap Vsh₁ (FractionRing Vsh₁) := by
    simp only [Spec.algebraMap, g, g', ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; exact (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv x).symm
  have hN1 := NeronMappingProperty.pullback (IsPullback.of_vert_isIso ⟨hsq_w⟩) hN
  have hcomp : g ≫ Spec.algebraMap V Vsh₁ = Spec.algebraMap V Vsh₂ := by
    simp only [Spec.algebraMap, g, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; exact e.commutes x
  exact MappingProperty.of_iso hN1 ((Over.pullbackCompIsoOfEq hcomp).app 𝒜)

/-- Transfer the Néron mapping property over `strictHenselizationDVR` along a finite étale local DVR extension. -/
theorem neronMappingProperty_baseChange_of_finite_etale
    {V₁ V' : Type} [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    [Finite (IsLocalRing.ResidueField V₁)]
    [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [Finite (IsLocalRing.ResidueField V')]
    [Algebra V₁ V'] [Module.Finite V₁ V'] [Algebra.Etale V₁ V']
    [IsLocalHom (algebraMap V₁ V')]
    (𝒜 : Over (Spec (CommRingCat.of V₁)))
    (hN : NeronMappingProperty
      (Spec.algebraMap (strictHenselizationDVR V₁) (FractionRing (strictHenselizationDVR V₁)))
      ((Over.pullback (Spec.algebraMap V₁ (strictHenselizationDVR V₁))).obj 𝒜)) :
    NeronMappingProperty
      (Spec.algebraMap (strictHenselizationDVR V') (FractionRing (strictHenselizationDVR V')))
      ((Over.pullback (Spec.algebraMap V' (strictHenselizationDVR V'))).obj
        ((Over.pullback (Spec.algebraMap V₁ V')).obj 𝒜)) := by
  obtain ⟨ι, _, ⟨eSh⟩⟩ := strictHenselizationDVR_equiv_of_finite_etale V₁ V'
  let : Algebra V' (strictHenselizationDVR V₁) := ι.toRingHom.toAlgebra
  have hcomp : Spec.algebraMap V' (strictHenselizationDVR V₁) ≫ Spec.algebraMap V₁ V' =
      Spec.algebraMap V₁ (strictHenselizationDVR V₁) := by
    simp only [Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext x; exact ι.commutes x
  have hN' := MappingProperty.of_iso hN ((Over.pullbackCompIsoOfEq hcomp).app 𝒜).symm
  exact neronMappingProperty_of_algEquiv eSh.symm ((Over.pullback (Spec.algebraMap V₁ V')).obj 𝒜) hN'

/-- Base change of a rank-`g` split torus from `k₁` to `k₂` is the rank-`g` split torus over `k₂`. -/
def splitTorusBaseChangeIso (k₁ k₂ : Type) [Field k₁] [Field k₂] [Algebra k₁ k₂] (g : ℕ) :
    TauCeti.SplitTorus.groupScheme k₂ (Fin g) ≅
      (Over.pullback (Spec.algebraMap k₁ k₂)).mapGrp.obj (TauCeti.SplitTorus.groupScheme k₁ (Fin g)) :=
  eqToIso (DiagonalizableGroup.groupScheme_def k₂ (SplitTorus.characterGroup (Fin g))) ≪≫
    (hopfSpec (CommRingCat.of k₂)).mapIso
      (DiagonalizableGroup.baseChangeCoordinateHopfAlgebraIso k₁ k₂ (SplitTorus.characterGroup (Fin g))).op ≪≫
    (AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso (R := k₁) (S := k₂)
      (DiagonalizableGroup.coordinateRing k₁ (SplitTorus.characterGroup (Fin g))).obj).symm ≪≫
    (Over.pullback (Spec.algebraMap k₁ k₂)).mapGrp.mapIso
      (eqToIso (DiagonalizableGroup.groupScheme_def k₁ (SplitTorus.characterGroup (Fin g)))).symm

end Lib.NumberTheory.SemistableReduction
