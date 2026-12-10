module

public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFUncondConj
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.ModularForm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Dimension
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Subspace
import Lib.HilbertModularForms.Geometry.Engine.GaloisDescentQExp
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Geometry.Engine.RationalLatticeBridge
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Even

/-! # Weight-2 cusp form and Eisenstein `q`-expansion rationality over `ℚ` -/
@[expose] public section
noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm NumberField UpperHalfPlane
open TauCeti TauCeti.EisensteinSeries Lib.HilbertModularForms
open scoped Manifold MatrixGroups ModularForm nonZeroDivisors Topology

namespace Lib.HilbertModularForms.Geometry.Engine

lemma qExp_eq_of_classical_eq {k : ℤ} {𝔫 : (Ideal (𝓞 ℚ))⁰} {f : AdelicFn ℚ}
    (hf : f ∈ ModularForms k (K1 𝔫))
    (Fcl : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) k)
    (hF : ∀ z : ℍ, Fcl z = ratComponentToFun ratDefaultPolData f z) :
    qExp ratDefaultPolData k f = qExp ratDefaultPolData k (ratFunToAdelic k 𝔫 Fcl) := by
  have h1 := rat_qExp_eq_classical_qExpansion ratDefaultPolData rfl hf Fcl hF
  have h2 := rat_qExp_of_classical Fcl
  refine Prod.ext (funext fun x ↦ (h1.2 x).trans (h2.2 x).symm) (funext fun cl ↦ ?_)
  rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
  exact h1.1.trans h2.1.symm

def rat_qMap2 (𝔫 : (Ideal (𝓞 ℚ))⁰) :
    ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) 2 →ₗ[ℂ] QExpansion ℚ ℂ where
  toFun Fcl := qExp ratDefaultPolData 2 (ratFunToAdelic 2 𝔫 Fcl)
  map_add' f g := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩
    have h1 := rat_qExp_of_classical f
    have h2 := rat_qExp_of_classical g
    have h12 := rat_qExp_of_classical (f + g)
    refine Prod.ext (funext fun x ↦ ?_) (funext fun cl ↦ ?_)
    · change (qExp _ _ _).coeff x = (qExp _ _ _).coeff x + (qExp _ _ _).coeff x
      rw [h12.2 x, h1.2 x, h2.2 x, FunLike.coe_add,
        ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map _), map_add]
    · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
      change (qExp _ _ _).const 1 = (qExp _ _ _).const 1 + (qExp _ _ _).const 1
      rw [h12.1, h1.1, h2.1, FunLike.coe_add,
        ModularForm.qExpansion_add one_pos (one_mem_strictPeriods_Gamma1_map _), map_add]
  map_smul' c f := by
    have : NeZero (Ideal.absNorm 𝔫.1) := ⟨(rat_ideal_eq_span_absNorm 𝔫).2.ne'⟩
    have h1 := rat_qExp_of_classical f
    have hc := rat_qExp_of_classical (c • f)
    refine Prod.ext (funext fun x ↦ ?_) (funext fun cl ↦ ?_)
    · change (qExp _ _ _).coeff x = c * (qExp _ _ _).coeff x
      rw [hc.2 x, h1.2 x, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _), map_smul, smul_eq_mul]
    · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
      change (qExp _ _ _).const 1 = c * (qExp _ _ _).const 1
      rw [hc.1, h1.1, FunLike.coe_smul,
        ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods_Gamma1_map _), map_smul, smul_eq_mul]

lemma rat_cuspForm_mem_cuspFormsOver2 (𝔫 : (Ideal (𝓞 ℚ))⁰) [NeZero (Ideal.absNorm 𝔫.1)]
    (Fcl : CuspForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) 2) :
    rat_qMap2 𝔫 (Fcl : ModularForm _ 2) ∈ cuspFormsOver ratDefaultPolData 2 (K1 𝔫) ℂ := by
  have hmem := Submodule.mem_map_of_mem (f := (rat_qMap2 𝔫).comp CuspForm.toModularFormₗ)
    (rat_cuspForm_mem_span_rat (k := 2) le_rfl Fcl)
  rw [Submodule.map_span] at hmem
  refine (Submodule.span_le.mpr <| Set.image_subset_iff.mpr fun G hG ↦ ?_) hmem
  obtain ⟨D, hD, hDZ⟩ := CuspForm.exists_nsmul_qExpansion_coeff_eq_intCast G hG
  choose r hr using hG
  let q : QExpansion ℚ ℚ := (fun 𝔪 ↦ r (Ideal.absNorm 𝔪.1), fun _ ↦ r 0)
  have hpair := rat_qExp_of_classical
    (G : ModularForm ((Gamma1 (Ideal.absNorm 𝔫.1)).map (mapGL ℝ)) 2)
  have hq : QExpansion.map (algebraMap ℚ ℂ) q = rat_qMap2 𝔫 G :=
    Prod.ext (funext fun 𝔪 ↦ (hr (Ideal.absNorm 𝔪.1)).symm.trans (hpair.2 𝔪).symm)
      (funext fun cl ↦ by
        rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
        exact (hr 0).symm.trans hpair.1.symm)
  exact mem_cuspFormsOver_complex_of_rat_bddDenom ratDefaultPolData 2 𝔫
    ⟨⟨ratFunToAdelic 2 𝔫 G,
      ModularForms_le_holomorphic _ _ (@ratModularFormToAdelic_mem 2 𝔫 (G : ModularForm _ 2))⟩,
      ratCuspFormToAdelic_mem G, rfl⟩
    q hq D (Int.natCast_ne_zero.mpr hD)
    (fun 𝔪 ↦ ⟨(hDZ (Ideal.absNorm 𝔪.1)).choose, Rat.cast_injective (α := ℂ)
      (by simpa [q, hr, nsmul_eq_mul] using (hDZ (Ideal.absNorm 𝔪.1)).choose_spec.symm)⟩)
    (fun _ ↦ ⟨(hDZ 0).choose, Rat.cast_injective (α := ℂ)
      (by simpa [q, hr, nsmul_eq_mul] using (hDZ 0).choose_spec.symm)⟩)

private lemma liftChar2 {N u : ℕ} [NeZero N] (hu : u ∣ N) (ψ : DirichletCharacter ℂ u) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ N.totient) :
    let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    ∃ χ : DirichletCharacter K u, χ.ringHomComp K.val.toRingHom = ψ ∧ ∀ x, IsIntegral ℤ (χ x) := by
  classical
  intro K
  have : NeZero u := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hu⟩
  have hM0 : N.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos N)).ne'
  have : NeZero N.totient := ⟨hM0⟩
  let ζK : K := ⟨ζ, IntermediateField.subset_adjoin ℚ _ rfl⟩
  have hζK_int : IsIntegral ℤ ζK :=
    (IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ).isIntegral (Nat.pos_of_ne_zero hM0)
  have hex : ∀ x : ZMod u, ∃ y : K, (y : ℂ) = ψ x ∧ IsIntegral ℤ y := fun x ↦
    if hx : IsUnit x then by
      have hord : x ^ u.totient = 1 := by
        rw [← hx.unit_spec, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient,
          pow_card_eq_one, Units.val_one]
      obtain ⟨m, hm⟩ := Nat.totient_dvd_of_dvd hu
      obtain ⟨j, _, hj⟩ := hζ.eq_pow_of_pow_eq_one
        (by rw [hm, pow_mul, ← map_pow, hord, map_one, one_pow] : (ψ x) ^ N.totient = 1)
      exact ⟨ζK ^ j, by simpa [ζK] using hj, hζK_int.pow j⟩
    else ⟨0, by simp [MulChar.map_nonunit ψ hx], isIntegral_zero⟩
  refine ⟨{ toFun := fun x ↦ (hex x).choose
            map_one' := Subtype.val_injective (by simpa using (hex 1).choose_spec.1)
            map_mul' := fun x y ↦ Subtype.val_injective (by
              simp only [IntermediateField.coe_mul]
              rw [(hex _).choose_spec.1, (hex _).choose_spec.1, (hex _).choose_spec.1, map_mul])
            map_nonunit' := fun x hx ↦ Subtype.val_injective
              (by simpa [MulChar.map_nonunit ψ hx] using (hex x).choose_spec.1) },
    by ext x; exact (hex x).choose_spec.1, fun x ↦ (hex x).choose_spec.2⟩

/-- Every weight-2 Eisenstein series `a.weightTwoForm` lies in `formsOver P 2 (K1 𝔫) ℂ`. -/
theorem rat_weightTwoEisenstein_mem_formsOver (P : PolarizationData ℚ) (𝔫 : (Ideal (𝓞 ℚ))⁰)
    [NeZero (Ideal.absNorm 𝔫.1)] (a : CharIndex (Ideal.absNorm 𝔫.1) 2) :
    qExp P 2 (ratFunToAdelic 2 𝔫 a.weightTwoForm) ∈ formsOver P 2 (K1 𝔫) ℂ := by
  classical
  rw [rat_formsOver_eq_default,
    qExp_independent_of_P P ratDefaultPolData (ratModularFormToAdelic_mem a.weightTwoForm)]
  by_cases h1 : a.psi = 1 ∧ a.phi = 1
  · have hpair := rat_qExp_of_classical a.weightTwoForm
    let fℤ : ℕ → ℤ := fun n ↦ if n = 0 then 1 - (a.t : ℤ) else
      -24 * ((ArithmeticFunction.sigma 1 n : ℤ) -
        if a.t ∣ n then (a.t : ℤ) * (ArithmeticFunction.sigma 1 (n / a.t) : ℤ) else 0)
    have hfℤ (n : ℕ) : (qExpansion 1 a.weightTwoForm).coeff n = fℤ n :=
      (eq_or_ne n 0).elim
        (fun h0 ↦ by
          subst h0
          have : NeZero a.t := NeZero.of_dvd a.t_dvd
          rw [CharIndex.weightTwoForm_of_eq_one a h1]
          change (qExpansion 1 (correctedE2 a.t)).coeff 0 = _
          simp [fℤ, qExpansion_coeff_correctedE2])
        fun hn ↦ by rw [a.qExpansion_weightTwoForm_coeff_of_eq_one h1 hn]; simp [fℤ, hn]
    let c : QExpansion ℚ ℤ := (fun 𝔪 ↦ fℤ (Ideal.absNorm 𝔪.1), fun _ ↦ fℤ 0)
    have hc : QExpansion.map (Int.castRingHom ℂ) c =
        qExp ratDefaultPolData 2 (ratFunToAdelic 2 𝔫 a.weightTwoForm) :=
      Prod.ext (funext fun x ↦ by change (fℤ (Ideal.absNorm x.1) : ℂ) = (qExp _ _ _).coeff x; rw [hpair.2 x, hfℤ])
        (funext fun cl ↦ by
          rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
          change (fℤ 0 : ℂ) = (qExp _ _ _).const 1
          rw [hpair.1, hfℤ 0])
    rw [← hc]
    exact Submodule.subset_span
      ⟨c, ⟨⟨_, ModularForms_le_holomorphic 2 _ (ratModularFormToAdelic_mem _)⟩,
        ratModularFormToAdelic_mem _, hc.symm⟩, rfl⟩
  · have h' := not_and_or.mp h1
    rw [CharIndex.weightTwoForm_of_ne_one a h']
    let N := Ideal.absNorm 𝔫.1
    have hM0 : N.totient ≠ 0 := (Nat.totient_pos.mpr (NeZero.pos N)).ne'
    have : NeZero N.totient := ⟨hM0⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N.totient)
    have hζ : IsPrimitiveRoot ζ N.totient := Complex.isPrimitiveRoot_exp N.totient hM0
    let K := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
    have : IsCyclotomicExtension {N.totient} ℚ K :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (K := ℚ) (L := ℂ)
        N.totient K hζ).mpr rfl
    have : FiniteDimensional ℚ K := IsCyclotomicExtension.finite_of_singleton N.totient ℚ K
    have : NumberField K := ⟨⟩
    have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N.totient} ℚ K
    obtain ⟨ψK, hψK, hψK_int⟩ := liftChar2 a.u_dvd a.psi ζ hζ
    obtain ⟨φK, hφK, hφK_int⟩ := liftChar2 a.v_dvd a.phi ζ hζ
    have : NeZero a.v := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) a.v_dvd⟩
    let q_a : QExpansion ℚ K :=
      (fun 𝔪 ↦ if a.t ∣ Ideal.absNorm 𝔪.1 then
        DirichletCharacter.twistedDivisorSum 1 ψK φK (Ideal.absNorm 𝔪.1 / a.t) else 0,
       fun _ ↦ if a.u = 1 then -DirichletCharacter.generalizedBernoulli φK 2 / 4 else 0)
    have hmap_q (ι : K →+* ℂ) (hne : ψK.ringHomComp ι ≠ 1 ∨ φK.ringHomComp ι ≠ 1)
        (hφ_p : DirichletCharacter.IsPrimitive (φK.ringHomComp ι))
        (hpar : (ψK.ringHomComp ι) (-1) * (φK.ringHomComp ι) (-1) = 1) :
        QExpansion.map ι q_a = qExp ratDefaultPolData 2
          (ratFunToAdelic 2 𝔫 (normalizedCharG2MFRaise (ψK.ringHomComp ι) (φK.ringHomComp ι)
            a.t a.level_dvd)) := by
      have hpair := rat_qExp_of_classical
        (normalizedCharG2MFRaise (ψK.ringHomComp ι) (φK.ringHomComp ι) a.t a.level_dvd)
      refine Prod.ext (funext fun x ↦ ?_) (funext fun cl ↦ ?_)
      · change ι (q_a.1 x) = (qExp _ _ _).coeff x
        rw [hpair.2 x, qExpansion_normalizedCharG2MFRaise_coeff _ _ a.level_dvd hne hpar hφ_p
          (rat_ideal_eq_span_absNorm x).2.ne']
        dsimp only [q_a]
        split_ifs <;> simp [DirichletCharacter.twistedDivisorSum_apply, map_sum, map_mul,
          MulChar.ringHomComp_apply]
      · rw [@Subsingleton.elim _ subsingleton_narrowClassGroup_rat cl 1]
        change ι (q_a.2 1) = (qExp _ _ _).const 1
        rw [hpair.1, qExpansion_normalizedCharG2MFRaise_coeff_zero _ _ a.level_dvd hne hφ_p]
        dsimp only [q_a]
        split_ifs
        · rw [map_div₀, map_neg, map_ofNat,
            show φK.ringHomComp ι = φK.ringHomComp ↑ι.toRatAlgHom from rfl,
            show ι (φK.generalizedBernoulli 2) = ι.toRatAlgHom (φK.generalizedBernoulli 2) from rfl,
            ← DirichletCharacter.map_generalizedBernoulli φK ι.toRatAlgHom 2]
        · rw [map_zero]
    have hKval := hmap_q K.val.toRingHom (hψK ▸ hφK ▸ h') (hφK ▸ a.phi_primitive)
      (by rw [hψK, hφK]; simpa using a.parity)
    rw [show normalizedCharG2MFRaise (ψK.ringHomComp K.val.toRingHom) (φK.ringHomComp K.val.toRingHom)
      a.t a.level_dvd = normalizedCharG2MFRaise a.psi a.phi a.t a.level_dvd from by rw [hψK, hφK]]
      at hKval
    rw [← hKval]
    let r (x : ZMod a.v) : ℚ :=
      (a.v : ℚ) * ((Polynomial.bernoulli 2).eval (((if x = 0 then a.v else x.val : ℕ) : ℚ) / a.v)) / (-4)
    let D : ℤ := ∏ x : ZMod a.v, ((r x).den : ℤ)
    refine mem_intSpan_of_galoisStable_bddDenom K.val.toRingHom
      (qExpImage ratDefaultPolData 2 (ModularForms 2 (K1 𝔫))) q_a (fun σ ↦ ?_) D
      (Finset.prod_ne_zero_iff.mpr fun x _ ↦ Int.natCast_ne_zero.mpr (r x).den_nz)
      (fun 𝔪 ↦ ?_) fun cl ↦ ?_
    · let ι := K.val.toRingHom.comp σ.toRingHom
      have hfix {m : ℕ} (χ : DirichletCharacter K m) (h : χ (-1) * χ (-1) = 1) :
          (χ.ringHomComp ι) (-1) = (χ.ringHomComp K.val.toRingHom) (-1) :=
        (sq_eq_one_iff.mp (by rw [← sq] at h; exact h)).elim
          (fun h ↦ by simp [MulChar.ringHomComp_apply, h])
          (fun h ↦ by simp [MulChar.ringHomComp_apply, h])
      have hne' : ψK.ringHomComp ι ≠ 1 ∨ φK.ringHomComp ι ≠ 1 := not_and_or.mp fun ⟨hp, hq⟩ ↦ h1
        ⟨hψK ▸ by
          ext x
          simpa [MulChar.ringHomComp_apply, ι] using σ.injective (Subtype.val_injective
            (by simpa [MulChar.ringHomComp_apply, ι] using DFunLike.congr_fun hp (x : ZMod a.u))),
         hφK ▸ by
          ext x
          simpa [MulChar.ringHomComp_apply, ι] using σ.injective (Subtype.val_injective
            (by simpa [MulChar.ringHomComp_apply, ι] using DFunLike.congr_fun hq (x : ZMod a.v)))⟩
      rw [hmap_q ι hne'
        ((DirichletCharacter.isPrimitive_ringHomComp_iff φK ι ι.injective).mpr
          ((DirichletCharacter.isPrimitive_ringHomComp_iff φK K.val.toRingHom Subtype.val_injective).mp
            (hφK ▸ a.phi_primitive)))
        (by
          rw [hfix ψK (by rw [← map_mul, neg_one_mul, neg_neg, map_one]),
            hfix φK (by rw [← map_mul, neg_one_mul, neg_neg, map_one]), hψK, hφK]
          simpa using a.parity)]
      exact ⟨⟨_, ModularForms_le_holomorphic 2 _ (ratModularFormToAdelic_mem _)⟩,
        ratModularFormToAdelic_mem _, rfl⟩
    · refine ⟨⟨(D : K) * q_a.1 𝔪, (isIntegral_intCast D).mul ?_⟩, rfl⟩
      dsimp only [q_a]
      split_ifs
      · rw [DirichletCharacter.twistedDivisorSum_apply]
        exact IsIntegral.sum _ fun d _ ↦ ((hψK_int _).mul (hφK_int _)).mul ((isIntegral_natCast d).pow _)
      · exact isIntegral_zero
    · refine ⟨⟨(D : K) * q_a.2 cl, ?_⟩, rfl⟩
      dsimp only [q_a]
      split_ifs
      · have hber : -DirichletCharacter.generalizedBernoulli φK 2 / 4 =
            ∑ x : ZMod a.v, φK x * ((r x : ℚ) : K) := by
          rw [DirichletCharacter.generalizedBernoulli_def, div_eq_mul_inv, neg_mul,
            Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by simp [r]; ring
        rw [hber, Finset.mul_sum]
        refine IsIntegral.sum _ fun x _ ↦ by
          obtain ⟨k₀, hk₀⟩ := Finset.dvd_prod_of_mem (fun y : ZMod a.v ↦ ((r y).den : ℤ))
            (Finset.mem_univ x)
          have hz : ((D : ℚ) * r x : ℚ) = ((k₀ * (r x).num : ℤ) : ℚ) := by
            rw [show D = (r x).den * k₀ from hk₀]
            push_cast
            rw [mul_comm ((r x).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
          have hmul : (D : K) * (φK x * ((r x : ℚ) : K)) = φK x * ((k₀ * (r x).num : ℤ) : K) := by
            have := congrArg (algebraMap ℚ K) hz
            simp only [map_mul, eq_ratCast, Rat.cast_intCast] at this
            rw [mul_left_comm, ← this]
          rw [hmul]
          exact (hφK_int x).mul (isIntegral_intCast _)
      · rw [mul_zero]
        exact isIntegral_zero

end Lib.HilbertModularForms.Geometry.Engine
