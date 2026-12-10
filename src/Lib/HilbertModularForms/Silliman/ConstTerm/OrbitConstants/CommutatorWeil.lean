module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalCover
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaDualLattice
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberAutOrbit
public import Lib.NumberTheory.SemistableReduction.WeilPairingThetaBasic
import Lib.Speed
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Weil Pairing via Theta Commutator for `σ`-Conjugation (`Constants/CommutatorWeil`)

1. `rm_sigma_riemannPhase_eq`: for any `σ : ℂ ≃+* ℂ` fixing `(M.X c).ηU τ`, the induced `𝓞 F`-linear
   action `hbc.pullSection` on `(M.X c).fiber (X.ηU τ)` satisfies
   `σ ((m • B).riemannPhase a b) = (m • B).riemannPhase a' b'` for all `m`-torsion points.
2. `exists_zeta_in_KGlob_of_dvd`: for every `d ≠ 0` dividing `M.M_glob * m_aux`,
   `exp (2πi / d)` lies in the image of `orbitKGlobToComplex M`.
3. `polDegree_mul_det_sub_one_mem`: if `σ` fixes `exp (2πi / d)` and `M_mat` represents
   `hbc.pullSection` on `m`-torsion (`m = d * r²`) in a basis `{![1, 0], ![0, π₀]}` aligned with
   `P.ϖ c mod N_big`, then `(polDegree (P.t c) (M.e c) : 𝓞 F) * (M_mat.det - 1) ∈ (d)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Limits MonoidalCategory CartesianMonoidalCategory NumberField Over TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.NumberTheory.SemistableReduction New New.LineBundle New.ThetaTori New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section CommutatorWeil

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma thetaCommutator_eq_of_bundle_eq {K : Type} [Field K] {A : Over (Spec (.of K))}
    [AddObj A] {ι : Type} {L₁ L₂ : LineBundle A.left ι} (hEq : L₁ = L₂)
    (hL₁ : L₁.IsLinearSystem) (hpar₁ : L₁.picClass.ParallelogramLaw)
    (hL₂ : L₂.IsLinearSystem) (hpar₂ : L₂.picClass.ParallelogramLaw)
    (hconst : HasConstFunctions A.hom) (m : ℕ) {x y : 𝟙_ (Over (Spec (.of K))) ⟶ A}
    (hx : m • x = 0) (hy : m • y = 0) :
    thetaCommutator L₁ hL₁ hpar₁ hconst m x y hx hy =
      thetaCommutator L₂ hL₂ hpar₂ hconst m x y hx hy := by
  subst hEq; rfl

/-- `σ`-equivariance of the Riemann phase `(m • B).riemannPhase` on `m`-torsion points of a
complex RM fiber fixed by `σ : ℂ ≃+* ℂ`. -/
theorem rm_sigma_riemannPhase_eq
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO} (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hx : specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ) (m : ℕ)
    {a b a' b' : RMComplexSpace F}
    (ha : m • (X.u τ).expMap a = 0) (hb : m • (X.u τ).expMap b = 0)
    (ha' : (X.u τ).expMap a' =
      (rmConcreteFamily_fiberMap_isGroupBaseChange X hx).pullSection ((X.u τ).expMap a))
    (hb' : (X.u τ).expMap b' =
      (rmConcreteFamily_fiberMap_isGroupBaseChange X hx).pullSection ((X.u τ).expMap b)) :
    let B : ThetaTori.LatticeForm (X.u τ).lattice := rmAutomorphyForm e (r * r * n) τ
    σ ((m • B).riemannPhase a b) = (m • B).riemannPhase a' b' := by
  let A := X.fiber (X.ηU τ)
  let L := X.fiberBundle (X.ηU τ)
  let p := X.fiberMap hx
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hx
  have hpar : L.picClass.ParallelogramLaw := fun _ x y ↦ by
    have hc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
    simpa only [L, RMConcreteFamily.fiberBundle, hc.atPoint_picClass_pull, map_add, map_sub,
      map_zero] using X.parallelogram (hc.pointEquiv x) (hc.pointEquiv y)
  have hconst : HasConstFunctions A.hom := hasConstFunctions_of_uniformisation (X.u τ)
  have hL_pull : L.pull (Y := A.left) p.left = L := by
    dsimp only [L]
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
    exact congrArg X.N_U.pull
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).isPullback.lift_fst _ _ _)
  have ha'0 : m • (X.u τ).expMap a' = 0 := by rw [ha', ← map_nsmul, ha, map_zero]
  have hb'0 : m • (X.u τ).expMap b' = 0 := by rw [hb', ← map_nsmul, hb, map_zero]
  have hbase := map_thetaCommutator_of_baseChange σ.toRingHom hbc L (X.u_theta τ).isLinearSystem
    hpar hconst hconst m ha hb ha'0 hb'0
    (by rw [ha']; exact hbc.pullSection_comp _)
    (by rw [hb']; exact hbc.pullSection_comp _)
  have hθ_lhs := thetaCommutator_eq_riemannPhase (X.u τ) (X.u_theta τ) hpar m ha hb
  have hθ_rhs := thetaCommutator_eq_riemannPhase (X.u τ) (X.u_theta τ) hpar m ha'0 hb'0
  dsimp only
  rw [← hθ_lhs, ← hθ_rhs]
  exact hbase.trans (thetaCommutator_eq_of_bundle_eq hL_pull _ _ _ _ hconst m ha'0 hb'0)

variable {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every `d`-th root of unity `exp (2πi / d)` for `d ∣ M.M_glob * m_aux` lies in the image of
`orbitKGlobToComplex M`. -/
theorem exists_zeta_in_KGlob_of_dvd (M : S7CommonGlobalModels P p m_aux hpm) {d : ℕ}
    (hd0 : d ≠ 0) (hd_dvd : d ∣ M.M_glob * m_aux) :
    ∃ k : M.KGlob, orbitKGlobToComplex M k =
      Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let D := M.M_glob * m_aux
  let K := CyclotomicField D ℚ
  have : NeZero (D : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne D)⟩
  have : IsCyclotomicExtension {D} ℚ K := CyclotomicField.isCyclotomicExtension D ℚ
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (Set.mem_singleton D) (NeZero.ne D)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne D), by simp [hζ.pow_eq_one]⟩
  let ζO : 𝓞 K := ⟨ζ, hζ_int⟩
  let ιL := cyclotomicComplexAlgHom D
  have hζC : IsPrimitiveRoot (ιL (ζO : K)) D :=
    hζ.map_of_injective ιL.toRingHom.injective
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))
  have hz_pow_d : z ^ d = 1 := by
    dsimp only [z]
    rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd0),
      Complex.exp_two_pi_mul_I]
  obtain ⟨q, hq⟩ := hd_dvd
  have hz_pow_D : z ^ D = 1 := by
    change z ^ (M.M_glob * m_aux) = 1
    rw [hq, pow_mul, hz_pow_d, one_pow]
  obtain ⟨a, -, ha⟩ := hζC.eq_pow_of_pow_eq_one hz_pow_D
  let o : M.OGlob := algebraMap (𝓞 K) (CycAway D D) (ζO ^ a)
  refine ⟨algebraMap M.OGlob M.KGlob o, ?_⟩
  rw [orbitKGlobToComplex, IsFractionRing.lift_algebraMap (A := M.OGlob), M.hιO_eq]
  change cycAwayComplexHom D D (NeZero.ne D) (algebraMap (𝓞 K) (CycAway D D) (ζO ^ a)) = z
  rw [cycAwayComplexHom, RingHom.comp_apply, awayLift_algebraMap (m := D) D (NeZero.ne D)]
  simpa [map_pow] using ha

/-- Core determinant congruence from `rm_sigma_riemannPhase_eq`: if `σ` fixes `exp (2πi / d)` and
`M_mat` gives the matrix of `hbc.pullSection` on `m`-torsion (`m = d * r²`) in a basis
`{![1, 0], ![0, π₀]}` with `(P.ϖ c)⁻¹ * π₀ ≡ 1 (mod N_big)`, then
`(polDegree (P.t c) (M.e c) : 𝓞 F) * (M_mat.det - 1) ∈ Ideal.span {(d : 𝓞 F)}`. -/
theorem polDegree_mul_det_sub_one_mem (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hx : specMap σ.toRingHom ≫ (M.X c).ηU τ = (M.X c).ηU τ)
    {d N_big : ℕ} (hd0 : d ≠ 0) (hN_big : N_big ≠ 0)
    (hd_dvd_N : d ∣ N_big)
    (hσ_zeta : σ (Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)))
    {π₀ : F} (hπ₀_mem : π₀ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (hπ₀_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F))
    (hM_act :
      let m : ℕ := d * (M.r c * M.r c * 1)
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![(m : F)⁻¹, 0])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 0 0 : F) / (m : F), (M_mat 0 1 : F) * π₀ / (m : F)]) ∧
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![0, (m : F)⁻¹ * π₀])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 1 0 : F) / (m : F), (M_mat 1 1 : F) * π₀ / (m : F)])) :
    ((polDegree (P.t c) (M.e c) : ℕ) : 𝓞 F) * (M_mat.det - 1) ∈
      Ideal.span {(d : 𝓞 F)} := by
  let X := M.X c
  let r := M.r c
  let e := M.e c
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange X hx
  let N₀ : ℕ := r * r * 1
  have hN₀ : N₀ ≠ 0 := mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero
  let m : ℕ := d * N₀
  have hm0 : m ≠ 0 := mul_ne_zero hd0 hN₀
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  have hdF : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  -- For any `α : 𝓞 F`, compare the commutator pairing of `α • e₁ / m` and `e₂ / m`.
  have htr_dvd (α : 𝓞 F) :
      ∃ k : ℤ, Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) = (d : ℚ) * k := by
    let u₁ : Fin 2 → F := ![(α : F) / (m : F), 0]
    let u₂ : Fin 2 → F := ![0, (m : F)⁻¹ * π₀]
    let u₁' : Fin 2 → F := ![(α : F) * (M_mat 0 0 : F) / (m : F), (α : F) * (M_mat 0 1 : F) * π₀ / (m : F)]
    let u₂' : Fin 2 → F := ![(M_mat 1 0 : F) / (m : F), (M_mat 1 1 : F) * π₀ / (m : F)]
    have ha_smul : rmPeriodMap τ u₁ = rmIntAction α (rmPeriodMap τ ![(m : F)⁻¹, 0]) := by
      ext w; simp [u₁, rmPeriodMap, rmIntAction, div_eq_mul_inv, mul_assoc]
    have ha'_smul : rmPeriodMap τ u₁' =
        rmIntAction α (rmPeriodMap τ ![(M_mat 0 0 : F) / (m : F), (M_mat 0 1 : F) * π₀ / (m : F)]) := by
      ext w; simp [u₁', rmPeriodMap, rmIntAction]; ring
    have ha_tor : m • (X.u τ).expMap (rmPeriodMap τ u₁) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← (X.u τ).eq_zero_iff, X.u_lattice τ]
      refine ⟨![(α : F), 0], mem_polarizationLattice.mpr ⟨by simp, Submodule.zero_mem _⟩, ?_⟩
      congr 1; ext i; fin_cases i <;> simp [u₁, nsmul_eq_mul, mul_div_cancel₀ _ hmF]
    have hb_tor : m • (X.u τ).expMap (rmPeriodMap τ u₂) = 0 := by
      rw [← map_nsmul, ← map_nsmul, ← (X.u τ).eq_zero_iff, X.u_lattice τ]
      refine ⟨![0, π₀], mem_polarizationLattice.mpr ⟨by simp, by simpa [periodIdeal] using hπ₀_mem⟩, ?_⟩
      congr 1; ext i; fin_cases i <;> simp [u₂, nsmul_eq_mul, mul_inv_cancel_left₀ hmF]
    have ha'_eq : (X.u τ).expMap (rmPeriodMap τ u₁') =
        hbc.pullSection ((X.u τ).expMap (rmPeriodMap τ u₁)) := by
      rw [ha_smul, ha'_smul, X.u_smul τ α, X.u_smul τ α, map_smul, hM_act.1]
    have hb'_eq : (X.u τ).expMap (rmPeriodMap τ u₂') =
        hbc.pullSection ((X.u τ).expMap (rmPeriodMap τ u₂)) :=
      hM_act.2.symm
    have hphase := rm_sigma_riemannPhase_eq X τ σ hx m ha_tor hb_tor ha'_eq hb'_eq
    have he_int : ∃ t : ℤ, Algebra.trace ℚ F (e * (α : F) * π₀) = (t : ℚ) := by
      have hmem : e * (α : F) * π₀ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have h1 : (α : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨α, rfl⟩
        have h2 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul (M.he c).1 h1) hπ₀_mem
        rw [mul_one, periodIdeal, coe_polarizationCoordinateIdeal, ← mul_assoc,
          mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at h2
        exact h2
      obtain ⟨t, ht⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hmem 1
        (FractionalIdeal.one_mem_one _)
      exact ⟨t, by simpa [Algebra.traceForm_apply] using ht.symm⟩
    obtain ⟨t, ht⟩ := he_int
    let B : ThetaTori.LatticeForm (X.u τ).lattice := rmAutomorphyForm e N₀ τ
    have hB_lhs : (m • B).riemannForm (rmPeriodMap τ u₁) (rmPeriodMap τ u₂) = -(t : ℝ) / (d : ℝ) := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      change (m : ℝ) * (rmAutomorphyForm e N₀ τ).riemannForm (rmPeriodMap τ u₁) (rmPeriodMap τ u₂) = _
      rw [rmAutomorphyForm_riemannForm_periodMap]
      have hu12 : e * (u₁ 1 * u₂ 0 - u₁ 0 * u₂ 1) = -(((m : F) * (m : F))⁻¹ * (e * (α : F) * π₀)) := by
        simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_sub]
        field_simp [hmF]
      have htr12 : Algebra.trace ℚ F (e * (u₁ 1 * u₂ 0 - u₁ 0 * u₂ 1)) =
          -(((m : ℚ) * (m : ℚ))⁻¹ * (t : ℚ)) := by
        rw [hu12, map_neg, show ((m : F) * (m : F))⁻¹ * (e * (α : F) * π₀) =
            (((m : ℚ) * (m : ℚ))⁻¹ : ℚ) • (e * (α : F) * π₀) by
              simp [Algebra.smul_def, map_mul, map_inv₀],
          LinearMap.map_smul, smul_eq_mul, ht]
      rw [htr12]
      push_cast [m]
      have hN₀R : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      field_simp [hN₀R, hdR]
    have hB_rhs : (m • B).riemannForm (rmPeriodMap τ u₁') (rmPeriodMap τ u₂') =
        -(Algebra.trace ℚ F (e * (M_mat.det : F) * (α : F) * π₀) : ℝ) / (d : ℝ) := by
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
      change (m : ℝ) * (rmAutomorphyForm e N₀ τ).riemannForm (rmPeriodMap τ u₁') (rmPeriodMap τ u₂') = _
      rw [rmAutomorphyForm_riemannForm_periodMap]
      have hu12' : e * (u₁' 1 * u₂' 0 - u₁' 0 * u₂' 1) =
          -(((m : F) * (m : F))⁻¹ * (e * (M_mat.det : F) * (α : F) * π₀)) := by
        simp only [u₁', u₂', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two,
          map_sub, map_mul]
        field_simp [hmF]; ring
      have htr12' : Algebra.trace ℚ F (e * (u₁' 1 * u₂' 0 - u₁' 0 * u₂' 1)) =
          -(((m : ℚ) * (m : ℚ))⁻¹ * Algebra.trace ℚ F (e * (M_mat.det : F) * (α : F) * π₀)) := by
        rw [hu12', map_neg, show ((m : F) * (m : F))⁻¹ * (e * (M_mat.det : F) * (α : F) * π₀) =
            (((m : ℚ) * (m : ℚ))⁻¹ : ℚ) • (e * (M_mat.det : F) * (α : F) * π₀) by
              simp [Algebra.smul_def, map_mul, map_inv₀],
          LinearMap.map_smul, smul_eq_mul]
      rw [htr12']
      push_cast [m]
      have hN₀R : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      field_simp [hN₀R, hdR]
    have hσ_lhs : σ ((m • B).riemannPhase (rmPeriodMap τ u₁) (rmPeriodMap τ u₂)) =
        Complex.exp (2 * Real.pi * Complex.I * (-(t : ℂ) / (d : ℂ))) := by
      rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, hB_lhs]
      have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * ((-(t : ℝ) / (d : ℝ) : ℝ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (-t) := by
        rw [← Complex.exp_intCast_mul]; congr 1; push_cast; ring
      rw [hexp_eq, map_zpow₀, hσ_zeta, ← Complex.exp_intCast_mul]; congr 1; push_cast; ring
    change σ ((m • B).riemannPhase _ _) = (m • B).riemannPhase _ _ at hphase
    rw [hσ_lhs, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, hB_rhs] at hphase
    have hdiv1 : Complex.exp (2 * Real.pi * Complex.I *
        (-((Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℝ) : ℂ) / (d : ℂ))) = 1 := by
      have hsub_tr : (Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℚ) =
          Algebra.trace ℚ F (e * (M_mat.det : F) * (α : F) * π₀) - (t : ℚ) := by
        rw [← ht, ← map_sub]; congr 1; push_cast; ring
      have hexp_sub :
          Complex.exp (2 * Real.pi * Complex.I *
              (-((Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℝ) : ℂ) / (d : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I *
              ((-(Algebra.trace ℚ F (e * (M_mat.det : F) * (α : F) * π₀) : ℝ) / (d : ℝ) : ℝ) : ℂ)) /
            Complex.exp (2 * Real.pi * Complex.I * (-(t : ℂ) / (d : ℂ))) := by
        rw [← Complex.exp_sub]; congr 1
        rw [hsub_tr]; push_cast; ring
      rw [hexp_sub, ← hphase, div_self (Complex.exp_ne_zero _)]
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiv1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hC : -((Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℚ) : ℂ) / (d : ℂ) = k :=
      mul_left_cancel₀ hpi (by linear_combination hk)
    have hQ : (Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℚ) = (d : ℚ) * (-k) := by
      have hC' : ((Algebra.trace ℚ F (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) : ℚ) : ℂ) =
          (((d : ℚ) * (-k : ℤ) : ℚ) : ℂ) := by
        have h1 := congrArg (· * (d : ℂ)) hC
        rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)] at h1
        rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast, Int.cast_neg]
        linear_combination -h1
      exact_mod_cast hC'
    exact ⟨-k, hQ⟩
  -- Deduce `(d : F)⁻¹ * e * (det - 1) * π₀ ∈ 𝔡⁻¹`.
  have hmem_dual : (d : F)⁻¹ * (e * ((M_mat.det - 1 : 𝓞 F) : F) * π₀) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero]
    intro y hy
    obtain ⟨α, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hy
    obtain ⟨k, hk⟩ := htr_dvd α
    refine ⟨k, ?_⟩
    rw [Algebra.traceForm_apply, show (d : F)⁻¹ * (e * ((M_mat.det - 1 : 𝓞 F) : F) * π₀) * (α : F) =
        ((d : ℚ)⁻¹ : ℚ) • (e * ((M_mat.det - 1 : 𝓞 F) : F) * (α : F) * π₀) by
          simp [Algebra.smul_def, map_inv₀]; ring,
      LinearMap.map_smul, smul_eq_mul, hk, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hd0)]
    rfl
  -- Multiply by `polDegree * e⁻¹ ∈ (P.t c)⁻¹` to land in `periodIdeal P c`.
  have he_ne : e ≠ 0 := ne_zero_of_isTotallyPositive (M.he c).2.1
  have hpol_inv : ((polDegree (P.t c) e : ℕ) : F) * e⁻¹ ∈ ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    have hd_mem : ((polDegree (P.t c) e : ℕ) : 𝓞 F) ∈ polIndexIdeal (P.t c) e := by
      simpa [polDegree] using Ideal.absNorm_mem (polIndexIdeal (P.t c) e)
    have hd_frac : ((polDegree (P.t c) e : ℕ) : F) ∈
        FractionalIdeal.spanSingleton (𝓞 F)⁰ e * ((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :=
      Submodule.mem_comap.mp hd_mem
    have h1 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ e⁻¹) hd_frac
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ he_ne, map_one, one_mul] at h1
    simpa [mul_comm] using h1
  have hmem_per : (d : F)⁻¹ * (((polDegree (P.t c) e : ℕ) : 𝓞 F) * (M_mat.det - 1) : 𝓞 F) * π₀ ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul := FractionalIdeal.mul_mem_mul hpol_inv hmem_dual
    rw [show (((P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹) *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) =
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by
          rw [periodIdeal, coe_polarizationCoordinateIdeal]] at hmul
    convert hmul using 1
    push_cast; field_simp [he_ne, hdF]
  -- Translate to finite adeles and cancel `(P.ϖ c)⁻¹ * π₀ ≡ 1 (mod d)`.
  set z : 𝓞 F := ((polDegree (P.t c) e : ℕ) : 𝓞 F) * (M_mat.det - 1)
  have hd_ne_bot : (natIdeal F hd0).1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero (natIdeal F hd0).2
  have hmem_fa : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
      algebraMap F 𝔸ᶠ[𝓞 F, F] ((d : F)⁻¹ * (z : F) * π₀) ∈ integralAdeles (𝓞 F) F := by
    have h1 : algebraMap F 𝔸ᶠ[𝓞 F, F] ((d : F)⁻¹ * (z : F) * π₀) ∈
        finiteAdelicIdeal (periodIdeal P c) :=
      (algebraMap_mem_finiteAdelicIdeal_iff _ _).mpr hmem_per
    exact (mem_finiteAdelicIdeal_iff (P.ϖ c) (P.toFractionalIdeal_ϖ c)).mp h1
  let d_u : Fˣ := Units.mk0 (d : F) hdF
  let td : 𝔸ᶠ[𝓞 F, F]ˣ := unitEmbedding (𝓞 F) F d_u
  have htd : toFractionalIdeal td = FractionalIdeal.mk0 F (natIdeal F hd0) := by
    rw [toFractionalIdeal_unitEmbedding]; apply Units.ext
    rw [coe_toPrincipalIdeal, FractionalIdeal.coe_mk0, natIdeal,
      FractionalIdeal.coeIdeal_span_singleton]
    simp [d_u]
  have hprod_mem : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) z * ⟨_, hπ₀_int⟩ ∈
      completedIdeal F (natIdeal F hd0).1 := by
    rw [← coe_mem_finiteAdelicIdeal_iff_mem_completedIdeal hd_ne_bot, mem_finiteAdelicIdeal_iff td htd]
    have heq : (((td⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          ((algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) z * ⟨_, hπ₀_int⟩ : integralAdeles (𝓞 F) F) :
            𝔸ᶠ[𝓞 F, F])) =
        (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) *
          algebraMap F 𝔸ᶠ[𝓞 F, F] ((d : F)⁻¹ * (z : F) * π₀) := by
      have htd_inv : ((td⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) = algebraMap F 𝔸ᶠ[𝓞 F, F] (d : F)⁻¹ := by
        simp [td, d_u, ← map_inv, unitEmbedding_apply]
      rw [htd_inv]
      change algebraMap F 𝔸ᶠ[𝓞 F, F] (d : F)⁻¹ *
          (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] z *
            ((((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀)) = _
      have hz_alg : algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F] z = algebraMap F 𝔸ᶠ[𝓞 F, F] (z : F) :=
        IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F] z
      rw [hz_alg, map_mul, map_mul]; ring
    rw [heq]; exact hmem_fa
  have hN_le_d : (natIdeal F hN_big).1 ≤ (natIdeal F hd0).1 := by
    obtain ⟨q, hq⟩ := hd_dvd_N
    dsimp [natIdeal]
    rw [Ideal.span_singleton_le_iff_mem, hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have hπ₀_d : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈ completedIdeal F (natIdeal F hd0).1 :=
    completedIdeal_mono F hN_le_d hπ₀_cong
  have hz_comp : algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) z ∈ completedIdeal F (natIdeal F hd0).1 := by
    have hsub := Ideal.sub_mem _ hprod_mem
      (Ideal.mul_mem_left _ (algebraMap (𝓞 F) (integralAdeles (𝓞 F) F) z) hπ₀_d)
    simpa [mul_sub, mul_one] using hsub
  exact (algebraMap_mem_completedIdeal_iff (K := F) hd_ne_bot).mp hz_comp

end CommutatorWeil

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
