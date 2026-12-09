module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.DyadicFieldExt
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.PowerSeriesNormal
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspHom
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateTorsionFrac
public import TauCeti.RingTheory.Henselian.Basic

/-!
# Cusp `q`-Expansion Ring Homomorphisms `qInf` and `qGam`

Lifts cusp evaluation homomorphisms `LOf →+* FractionRing (PowerSeries O)` into `PowerSeries O`
on `integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4)` via `isIntegrallyClosed_powerSeries_of_dvr`,
and instantiates `infCuspEval` (at `∞`) and `gamCuspEval` (at `γ_b • ∞`).
-/

@[expose] public section

noncomputable section

open IsLocalRing PowerSeries TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLineNormalization WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

def liftPowO {O R : Type} [CommRing O] [IsDomain O] [CommRing R]
    (f : R →+* FractionRing (PowerSeries O))
    (hf : ∀ x : R, f x ∈ Set.range (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)))) :
    { g : R →+* PowerSeries O //
      ∀ x : R, algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (g x) = f x } :=
  let F := FractionRing (PowerSeries O)
  let fn : R → PowerSeries O := fun x ↦ Classical.choose (hf x)
  have hfn : ∀ x, algebraMap (PowerSeries O) F (fn x) = f x := fun x ↦ Classical.choose_spec (hf x)
  ⟨{ toFun := fn
     map_one' := IsFractionRing.injective _ F (by rw [hfn, f.map_one, map_one])
     map_mul' := fun x y ↦ IsFractionRing.injective _ F (by rw [map_mul, hfn, hfn, hfn, f.map_mul])
     map_zero' := IsFractionRing.injective _ F (by rw [hfn, f.map_zero, map_zero])
     map_add' := fun x y ↦ IsFractionRing.injective _ F (by rw [map_add, hfn, hfn, hfn, f.map_add]) },
    hfn⟩

/-- Cusp evaluation package on `LOf` and `integralClosure A₀ LOf`. -/
structure CuspEvalData (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] (ϖ : O) where
  q_L : LOf O hb hM'4 →+* FractionRing (PowerSeries O)
  q_int :
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4) →+* PowerSeries O
  hq_compat :
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    ∀ z : integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4),
      algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (q_int z) = q_L z.1
  hq_ϖ :
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    q_int (algebraMap (A₀Of O hM'4 hM') _ (algebraMap O (A₀Of O hM'4 hM') ϖ)) =
      PowerSeries.C ϖ
  h𝔓_comap :
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    (Ideal.comap q_int (Ideal.span {PowerSeries.C ϖ})).comap
      (algebraMap (A₀Of O hM'4 hM') (integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4))) =
      Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ}
  g_y1 :
    let _ := dyadicMul_neZero b M'
    yOneBaseRing (FractionRing O) (2 ^ b * M') →+* FractionRing (PowerSeries O)
  hg_j :
    let _ := dyadicMul_neZero b M'
    ∃ e : ℕ, ∃ w : PowerSeries O, e ≠ 0 ∧ IsUnit w ∧
      (g_y1 (jUniv (FractionRing O) (2 ^ b * M')) - 1728)⁻¹ =
        algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (X ^ e * w)
  hq_y1 :
    let _ := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    ∀ y : yOneBaseRing (FractionRing O) (2 ^ b * M'),
      q_L ((lOfEquiv O hb hM'4).symm (algebraMap _ _ y)) = g_y1 y

/-- Build `CuspEvalData` from an exact-order torsion point on `tateCurvePowO O he`. -/
def buildCuspEvalData (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {e : ℕ} (he : e ≠ 0)
    (P : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).toAffine.Point)
    (hWP : (⟨(tateCurvePowO O he).baseChange (FractionRing (PowerSeries O)), P⟩ :
        PointedWeierstrassCurve (FractionRing (PowerSeries O))) ∈
      PointedWeierstrassCurve.exactOrder (FractionRing (PowerSeries O)) (2 ^ b * M')) :
    CuspEvalData O hb (by omega) hM' ϖ := by
  have hM'4 : 4 ≤ M' := by omega
  let K₀ := FractionRing O
  let N := 2 ^ b * M'
  let _ : NeZero N := dyadicMul_neZero b M'
  have hN4 : 4 ≤ N := by
    have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    dsimp only [N]; nlinarith
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  have _ : IsDomain (yOneBaseRing K₀ N) := isIntegral_yOne_fracBase O hN4
  let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
  let F := FractionRing (PowerSeries O)
  let E := (tateCurvePowO O he).baseChange F
  let _ := isElliptic_tateCurvePowO_frac O he
  rcases yOneHomOfExactOrder (k0ToFracPowO O) hN4 E P hWP with ⟨g, hgK, hgj⟩
  have hj_ex := j_sub_1728_inv_tateCurvePowO O he
  have hinj_g : Function.Injective g := by
    obtain ⟨w, _, hne1728, hinv1728⟩ := hj_ex
    exact injective_yOneHom_of_jSub_inv O hN4 he w g hgK (by rwa [hgj]) (by rwa [hgj])
  let g_frac : xOneField K₀ N →+* F :=
    IsFractionRing.lift (A := yOneBaseRing K₀ N) (K := xOneField K₀ N) (g := g) hinj_g
  let q_L : LOf O hb hM'4 →+* F := g_frac.comp (lOfEquiv O hb hM'4).toRingHom
  have hq_y1 : ∀ y : yOneBaseRing K₀ N,
      q_L ((lOfEquiv O hb hM'4).symm (algebraMap _ _ y)) = g y := fun y ↦ by
    simp only [q_L, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
    exact IsFractionRing.lift_algebraMap (A := yOneBaseRing K₀ N) (K := xOneField K₀ N)
      (g := g) hinj_g y
  have hq_O : ∀ r : O,
      q_L (a₀ToLOf O hb hM'4 hM' (algebraMap O (A₀Of O hM'4 hM') r)) =
        algebraMap (PowerSeries O) F (PowerSeries.C r) := fun r ↦ by
    have h1 : algebraMap (A₀Of O hM'4 hM') (xOneField O M') (algebraMap O (A₀Of O hM'4 hM') r) =
        algebraMap (yOneBaseRing O M') (xOneField O M') (baseToYOneRingHom O M' r) := rfl
    simp only [a₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1]
    rw [baseChangeFracIso_algebraMap O hM'4 hM', baseChangeYOneRingHom_comp_base]
    rw [fracForgetDyadicRingHom_algebraMap O hb hM'4, yOneForgetDyadicRingHom_comp_base]
    rw [hq_y1, hgK, k0ToFracPowO_algebraMap]
  let u := xOneGenCoord O hM'4 hM'
  let e₀ := a₀OfEquivInfinityChart O hM'4 hM'
  let e₀_inv : infinityChart O u →+* A₀Of O hM'4 hM' := e₀.symm.toRingHom
  let Ainf := Algebra.adjoin O {((u⁻¹ : (xOneField O M')ˣ) : xOneField O M')}
  let toA0 : Ainf →+* A₀Of O hM'4 hM' := e₀_inv.comp (algebraMap Ainf _)
  let uA : Ainf := ⟨((u⁻¹ : (xOneField O M')ˣ) : xOneField O M'), Algebra.subset_adjoin rfl⟩
  have hq_uInv : ∃ w : PowerSeries O, IsUnit w ∧
      q_L (a₀ToLOf O hb hM'4 hM' (toA0 uA)) =
        algebraMap (PowerSeries O) F (X ^ e * w) := by
    obtain ⟨w, hw_unit, _, hinv1728⟩ := hj_ex
    refine ⟨w, hw_unit, ?_⟩
    have hu1 : algebraMap (A₀Of O hM'4 hM') (xOneField O M') (toA0 uA) =
        ((u⁻¹ : (xOneField O M')ˣ) : xOneField O M') := rfl
    have hu_val : ((u : (xOneField O M')ˣ) : xOneField O M') =
        algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728) :=
      xOneGenCoord_val O hM'4 hM'
    simp only [a₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      hu1, Units.val_inv_eq_inv_val, hu_val]
    rw [← RingEquiv.coe_toRingHom (baseChangeFracIso O hM'4 hM'), map_inv₀,
      RingEquiv.coe_toRingHom, baseChangeFracIso_algebraMap O hM'4 hM',
      map_sub, map_ofNat, baseChangeYOneRingHom_jUniv]
    rw [map_inv₀ (fracForgetDyadicRingHom O hb hM'4),
      fracForgetDyadicRingHom_algebraMap O hb hM'4, map_sub, map_ofNat,
      yOneForgetDyadicRingHom_jUniv]
    rw [← RingEquiv.coe_toRingHom (lOfEquiv O hb hM'4).symm, map_inv₀, map_inv₀ q_L,
      RingEquiv.coe_toRingHom]
    simp only [map_sub, map_ofNat]
    rw [hq_y1, hgj, hinv1728]
  have hAinf_mem : ∀ x : Ainf,
      q_L (a₀ToLOf O hb hM'4 hM' (toA0 x)) ∈
        Set.range (algebraMap (PowerSeries O) F) := by
    intro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      obtain ⟨w, _, hw⟩ := hq_uInv
      exact ⟨X ^ e * w, hw.symm⟩
    | algebraMap r =>
      refine ⟨PowerSeries.C r, ?_⟩
      change _ = q_L (a₀ToLOf O hb hM'4 hM' (toA0 (algebraMap O Ainf r)))
      have hr_eq : toA0 (algebraMap O Ainf r) = algebraMap O (A₀Of O hM'4 hM') r := rfl
      rw [hr_eq]
      exact (hq_O r).symm
    | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁⟩ := ih₁
      obtain ⟨s₂, hs₂⟩ := ih₂
      refine ⟨s₁ + s₂, ?_⟩
      change algebraMap (PowerSeries O) F (s₁ + s₂) =
        q_L (a₀ToLOf O hb hM'4 hM' (toA0 (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)))
      rw [map_add, hs₁, hs₂, toA0.map_add, (a₀ToLOf O hb hM'4 hM').map_add, q_L.map_add]
    | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁⟩ := ih₁
      obtain ⟨s₂, hs₂⟩ := ih₂
      refine ⟨s₁ * s₂, ?_⟩
      change algebraMap (PowerSeries O) F (s₁ * s₂) =
        q_L (a₀ToLOf O hb hM'4 hM' (toA0 (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)))
      rw [map_mul, hs₁, hs₂, toA0.map_mul, (a₀ToLOf O hb hM'4 hM').map_mul, q_L.map_mul]
  have _ : IsIntegrallyClosed (PowerSeries O) := isIntegrallyClosed_powerSeries_of_dvr O
  have _ : Module.Finite Ainf (infinityChart O u) := finite_xOneGenInfinityChart O hM'4 hM'
  have hint_A0 : Algebra.IsIntegral Ainf (infinityChart O u) := Algebra.IsIntegral.of_finite _ _
  have hA0_mem : ∀ a : A₀Of O hM'4 hM',
      q_L (a₀ToLOf O hb hM'4 hM' a) ∈ Set.range (algebraMap (PowerSeries O) F) := by
    intro a
    obtain ⟨P, hPm, hPa⟩ := hint_A0.isIntegral (e₀ a)
    rcases liftPowO ((q_L.comp (a₀ToLOf O hb hM'4 hM')).comp toA0) hAinf_mem with ⟨φA, hφA⟩
    have hP_int : IsIntegral (PowerSeries O) (q_L (a₀ToLOf O hb hM'4 hM' a)) := by
      refine ⟨P.map φA, hPm.map φA, ?_⟩
      rw [Polynomial.eval₂_map]
      let fA := (q_L.comp (a₀ToLOf O hb hM'4 hM')).comp e₀_inv
      have hcomm : (algebraMap (PowerSeries O) F).comp φA =
          fA.comp (algebraMap Ainf (infinityChart O u)) :=
        RingHom.ext fun x ↦ hφA x
      rw [hcomm]
      change Polynomial.eval₂ _ (fA (e₀ a)) P = 0
      rw [← Polynomial.hom_eval₂]
      change fA (Polynomial.eval₂ (algebraMap Ainf _) (e₀ a) P) = 0
      rw [hPa, map_zero]
    exact IsIntegrallyClosed.isIntegral_iff.mp hP_int
  rcases liftPowO (q_L.comp (a₀ToLOf O hb hM'4 hM')) hA0_mem with ⟨q_A0_hom, hq_A0⟩
  have hInt_mem : ∀ z : integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4),
      q_L z.1 ∈ Set.range (algebraMap (PowerSeries O) F) := by
    intro ⟨z, hz⟩
    obtain ⟨P, hPm, hPz⟩ := hz
    have hP_int : IsIntegral (PowerSeries O) (q_L z) := by
      refine ⟨P.map q_A0_hom, hPm.map q_A0_hom, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomm : (algebraMap (PowerSeries O) F).comp q_A0_hom =
          q_L.comp (a₀ToLOf O hb hM'4 hM') :=
        RingHom.ext fun a ↦ hq_A0 a
      rw [hcomm, ← Polynomial.hom_eval₂]
      have hPz' : Polynomial.eval₂ (a₀ToLOf O hb hM'4 hM') z P = 0 := hPz
      rw [hPz', map_zero]
    exact IsIntegrallyClosed.isIntegral_iff.mp hP_int
  let incInt : integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4) →+* LOf O hb hM'4 :=
    SubringClass.subtype _
  rcases liftPowO (q_L.comp incInt) hInt_mem with ⟨q_int, hq_compat⟩
  have hq_ϖ : q_int (algebraMap (A₀Of O hM'4 hM') _ (algebraMap O (A₀Of O hM'4 hM') ϖ)) =
      PowerSeries.C ϖ := by
    apply IsFractionRing.injective (PowerSeries O) F
    rw [hq_compat]
    exact hq_O ϖ
  have h𝔓_comap : (Ideal.comap q_int (Ideal.span {PowerSeries.C ϖ})).comap
      (algebraMap (A₀Of O hM'4 hM') (integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4))) =
      Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ} := by
    apply le_antisymm
    · intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_span_singleton] at ha
      obtain ⟨s, hs⟩ := ha
      obtain ⟨w, hw_unit, hqu⟩ := hq_uInv
      let res := residue O
      let ψ₀ : A₀Of O hM'4 hM' →+* PowerSeries (ResidueField O) :=
        (PowerSeries.map res).comp
          (q_int.comp (algebraMap (A₀Of O hM'4 hM') (integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4))))
      have hres_ϖ : res ϖ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl)
      have hψ₀_ϖ : ψ₀ (algebraMap O (A₀Of O hM'4 hM') ϖ) = 0 := by
        simp only [ψ₀, RingHom.comp_apply, hq_ϖ, PowerSeries.map_C, hres_ϖ, map_zero]
      let I₀ := Ideal.span {algebraMap O (A₀Of O hM'4 hM') ϖ}
      let ψbar : A₀Of O hM'4 hM' ⧸ I₀ →+* PowerSeries (ResidueField O) :=
        Ideal.Quotient.lift I₀ ψ₀ fun x hx ↦ by
          obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hx
          rw [map_mul, hψ₀_ϖ, zero_mul]
      have _ : IsDomain (A₀Of O hM'4 hM' ⧸ I₀) := isDomain_A₀Of_quot O hM'4 hM' hM'5 hϖ
      let vbar : A₀Of O hM'4 hM' ⧸ I₀ := Ideal.Quotient.mk I₀ (toA0 uA)
      have hv_img : ψbar vbar = X ^ e * PowerSeries.map res w := by
        change ψ₀ (toA0 uA) = _
        have hqu' : q_int (algebraMap (A₀Of O hM'4 hM') _ (toA0 uA)) = X ^ e * w := by
          apply IsFractionRing.injective (PowerSeries O) F
          rw [hq_compat]; exact hqu
        simp [ψ₀, hqu', PowerSeries.map_X]
      let kToQuot : ResidueField O →+* A₀Of O hM'4 hM' ⧸ I₀ :=
        Ideal.Quotient.lift (maximalIdeal O)
          ((Ideal.Quotient.mk I₀).comp (algebraMap O (A₀Of O hM'4 hM'))) fun x hx ↦ by
            rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
            obtain ⟨r, rfl⟩ := hx
            rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      let φk : Polynomial (ResidueField O) →+* A₀Of O hM'4 hM' ⧸ I₀ :=
        Polynomial.eval₂RingHom kToQuot vbar
      have hcomp_k : ψbar.comp φk = Polynomial.eval₂RingHom PowerSeries.C
          (X ^ e * PowerSeries.map res w) := by
        apply Polynomial.ringHom_ext
        · intro c
          obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
          have hk : kToQuot (res r) = Ideal.Quotient.mk I₀ (algebraMap O (A₀Of O hM'4 hM') r) := rfl
          dsimp only [φk]
          rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
            Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hk]
          change ψ₀ (algebraMap O (A₀Of O hM'4 hM') r) = PowerSeries.C (res r)
          have hqr : q_int (algebraMap (A₀Of O hM'4 hM') _ (algebraMap O (A₀Of O hM'4 hM') r)) =
              PowerSeries.C r := by
            apply IsFractionRing.injective (PowerSeries O) F
            rw [hq_compat]; exact hq_O r
          simp [ψ₀, hqr, PowerSeries.map_C]
        · simpa [φk] using hv_img
      have hinj_k : Function.Injective (ψbar.comp φk) := by
        rw [hcomp_k]
        exact injective_poly_X_pow_mul_unit he (PowerSeries.map res w) (hw_unit.map _)
      have hsurj_Ainf : ∀ x : Ainf, ∃ p : Polynomial (ResidueField O),
          Ideal.Quotient.mk I₀ (toA0 x) = φk p := by
        intro ⟨x, hx⟩
        induction hx using Algebra.adjoin_induction with
        | mem y hy =>
          obtain rfl := Set.mem_singleton_iff.mp hy
          exact ⟨Polynomial.X, by dsimp only [φk]; rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]⟩
        | algebraMap r =>
          refine ⟨Polynomial.C (res r), ?_⟩
          have hr_eq : toA0 (⟨algebraMap O (xOneField O M') r, (algebraMap O Ainf r).2⟩ : Ainf) =
              algebraMap O (A₀Of O hM'4 hM') r := rfl
          have hk : kToQuot (res r) = Ideal.Quotient.mk I₀ (algebraMap O (A₀Of O hM'4 hM') r) := rfl
          dsimp only [φk]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, hk]; exact congrArg _ hr_eq.symm
        | add x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁; obtain ⟨p₂, hp₂⟩ := ih₂
          refine ⟨p₁ + p₂, ?_⟩
          change Ideal.Quotient.mk I₀ (toA0 (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩)) = φk (p₁ + p₂)
          rw [toA0.map_add, (Ideal.Quotient.mk I₀).map_add, φk.map_add, hp₁, hp₂]
        | mul x₁ x₂ hx₁ hx₂ ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁; obtain ⟨p₂, hp₂⟩ := ih₂
          refine ⟨p₁ * p₂, ?_⟩
          change Ideal.Quotient.mk I₀ (toA0 (⟨x₁, hx₁⟩ * ⟨x₂, hx₂⟩)) = φk (p₁ * p₂)
          rw [toA0.map_mul, (Ideal.Quotient.mk I₀).map_mul, φk.map_mul, hp₁, hp₂]
      let _ : Algebra (Polynomial (ResidueField O)) (A₀Of O hM'4 hM' ⧸ I₀) := φk.toAlgebra
      have hfin_k : Module.Finite (Polynomial (ResidueField O)) (A₀Of O hM'4 hM' ⧸ I₀) := by
        obtain ⟨S, hS_fin, hS⟩ := Submodule.fg_def.mp
          (Module.Finite.fg_top : (⊤ : Submodule Ainf (infinityChart O u)).FG)
        rw [Module.finite_def, Submodule.fg_def]
        refine ⟨(Ideal.Quotient.mk I₀ ∘ e₀_inv) '' S, hS_fin.image _, eq_top_iff.mpr fun z _ ↦ ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        have hmem : ∀ y : infinityChart O u, y ∈ Submodule.span Ainf S →
            Ideal.Quotient.mk I₀ (e₀_inv y) ∈ Submodule.span (Polynomial (ResidueField O))
              ((Ideal.Quotient.mk I₀ ∘ e₀_inv) '' S) := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem s hs => exact Submodule.subset_span ⟨s, hs, rfl⟩
          | zero => simp
          | add x₁ x₂ _ _ hx hy =>
            rw [e₀_inv.map_add, (Ideal.Quotient.mk I₀).map_add]
            exact Submodule.add_mem _ hx hy
          | smul c x₁ _ hx =>
            obtain ⟨p, hp⟩ := hsurj_Ainf c
            change Ideal.Quotient.mk I₀ (e₀_inv (algebraMap Ainf _ c * x₁)) ∈ _
            rw [e₀_inv.map_mul, (Ideal.Quotient.mk I₀).map_mul]
            change Ideal.Quotient.mk I₀ (toA0 c) * Ideal.Quotient.mk I₀ (e₀_inv x₁) ∈ _
            rw [hp]
            exact Submodule.smul_mem _ p hx
        simpa [e₀, e₀_inv] using hmem (e₀ x) (hS ▸ trivial)
      have hint_k : Algebra.IsIntegral (Polynomial (ResidueField O)) (A₀Of O hM'4 hM' ⧸ I₀) :=
        Algebra.IsIntegral.of_finite _ _
      have hinj_ψbar : Function.Injective ψbar := by
        classical
        rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
        intro z hz
        by_contra hz0
        obtain ⟨Q, hQm, hQz⟩ := hint_k.isIntegral z
        let S : Set ℕ := {n : ℕ | ∃ f : Polynomial (Polynomial (ResidueField O)),
          f ≠ 0 ∧ f.natDegree = n ∧ Polynomial.eval₂ φk z f = 0}
        have hSne : S.Nonempty := ⟨Q.natDegree, Q, hQm.ne_zero, rfl, hQz⟩
        obtain ⟨f, hf0, _, hfz⟩ := Nat.find_spec hSne
        have hfc0 : f.coeff 0 ≠ 0 := by
          intro h0
          obtain ⟨q, rfl⟩ := Polynomial.X_dvd_iff.mpr h0
          have hq0 : q ≠ 0 := fun hq ↦ hf0 (by simp [hq])
          have hqz : Polynomial.eval₂ φk z q = 0 := by
            have hmul : z * Polynomial.eval₂ φk z q = 0 := by
              simpa [Polynomial.eval₂_mul, Polynomial.eval₂_X] using hfz
            exact (mul_eq_zero.mp hmul).resolve_left hz0
          have hlt : q.natDegree < Nat.find hSne := by
            have hqdeg : (Polynomial.X * q).natDegree = q.natDegree + 1 :=
              Polynomial.natDegree_X_mul hq0
            omega
          exact Nat.find_min hSne hlt ⟨q, hq0, rfl, hqz⟩
        have h0 : (ψbar.comp φk) (f.coeff 0) = 0 := by
          have hfeval := congrArg ψbar hfz
          rw [map_zero, Polynomial.hom_eval₂, hz, Polynomial.eval₂_at_zero] at hfeval
          exact hfeval
        exact hfc0 (hinj_k (h0.trans (map_zero _).symm))
      have hψa : ψbar (Ideal.Quotient.mk I₀ a) = 0 := by
        change (PowerSeries.map res) (q_int (algebraMap (A₀Of O hM'4 hM') _ a)) = 0
        rw [hs, map_mul, PowerSeries.map_C, hres_ϖ, map_zero, zero_mul]
      exact Ideal.Quotient.eq_zero_iff_mem.mp (hinj_ψbar (hψa.trans (map_zero ψbar).symm))
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, Ideal.mem_comap, hq_ϖ]
      exact Ideal.subset_span rfl
  have hg_j : ∃ e' : ℕ, ∃ w : PowerSeries O, e' ≠ 0 ∧ IsUnit w ∧
      (g (jUniv (FractionRing O) (2 ^ b * M')) - 1728)⁻¹ =
        algebraMap (PowerSeries O) F (X ^ e' * w) := by
    obtain ⟨w, hw_unit, _, hinv1728⟩ := hj_ex
    exact ⟨e, w, he, hw_unit, by rwa [hgj]⟩
  exact ⟨q_L, q_int, hq_compat, hq_ϖ, h𝔓_comap, g, hg_j, hq_y1⟩

/-- Cusp `∞` evaluation package (`e = 1, δ = 0, u = ζ`). -/
def infCuspEval (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0 : IsUnit (1 - X ^ 0 * C ζ)) :
    CuspEvalData O hb (by omega) hM' ϖ :=
  let h_ex := infTateExactOrder O hb hM'5 hζ h0
  buildCuspEvalData O hb hM'5 hM' hϖ (by omega) (.some _ _ h_ex.choose) h_ex.choose_spec

/-- Cusp `γ_b • ∞` evaluation package (`e = M', δ = 1, u = X * ζ`). -/
def gamCuspEval (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0 : IsUnit (1 - X ^ 1 * C ζ)) :
    CuspEvalData O hb (by omega) hM' ϖ :=
  let h_ex := gamTateExactOrder O hb hM'5 hζ h0
  buildCuspEvalData O hb hM'5 hM' hϖ (by omega) (.some _ _ h_ex.choose) h_ex.choose_spec

end Lib.HilbertModularForms.Geometry.Classical.X1
