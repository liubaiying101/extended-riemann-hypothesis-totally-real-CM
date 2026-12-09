module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBridge
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesTwistPullback
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine
public import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Chart-Level Weight-12 Discriminant Twist Trivializations (`g = 1`)

Constructs:
1. Weight-shift identities (`mfPow12DivDelta_mul_discriminant`, `mfPow12DivE4_mul_discriminant`,
   `baseCocycle_mul_discriminant`, `σ_act_mul_discriminant`) for `W'.F τ = W.F τ * Δ τ ^ n`.
2. Chart comparison on `ℙ¹`: `res_chartGenerator_one_eq_affineCoordinate_pow_smul`.
3. Affine chart global trivialization of `L_j := (pullback (ι_j ≫ yZeroProj)).obj (𝒪_proj1 n)`
   and the `A_j`-linear equivariant chart isomorphisms `L_j ⊗ D.obj j ≅ D'.obj j` on `Spec A_fin`,
   `Spec A_inf`, and `Spec A_ov`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CongruenceSubgroup
  Matrix.SpecialLinearGroup MonoidalCategory Opposite Subgroup.CompactifiedQuotient
  TauCeti TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface
  TauCeti.SymmetricAlgebra UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups ModularForm TensorProduct nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section DiscriminantWeightShift

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma ext_ofQuotient_gOne {N : ℕ}
    {F G : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with | h τ => exact h τ)

lemma mfPow12DivDelta_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe w n : ℕ} [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) :
    W'.aFin = W.aFin := by
  let hmN := dvd_mul_left m pe
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
  refine ext_ofQuotient_gOne fun τ ↦ ?_
  rw [W'.haFin, W.haFin, coe_mfPow12DivDelta, coe_mfPow12DivDelta,
    IsWeakForm.meromorphicFunction_ofQuotient_mk, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
  rw [hF' τ]
  have hD0 : _root_.ModularForm.discriminant τ ≠ 0 := _root_.ModularForm.discriminant_ne_zero τ
  have hz : (-(w + 12 * n : ℕ) : ℤ) = -((w : ℕ) : ℤ) + (-12 : ℤ) * (n : ℤ) := by
    push_cast; ring
  have hD_cancel : _root_.ModularForm.discriminant τ ^ (n * 12) *
      _root_.ModularForm.discriminant τ ^ (-12 * (n : ℤ)) = 1 := by
    rw [← zpow_natCast _ (n * 12), ← zpow_add₀ hD0,
      show ((n * 12 : ℕ) : ℤ) + -12 * (n : ℤ) = 0 by push_cast; ring, zpow_zero]
  congr 1
  rw [mul_pow, ← pow_mul, hz, zpow_add₀ hD0]
  calc W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (n * 12) *
        (_root_.ModularForm.discriminant τ ^ (-(w : ℕ) : ℤ) *
          _root_.ModularForm.discriminant τ ^ (-12 * (n : ℤ)))
      = W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℕ) : ℤ) *
          (_root_.ModularForm.discriminant τ ^ (n * 12) *
            _root_.ModularForm.discriminant τ ^ (-12 * (n : ℤ))) := by ring
    _ = W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℕ) : ℤ) := by
      rw [hD_cancel, mul_one]

lemma mfPow12DivE4_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe w n : ℕ} [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n) :
    let hmN := dvd_mul_left m pe
    (W'.aInf : LOneK (pe * m) m hmN) =
      (W.aInf : LOneK (pe * m) m hmN) *
        (((jUnit hmN)⁻¹ : (LOneK (pe * m) m hmN)ˣ) : LOneK (pe * m) m hmN) ^ (12 * n) := by
  let hmN := dvd_mul_left m pe
  have hFin : (W'.aFin : LOneK (pe * m) m hmN) = (W.aFin : LOneK (pe * m) m hmN) :=
    congrArg Subtype.val (mfPow12DivDelta_mul_discriminant B W W' hF')
  rw [W'.haInf, W.haInf, mfPow12DivE4, mfPow12DivE4, ← W'.haFin, ← W.haFin, hFin]
  rw [pow_add, div_eq_mul_inv, mul_inv, ← mul_assoc, div_eq_mul_inv]
  congr 1
  rw [← inv_pow, Units.val_inv_eq_inv_val]

lemma diamondOp_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe w n : ℕ} [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod (pe * m))ˣ) (τ : ℍ) :
    diamondOp ((w + 12 * n : ℕ) : ℤ) a W'.F τ =
      diamondOp (w : ℤ) a W.F τ * _root_.ModularForm.discriminant τ ^ n := by
  let N := pe * m
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  rw [congrFun (coe_diamondOp ((w + 12 * n : ℕ) : ℤ) a ⟨γ, hγ0⟩ hγu W'.F) τ,
    congrFun (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu W.F) τ]
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ)| = 1 := by
    change |Matrix.det (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : Matrix (Fin 2) (Fin 2) ℝ)| = 1
    rw [Matrix.SpecialLinearGroup.det_coe, abs_one]
  have hD1 : (_root_.ModularForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] mapGL ℝ γ =
      _root_.ModularForm.discriminant := by
    rw [← CuspForm.coe_discriminant]
    exact CuspForm.discriminant.slash_action_eq' (mapGL ℝ γ) ⟨γ, rfl⟩
  have hD_slash : ∀ k : ℕ, ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ k) ∣[((12 * k : ℕ) : ℤ)] mapGL ℝ γ =
      (_root_.ModularForm.discriminant : ℍ → ℂ) ^ k := fun k ↦ by
    induction k with
    | zero => ext z; simp [_root_.ModularForm.slash_apply]
    | succ k ih =>
      have hk : ((12 * (k + 1) : ℕ) : ℤ) = ((12 * k : ℕ) : ℤ) + 12 := by push_cast; ring
      have hm := _root_.ModularForm.mul_slash ((12 * k : ℕ) : ℤ) 12 (mapGL ℝ γ)
        ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ k) _root_.ModularForm.discriminant
      rw [hdet, one_smul] at hm
      rw [hk, pow_succ, hm, ih, hD1]
  have hfun : (W'.F : ℍ → ℂ) = (W.F : ℍ → ℂ) * (_root_.ModularForm.discriminant : ℍ → ℂ) ^ n := funext hF'
  have hw_eq : ((w + 12 * n : ℕ) : ℤ) = (w : ℤ) + ((12 * n : ℕ) : ℤ) := by push_cast; ring
  have hm := _root_.ModularForm.mul_slash (w : ℤ) ((12 * n : ℕ) : ℤ) (mapGL ℝ γ)
    (W.F : ℍ → ℂ) ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ n)
  rw [hdet, one_smul] at hm; rw [hfun, hw_eq, hm, hD_slash n]; rfl

lemma baseCocycle_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe w n : ℕ} [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod (pe * m))ˣ) :
    baseCocycle W' a = baseCocycle W a := by
  let hmN := dvd_mul_left m pe
  let A' := mfWeight12DivDelta hmN (w + 12 * n)
    (_root_.ModularForm.mcast (by push_cast; ring) ((diamondOp ((w + 12 * n : ℕ) : ℤ) a W'.F).mul (W'.F.pow 11)))
    (mul_pow_eleven_qExpansion_mem (diamondOp _ a W'.F) W'.F (W'.hFa_q a) W'.hF_q)
  let B' := mfPow12DivDelta hmN (w + 12 * n) W'.F W'.hF_q
  let A := mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) ((diamondOp (w : ℤ) a W.F).mul (W.F.pow 11)))
    (mul_pow_eleven_qExpansion_mem (diamondOp _ a W.F) W.F (W.hFa_q a) W.hF_q)
  let Bw := mfPow12DivDelta hmN w W.F W.hF_q
  have hb' : B' ≠ 0 := mfPow12DivDelta_ne_zero hmN (w + 12 * n) W'.F W'.hF_q W'.hF0
  have hb : Bw ≠ 0 := mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0
  change A' / B' = A / Bw
  rw [div_eq_div_iff hb' hb]
  apply Subtype.ext; apply Subtype.ext
  refine ext_ofQuotient_gOne fun τ ↦ ?_
  have hA' : (A'.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
      (((diamondOp ((w + 12 * n : ℕ) : ℤ) a W'.F τ * W'.F τ ^ 11) *
        (_root_.ModularForm.discriminant τ) ^ (-(w + 12 * n : ℕ) : ℤ) : ℂ) : OnePoint ℂ) := by
    change (mfWeight12DivDelta hmN (w + 12 * n) _ _).1.1 (ofQuotient (Quotient.mk _ τ)) = _
    rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
  have hBw : (Bw.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
      ((W.F τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-(w : ℕ) : ℤ) : ℂ) : OnePoint ℂ) := by
    change (mfPow12DivDelta hmN w W.F W.hF_q).1.1 (ofQuotient (Quotient.mk _ τ)) = _
    rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
    simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
  have hA : (A.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
      (((diamondOp (w : ℤ) a W.F τ * W.F τ ^ 11) *
        (_root_.ModularForm.discriminant τ) ^ (-(w : ℕ) : ℤ) : ℂ) : OnePoint ℂ) := by
    change (mfWeight12DivDelta hmN w _ _).1.1 (ofQuotient (Quotient.mk _ τ)) = _
    rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
  have hB' : (B'.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
      ((W'.F τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (-(w + 12 * n : ℕ) : ℤ) : ℂ) : OnePoint ℂ) := by
    change (mfPow12DivDelta hmN (w + 12 * n) W'.F W'.hF_q).1.1 (ofQuotient (Quotient.mk _ τ)) = _
    rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
    simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
  change ((A'.1.1 : MeromorphicFunction _) * (Bw.1.1 : MeromorphicFunction _)) (ofQuotient (Quotient.mk _ τ)) =
    ((A.1.1 : MeromorphicFunction _) * (B'.1.1 : MeromorphicFunction _)) (ofQuotient (Quotient.mk _ τ))
  rw [MeromorphicFunction.mul_apply_of_eq_coe hA' hBw, MeromorphicFunction.mul_apply_of_eq_coe hA hB']
  congr 1; rw [diamondOp_mul_discriminant B W W' hF' a τ, hF' τ]; ring

lemma σ_act_mul_discriminant (B : RLocCyclotomicBridge p hm hcop E)
    {pe w n : ℕ} [NeZero pe] (W : BaseCuspWeightForm B pe w)
    (W' : BaseCuspWeightForm B pe (w + 12 * n))
    (hF' : ∀ τ : ℍ, W'.F τ = W.F τ * _root_.ModularForm.discriminant τ ^ n)
    (a : (ZMod (pe * m))ˣ) (x : LOneK (pe * m) m (dvd_mul_left m pe)) :
    σ_act W' a x = σ_act W a x := by
  rw [σ_act, σ_act, baseCocycle_mul_discriminant B W W' hF' a]

end DiscriminantWeightShift

section ProjectiveLineChartTwist

lemma res_chartGenerator_one_eq_affineCoordinate_pow_smul (R : Type) [CommRing R] (n : ℕ)
    (V : (projectiveLine R).Opens)
    (hV0 : V ≤ Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 0))
    (hV1 : V ≤ Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R 1)) :
    let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
    let U₀ := Proj.basicOpen 𝒜 (projectiveLine.coord R 0)
    let U₁ := Proj.basicOpen 𝒜 (projectiveLine.coord R 1)
    let s₀ := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R 0)
      (projectiveLine.coord_mem R 0) U₀ le_rfl
    let s₁ := Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R 1)
      (projectiveLine.coord_mem R 1) U₁ le_rfl
    (Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE hV1).op s₁ =
      ((projectiveLine R).presheaf.map (homOfLE hV0).op (projectiveLine.affineCoordinate R 0)) ^ n •
        (Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE hV0).op s₀ := by
  intro 𝒜 U₀ U₁ s₀ s₁; apply Proj.twistingSheaf.ext; intro x; let := x.val.isPrime
  have hx1 : ((Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE hV1).op s₁).val x =
      Localization.mk (projectiveLine.coord R 1 ^ n) 1 := by
    change (s₁.val ⟨x.val, hV1 x.property⟩) = _; erw [Proj.twistingSheaf.chartGenerator_apply]
    simp [Int.toNat_natCast]; apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq; simp
  have hx0 : ((Proj.twistingSheaf 𝒜 (n : ℤ)).presheaf.map (homOfLE hV0).op s₀).val x =
      Localization.mk (projectiveLine.coord R 0 ^ n) 1 := by
    change (s₀.val ⟨x.val, hV0 x.property⟩) = _; erw [Proj.twistingSheaf.chartGenerator_apply]
    simp [Int.toNat_natCast]; apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq; simp
  have hX0 := projectiveLine.val_res_affineCoordinate R 0 V hV0 x
  rw [show (0 : Fin 2).rev = 1 from rfl] at hX0
  have hpow : ∀ k : ℕ, ((((projectiveLine R).presheaf.map (homOfLE hV0).op
        (projectiveLine.affineCoordinate R 0) ^ k).val x).val) =
      Localization.mk (projectiveLine.coord R 1 ^ k) (⟨projectiveLine.coord R 0, hV0 x.property⟩ ^ k) := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero]; change ((1 : HomogeneousLocalization _ _).val) = Localization.mk 1 1
      apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq; simp
    | succ k ih =>
      have hmul : ((((projectiveLine R).presheaf.map (homOfLE hV0).op
            (projectiveLine.affineCoordinate R 0) ^ (k + 1)).val x).val) =
          ((((projectiveLine R).presheaf.map (homOfLE hV0).op (projectiveLine.affineCoordinate R 0) ^ k).val x).val) *
          ((((projectiveLine R).presheaf.map (homOfLE hV0).op (projectiveLine.affineCoordinate R 0)).val x).val) := by
        rw [pow_succ ((projectiveLine R).presheaf.map (homOfLE hV0).op _)]
        exact HomogeneousLocalization.val_mul _ _
      rw [hmul, ih, hX0, Localization.mk_mul, pow_succ, pow_succ]
  rw [Proj.twistingSheaf.smul_apply, hx1, hx0, hpow n, Localization.mk_mul, mul_one]
  apply Localization.mk_eq_mk_iff.mpr; apply Localization.r_of_eq; simp [SubmonoidClass.coe_pow, mul_comm]

private noncomputable def chartBaseEquiv {R₀ : Type} [CommRing R₀] (R : Type) [CommRing R]
    (n : ℕ) (i : Fin 2) (f : Spec (.of R₀) ⟶ projectiveLine R) :
    let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
    let Uᵢ := Proj.basicOpen 𝒜 (projectiveLine.coord R i)
    Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ) ≃ₗ[Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)]
      (ModuleCat.extendScalars (f.app Uᵢ).hom).obj
        (.of Γ(projectiveLine R, Uᵢ) Γ((𝒪_proj1 R (n : ℤ)).obj, Uᵢ)) :=
  let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
  let Uᵢ := Proj.basicOpen 𝒜 (projectiveLine.coord R i)
  letI : Algebra Γ(projectiveLine R, Uᵢ) Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ) := (f.app Uᵢ).hom.toAlgebra
  let e_chart : Γ(projectiveLine R, Uᵢ) ≃ₗ[Γ(projectiveLine R, Uᵢ)] Γ((𝒪_proj1 R (n : ℤ)).obj, Uᵢ) :=
    Proj.twistingSheaf.chartSectionsLinearEquiv (n : ℤ) (projectiveLine.coord R i)
      (projectiveLine.coord_mem R i) Uᵢ le_rfl
  ((Algebra.TensorProduct.rid Γ(projectiveLine R, Uᵢ) Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)
    Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)).toLinearEquiv).symm.trans
    (e_chart.baseChange Γ(projectiveLine R, Uᵢ) Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ) _ _)

private lemma chartBaseEquiv_one {R₀ : Type} [CommRing R₀] (R : Type) [CommRing R]
    (n : ℕ) (i : Fin 2) (f : Spec (.of R₀) ⟶ projectiveLine R) :
    let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
    let Uᵢ := Proj.basicOpen 𝒜 (projectiveLine.coord R i)
    let sᵢ : Γ((𝒪_proj1 R (n : ℤ)).obj, Uᵢ) :=
      Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R i)
        (projectiveLine.coord_mem R i) Uᵢ le_rfl
    chartBaseEquiv R n i f 1 = (let _ := (f.app Uᵢ).hom.toAlgebra
      (1 : Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)) ⊗ₜ[Γ(projectiveLine R, Uᵢ)] sᵢ) := by
  intro 𝒜 Uᵢ sᵢ; let _ := (f.app Uᵢ).hom.toAlgebra
  have he1 : Proj.twistingSheaf.chartSectionsLinearEquiv (n : ℤ) (projectiveLine.coord R i)
      (projectiveLine.coord_mem R i) Uᵢ le_rfl (1 : Γ(projectiveLine R, Uᵢ)) = sᵢ :=
    Proj.twistingSheaf.ext fun x ↦ by
      rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply_apply]
      change (1 : HomogeneousLocalization _ _).val * (sᵢ.val x) = sᵢ.val x
      simp [HomogeneousLocalization.val_one]
  have hrid : ((Algebra.TensorProduct.rid Γ(projectiveLine R, Uᵢ) Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)
      Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)).toLinearEquiv).symm 1 =
      (1 : Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)) ⊗ₜ[Γ(projectiveLine R, Uᵢ)] (1 : Γ(projectiveLine R, Uᵢ)) := by
    rw [LinearEquiv.symm_apply_eq]; erw [AlgEquiv.toLinearEquiv_apply, Algebra.TensorProduct.rid_tmul]; simp
  dsimp only [chartBaseEquiv]; erw [LinearEquiv.trans_apply, hrid, LinearEquiv.baseChange_tmul]
  exact congrArg ((1 : Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)) ⊗ₜ[Γ(projectiveLine R, Uᵢ)] ·) he1

theorem pullback_chartGenerator_bijective {R₀ : Type} [CommRing R₀] (R : Type) [CommRing R]
    (n : ℕ) (i : Fin 2) (f : Spec (.of R₀) ⟶ projectiveLine R)
    (hpre : f ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule R (Fin 2 → R)) (projectiveLine.coord R i) = ⊤) :
    let 𝒜 := homogeneousSubmodule R (Fin 2 → R)
    let Uᵢ := Proj.basicOpen 𝒜 (projectiveLine.coord R i)
    let sᵢ : Γ((𝒪_proj1 R (n : ℤ)).obj, Uᵢ) :=
      Proj.twistingSheaf.chartGenerator (n : ℤ) (projectiveLine.coord R i)
        (projectiveLine.coord_mem R i) Uᵢ le_rfl
    let L := (Scheme.Modules.pullback f).obj (𝒪_proj1 R (n : ℤ)).obj
    let b : Γ(L, ⊤) := f.pullbackSectionsLE (𝒪_proj1 R (n : ℤ)).obj Uᵢ ⊤ hpre.ge sᵢ
    Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L, ⊤) b) := by
  intro 𝒜 Uᵢ sᵢ L b
  have hUᵢ : IsAffineOpen Uᵢ := projectiveLine.isAffineOpen_basicOpen_coord R i
  have hV : IsAffineOpen (f ⁻¹ᵁ Uᵢ) := hpre ▸ isAffineOpen_top (Spec (.of R₀))
  have _ : (𝒪_proj1 R (n : ℤ)).obj.IsQuasicoherent := inferInstance
  let e_pb := f.pullbackSectionsEquiv (𝒪_proj1 R (n : ℤ)).obj hUᵢ hV
  let e_base := chartBaseEquiv R n i f
  let e_ring : Γ(Spec (.of R₀), ⊤) ≃+* Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ) :=
    ((Spec (.of R₀)).presheaf.mapIso (eqToIso hpre).op).commRingCatIsoToRingEquiv
  let e_top : Γ(L, f ⁻¹ᵁ Uᵢ) ≃+ Γ(L, ⊤) :=
    (L.presheaf.mapIso (eqToIso hpre.symm).op).addCommGroupIsoToAddEquiv
  have hfun : (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L, ⊤) b :
      Γ(Spec (.of R₀), ⊤) → Γ(L, ⊤)) = fun r ↦ e_top (e_pb (e_base (e_ring r))) := by
    ext r
    have hsm : e_base (e_ring r) = e_ring r • e_base 1 := by
      rw [← LinearEquiv.map_smul, smul_eq_mul, mul_one]
    have h1 : e_base 1 = (let _ := (f.app Uᵢ).hom.toAlgebra
        (1 : Γ(Spec (.of R₀), f ⁻¹ᵁ Uᵢ)) ⊗ₜ[Γ(projectiveLine R, Uᵢ)] sᵢ) :=
      chartBaseEquiv_one R n i f
    have htm_pb : e_pb (e_base 1) = f.pullbackSections (𝒪_proj1 R (n : ℤ)).obj Uᵢ sᵢ := by
      rw [h1]
      exact f.pullbackSectionsEquiv_one_tmul (𝒪_proj1 R (n : ℤ)).obj hUᵢ hV sᵢ
    rw [hsm, LinearEquiv.map_smul, htm_pb]
    change r • f.pullbackSectionsLE _ Uᵢ ⊤ hpre.ge sᵢ =
      e_top (e_ring r • f.pullbackSections _ Uᵢ sᵢ)
    rw [show e_top (e_ring r • f.pullbackSections _ Uᵢ sᵢ) =
        L.presheaf.map (eqToHom hpre.symm).op (e_ring r • f.pullbackSections _ Uᵢ sᵢ) from rfl,
      L.map_smul]
    have hr : (Spec (.of R₀)).presheaf.map (eqToHom hpre.symm).op (e_ring r) = r := by
      change ((Spec (.of R₀)).presheaf.map (eqToHom hpre.symm).op)
        ((Spec (.of R₀)).presheaf.map (eqToHom hpre).op r) = r
      rw [← Functor.map_comp_apply, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        (Spec (.of R₀)).presheaf.map_id, ConcreteCategory.id_apply]
    rw [hr, Scheme.Hom.pullbackSectionsLE_apply]
    exact congrArg (r • ·) (by rfl)
  rw [hfun]
  exact e_top.bijective.comp (e_pb.bijective.comp (e_base.bijective.comp e_ring.bijective))

def affineTensorModEquiv {R₀ : Type} [CommRing R₀]
    (L₀ M₀ N₀ : (Spec (.of R₀)).Modules) [L₀.IsQuasicoherent] [M₀.IsQuasicoherent] [N₀.IsQuasicoherent]
    (b : Γ(L₀, ⊤)) (hb : Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L₀, ⊤) b))
    (eMN : Γ(M₀, ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(N₀, ⊤)) :
    (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj (L₀ ⊗ M₀) ≃ₗ[CommRingCat.of R₀]
      (moduleSpecΓFunctor (R := CommRingCat.of R₀)).obj N₀ :=
  let X := Spec (.of R₀)
  let eL : Γ(X, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(L₀, ⊤) := LinearEquiv.ofBijective _ hb
  let μ₀ : Γ(L₀, ⊤) ⊗[Γ(X, ⊤)] Γ(M₀, ⊤) →ₗ[Γ(X, ⊤)] Γ(L₀ ⊗ M₀, ⊤) :=
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := X) ⊤) L₀ M₀).hom
  let eμ : Γ(L₀, ⊤) ⊗[Γ(X, ⊤)] Γ(M₀, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(L₀ ⊗ M₀, ⊤) :=
    LinearEquiv.ofBijective μ₀ (Scheme.Modules.bijective_μ_sectionsFunctor L₀ M₀ (isAffineOpen_top X))
  let e_sec : Γ(L₀ ⊗ M₀, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(N₀, ⊤) :=
    eμ.symm.trans ((TensorProduct.congr eL.symm eMN).trans (TensorProduct.lid Γ(X, ⊤) Γ(N₀, ⊤)))
  AddEquiv.toLinearEquiv
    ((L₀ ⊗ M₀).moduleSpecΓAddEquiv.trans (e_sec.toAddEquiv.trans N₀.moduleSpecΓAddEquiv.symm))
    fun r x ↦ by
      dsimp only [AddEquiv.trans_apply]
      rw [(L₀ ⊗ M₀).moduleSpecΓAddEquiv_smul r x]
      change N₀.moduleSpecΓAddEquiv.symm (e_sec ((Scheme.ΓSpecIso (.of R₀)).inv r • _)) = _
      rw [e_sec.map_smul, N₀.moduleSpecΓAddEquiv_symm_smul]; rfl

def toModHom {A : CommRingCat} {X Y : ModuleCat A} (f : X →ₗ[A] Y) : X ⟶ Y :=
  ModuleCat.ofHom f

def affineTensorIsoOfSection {R₀ : Type} [CommRing R₀] (L₀ M₀ N₀ : (Spec (.of R₀)).Modules)
    [L₀.IsQuasicoherent] [M₀.IsQuasicoherent] [N₀.IsQuasicoherent] (b : Γ(L₀, ⊤))
    (hb : Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L₀, ⊤) b))
    (eMN : Γ(M₀, ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(N₀, ⊤)) : L₀ ⊗ M₀ ≅ N₀ := by
  let e_mod := affineTensorModEquiv L₀ M₀ N₀ b hb eMN
  have h1 := Scheme.Modules.moduleSpecΓFunctor_map_bijective (L₀ ⊗ M₀) N₀
  let mHom := toModHom e_mod.toLinearMap
  let φ : L₀ ⊗ M₀ ⟶ N₀ := (h1.2 mHom).choose
  have hφ : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ = mHom := (h1.2 mHom).choose_spec
  have _ : IsIso mHom := ⟨⟨toModHom e_mod.symm.toLinearMap,
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ e_mod.symm_apply_apply x),
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ e_mod.apply_symm_apply x)⟩⟩
  have _ : IsIso ((moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ) := by rw [hφ]; infer_instance
  have _ : IsIso φ := Scheme.Modules.isIso_of_isIso_moduleSpecΓFunctor_map φ
  exact asIso φ

lemma affineTensorIsoOfSection_hom_app_top {R₀ : Type} [CommRing R₀]
    (L₀ M₀ N₀ : (Spec (.of R₀)).Modules) [L₀.IsQuasicoherent] [M₀.IsQuasicoherent]
    [N₀.IsQuasicoherent] (b : Γ(L₀, ⊤))
    (hb : Function.Bijective (LinearMap.toSpanSingleton Γ(Spec (.of R₀), ⊤) Γ(L₀, ⊤) b))
    (eMN : Γ(M₀, ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(N₀, ⊤)) (m : Γ(M₀, ⊤)) :
    (affineTensorIsoOfSection L₀ M₀ N₀ b hb eMN).hom.app ⊤
        ((Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of R₀)) ⊤) L₀ M₀).hom
          (b ⊗ₜ m)) =
      eMN m := by
  dsimp only [affineTensorIsoOfSection]
  let e_mod := affineTensorModEquiv L₀ M₀ N₀ b hb eMN
  let mHom := toModHom e_mod.toLinearMap
  let φ := (Scheme.Modules.moduleSpecΓFunctor_map_bijective (L₀ ⊗ M₀) N₀).2 mHom |>.choose
  have hφ : (moduleSpecΓFunctor (R := CommRingCat.of R₀)).map φ = mHom :=
    (Scheme.Modules.moduleSpecΓFunctor_map_bijective (L₀ ⊗ M₀) N₀).2 mHom |>.choose_spec
  let μ₀ : Γ(L₀, ⊤) ⊗[Γ(Spec (.of R₀), ⊤)] Γ(M₀, ⊤) →ₗ[Γ(Spec (.of R₀), ⊤)] Γ(L₀ ⊗ M₀, ⊤) :=
    (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (X := Spec (.of R₀)) ⊤) L₀ M₀).hom
  have hnat := Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality φ (μ₀ (b ⊗ₜ m))
  rw [hφ] at hnat
  change φ.app ⊤ (μ₀ (b ⊗ₜ m)) = eMN m
  refine N₀.moduleSpecΓAddEquiv.symm.injective ?_
  rw [hnat]
  change e_mod ((L₀ ⊗ M₀).moduleSpecΓAddEquiv.symm (μ₀ (b ⊗ₜ m))) = N₀.moduleSpecΓAddEquiv.symm (eMN m)
  dsimp only [e_mod, affineTensorModEquiv]
  rw [AddEquiv.coe_toLinearEquiv, AddEquiv.trans_apply, AddEquiv.trans_apply,
    (L₀ ⊗ M₀).moduleSpecΓAddEquiv.apply_symm_apply]
  change N₀.moduleSpecΓAddEquiv.symm _ = _; congr 1
  set eL : Γ(Spec (.of R₀), ⊤) ≃ₗ[Γ(Spec (.of R₀), ⊤)] Γ(L₀, ⊤) := LinearEquiv.ofBijective _ hb
  set eμ := LinearEquiv.ofBijective μ₀
    (Scheme.Modules.bijective_μ_sectionsFunctor L₀ M₀ (isAffineOpen_top (Spec (.of R₀))))
  have hb_symm : eL.symm b = 1 := eL.symm_apply_eq.mpr (one_smul (Γ(Spec (.of R₀), ⊤)) b).symm
  change (TensorProduct.lid Γ(Spec (.of R₀), ⊤) Γ(N₀, ⊤))
    ((TensorProduct.congr eL.symm eMN) (eμ.symm (eμ (b ⊗ₜ m)))) = eMN m
  rw [eμ.symm_apply_apply, TensorProduct.congr_tmul, hb_symm, TensorProduct.lid_tmul, one_smul]

end ProjectiveLineChartTwist

end Lib.HilbertModularForms.Silliman.DegreeOne
