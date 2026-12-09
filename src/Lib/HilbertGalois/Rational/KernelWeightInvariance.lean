module

public import Lib.HilbertGalois.Rational.KernelGammaAction
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelGammaCoords
import Lib.HilbertGalois.Rational.KernelGenusChar
import Lib.HilbertGalois.Rational.KernelPolyProps

/-!
# Weight transformation and termwise `Γ₀(N d 𝓞_K)_1`-automorphy

* `kernelWeight_neg`: `Φ(-X) = conj(χ_ψ(-1)) · Φ(X)`.
* `kernelWeight_gammaAct`: on `{X : d ∣ q_lat(X)}`, for `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry
  `δ ∈ 𝓞 K_d`, `Φ(γ · X) = conj(χ_ψ(N δ)) · Φ(X)`.
* `kernelTerm_neg`: for odd `k` and odd `ψ` (`χ_ψ(-1) = -1`), `kernelTerm (-X) = kernelTerm X`.
* `kernelTerm_slash_gamma0`: for `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry `δ ∈ 𝓞 K_d` and
  `X` with `q_lat(X) = d * m` (`m > 0`),
  `slash k γ (kernelTerm ... X) = χ_ψ(N δ) • kernelTerm ... (γ · X)`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Parity of the combined weight `Φ(-X) = conj(χ_ψ(-1)) · Φ(X)`. -/
theorem kernelWeight_neg {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (X : KernelVec d) :
    kernelWeight d 𝔫 ψ (-X) =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1))) *
        kernelWeight d 𝔫 ψ X := by
  simp only [kernelWeight, KernelVec.neg_c]
  rw [kernelLevelWeight_neg 𝔫 ψ X.c, kernelGenusChar_neg hd8 X]
  ring

/-- Exact transformation of `kernelWeight` under `γ ∈ Γ₀(N d 𝓞_K)_1` on `{X : d ∣ q_lat(X)}`:
`Φ(γ · X) = conj(χ_ψ(N δ)) · Φ(X)`. -/
theorem kernelWeight_gammaAct {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (δ : 𝓞 (realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    {X : KernelVec d} (hq : (d : ℤ) ∣ kernelQuadLat d (kernelCofactor 𝔫 ψ) X) :
    kernelWeight d 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1))) *
        kernelWeight d 𝔫 ψ X := by
  have hd : d.Prime := Fact.out
  obtain ⟨hN, hf', hN₁', _⟩ := kernelModulus_mul_cofactor 𝔫 ψ
  obtain ⟨α, δ', w, v, h00, h01, h10, h11', _, hcop, hα, hδ'⟩ :=
    exists_gamma0_coords hd hd8 𝔫 P' ht1 hγ
  have hδ_eq : δ' = δ := Subtype.ext (h11'.symm.trans h11)
  rw [hδ_eq] at hcop hδ'
  obtain ⟨_, ha_eq, hy_eq, hc_eq⟩ :=
    kernelGammaAct_coords hd hd8 hN hf' hN₁' γ α δ w v h00 h01 h10 h11 X
  have hw : kernelLevelWeight 𝔫 ψ
      (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X).c =
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1))) *
        kernelLevelWeight 𝔫 ψ X.c := by
    refine kernelLevelWeight_congr_mul 𝔫 ψ hcop.of_mul_right_left ?_
    refine ⟨-(Ideal.absNorm 𝔫.1 : ℤ) * X.a * realQuadNorm d w +
      realQuadTrace d (w * realQuadConj d δ * X.y), ?_⟩
    rw [hc_eq]
    ring
  have hmod := realQuadModD_conj_norm_trace hd hd8
  have ha : ((kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X).a : ZMod d) =
      (X.a : ZMod d) * (realQuadModD hd hd8 α) ^ 2 := by
    rw [ha_eq]
    push_cast
    rw [(hmod α).2.1, ZMod.natCast_self]
    ring
  have hy : realQuadModD hd hd8
      (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X).y =
      -(Ideal.absNorm 𝔫.1 : ZMod d) * (X.a : ZMod d) * realQuadModD hd hd8 α *
        realQuadModD hd hd8 w +
      realQuadModD hd hd8 α * realQuadModD hd hd8 δ * realQuadModD hd hd8 X.y := by
    rw [hy_eq]
    simp only [map_add, map_neg, map_mul, map_intCast, (hmod _).1]
    push_cast
    rw [ZMod.natCast_self]
    ring
  have hc : ((kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X).c : ZMod d) =
      -(Ideal.absNorm 𝔫.1 * kernelModulus 𝔫 ψ : ZMod d) * (X.a : ZMod d) *
        (realQuadModD hd hd8 w) ^ 2 +
      2 * (kernelModulus 𝔫 ψ : ZMod d) * realQuadModD hd hd8 w *
        realQuadModD hd hd8 δ * realQuadModD hd hd8 X.y +
      (X.c : ZMod d) * (realQuadModD hd hd8 δ) ^ 2 := by
    rw [hc_eq]
    push_cast
    rw [(hmod w).2.1, (hmod δ).2.1, (hmod _).2.2]
    simp only [map_mul, (hmod _).1]
    ring
  have hg : kernelGenusChar d (kernelCofactor 𝔫 ψ)
      (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) =
      kernelGenusChar d (kernelCofactor 𝔫 ψ) X :=
    kernelGenusChar_eq_of_congr hd8 hq α δ w hα hδ' ha hy hc
  simp only [kernelWeight]
  rw [hw, hg]
  ring

/-- `±X`-invariance of `kernelTerm` for odd weight `k` and odd nebentypus `χ_ψ(-1) = -1`. -/
theorem kernelTerm_neg {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk : Odd k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (X : KernelVec d) (z : HilbertHalfSpace (realQuadField d)) :
    kernelTerm d k 𝔫 ψ (-X) z = kernelTerm d k 𝔫 ψ X z := by
  simp only [kernelTerm]
  rw [kernelWeight_neg hd8 𝔫 ψ X, hodd, map_neg, map_one, kernelPoly_neg X z,
    zpow_neg, zpow_natCast, hk.neg_pow, inv_neg, ← zpow_natCast, ← zpow_neg]
  ring

/-- Termwise weight-`k` automorphy under `γ ∈ Γ₀(N d 𝓞_K)_1` with lower-right entry `δ ∈ 𝓞 K_d` on
positive-norm fibers `{X : q_lat(X) = d * m}` (`0 < m`):
`slash k γ (kernelTerm ... X) z = χ_ψ(N δ) · kernelTerm ... (γ · X) z`. -/
theorem kernelTerm_slash_gamma0 {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    {γ : GL (Fin 2) (realQuadField d)} (hγ : γ ∈ Gamma0 P' (liftLevel d (dLevel d 𝔫)) 1)
    (δ : 𝓞 (realQuadField d))
    (h11 : (γ : Matrix (Fin 2) (Fin 2) (realQuadField d)) 1 1 = (δ : realQuadField d))
    {X : KernelVec d} (hq : (d : ℤ) ∣ kernelQuadLat d (kernelCofactor 𝔫 ψ) X)
    (hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X)
    (z : HilbertHalfSpace (realQuadField d)) :
    slash (k : ℤ) γ (kernelTerm d k 𝔫 ψ X) z =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelTerm d k 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) z := by
  let _ := hpos
  have hd : d.Prime := Fact.out
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  obtain ⟨_, δ', _, _, _, _, _, h11', hdet, hcop, _, _⟩ :=
    exists_gamma0_coords hd hd8 𝔫 P' ht1 hγ
  have hδ_eq : δ' = δ := Subtype.ext (h11'.symm.trans h11)
  rw [hδ_eq] at hcop
  have hmul_conj : ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
      starRingEnd ℂ (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1))) = 1 := by
    obtain ⟨x, y, hxy⟩ := hcop.of_mul_right_left
    let u : (ZMod (Ideal.absNorm 𝔫.1))ˣ :=
      ⟨(realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)), (x : ZMod (Ideal.absNorm 𝔫.1)),
        by
          have h := congrArg (Int.cast : ℤ → ZMod (Ideal.absNorm 𝔫.1)) hxy
          push_cast at h
          rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm] at h
          exact h,
        by
          have h := congrArg (Int.cast : ℤ → ZMod (Ideal.absNorm 𝔫.1)) hxy
          push_cast at h
          rw [ZMod.natCast_self, mul_zero, add_zero] at h
          exact h⟩
    obtain ⟨m, hm_pos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite u)
    have hpow : (ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))) ^ m = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hm, Units.val_one, map_one]
    have hnorm : ‖ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))‖ = 1 := by
      have hn : ‖ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))‖ ^ m = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm_pos.ne').mp hn
    have hc : ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1)) *
        starRingEnd ℂ (ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))) =
        ((Complex.normSq (ratDirichletChar 𝔫 ψ (u : ZMod (Ideal.absNorm 𝔫.1))) : ℝ) : ℂ) :=
      Complex.mul_conj _
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one] at hc
    exact hc
  have hdetNorm : detNormFactor (k : ℤ) γ = 1 := by
    rw [detNormFactor, hdet]
    norm_num
  obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hprod : ∏ w : InfinitePlace (realQuadField d),
      (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k : ℤ)) =
      (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) ^
          (-(k : ℤ)) *
        (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) ^
          (-(k : ℤ)) := by
    rw [huniv, Finset.prod_pair hne]
  have hpoly : (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) *
      (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) *
      kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X (γ • z) =
      kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ)
        (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) z := by
    simp only [kernelPoly]
    rw [kernelPolyMatrix_mobius hd _ hγ.1 z,
      (kernelGammaAct_matrix_and_quad hd hd8 𝔫 ψ P' ht1 hγ X).1]
  have hw := kernelWeight_gammaAct hd8 𝔫 ψ P' ht1 hγ δ h11 hq
  have hw' : kernelWeight d 𝔫 ψ X =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelWeight d 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) := by
    rw [hw, ← mul_assoc, hmul_conj, one_mul]
  simp only [slash, automorphyFactor, kernelTerm]
  rw [hdetNorm, one_mul, hprod, hw']
  have hpow_eq :
      ((UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) ^
          (-(k : ℤ)) *
        (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) ^
          (-(k : ℤ))) *
        (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X (γ • z)) ^ (-(k : ℤ)) =
      (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ)
        (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) z) ^ (-(k : ℤ)) := by
    rw [← mul_zpow, ← mul_zpow, hpoly]
  calc
    (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) ^
          (-(k : ℤ)) *
        (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) ^
          (-(k : ℤ)) *
        (ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
          kernelWeight d 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) *
          (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X (γ • z)) ^ (-(k : ℤ))) =
      ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelWeight d 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) *
        (((UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ) (z (realQuadPosPlace d)) : ℂ) ^
            (-(k : ℤ)) *
          (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ) (z (realQuadNegPlace d)) : ℂ) ^
            (-(k : ℤ))) *
          (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X (γ • z)) ^ (-(k : ℤ))) := by
        ring
    _ = ratDirichletChar 𝔫 ψ (realQuadNorm d δ : ZMod (Ideal.absNorm 𝔫.1)) *
        (kernelWeight d 𝔫 ψ (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) *
          (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ)
            (kernelGammaAct d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) γ X) z) ^ (-(k : ℤ))) := by
        rw [hpow_eq]; ring

end Lib.HilbertGalois.Rational
