module

public import Lib.General.Algebra.Determinantal.SegreRing
public import TauCeti.RingTheory.KoszulComplex.Basic
import Lib.General.Algebra.Determinantal.ExteriorContract
import Mathlib.Tactic.Lemma

/-!
# The Minimal Eagon–Northcott / Divided-Power Complex for `2 × m` Maps

For any commutative ring `R`, `R`-module `F`, and linear map `φ : F →ₗ[R] (Fin 2 → R)`, this file
constructs the minimal Eagon–Northcott (divided-power) chain complex `eagonNorthcottComplex φ`:
```
⋯ → (Fin 3 → ⋀⁴ F) → (Fin 2 → ⋀³ F) → (Fin 1 → ⋀² F) → R → 0
```
where the `a`-th coordinate of `Fin (n + 1) → ⋀^{n+2} F` represents the divided-power basis
element `e₀^{(a)} e₁^{(n - a)}`.

Main definitions and results:
* `minorsIdeal2 φ`: the ideal of `2 × 2` minors `φ u 0 * φ v 1 - φ v 0 * φ u 1`, agreeing with
  `detIdeal2 R m` for the generic `2 × m` matrix (`minorsIdeal2_genericTwoByMLin`).
* `eagonNorthcottComplex φ`: the chain complex in `ChainComplex (ModuleCat.{u} R) ℕ` with
  `H₀ ≃ R ⧸ minorsIdeal2 φ` (`eagonNorthcottComplex_homologyZeroEquiv`) and vanishing terms
  in degrees `≥ m` when `F = Fin m → R` (`eagonNorthcottComplex_X_subsingleton`).
* `eagonNorthcottMinorSqHomotopyMap`: an explicit integral chain homotopy showing that for every
  `2 × 2` minor `g = φ u 0 * φ v 1 - φ v 0 * φ u 1`, multiplication by `g²` is null-homotopic on
  `eagonNorthcottComplex φ`, hence annihilates all homology (`minorSq_smul_homology_eq_zero`).
-/

@[expose] public section

open CategoryTheory

namespace Lib.General.Algebra.Determinantal

universe u

section Definitions

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

/-- First coordinate functional `F →ₗ[R] R` of `φ : F →ₗ[R] (Fin 2 → R)`. -/
def coord0 (φ : F →ₗ[R] (Fin 2 → R)) : Module.Dual R F :=
  (LinearMap.proj (0 : Fin 2)).comp φ

/-- Second coordinate functional `F →ₗ[R] R` of `φ : F →ₗ[R] (Fin 2 → R)`. -/
def coord1 (φ : F →ₗ[R] (Fin 2 → R)) : Module.Dual R F :=
  (LinearMap.proj (1 : Fin 2)).comp φ

/-- The ideal of `2 × 2` minors `φ u 0 * φ v 1 - φ v 0 * φ u 1` of `φ : F →ₗ[R] (Fin 2 → R)`. -/
def minorsIdeal2 (φ : F →ₗ[R] (Fin 2 → R)) : Ideal R :=
  Ideal.span { r : R | ∃ u v : F, r = φ u 0 * φ v 1 - φ v 0 * φ u 1 }

/-- The generic `2 × m` linear map over `TwoByMMatrixPoly R m = R[X_{2 × m}]`. -/
noncomputable def genericTwoByMLin (R : Type u) [CommRing R] (m : ℕ) :
    (Fin m → TwoByMMatrixPoly R m) →ₗ[TwoByMMatrixPoly R m] (Fin 2 → TwoByMMatrixPoly R m) :=
  Matrix.toLin' (Matrix.of fun (r : Fin 2) (c : Fin m) => MvPolynomial.X (r, c))

/-- For the generic `2 × m` matrix, `minorsIdeal2` equals `detIdeal2 R m`. -/
theorem minorsIdeal2_genericTwoByMLin (R : Type u) [CommRing R] (m : ℕ) :
    minorsIdeal2 (genericTwoByMLin R m) = detIdeal2 R m := by
  refine le_antisymm ?_ ?_
  · rw [minorsIdeal2, Ideal.span_le]
    rintro _ ⟨u, v, rfl⟩
    have hdet (w : Fin m → TwoByMMatrixPoly R m) (r : Fin 2) :
        genericTwoByMLin R m w r = ∑ i : Fin m, w i * MvPolynomial.X (r, i) := by
      simp [genericTwoByMLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [hdet u 0, hdet v 1, hdet v 0, hdet u 1, mul_comm (∑ j, v j * MvPolynomial.X (0, j)),
      Finset.sum_mul, Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    rw [show u i * MvPolynomial.X (0, i) * (v j * MvPolynomial.X (1, j)) -
        u i * MvPolynomial.X (1, i) * (v j * MvPolynomial.X (0, j)) =
      (u i * v j) * (MvPolynomial.X (0, i) * MvPolynomial.X (1, j) -
        MvPolynomial.X (0, j) * MvPolynomial.X (1, i)) by ring]
    refine Ideal.mul_mem_left _ _ ?_
    rw [detIdeal2_eq_span_pairs]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact Ideal.subset_span ⟨i, j, hij, rfl⟩
    · simp
    · rw [← neg_sub]; exact neg_mem (Ideal.subset_span ⟨j, i, hij, rfl⟩)
  · rw [detIdeal2_eq_span_pairs, Ideal.span_le]
    rintro _ ⟨i, j, _, rfl⟩
    exact Ideal.subset_span ⟨Pi.single i 1, Pi.single j 1, by
      simp [genericTwoByMLin, Matrix.toLin'_apply]⟩

/-- Objects of the minimal Eagon–Northcott complex: `R` in degree `0`,
`Fin (n + 1) → ⋀[R]^(n + 2) F` in degree `n + 1`. -/
noncomputable abbrev eagonNorthcottObj (R F : Type u) [CommRing R] [AddCommGroup F] [Module R F] :
    ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R R
  | n + 1 => ModuleCat.of R (Fin (n + 1) → ⋀[R]^(n + 2) F)

/-- Differentials of the minimal Eagon–Northcott complex. -/
noncomputable def eagonNorthcottDiff (φ : F →ₗ[R] (Fin 2 → R)) :
    ∀ n : ℕ, eagonNorthcottObj R F (n + 1) ⟶ eagonNorthcottObj R F n
  | 0 => ModuleCat.ofHom <|
      ((exteriorPower.zeroEquiv R F).toLinearMap.comp
        (TauCeti.koszulDifferential (coord1 φ) 0 ∘ₗ
          TauCeti.koszulDifferential (coord0 φ) 1)).comp (LinearMap.proj (0 : Fin 1))
  | n + 1 => ModuleCat.ofHom <| LinearMap.pi fun a : Fin (n + 1) =>
      (TauCeti.koszulDifferential (coord0 φ) (n + 2)).comp (LinearMap.proj a.succ) +
      (TauCeti.koszulDifferential (coord1 φ) (n + 2)).comp (LinearMap.proj a.castSucc)

/-- Consecutive Eagon–Northcott differentials compose to zero. -/
theorem eagonNorthcottDiff_comp (φ : F →ₗ[R] (Fin 2 → R)) (n : ℕ) :
    eagonNorthcottDiff φ (n + 1) ≫ eagonNorthcottDiff φ n = 0 := by
  cases n with
  | zero =>
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      eagonNorthcottDiff, ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.add_apply,
      LinearMap.proj_apply, Fin.succ_zero_eq_one, Fin.castSucc_zero]
    have h0 := TauCeti.koszulDifferential_koszulDifferential (coord0 φ) 1 (g 1)
    have h10 := LinearMap.congr_fun (contractLeft1_comp_antisymm (coord0 φ) (coord1 φ) 1) (g 0)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h10
    change (exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
      (TauCeti.koszulDifferential (coord0 φ) 1 (TauCeti.koszulDifferential (coord0 φ) 2 (g 1) +
        TauCeti.koszulDifferential (coord1 φ) 2 (g 0)))) = 0
    have hswap : TauCeti.koszulDifferential (coord0 φ) 1 (TauCeti.koszulDifferential (coord1 φ) 2 (g 0)) =
        -TauCeti.koszulDifferential (coord1 φ) 1 (TauCeti.koszulDifferential (coord0 φ) 2 (g 0)) :=
      eq_neg_of_add_eq_zero_left h10
    simp only [map_add, h0, zero_add, hswap, map_neg,
      TauCeti.koszulDifferential_koszulDifferential, neg_zero, map_zero]
  | succ n =>
    refine ModuleCat.hom_ext (LinearMap.ext fun g => funext fun a => ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply,
      eagonNorthcottDiff, ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.add_apply,
      LinearMap.proj_apply, map_add, TauCeti.koszulDifferential_koszulDifferential, zero_add,
      add_zero]
    have hidx : a.succ.castSucc = a.castSucc.succ := rfl
    rw [hidx]
    exact LinearMap.congr_fun (contractLeft1_comp_antisymm (coord0 φ) (coord1 φ) (n + 2))
      (g a.castSucc.succ)

/-- The minimal Eagon–Northcott / divided-power chain complex for `φ : F →ₗ[R] (Fin 2 → R)`. -/
noncomputable def eagonNorthcottComplex (φ : F →ₗ[R] (Fin 2 → R)) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (eagonNorthcottObj R F) (eagonNorthcottDiff φ) (eagonNorthcottDiff_comp φ)

end Definitions

section Properties

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

/-- On `u ∧ v`, the first differential `d₁` computes the `2 × 2` minor
`φ u 0 * φ v 1 - φ v 0 * φ u 1`. -/
theorem eagonNorthcottComplex_d_zero_ιMulti (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) :
    ((eagonNorthcottComplex φ).d 1 0).hom (fun _ => exteriorPower.ιMulti R 2 ![u, v]) =
      φ u 0 * φ v 1 - φ v 0 * φ u 1 := by
  change (exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
    (TauCeti.koszulDifferential (coord0 φ) 1 (exteriorPower.ιMulti R 2 ![u, v]))) = _
  rw [TauCeti.zeroEquiv_koszulDifferential_zero, TauCeti.oneEquiv_koszulDifferential_one]
  simp [coord0, coord1]

/-- The image of the first differential `d₁` is `minorsIdeal2 φ`. -/
theorem eagonNorthcottComplex_range_d_zero (φ : F →ₗ[R] (Fin 2 → R)) :
    LinearMap.range ((eagonNorthcottComplex φ).d 1 0).hom = minorsIdeal2 φ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨g, rfl⟩
    rw [show g = fun _ => g 0 from funext fun i => congrArg g (Fin.eq_zero i)]
    let d : ⋀[R]^2 F →ₗ[R] R :=
      ((eagonNorthcottComplex φ).d 1 0).hom.comp (LinearMap.pi fun _ : Fin 1 => LinearMap.id)
    refine Submodule.span_induction (p := fun z _ => d z ∈ minorsIdeal2 φ)
      ?_ (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact add_mem hx hy)
      (fun c _ _ hx => by rw [map_smul]; exact Ideal.mul_mem_left _ c hx)
      (exteriorPower.mem_span_ιMulti (g 0))
    rintro _ ⟨w, rfl⟩
    rw [show w = ![w 0, w 1] from funext fun i => by fin_cases i <;> rfl]
    change ((eagonNorthcottComplex φ).d 1 0).hom (fun _ => exteriorPower.ιMulti R 2 ![w 0, w 1]) ∈ _
    rw [eagonNorthcottComplex_d_zero_ιMulti]; exact Ideal.subset_span ⟨w 0, w 1, rfl⟩
  · intro y hy
    refine Submodule.span_induction (p := fun z _ => z ∈ LinearMap.range ((eagonNorthcottComplex φ).d 1 0).hom)
      ?_ (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => Submodule.smul_mem _ c) hy
    rintro _ ⟨u, v, rfl⟩
    exact ⟨fun _ => exteriorPower.ιMulti R 2 ![u, v], eagonNorthcottComplex_d_zero_ιMulti φ u v⟩

/-- Zeroth homology of `eagonNorthcottComplex φ` is `R ⧸ minorsIdeal2 φ`. -/
theorem eagonNorthcottComplex_homologyZeroEquiv (φ : F →ₗ[R] (Fin 2 → R)) :
    Nonempty (((eagonNorthcottComplex φ).homology 0) ≃ₗ[R] R ⧸ minorsIdeal2 φ) := by
  let iso := (eagonNorthcottComplex φ).isoHomologyι₀ ≪≫
    (eagonNorthcottComplex φ).opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    ((eagonNorthcottComplex φ).sc' 1 0 0).moduleCatOpcyclesIso
  exact ⟨iso.toLinearEquiv ≪≫ₗ Submodule.quotEquivOfEq _ _ (eagonNorthcottComplex_range_d_zero φ)⟩

/-- When `F = Fin m → R`, the Eagon–Northcott complex vanishes in all degrees `q ≥ m` (`q ≥ 1`). -/
theorem eagonNorthcottComplex_X_subsingleton {m : ℕ}
    (φ : (Fin m → R) →ₗ[R] (Fin 2 → R)) {q : ℕ} (hq1 : 1 ≤ q) (hqm : m ≤ q) :
    Subsingleton ((eagonNorthcottComplex φ).X q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq1
  change Subsingleton (Fin (n + 1) → ⋀[R]^(n + 2) (Fin m → R))
  have : Subsingleton (⋀[R]^(n + 2) (Fin m → R)) := by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Module.subsingleton R _
    · have h0 : ∀ a : ⋀[R]^(n + 2) (Fin m → R), a = 0 :=
        exteriorPower.eq_zero_of_finrank_lt (n + 2) (by rw [Module.finrank_fin_fun]; omega)
      exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  infer_instance

end Properties

section MinorNullHomotopy

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

/-- The integral homotopy map `K_q(φ) → K_{q+1}(φ)` null-homotoping multiplication by
`(φ u 0 * φ v 1 - φ v 0 * φ u 1)²` directly over `R` (no localization). -/
noncomputable def eagonNorthcottMinorSqHomotopyMap (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) :
    ∀ q : ℕ, (eagonNorthcottComplex φ).X q ⟶ (eagonNorthcottComplex φ).X (q + 1)
  | 0 =>
    let u₀ : F := φ v 1 • u - φ u 1 • v
    let u₁ : F := -(φ v 0 • u) + φ u 0 • v
    ModuleCat.ofHom <| LinearMap.pi fun _ : Fin 1 =>
      LinearMap.toSpanSingleton R (⋀[R]^2 F) (exteriorPower.ιMulti R 2 ![u₀, u₁])
  | n + 1 =>
    let g : R := φ u 0 * φ v 1 - φ v 0 * φ u 1
    let u₀ : F := φ v 1 • u - φ u 1 • v
    let u₁ : F := -(φ v 0 • u) + φ u 0 • v
    ModuleCat.ofHom <| LinearMap.pi fun a : Fin (n + 2) =>
      Fin.cases
        ((TauCeti.ExteriorAlgebra.wedgeLeft u₁ (n + 2) ∘ₗ
          TauCeti.ExteriorAlgebra.wedgeLeft u₀ (n + 1) ∘ₗ
          TauCeti.koszulDifferential (coord0 φ) (n + 1)).comp (LinearMap.proj (0 : Fin (n + 1))))
        (fun k => g • (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (n + 2)).comp (LinearMap.proj k))
        a

private lemma homotopy_zero_coord_aux (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (k : ℕ)
    (x : ⋀[R]^(k + 2) F) :
    let g : R := φ u 0 * φ v 1 - φ v 0 * φ u 1
    let u₀ : F := φ v 1 • u - φ u 1 • v
    let u₁ : F := -(φ v 0 • u) + φ u 0 • v
    g • TauCeti.koszulDifferential (coord0 φ) (k + 2) (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (k + 2) x) +
      TauCeti.koszulDifferential (coord1 φ) (k + 2) (TauCeti.ExteriorAlgebra.wedgeLeft u₁ (k + 2)
        (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (k + 1) (TauCeti.koszulDifferential (coord0 φ) (k + 1) x))) -
      TauCeti.ExteriorAlgebra.wedgeLeft u₁ (k + 1) (TauCeti.ExteriorAlgebra.wedgeLeft u₀ k
        (TauCeti.koszulDifferential (coord1 φ) k (TauCeti.koszulDifferential (coord0 φ) (k + 1) x))) =
      g ^ 2 • x := by
  intro g u₀ u₁
  have hc00 : coord0 φ u₀ = g := by simp [coord0, u₀, g]; ring
  have hc10 : coord1 φ u₀ = 0 := by simp [coord1, u₀]; ring
  have hc11 : coord1 φ u₁ = g := by simp [coord1, u₁, g]; ring
  have h00 : TauCeti.koszulDifferential (coord0 φ) (k + 2) (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (k + 2) x) +
      TauCeti.ExteriorAlgebra.wedgeLeft u₀ (k + 1) (TauCeti.koszulDifferential (coord0 φ) (k + 1) x) = g • x :=
    (add_comm _ _).trans <| by
      simpa [hc00] using LinearMap.congr_fun
        (TauCeti.wedgeLeft_comp_koszulDifferential_add (coord0 φ) u₀ (k + 1)) x
  have h11 := LinearMap.congr_fun (TauCeti.wedgeLeft_comp_koszulDifferential_add (coord1 φ) u₁ (k + 1))
    (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (k + 1) (TauCeti.koszulDifferential (coord0 φ) (k + 1) x))
  have h10 := LinearMap.congr_fun (TauCeti.wedgeLeft_comp_koszulDifferential_add (coord1 φ) u₀ k)
    (TauCeti.koszulDifferential (coord0 φ) (k + 1) x)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hc10, hc11, zero_smul] at h11 h10
  rw [eq_sub_of_add_eq' h11, eq_neg_of_add_eq_zero_right h10, map_neg, sub_neg_eq_add,
    ← add_assoc, add_sub_cancel_right]
  exact (smul_add g _ _).symm.trans ((congrArg (g • ·) h00).trans (by rw [smul_smul, ← sq]))

private lemma wedgeLeft_antisymm (a b : F) (k : ℕ) (x : ⋀[R]^k F) :
    TauCeti.ExteriorAlgebra.wedgeLeft a (k + 1) (TauCeti.ExteriorAlgebra.wedgeLeft b k x) =
      -TauCeti.ExteriorAlgebra.wedgeLeft b (k + 1) (TauCeti.ExteriorAlgebra.wedgeLeft a k x) :=
  Subtype.ext <| by
    simp only [Submodule.coe_neg, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, ← mul_assoc]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap a b), neg_mul]

private lemma d_succ_apply (φ : F →ₗ[R] (Fin 2 → R)) (n : ℕ)
    (f : (eagonNorthcottComplex φ).X (n + 2)) (a : Fin (n + 1)) :
    ((eagonNorthcottComplex φ).d (n + 2) (n + 1)).hom f a =
      TauCeti.koszulDifferential (coord0 φ) (n + 2) (f a.succ) +
        TauCeti.koszulDifferential (coord1 φ) (n + 2) (f a.castSucc) := by
  rw [show (eagonNorthcottComplex φ).d (n + 2) (n + 1) = eagonNorthcottDiff φ (n + 1) from
    ChainComplex.of_d _ _ _]; rfl

private lemma h_succ_zero (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (n : ℕ) (f : (eagonNorthcottComplex φ).X (n + 1)) :
    (eagonNorthcottMinorSqHomotopyMap φ u v (n + 1)).hom f 0 =
      TauCeti.ExteriorAlgebra.wedgeLeft (-(φ v 0 • u) + φ u 0 • v) (n + 2)
        (TauCeti.ExteriorAlgebra.wedgeLeft (φ v 1 • u - φ u 1 • v) (n + 1)
          (TauCeti.koszulDifferential (coord0 φ) (n + 1) (f 0))) := rfl

private lemma h_succ_succ (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (n : ℕ) (f : (eagonNorthcottComplex φ).X (n + 1)) (k : Fin (n + 1)) :
    (eagonNorthcottMinorSqHomotopyMap φ u v (n + 1)).hom f k.succ =
      (φ u 0 * φ v 1 - φ v 0 * φ u 1) • TauCeti.ExteriorAlgebra.wedgeLeft (φ v 1 • u - φ u 1 • v) (n + 2) (f k) := rfl

private lemma homotopy_succ_aux (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (n : ℕ) :
    eagonNorthcottMinorSqHomotopyMap φ u v (n + 2) ≫ (eagonNorthcottComplex φ).d (n + 3) (n + 2) +
      (eagonNorthcottComplex φ).d (n + 2) (n + 1) ≫ eagonNorthcottMinorSqHomotopyMap φ u v (n + 1) =
      (φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • 𝟙 ((eagonNorthcottComplex φ).X (n + 2)) := by
  let g : R := φ u 0 * φ v 1 - φ v 0 * φ u 1
  let u₀ : F := φ v 1 • u - φ u 1 • v
  refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun a => ?_)
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
    LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  change ((eagonNorthcottComplex φ).d (n + 3) (n + 2)).hom
      ((eagonNorthcottMinorSqHomotopyMap φ u v (n + 2)).hom f) a +
    ((eagonNorthcottMinorSqHomotopyMap φ u v (n + 1)).hom
      (((eagonNorthcottComplex φ).d (n + 2) (n + 1)).hom f)) a = g ^ 2 • f a
  refine Fin.cases ?_ (fun k => ?_) a
  · rw [d_succ_apply, h_succ_succ, Fin.castSucc_zero, h_succ_zero, h_succ_zero, d_succ_apply,
      Fin.succ_zero_eq_one, Fin.castSucc_zero, map_smul, map_add,
      TauCeti.koszulDifferential_koszulDifferential, zero_add]
    have h01 := LinearMap.congr_fun (contractLeft1_comp_antisymm (coord0 φ) (coord1 φ) (n + 1)) (f 0)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h01
    rw [eq_neg_of_add_eq_zero_left h01, map_neg, map_neg, ← sub_eq_add_neg]
    exact homotopy_zero_coord_aux φ u v (n + 1) (f 0)
  · have hc10 : coord1 φ u₀ = 0 := by simp [coord1, u₀]; ring
    have hc00 : coord0 φ u₀ = g := by simp [coord0, u₀, g]; ring
    have hkw (ψ : Module.Dual R F) (y : ⋀[R]^(n + 3) F) :
        TauCeti.koszulDifferential ψ (n + 3) (TauCeti.ExteriorAlgebra.wedgeLeft u₀ (n + 3) y) +
          TauCeti.ExteriorAlgebra.wedgeLeft u₀ (n + 2) (TauCeti.koszulDifferential ψ (n + 2) y) =
          ψ u₀ • y := (add_comm _ _).trans <| by
      simpa using LinearMap.congr_fun (TauCeti.wedgeLeft_comp_koszulDifferential_add ψ u₀ (n + 2)) y
    have hidx : k.succ.castSucc = k.castSucc.succ := rfl
    rw [d_succ_apply, h_succ_succ, hidx, h_succ_succ, h_succ_succ, d_succ_apply, map_smul,
      map_smul, map_add, smul_add, add_add_add_comm, ← smul_add, hkw (coord0 φ), hc00,
      ← smul_add, hkw (coord1 φ), hc10, zero_smul, smul_zero, add_zero, smul_smul, ← sq]

/-- Homotopy identity at degree `0`: `h₀ ≫ d₁ = g² • id`. -/
theorem eagonNorthcottMinorSqHomotopy_zero (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) :
    eagonNorthcottMinorSqHomotopyMap φ u v 0 ≫ (eagonNorthcottComplex φ).d 1 0 =
      (φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • 𝟙 ((eagonNorthcottComplex φ).X 0) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun (r : R) => ?_)
  let y : (eagonNorthcottComplex φ).X 1 :=
    fun _ : Fin 1 => exteriorPower.ιMulti R 2 ![φ v 1 • u - φ u 1 • v, -(φ v 0 • u) + φ u 0 • v]
  change ((eagonNorthcottComplex φ).d 1 0).hom (r • y) = (φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • r
  rw [map_smul, eagonNorthcottComplex_d_zero_ιMulti]
  simp only [map_sub, map_add, map_neg, map_smul, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
    Pi.smul_apply]
  change r * _ = _ * r; ring

/-- Homotopy identity in positive degrees: `h_{q+1} ≫ d_{q+2} + d_{q+1} ≫ h_q = g² • id`. -/
theorem eagonNorthcottMinorSqHomotopy_succ (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (q : ℕ) :
    eagonNorthcottMinorSqHomotopyMap φ u v (q + 1) ≫ (eagonNorthcottComplex φ).d (q + 2) (q + 1) +
      (eagonNorthcottComplex φ).d (q + 1) q ≫ eagonNorthcottMinorSqHomotopyMap φ u v q =
      (φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • 𝟙 ((eagonNorthcottComplex φ).X (q + 1)) := by
  cases q with
  | zero =>
    let g : R := φ u 0 * φ v 1 - φ v 0 * φ u 1
    let u₀ : F := φ v 1 • u - φ u 1 • v
    let u₁ : F := -(φ v 0 • u) + φ u 0 • v
    have hι : ∀ r : R, r • exteriorPower.ιMulti R 2 ![u₀, u₁] =
        TauCeti.ExteriorAlgebra.wedgeLeft u₀ 1
          (TauCeti.ExteriorAlgebra.wedgeLeft u₁ 0 ((exteriorPower.zeroEquiv R F).symm r)) := fun r =>
      Subtype.ext <| by simp [exteriorPower.coe_eq_algebraMap_zeroEquiv, Algebra.algebraMap_eq_smul_one]
    refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun a => ?_)
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_smul, ModuleCat.hom_id,
      LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have ha : a = 0 := Fin.eq_zero a; subst ha
    let d0 : R := ((eagonNorthcottComplex φ).d 1 0).hom f
    change ((eagonNorthcottComplex φ).d 2 1).hom ((eagonNorthcottMinorSqHomotopyMap φ u v 1).hom f) 0 +
      ((eagonNorthcottMinorSqHomotopyMap φ u v 0).hom (((eagonNorthcottComplex φ).d 1 0).hom f)) 0 = g ^ 2 • f 0
    rw [d_succ_apply, h_succ_succ, Fin.castSucc_zero, h_succ_zero, map_smul,
      show ((eagonNorthcottMinorSqHomotopyMap φ u v 0).hom (((eagonNorthcottComplex φ).d 1 0).hom f)) 0 =
        d0 • exteriorPower.ιMulti R 2 ![u₀, u₁] from rfl, hι,
      show d0 = (exteriorPower.zeroEquiv R F)
        (TauCeti.koszulDifferential (coord1 φ) 0 (TauCeti.koszulDifferential (coord0 φ) 1 (f 0))) from rfl,
      LinearEquiv.symm_apply_apply, wedgeLeft_antisymm u₀ u₁ 0, ← sub_eq_add_neg]
    exact homotopy_zero_coord_aux φ u v 0 (f 0)
  | succ n => exact homotopy_succ_aux φ u v n

/-- Every `2 × 2` minor's square annihilates all homology of `eagonNorthcottComplex φ`. -/
theorem minorSq_smul_homology_eq_zero (φ : F →ₗ[R] (Fin 2 → R)) (u v : F) (q : ℕ)
    (x : (eagonNorthcottComplex φ).homology q) :
    (φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • x = 0 := by
  let H : Homotopy ((φ u 0 * φ v 1 - φ v 0 * φ u 1) ^ 2 • 𝟙 (eagonNorthcottComplex φ)) 0 :=
    Homotopy.mkChainComplex _ (eagonNorthcottMinorSqHomotopyMap φ u v)
      (eagonNorthcottMinorSqHomotopy_zero φ u v).symm
      fun k => (eagonNorthcottMinorSqHomotopy_succ φ u v k).symm.trans (add_comm _ _)
  have h := H.homologyMap_eq q
  rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id,
    HomologicalComplex.homologyMap_zero] at h
  simpa using congrArg (fun f : (eagonNorthcottComplex φ).homology q ⟶ _ => f x) h

/-- Every element of `minorsIdeal2 φ` annihilates every homology class up to a power. -/
theorem exists_pow_smul_homology_eq_zero_of_mem_minorsIdeal2 (φ : F →ₗ[R] (Fin 2 → R))
    {r : R} (hr : r ∈ minorsIdeal2 φ) (q : ℕ) (x : (eagonNorthcottComplex φ).homology q) :
    ∃ k : ℕ, r ^ k • x = 0 := by
  refine Submodule.span_induction ?_ ⟨1, by simp⟩ ?_ ?_ hr
  · rintro _ ⟨u, v, rfl⟩; exact ⟨2, minorSq_smul_homology_eq_zero φ u v q x⟩
  · rintro a b _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    rw [add_pow, Finset.sum_smul]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Finset.mem_range] at hm
    rcases le_or_gt k₁ m with h1 | h1
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [pow_add, show a ^ k₁ * a ^ d * b ^ (k₁ + k₂ - (k₁ + d)) * ↑((k₁ + k₂).choose (k₁ + d)) =
        (a ^ d * b ^ (k₁ + k₂ - (k₁ + d)) * ↑((k₁ + k₂).choose (k₁ + d))) * a ^ k₁ by ring,
        mul_smul, hk₁, smul_zero]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k₂ ≤ k₁ + k₂ - m by omega)
      rw [hd, pow_add, show a ^ m * (b ^ k₂ * b ^ d) * ↑((k₁ + k₂).choose m) =
        (a ^ m * b ^ d * ↑((k₁ + k₂).choose m)) * b ^ k₂ by ring, mul_smul, hk₂, smul_zero]
  · rintro c a _ ⟨k, hk⟩; exact ⟨k, by rw [smul_eq_mul, mul_pow, mul_smul, hk, smul_zero]⟩

end MinorNullHomotopy

end Lib.General.Algebra.Determinantal
