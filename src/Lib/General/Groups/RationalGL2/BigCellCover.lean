module

public import Lib.General.Groups.RationalGL2.BorelSchemeBridge
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Two-open affine cover `GL₂ = D(x₁₁) ∪ D(x₁₀)` and left `O(B)`-trivializations

This module covers `GL₂` by the two left-`B`-invariant principal affine opens
`U₀ = D(x₁₁)` and `U₁ = D(x₁₀)` (with overlap `U₀ ∩ U₁ = D(x₁₀ x₁₁)`), equips
`O(U₀)`, `O(U₁)`, and `O(U₀ ∩ U₁)` with their left `O(B)`-coactions, and states:

* Mayer–Vietoris exactness `0 → O(GL₂) → O(U₀) × O(U₁) → O(U₀ ∩ U₁) → 0`.
* Left-`O(B)`-comodule trivializations `O(U₀) ≃ O(B) ⊗ R[u]`, `O(U₁) ≃ O(B) ⊗ R[v]`,
  `O(U₀ ∩ U₁) ≃ O(B) ⊗ R[u, u⁻¹]`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Coordinate ring `O(U₀) = O(GL₂)[x₁₁⁻¹]` of the big-cell open `D(x₁₁)`. -/
abbrev OU0 : Type u := Localization.Away (matEntry R 1 1)

/-- Coordinate ring `O(U₁) = O(GL₂)[x₁₀⁻¹]` of the opposite open `D(x₁₀)`. -/
abbrev OU1 : Type u := Localization.Away (matEntry R 1 0)

/-- Coordinate ring `O(U₀ ∩ U₁) = O(GL₂)[(x₁₀ x₁₁)⁻¹]` of the overlap. -/
abbrev OU01 : Type u := Localization.Away (matEntry R 1 0 * matEntry R 1 1)

/-- Canonical `R`-algebra map `O(GL₂) →ₐ[R] O(U₀)`. -/
noncomputable abbrev toOU0 : OGL2 R →ₐ[R] OU0 R :=
  IsScalarTower.toAlgHom R (OGL2 R) (OU0 R)

/-- Canonical `R`-algebra map `O(GL₂) →ₐ[R] O(U₁)`. -/
noncomputable abbrev toOU1 : OGL2 R →ₐ[R] OU1 R :=
  IsScalarTower.toAlgHom R (OGL2 R) (OU1 R)

/-- Canonical `R`-algebra map `O(GL₂) →ₐ[R] O(U₀ ∩ U₁)`. -/
noncomputable abbrev toOU01 : OGL2 R →ₐ[R] OU01 R :=
  IsScalarTower.toAlgHom R (OGL2 R) (OU01 R)

lemma isUnit_toOU01_10 : IsUnit (toOU01 R (matEntry R 1 0)) := by
  have h : IsUnit (toOU01 R (matEntry R 1 0 * matEntry R 1 1)) :=
    IsLocalization.Away.algebraMap_isUnit (matEntry R 1 0 * matEntry R 1 1)
  rw [map_mul] at h; exact isUnit_of_mul_isUnit_left h

lemma isUnit_toOU01_11 : IsUnit (toOU01 R (matEntry R 1 1)) := by
  have h : IsUnit (toOU01 R (matEntry R 1 0 * matEntry R 1 1)) :=
    IsLocalization.Away.algebraMap_isUnit (matEntry R 1 0 * matEntry R 1 1)
  rw [map_mul] at h; exact isUnit_of_mul_isUnit_right h

/-- Restriction `O(U₀) →ₐ[R] O(U₀ ∩ U₁)`. -/
noncomputable def ou0ToOU01 : OU0 R →ₐ[R] OU01 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 1)) (f := toOU01 R)
    (fun x ↦ by rcases x with ⟨_, n, rfl⟩; change IsUnit (toOU01 R (matEntry R 1 1 ^ n)); rw [map_pow]; exact (isUnit_toOU01_11 R).pow n)

/-- Restriction `O(U₁) →ₐ[R] O(U₀ ∩ U₁)`. -/
noncomputable def ou1ToOU01 : OU1 R →ₐ[R] OU01 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 0)) (f := toOU01 R)
    (fun x ↦ by rcases x with ⟨_, n, rfl⟩; change IsUnit (toOU01 R (matEntry R 1 0 ^ n)); rw [map_pow]; exact (isUnit_toOU01_10 R).pow n)

/-- Left `O(B)`-coaction `(gl2ToB ⊗ id) ∘ Δ : O(GL₂) →ₐ[R] O(B) ⊗[R] O(GL₂)`. -/
noncomputable def gl2LeftBCoact : OGL2 R →ₐ[R] OB R ⊗[R] OGL2 R :=
  (Algebra.TensorProduct.map (gl2ToB R).hom.toAlgHom (AlgHom.id R (OGL2 R))).comp (Bialgebra.comulAlgHom R (OGL2 R))

private lemma fin2 {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma gl2LeftBCoact_matEntry (i j : Fin 2) :
    gl2LeftBCoact R (matEntry R i j) = ∑ k : Fin 2, borelEntry R i k ⊗ₜ[R] matEntry R k j := by
  have hcomul := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) i) j
  simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at hcomul
  change (Algebra.TensorProduct.map (gl2ToB R).hom.toAlgHom (AlgHom.id R (OGL2 R))) (Bialgebra.comulAlgHom R (OGL2 R) (matEntry R i j)) = _
  rw [matEntry, Bialgebra.comulAlgHom_apply, hcomul, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl

private lemma isUnit_borelEntry_diag (i : Fin 2) : IsUnit (borelEntry R i i) :=
  isUnit_iff_exists_inv.mpr ⟨((borelDiagGroupLike R i)⁻¹ : GroupLike R (OB R)), by
    change ((borelDiagGroupLike R i * (borelDiagGroupLike R i)⁻¹ : GroupLike R (OB R)) : OB R) = 1; simp⟩

private lemma isUnit_tmul {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {a : A} {b : B} (ha : IsUnit a) (hb : IsUnit b) : IsUnit (a ⊗ₜ[R] b) := by
  rw [show a ⊗ₜ[R] b = (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) a *
    (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) b by simp]; exact (ha.map _).mul (hb.map _)

private lemma isUnit_gl2LeftBCoact_row1 {A : Type u} [CommRing A] [Algebra R A] (f : OGL2 R →ₐ[R] A)
    (j : Fin 2) (hj : IsUnit (f (matEntry R 1 j))) :
    IsUnit ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) f) (gl2LeftBCoact R (matEntry R 1 j))) := by
  rw [gl2LeftBCoact_matEntry, map_sum, Fin.sum_univ_two]
  simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, borelEntry_one_zero, TensorProduct.zero_tmul, map_zero, zero_add]
  exact isUnit_tmul R (isUnit_borelEntry_diag R 1) hj

/-- `gl2LeftBCoact` sends `x₁₁` to `borelEntry 1 1 ⊗ x₁₁`, which becomes a unit in `O(B) ⊗ O(U₀)`. -/
theorem isUnit_gl2LeftBCoact_11_OU0 :
    IsUnit ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU0 R)) (gl2LeftBCoact R (matEntry R 1 1))) :=
  isUnit_gl2LeftBCoact_row1 R (toOU0 R) 1 (IsLocalization.Away.algebraMap_isUnit _)

/-- `gl2LeftBCoact` sends `x₁₀` to `borelEntry 1 1 ⊗ x₁₀`, which becomes a unit in `O(B) ⊗ O(U₁)`. -/
theorem isUnit_gl2LeftBCoact_10_OU1 :
    IsUnit ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU1 R)) (gl2LeftBCoact R (matEntry R 1 0))) :=
  isUnit_gl2LeftBCoact_row1 R (toOU1 R) 0 (IsLocalization.Away.algebraMap_isUnit _)

/-- `gl2LeftBCoact` sends `x₁₀ x₁₁` to a unit in `O(B) ⊗ O(U₀ ∩ U₁)`. -/
theorem isUnit_gl2LeftBCoact_1011_OU01 :
    IsUnit ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU01 R))
      (gl2LeftBCoact R (matEntry R 1 0 * matEntry R 1 1))) := by
  rw [map_mul, map_mul]; exact (isUnit_gl2LeftBCoact_row1 R (toOU01 R) 0 (isUnit_toOU01_10 R)).mul
    (isUnit_gl2LeftBCoact_row1 R (toOU01 R) 1 (isUnit_toOU01_11 R))

/-- Left `O(B)`-coaction on `O(U₀)`. -/
noncomputable def ou0LeftBCoact : OU0 R →ₐ[R] OB R ⊗[R] OU0 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 1))
    (f := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU0 R)).comp (gl2LeftBCoact R))
    (fun ⟨_, n, rfl⟩ ↦ by change IsUnit (((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU0 R)).comp
      (gl2LeftBCoact R)) (matEntry R 1 1 ^ n)); rw [map_pow]; exact (isUnit_gl2LeftBCoact_11_OU0 R).pow n)

/-- Left `O(B)`-coaction on `O(U₁)`. -/
noncomputable def ou1LeftBCoact : OU1 R →ₐ[R] OB R ⊗[R] OU1 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 0))
    (f := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU1 R)).comp (gl2LeftBCoact R))
    (fun ⟨_, n, rfl⟩ ↦ by change IsUnit (((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU1 R)).comp
      (gl2LeftBCoact R)) (matEntry R 1 0 ^ n)); rw [map_pow]; exact (isUnit_gl2LeftBCoact_10_OU1 R).pow n)

/-- Left `O(B)`-coaction on `O(U₀ ∩ U₁)`. -/
noncomputable def ou01LeftBCoact : OU01 R →ₐ[R] OB R ⊗[R] OU01 R :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (matEntry R 1 0 * matEntry R 1 1))
    (f := (Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU01 R)).comp (gl2LeftBCoact R))
    (fun ⟨_, n, rfl⟩ ↦ by change IsUnit (((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (toOU01 R)).comp
      (gl2LeftBCoact R)) ((matEntry R 1 0 * matEntry R 1 1) ^ n)); rw [map_pow]; exact (isUnit_gl2LeftBCoact_1011_OU01 R).pow n)

private lemma ou0ToOU01_toOU0 (f : OGL2 R) : ou0ToOU01 R (toOU0 R f) = toOU01 R f := IsLocalization.lift_eq (M := Submonoid.powers (matEntry R 1 1)) _ f
private lemma ou1ToOU01_toOU1 (f : OGL2 R) : ou1ToOU01 R (toOU1 R f) = toOU01 R f := IsLocalization.lift_eq (M := Submonoid.powers (matEntry R 1 0)) _ f
private lemma isUnit_detGroupLike : IsUnit (detGroupLike R : OGL2 R) := isUnit_iff_exists_inv.mpr ⟨((detGroupLike R)⁻¹ : GroupLike R (OGL2 R)), by
  change (((detGroupLike R) * (detGroupLike R)⁻¹ : GroupLike R (OGL2 R)) : OGL2 R) = 1; simp⟩
private lemma detGroupLike_eq : (detGroupLike R : OGL2 R) = matEntry R 0 0 * matEntry R 1 1 - matEntry R 0 1 * matEntry R 1 0 := by
  rw [detGroupLike, ← TauCeti.GeneralLinear.det_genericMatrix, Matrix.det_fin_two]; rfl

/-- Mayer–Vietoris exactness for the two-open cover `GL₂ = D(x₁₁) ∪ D(x₁₀)`:
`0 → O(GL₂) → O(U₀) × O(U₁) → O(U₀ ∩ U₁) → 0`. -/
theorem ou_mayerVietoris_exact :
    Function.Injective (fun f : OGL2 R ↦ (toOU0 R f, toOU1 R f)) ∧
    (∀ p : OU0 R × OU1 R, ou0ToOU01 R p.1 = ou1ToOU01 R p.2 ↔
      ∃ f : OGL2 R, toOU0 R f = p.1 ∧ toOU1 R f = p.2) ∧
    Function.Surjective (fun p : OU0 R × OU1 R ↦ ou0ToOU01 R p.1 - ou1ToOU01 R p.2) := by
  have hcop : IsCoprime (matEntry R 1 0) (matEntry R 1 1) := by
    let dinv : OGL2 R := ((detGroupLike R)⁻¹ : GroupLike R (OGL2 R))
    have hd : dinv * (detGroupLike R : OGL2 R) = 1 := by
      change (((detGroupLike R)⁻¹ * detGroupLike R : GroupLike R (OGL2 R)) : OGL2 R) = 1; simp
    refine ⟨-(dinv * matEntry R 0 1), dinv * matEntry R 0 0, ?_⟩; rw [← hd, detGroupLike_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (matEntry R 1 1)) (Prod.mk.inj hfg).1
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (matEntry R 1 0)) (Prod.mk.inj hfg).2
    dsimp only at hm hn; obtain ⟨r, s, hrs⟩ := hcop.pow (m := n) (n := m); linear_combination -(f - g) * hrs + r * hn + s * hm
  · rintro ⟨p₁, p₂⟩
    refine ⟨fun hp ↦ ?_, fun ⟨f, hf1, hf2⟩ ↦ by rw [← hf1, ← hf2, ou0ToOU01_toOU0, ou1ToOU01_toOU1]⟩
    obtain ⟨m, x, hx⟩ := IsLocalization.Away.surj (matEntry R 1 1) p₁; change p₁ * toOU0 R (matEntry R 1 1) ^ m = toOU0 R x at hx
    obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (matEntry R 1 0) p₂; change p₂ * toOU1 R (matEntry R 1 0) ^ n = toOU1 R y at hy
    have heq : toOU01 R (x * matEntry R 1 0 ^ n) = toOU01 R (y * matEntry R 1 1 ^ m) := by
      rw [map_mul, map_mul, ← ou0ToOU01_toOU0 R x, ← ou1ToOU01_toOU1 R y, ← hx, ← hy]
      simp only [map_mul, map_pow, ou0ToOU01_toOU0, ou1ToOU01_toOU1, hp]; ring
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (matEntry R 1 0 * matEntry R 1 1)) heq
    have hxy : (x * matEntry R 1 1 ^ k) * matEntry R 1 0 ^ (n + k) = (y * matEntry R 1 0 ^ k) * matEntry R 1 1 ^ (m + k) := by
      dsimp only at hk; linear_combination hk
    obtain ⟨r, s, hrs⟩ := hcop.pow (m := n + k) (n := m + k)
    refine ⟨r * (y * matEntry R 1 0 ^ k) + s * (x * matEntry R 1 1 ^ k), ?_, ?_⟩
    · apply ((IsLocalization.Away.algebraMap_isUnit (S := OU0 R) (matEntry R 1 1)).pow (m + k)).mul_left_inj.mp
      change toOU0 R _ * toOU0 R (matEntry R 1 1) ^ (m + k) = p₁ * toOU0 R (matEntry R 1 1) ^ (m + k)
      rw [← map_pow, ← map_mul, show (r * (y * matEntry R 1 0 ^ k) + s * (x * matEntry R 1 1 ^ k)) * matEntry R 1 1 ^ (m + k) =
        x * matEntry R 1 1 ^ k by linear_combination (x * matEntry R 1 1 ^ k) * hrs - r * hxy, map_mul, ← hx, pow_add, map_mul, map_pow, map_pow]; ring
    · apply ((IsLocalization.Away.algebraMap_isUnit (S := OU1 R) (matEntry R 1 0)).pow (n + k)).mul_left_inj.mp
      change toOU1 R _ * toOU1 R (matEntry R 1 0) ^ (n + k) = p₂ * toOU1 R (matEntry R 1 0) ^ (n + k)
      rw [← map_pow, ← map_mul, show (r * (y * matEntry R 1 0 ^ k) + s * (x * matEntry R 1 1 ^ k)) * matEntry R 1 0 ^ (n + k) =
        y * matEntry R 1 0 ^ k by linear_combination (y * matEntry R 1 0 ^ k) * hrs + s * hxy, map_mul, ← hy, pow_add, map_mul, map_pow, map_pow]; ring
  · intro z; obtain ⟨n, w, hw⟩ := IsLocalization.Away.surj (matEntry R 1 0 * matEntry R 1 1) z
    obtain ⟨r, s, hrs⟩ := hcop.pow (m := n) (n := n)
    let d₁ : Submonoid.powers (matEntry R 1 1) := ⟨matEntry R 1 1 ^ n, n, rfl⟩
    let d₀ : Submonoid.powers (matEntry R 1 0) := ⟨matEntry R 1 0 ^ n, n, rfl⟩
    let p₁ := IsLocalization.mk' (OU0 R) (r * w) d₁; let p₂ := -IsLocalization.mk' (OU1 R) (s * w) d₀
    refine ⟨(p₁, p₂), ((IsLocalization.Away.algebraMap_isUnit (S := OU01 R) (matEntry R 1 0 * matEntry R 1 1)).pow n).mul_left_inj.mp ?_⟩
    have hp1 : ou0ToOU01 R p₁ * toOU01 R (matEntry R 1 1 ^ n) = toOU01 R (r * w) := by
      have h := IsLocalization.mk'_spec' (OU0 R) (r * w) d₁
      rw [mul_comm, ← ou0ToOU01_toOU0, ← map_mul]; change ou0ToOU01 R (algebraMap (OGL2 R) (OU0 R) ↑d₁ * p₁) = _
      rw [h]; exact ou0ToOU01_toOU0 R _
    have hp2 : ou1ToOU01 R (-p₂) * toOU01 R (matEntry R 1 0 ^ n) = toOU01 R (s * w) := by
      have h := IsLocalization.mk'_spec' (OU1 R) (s * w) d₀
      rw [show -p₂ = IsLocalization.mk' (OU1 R) (s * w) d₀ from neg_neg _, mul_comm, ← ou1ToOU01_toOU1, ← map_mul]
      change ou1ToOU01 R (algebraMap (OGL2 R) (OU1 R) ↑d₀ * _) = _; rw [h]; exact ou1ToOU01_toOU1 R _
    calc (ou0ToOU01 R p₁ - ou1ToOU01 R p₂) * algebraMap (OGL2 R) (OU01 R) (matEntry R 1 0 * matEntry R 1 1) ^ n
        = (ou0ToOU01 R p₁ * toOU01 R (matEntry R 1 1 ^ n)) * toOU01 R (matEntry R 1 0 ^ n) +
          (ou1ToOU01 R (-p₂) * toOU01 R (matEntry R 1 0 ^ n)) * toOU01 R (matEntry R 1 1 ^ n) := by
          simp only [IsScalarTower.toAlgHom_apply, ← map_pow, mul_pow, map_mul, map_neg]; ring
      _ = z * algebraMap (OGL2 R) (OU01 R) (matEntry R 1 0 * matEntry R 1 1) ^ n := by
          rw [hp1, hp2, ← map_mul, ← map_mul, ← map_add,
            show r * w * matEntry R 1 0 ^ n + s * w * matEntry R 1 1 ^ n = w by linear_combination w * hrs]; exact hw.symm

private noncomputable def gl2MkAlgHom {T : Type u} [CommRing T] [Algebra R T] (M : Matrix (Fin 2) (Fin 2) T) (hM : IsUnit M.det) : OGL2 R →ₐ[R] T :=
  (IsLocalization.Away.liftAlgHom (Matrix.det (Matrix.mvPolynomialX (Fin 2) (Fin 2) R)) (f := MvPolynomial.aeval (Function.uncurry M))
    (by rw [AlgHom.map_det, AlgHom.mapMatrix_apply]; convert hM using 2; ext i j; simp [Matrix.mvPolynomialX]; rfl)).comp
    (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2).symm.toAlgHom

private lemma gl2MkAlgHom_matEntry {T : Type u} [CommRing T] [Algebra R T] (M : Matrix (Fin 2) (Fin 2) T) (hM : IsUnit M.det) (i j : Fin 2) :
    gl2MkAlgHom R M hM (matEntry R i j) = M i j := by
  simp [gl2MkAlgHom, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.coordinateRingMap_apply]; rfl
private noncomputable def borelMkAlgHom {T : Type u} [CommRing T] [Algebra R T] (M : Matrix (Fin 2) (Fin 2) T) (hM : IsUnit M.det) (h10 : M 1 0 = 0) : OB R →ₐ[R] T :=
  Ideal.Quotient.liftₐ (TauCeti.GeneralLinear.Borel.definingHopfIdeal R).toIdeal (gl2MkAlgHom R M hM) (fun _ ha ↦ by
    rw [TauCeti.GeneralLinear.Borel.definingHopfIdeal_toIdeal, Ideal.mem_span_singleton] at ha; rcases ha with ⟨_, rfl⟩
    rw [TauCeti.GeneralLinear.Borel.lowerLeftCoordinate_def, ← TauCeti.GeneralLinear.genericMatrix_apply, ← matEntry, map_mul, gl2MkAlgHom_matEntry, h10, zero_mul])
private lemma borelMkAlgHom_borelEntry {T : Type u} [CommRing T] [Algebra R T] (M : Matrix (Fin 2) (Fin 2) T) (hM : IsUnit M.det) (h10 : M 1 0 = 0) (i j : Fin 2) :
    borelMkAlgHom R M hM h10 (borelEntry R i j) = M i j := by
  have hmk : borelEntry R i j = Ideal.Quotient.mkₐ R (TauCeti.GeneralLinear.Borel.definingHopfIdeal R).toIdeal (matEntry R i j) := by
    rw [borelEntry, gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def, _root_.CommHopfAlgCat.mkQuotient_apply]
  rw [hmk]; exact gl2MkAlgHom_matEntry R M hM i j
private lemma ob_algHom_ext {T : Type u} [CommRing T] [Algebra R T] {f g : OB R →ₐ[R] T} (h : ∀ i j, f (borelEntry R i j) = g (borelEntry R i j)) : f = g := by
  apply (AlgHom.cancel_right (Ideal.Quotient.mkₐ_surjective R (TauCeti.GeneralLinear.Borel.definingHopfIdeal R).toIdeal)).mp
  apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2; intro i j
  have hmk : Ideal.Quotient.mkₐ R (TauCeti.GeneralLinear.Borel.definingHopfIdeal R).toIdeal
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2 (TauCeti.GeneralLinear.coordinateRingMap R 2 (MvPolynomial.X (i, j)))) = borelEntry R i j := by
    rw [borelEntry, matEntry, TauCeti.GeneralLinear.genericMatrix_apply, gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def, _root_.CommHopfAlgCat.mkQuotient_apply]
  simpa only [AlgHom.comp_apply, hmk] using h i j
private lemma comul_borelEntry (i j : Fin 2) : Bialgebra.comulAlgHom R (OB R) (borelEntry R i j) = ∑ k : Fin 2, borelEntry R i k ⊗ₜ[R] borelEntry R k j := by
  have hcomul := congrFun (congrFun (TauCeti.GeneralLinear.map_comul_genericMatrix R 2) i) j
  simp only [Matrix.map_apply, Bialgebra.comulAlgHom_apply, Matrix.mul_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at hcomul
  have hmap : Coalgebra.comul (R := R) (borelEntry R i j) = TensorProduct.map (gl2ToB R).hom.toLinearMap
      (gl2ToB R).hom.toLinearMap (Coalgebra.comul (R := R) (matEntry R i j)) := (LinearMap.congr_fun (gl2ToB R).hom.toCoalgHom.map_comp_comul (matEntry R i j)).symm
  change Coalgebra.comul (R := R) (borelEntry R i j) = _; rw [hmap, matEntry, hcomul, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [TensorProduct.map_tmul]; rfl
private noncomputable def laurentMkAlgHom {T : Type u} [CommRing T] [Algebra R T] (x : Tˣ) : LaurentPolynomial R →ₐ[R] T :=
  { LaurentPolynomial.eval₂ (algebraMap R T) x with commutes' := LaurentPolynomial.eval₂_C _ x }
private lemma laurent_algHom_ext {T : Type u} [CommRing T] [Algebra R T] {f g : LaurentPolynomial R →ₐ[R] T} (h : f (LaurentPolynomial.T 1) = g (LaurentPolynomial.T 1)) : f = g := by
  have hm1 : f (LaurentPolynomial.T (-1)) = g (LaurentPolynomial.T (-1)) := by
    apply ((LaurentPolynomial.isUnit_T (R := R) 1).map f).mul_left_cancel
    rw [← map_mul, h, ← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one, map_one]
  refine AlgHom.ext fun p ↦ ?_; induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => rw [LaurentPolynomial.C_eq_algebraMap, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]; congr 1
                   rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩ <;> [rw [← mul_one (k : ℤ), ← LaurentPolynomial.T_pow, map_pow, map_pow, h];
                     rw [show -(k : ℤ) = (k : ℤ) * (-1) by ring, ← LaurentPolynomial.T_pow, map_pow, map_pow, hm1]]
private noncomputable def trivMat {P : Type u} [CommRing P] [Algebra R P] (swap : Bool) (t : P) : Matrix (Fin 2) (Fin 2) (OB R ⊗[R] P) :=
  cond swap !![borelEntry R 0 1 ⊗ₜ[R] 1, borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] t; borelEntry R 1 1 ⊗ₜ[R] 1, borelEntry R 1 1 ⊗ₜ[R] t]
    !![borelEntry R 0 0 ⊗ₜ[R] 1 + borelEntry R 0 1 ⊗ₜ[R] t, borelEntry R 0 1 ⊗ₜ[R] 1; borelEntry R 1 1 ⊗ₜ[R] t, borelEntry R 1 1 ⊗ₜ[R] 1]
private lemma isUnit_det_trivMat {P : Type u} [CommRing P] [Algebra R P] (swap : Bool) (t : P) : IsUnit (trivMat R swap t).det := by
  have hu := isUnit_tmul R ((isUnit_borelEntry_diag R 0).mul (isUnit_borelEntry_diag R 1)) (isUnit_one (M := P))
  cases swap <;> rw [Matrix.det_fin_two]
  · rw [show trivMat R false t 0 0 * trivMat R false t 1 1 - trivMat R false t 0 1 * trivMat R false t 1 0 = (borelEntry R 0 0 * borelEntry R 1 1) ⊗ₜ[R] (1 : P) by
      simp [trivMat, add_mul, Algebra.TensorProduct.tmul_mul_tmul]]; exact hu
  · rw [show trivMat R true t 0 0 * trivMat R true t 1 1 - trivMat R true t 0 1 * trivMat R true t 1 0 = -(borelEntry R 0 0 * borelEntry R 1 1) ⊗ₜ[R] (1 : P) by
      simp [trivMat, add_mul, Algebra.TensorProduct.tmul_mul_tmul]]; exact hu.neg

private noncomputable def borelTriv {P : Type u} [CommRing P] [Algebra R P] (d : OGL2 R) {A : Type u} [CommRing A] [Algebra R A] [Algebra (OGL2 R) A]
    [IsScalarTower R (OGL2 R) A] [IsLocalization.Away d A] (ρA : A →ₐ[R] OB R ⊗[R] A) (swap : Bool) (t : P)
    (hρA : ∀ a b, ρA (algebraMap (OGL2 R) A (matEntry R a b)) = ∑ k : Fin 2, borelEntry R a k ⊗ₜ[R] algebraMap (OGL2 R) A (matEntry R k b))
    (h1c : IsUnit (algebraMap (OGL2 R) A (matEntry R 1 (cond swap 0 1))))
    (ht_d : IsUnit (gl2MkAlgHom R (trivMat R swap t) (isUnit_det_trivMat R swap t) d))
    (bwdP : P →ₐ[R] A) (hbwdPt : bwdP t = algebraMap (OGL2 R) A (matEntry R 1 (cond swap 1 0)) * ↑h1c.unit⁻¹)
    (hP_ext : ∀ {f g : P →ₐ[R] OB R ⊗[R] P}, f t = g t → f = g) :
    { e : A ≃ₐ[R] OB R ⊗[R] P // ∀ f, TensorProduct.map LinearMap.id e.toLinearMap (ρA f) =
      TensorProduct.assoc R (OB R) (OB R) P (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e f)) } := by
  let M := trivMat R swap t
  let fwd : A →ₐ[R] OB R ⊗[R] P := IsLocalization.Away.liftAlgHom d (f := gl2MkAlgHom R M (isUnit_det_trivMat R swap t)) ht_d
  have hfwd (a b : Fin 2) : fwd (algebraMap (OGL2 R) A (matEntry R a b)) = M a b := by
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; exact gl2MkAlgHom_matEntry R M _ a b
  let invc : A := ↑h1c.unit⁻¹; have hinvc : invc * algebraMap (OGL2 R) A (matEntry R 1 (cond swap 0 1)) = 1 := h1c.unit.inv_mul
  have hd_eq : algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) = algebraMap (OGL2 R) A (matEntry R 0 0) * algebraMap (OGL2 R) A (matEntry R 1 1) -
      algebraMap (OGL2 R) A (matEntry R 0 1) * algebraMap (OGL2 R) A (matEntry R 1 0) := by rw [detGroupLike_eq, map_sub, map_mul, map_mul]
  let B : Matrix (Fin 2) (Fin 2) A :=
    cond swap !![-(algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) * invc), algebraMap (OGL2 R) A (matEntry R 0 0); 0, algebraMap (OGL2 R) A (matEntry R 1 0)]
      !![algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) * invc, algebraMap (OGL2 R) A (matEntry R 0 1); 0, algebraMap (OGL2 R) A (matEntry R 1 1)]
  have hBdet : IsUnit B.det := by
    have hc : (algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) * invc) * algebraMap (OGL2 R) A (matEntry R 1 (cond swap 0 1)) =
        algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) := by linear_combination algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) * hinvc
    rw [Matrix.det_fin_two]; cases swap
    · rw [show B 0 0 * B 1 1 - B 0 1 * B 1 0 = algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) by dsimp [B, cond]; rw [mul_zero, sub_zero]; exact hc]
      exact (isUnit_detGroupLike R).map _
    · rw [show B 0 0 * B 1 1 - B 0 1 * B 1 0 = -algebraMap (OGL2 R) A (detGroupLike R : OGL2 R) by
        dsimp [B, cond]; rw [mul_zero, sub_zero, neg_mul]; exact congrArg Neg.neg hc]; exact ((isUnit_detGroupLike R).map _).neg
  let bwd : OB R ⊗[R] P →ₐ[R] A := Algebra.TensorProduct.lift (borelMkAlgHom R B hBdet (by cases swap <;> rfl)) bwdP (fun _ _ ↦ Commute.all _ _)
  have hbwd_b (a b : Fin 2) : bwd (borelEntry R a b ⊗ₜ[R] 1) = B a b := by dsimp [bwd]; rw [borelMkAlgHom_borelEntry, map_one, mul_one]
  have hbwd_t (a b : Fin 2) : bwd (borelEntry R a b ⊗ₜ[R] t) = B a b * bwdP t := by dsimp [bwd]; rw [borelMkAlgHom_borelEntry]
  have hinvL : bwd.comp fwd = AlgHom.id R A := by
    apply IsLocalization.algHom_ext (Submonoid.powers d); apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2; intro i j
    have hmat := (TauCeti.GeneralLinear.genericMatrix_apply R 2 i j).symm; simp only [AlgHom.comp_apply, AlgHom.id_apply, hmat]; clear hmat
    change bwd (fwd (algebraMap (OGL2 R) A (matEntry R i j))) = algebraMap (OGL2 R) A (matEntry R i j); rw [hfwd]
    revert i j; apply fin2 <;> apply fin2 <;> cases swap <;>
      simp only [M, trivMat, B, Bool.cond_true, Bool.cond_false, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_add, hbwd_b, hbwd_t, hbwdPt]
    all_goals (have h := hinvc; simp only [invc, Bool.cond_true, Bool.cond_false] at h
               first | (rw [hd_eq]; linear_combination algebraMap (OGL2 R) A (matEntry R 0 0) * h) |
                 linear_combination algebraMap (OGL2 R) A (matEntry R 1 0) * h |
                 (rw [hd_eq]; linear_combination algebraMap (OGL2 R) A (matEntry R 0 1) * h) |
                 linear_combination algebraMap (OGL2 R) A (matEntry R 1 1) * h)
  have hinvR : fwd.comp bwd = AlgHom.id R (OB R ⊗[R] P) := by
    have hinv_gl : (((borelDiagGroupLike R 1)⁻¹ : GroupLike R (OB R)) : OB R) * borelEntry R 1 1 = 1 := by
      change (((borelDiagGroupLike R 1)⁻¹ * borelDiagGroupLike R 1 : GroupLike R (OB R)) : OB R) = 1; simp
    have hcinv : fwd invc = (((borelDiagGroupLike R 1)⁻¹ : GroupLike R (OB R)) : OB R) ⊗ₜ[R] (1 : P) := by
      apply (isUnit_tmul R (isUnit_borelEntry_diag R 1) isUnit_one).mul_right_cancel
      have hmul : fwd invc * (borelEntry R 1 1 ⊗ₜ[R] (1 : P)) = 1 := by
        have := congrArg fwd hinvc; cases swap <;> simpa [map_mul, map_one, hfwd, M, trivMat, Bool.cond_true, Bool.cond_false] using this
      rw [hmul, Algebra.TensorProduct.tmul_mul_tmul, hinv_gl, mul_one]; rfl
    have hd_img : fwd (algebraMap (OGL2 R) A (detGroupLike R : OGL2 R)) = cond swap (-1) 1 * ((borelEntry R 0 0 * borelEntry R 1 1) ⊗ₜ[R] (1 : P)) := by
      rw [hd_eq, map_sub, map_mul, map_mul, hfwd, hfwd, hfwd, hfwd]; cases swap <;> simp [M, trivMat, add_mul, Algebra.TensorProduct.tmul_mul_tmul]
    apply Algebra.TensorProduct.ext
    · apply ob_algHom_ext R; apply fin2 <;> apply fin2 <;> (
        simp only [AlgHom.comp_apply, AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply]
        change fwd (bwd (borelEntry R _ _ ⊗ₜ[R] 1)) = borelEntry R _ _ ⊗ₜ[R] 1; rw [hbwd_b]
        have hc : borelEntry R 1 1 * (((borelDiagGroupLike R 1)⁻¹ : GroupLike R (OB R)) : OB R) = 1 := by
          change ((borelDiagGroupLike R 1 * (borelDiagGroupLike R 1)⁻¹ : GroupLike R (OB R)) : OB R) = 1; simp
        cases swap <;> simp only [B, M, trivMat, Bool.cond_true, Bool.cond_false, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_neg, map_mul, map_zero, hfwd, hcinv, hd_img,
          borelEntry_one_zero, TensorProduct.zero_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, neg_mul, neg_neg, mul_assoc, hc])
    · apply hP_ext; simp only [AlgHom.comp_apply, AlgHom.id_apply, AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply]
      change fwd (bwd (1 ⊗ₜ[R] t)) = 1 ⊗ₜ[R] t; rw [show bwd (1 ⊗ₜ[R] t) = bwdP t by dsimp [bwd]; rw [map_one, one_mul]]
      apply (isUnit_tmul R (isUnit_borelEntry_diag R 1) isUnit_one).mul_right_cancel
      have hf1c : borelEntry R 1 1 ⊗ₜ[R] (1 : P) = fwd (algebraMap (OGL2 R) A (matEntry R 1 (cond swap 0 1))) := by
        cases swap <;> [exact (hfwd 1 1).symm; exact (hfwd 1 0).symm]
      rw [hbwdPt, map_mul, mul_assoc, hf1c, ← map_mul, hinvc, map_one, mul_one]; cases swap <;> simp [hfwd, M, trivMat]
  let e : A ≃ₐ[R] OB R ⊗[R] P := AlgEquiv.ofAlgHom fwd bwd hinvR hinvL; refine ⟨e, fun f ↦ ?_⟩
  have he (a b : Fin 2) : e (algebraMap (OGL2 R) A (matEntry R a b)) = M a b := hfwd a b
  have he' (a b : Fin 2) : e.toAlgHom (algebraMap (OGL2 R) A (matEntry R a b)) = M a b := hfwd a b
  have hcb (a b : Fin 2) := comul_borelEntry R a b
  have hassoc (a b : OB R) (c : P) : Algebra.TensorProduct.assoc R R R (OB R) (OB R) P ((a ⊗ₜ[R] b) ⊗ₜ[R] c) = a ⊗ₜ[R] (b ⊗ₜ[R] c) := rfl
  have heq : (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e.toAlgHom).comp ρA = (Algebra.TensorProduct.assoc R R R (OB R) (OB R) P).toAlgHom.comp
      ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (OB R)) (AlgHom.id R P)).comp e.toAlgHom) := by
    apply IsLocalization.algHom_ext (Submonoid.powers d); apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2; intro i j
    have hmat := (TauCeti.GeneralLinear.genericMatrix_apply R 2 i j).symm; simp only [AlgHom.comp_apply, hmat]; clear hmat
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e.toAlgHom) (ρA (algebraMap (OGL2 R) A (matEntry R i j))) =
      (Algebra.TensorProduct.assoc R R R (OB R) (OB R) P) ((Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (OB R)) (AlgHom.id R P))
        (e (algebraMap (OGL2 R) A (matEntry R i j))))
    rw [hρA, map_sum, he]; revert i j; apply fin2 <;> apply fin2 <;> cases swap <;> simp only [Fin.sum_univ_two,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, he', M, trivMat, Bool.cond_true, Bool.cond_false, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, hcb,
      borelEntry_one_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, TensorProduct.tmul_add, TensorProduct.add_tmul, zero_add, add_zero, hassoc, add_assoc]
  have hlhs : TensorProduct.map LinearMap.id e.toLinearMap = (Algebra.TensorProduct.map (AlgHom.id R (OB R)) e.toAlgHom).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  have hrhs1 : TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id =
      (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (OB R)) (AlgHom.id R P)).toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
  have hrhs2 (x : (OB R ⊗[R] OB R) ⊗[R] P) : TensorProduct.assoc R (OB R) (OB R) P x = Algebra.TensorProduct.assoc R R R (OB R) (OB R) P x := by
    induction x using TensorProduct.inductionOn with
    | tmul a _ => induction a using TensorProduct.inductionOn with | tmul => rfl | add _ _ hx hy => simp [TensorProduct.add_tmul, hx, hy]
    | add _ _ hx hy => simp [hx, hy]
  change (TensorProduct.map LinearMap.id e.toLinearMap) (ρA f) =
    (TensorProduct.assoc R (OB R) (OB R) P) ((TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id) (e f))
  rw [hlhs, hrhs1, hrhs2]; exact AlgHom.congr_fun heq f

/-- Left `O(B)`-comodule trivializations `O(U₀) ≃ O(B) ⊗ R[X]`, `O(U₁) ≃ O(B) ⊗ R[X]`,
`O(U₀ ∩ U₁) ≃ O(B) ⊗ R[X, X⁻¹]` (making `cech0`, `cech1`, `cech01` exact functors of `M`). -/
theorem ou_leftB_trivializations :
    (∃ e₀ : OU0 R ≃ₐ[R] OB R ⊗[R] Polynomial R,
      ∀ f, TensorProduct.map LinearMap.id e₀.toLinearMap (ou0LeftBCoact R f) =
        TensorProduct.assoc R (OB R) (OB R) (Polynomial R)
          (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e₀ f))) ∧
    (∃ e₁ : OU1 R ≃ₐ[R] OB R ⊗[R] Polynomial R,
      ∀ f, TensorProduct.map LinearMap.id e₁.toLinearMap (ou1LeftBCoact R f) =
        TensorProduct.assoc R (OB R) (OB R) (Polynomial R)
          (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e₁ f))) ∧
    (∃ e₀₁ : OU01 R ≃ₐ[R] OB R ⊗[R] LaurentPolynomial R,
      ∀ f, TensorProduct.map LinearMap.id e₀₁.toLinearMap (ou01LeftBCoact R f) =
        TensorProduct.assoc R (OB R) (OB R) (LaurentPolynomial R)
          (TensorProduct.map (Coalgebra.comul (R := R) (A := OB R)) LinearMap.id (e₀₁ f))) := by
  have h11_0 : IsUnit (toOU0 R (matEntry R 1 1)) := IsLocalization.Away.algebraMap_isUnit _
  have h10_1 : IsUnit (toOU1 R (matEntry R 1 0)) := IsLocalization.Away.algebraMap_isUnit _
  have hcoact {d : OGL2 R} {A : Type u} [CommRing A] [Algebra R A] [Algebra (OGL2 R) A] [IsScalarTower R (OGL2 R) A] [IsLocalization.Away d A]
      (hd : IsUnit ((Algebra.TensorProduct.map (AlgHom.id R (OB R)) (IsScalarTower.toAlgHom R (OGL2 R) A)) (gl2LeftBCoact R d))) (a b : Fin 2) :
      IsLocalization.liftAlgHom (M := Submonoid.powers d) (f := (Algebra.TensorProduct.map (AlgHom.id R (OB R))
        (IsScalarTower.toAlgHom R (OGL2 R) A)).comp (gl2LeftBCoact R)) (fun ⟨_, n, rfl⟩ ↦ by
        change IsUnit (((Algebra.TensorProduct.map (AlgHom.id R (OB R)) _).comp (gl2LeftBCoact R)) (d ^ n)); rw [map_pow]; exact hd.pow n)
        (algebraMap (OGL2 R) A (matEntry R a b)) = ∑ k : Fin 2, borelEntry R a k ⊗ₜ[R] algebraMap (OGL2 R) A (matEntry R k b) := by
    change IsLocalization.lift _ (algebraMap (OGL2 R) A (matEntry R a b)) = _; rw [IsLocalization.lift_eq]
    change (Algebra.TensorProduct.map (AlgHom.id R (OB R)) _) (gl2LeftBCoact R (matEntry R a b)) = _
    rw [gl2LeftBCoact_matEntry, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]; rfl
  have ht0 := borelTriv R (matEntry R 1 1) (ou0LeftBCoact R) false Polynomial.X (hcoact (isUnit_gl2LeftBCoact_11_OU0 R)) h11_0
    (by rw [gl2MkAlgHom_matEntry]; exact isUnit_tmul R (isUnit_borelEntry_diag R 1) isUnit_one)
    (Polynomial.aeval (toOU0 R (matEntry R 1 0) * ↑h11_0.unit⁻¹)) (Polynomial.aeval_X _) (fun h ↦ Polynomial.algHom_ext h)
  have ht1 := borelTriv R (matEntry R 1 0) (ou1LeftBCoact R) true Polynomial.X (hcoact (isUnit_gl2LeftBCoact_10_OU1 R)) h10_1
    (by rw [gl2MkAlgHom_matEntry]; exact isUnit_tmul R (isUnit_borelEntry_diag R 1) isUnit_one)
    (Polynomial.aeval (toOU1 R (matEntry R 1 1) * ↑h10_1.unit⁻¹)) (Polynomial.aeval_X _) (fun h ↦ Polynomial.algHom_ext h)
  have ht01 := borelTriv R (matEntry R 1 0 * matEntry R 1 1) (ou01LeftBCoact R) false (LaurentPolynomial.T 1)
    (hcoact (isUnit_gl2LeftBCoact_1011_OU01 R)) (isUnit_toOU01_11 R)
    (by rw [map_mul, gl2MkAlgHom_matEntry, gl2MkAlgHom_matEntry]
        exact (isUnit_tmul R (isUnit_borelEntry_diag R 1) (LaurentPolynomial.isUnit_T (R := R) 1)).mul (isUnit_tmul R (isUnit_borelEntry_diag R 1) isUnit_one))
    (laurentMkAlgHom R ((isUnit_toOU01_10 R).unit * (isUnit_toOU01_11 R).unit⁻¹)) (by simp [laurentMkAlgHom]) (fun h ↦ laurent_algHom_ext R h)
  exact ⟨⟨ht0.1, ht0.2⟩, ⟨ht1.1, ht1.2⟩, ⟨ht01.1, ht01.2⟩⟩

end RationalGL2
