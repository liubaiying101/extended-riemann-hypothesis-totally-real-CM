module

public import Lib.Cohomology.Etale.EllAdicCohomology
public import Lib.GaloisRep.Main.Defs
public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.Tactic.TypeStar

/-!
# Hecke correspondences `T_v`, spherical central operators `S_v`, and quadratic Hecke polynomials

Defines the quadratic Hecke polynomial `carayolHeckePoly q aT aS = X² - C aT * X + C (q * aS)`
(and identifies it with `New.heckePoly q 2`), the spherical central operator `quatSphericalS`
(`diag(ϖ_v, ϖ_v)`), its centrality in `D.QuatAdelic` (hence invariance on `IndefQuatForms` and
commutation with all `indefQuatHeckeT`), and Galois-equivariance of correspondence operators on
`New.Variety.ellAdicCohom`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Polynomial
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

/-- The quadratic Hecke polynomial `X² - a_T X + q · a_S` attached to a split place of residue
cardinality `q` with `T_v`-eigenvalue `a_T` and spherical central `S_v`-eigenvalue `a_S`. -/
def carayolHeckePoly {R : Type*} [CommRing R] (q : ℕ) (aT aS : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C aT * Polynomial.X + Polynomial.C ((q : R) * aS)

/-- The spherical central operator `S_v` acting on indefinite quaternionic functions by right
translation by `diag(ϖ_v, ϖ_v)` at a split place `v`. -/
def quatSphericalS {F : Type*} [Field F] [NumberField F] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) where
  toFun f z :=
    quatRightTranslate (D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)) (f z)
  map_add' _ _ := funext fun _ ↦ map_add (quatRightTranslate _) _ _
  map_smul' c f := funext fun z ↦ map_smul (quatRightTranslate _) c (f z)

/-- A Hecke eigensystem `(a_T, a_S)` outside `S` for a nonzero indefinite quaternionic form `f_D`,
matching the exact input contract of `CarayolShimuraProp`. -/
def IsCarayolHeckeSystem {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (φ : ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) (S : Finset (New.FinPlace F))
    (f_D : IndefQuatFn D τ₀ w) (a_T a_S : New.FinPlace F → ℂ) : Prop :=
  f_D ∈ IndefQuatForms D τ₀ hsplit w K ∧
  f_D ≠ 0 ∧
  (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
    indefQuatHeckeT D v (φ v hv) K f_D = a_T v • f_D) ∧
  (∀ v : New.FinPlace F, (hv : D.IsSplitAtFinPlace v) → v ∉ S →
    quatSphericalS D v (φ v hv) f_D = a_S v • f_D)

/-- An operator `T` on `ℓ`-adic cohomology `H^n(X_Ω, ℚ_ℓ)` satisfies the correspondence pull-back
relation for `(π₁ : W ⟶ X, u : ι → (W ⟶ X))` if `π₁^* ∘ T = ∑_i u_i^*`. -/
def IsCorrespondenceOperator {ℓ : ℕ} [New.ThePrime ℓ] (R : CommRingCat)
    (Ω : Type) [CommRing Ω] [Algebra R Ω] (n : ℕ)
    {W X : Over (Spec R)} {ι : Type*} [Fintype ι]
    (π₁ : W ⟶ X) (u : ι → (W ⟶ X))
    (T : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R Ω n).obj (.op X))) : Prop :=
  ((New.Variety.ellAdicCohom (ℓ := ℓ) R Ω n).map π₁.op).hom ∘ₗ T =
    ∑ i : ι, ((New.Variety.ellAdicCohom (ℓ := ℓ) R Ω n).map (u i).op).hom

section PolyProperties

variable {R S : Type*} [CommRing R] [CommRing S]

theorem carayolHeckePoly_monic (q : ℕ) (aT aS : R) :
    (carayolHeckePoly q aT aS).Monic := by
  nontriviality R
  rw [carayolHeckePoly, sub_eq_add_neg, add_assoc]
  exact (monic_X_pow 2).add_of_left (by compute_degree!)

theorem carayolHeckePoly_natDegree [Nontrivial R] (q : ℕ) (aT aS : R) :
    (carayolHeckePoly q aT aS).natDegree = 2 := by
  unfold carayolHeckePoly
  compute_degree!

/-- `carayolHeckePoly q aT aS` coincides with `New.heckePoly q 2` for coefficients `(1, aT, aS)`. -/
theorem carayolHeckePoly_eq_heckePoly {R₀ : Type} [CommRing R₀] (q : ℕ) (aT aS : R₀) :
    carayolHeckePoly q aT aS =
      New.heckePoly (R := R₀) q 2 (fun j ↦ match j with | 0 => 1 | 1 => aT | _ => aS) := by
  rw [New.heckePoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  simp [carayolHeckePoly, Nat.choose]
  ring

theorem carayolHeckePoly_map (φ : R →+* S) (q : ℕ) (aT aS : R) :
    (carayolHeckePoly q aT aS).map φ = carayolHeckePoly q (φ aT) (φ aS) := by
  simp [carayolHeckePoly]

end PolyProperties

section QuatOperators

variable {F : Type*} [Field F] [NumberField F]

/-- The scalar diagonal idele `diag(a, a)` at a split place `v` is central in `D.QuatAdelic`. -/
theorem diagAtPlace_diag_comm (D : QuatAlg F) (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (a : (New.LocField v)ˣ) (g : D.QuatAdelic) :
    Commute (D.diagAtPlace v φ_v a a) g := by
  have hmat : (Matrix.diagonal fun i : Fin 2 ↦ ((![a, a] i : (New.LocField v)ˣ) : New.LocField v)) =
      algebraMap (New.LocField v) (Matrix (Fin 2) (Fin 2) (New.LocField v)) a := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]
  have hloc : φ_v.symm (Matrix.diagonal fun i : Fin 2 ↦
      ((![a, a] i : (New.LocField v)ˣ) : New.LocField v)) =
      algebraMap (New.LocField v) (D.atFinPlace v) a := by
    rw [hmat, φ_v.symm.commutes]
  have halg : ((D.diagAtPlace v φ_v a a : D.QuatAdelic) : D.AdelicRing) =
      algebraMap (New.𝔸f F) D.AdelicRing (1 + New.singleAdele v ((a : New.LocField v) - 1)) := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [QuatAlg.diagAtPlace, QuatAlg.singleQuatUnit, hloc]
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, halg]; exact Algebra.commutes _ _)

/-- The spherical central operator `S_v` preserves `IndefQuatForms D τ₀ hsplit w K`. -/
theorem quatSphericalS_mem_indefQuatForms [NumberField.IsTotallyReal F]
    (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic)
    {f : IndefQuatFn D τ₀ w} (hf : f ∈ IndefQuatForms D τ₀ hsplit w K) :
    quatSphericalS D v φ_v f ∈ IndefQuatForms D τ₀ hsplit w K := by
  set s := D.diagAtPlace v φ_v (New.uniformizer v) (New.uniformizer v)
  refine ⟨fun γ hγ g z ↦ ?_, fun u hu z g ↦ ?_, fun g i ↦ hf.2.2 (g * s) i⟩
  · simpa [s, quatSphericalS, quatRightTranslate, mul_assoc] using hf.1 γ hγ (g * s) z
  · have hcomm : u * s = s * u := (diagAtPlace_diag_comm D v φ_v (New.uniformizer v) u).symm.eq
    simpa [s, quatSphericalS, quatRightTranslate, mul_assoc, hcomm] using hf.2.1 u hu z (g * s)

/-- `quatSphericalS` at any split place `v₁` commutes with `indefQuatHeckeT` at any split place
`v₂`. -/
theorem quatSphericalS_comm_indefQuatHeckeT {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : QuatAlg F) (v₁ v₂ : New.FinPlace F)
    (φ₁ : D.atFinPlace v₁ ≃ₐ[New.LocField v₁] Matrix (Fin 2) (Fin 2) (New.LocField v₁))
    (φ₂ : D.atFinPlace v₂ ≃ₐ[New.LocField v₂] Matrix (Fin 2) (Fin 2) (New.LocField v₂))
    (K : Subgroup D.QuatAdelic) (f : UpperHalfPlane → D.QuatAdelic → V) :
    quatSphericalS D v₁ φ₁ (indefQuatHeckeT D v₂ φ₂ K f) =
      indefQuatHeckeT D v₂ φ₂ K (quatSphericalS D v₁ φ₁ f) := by
  let s := D.diagAtPlace v₁ φ₁ (New.uniformizer v₁) (New.uniformizer v₁)
  let g₂ := D.diagAtPlace v₂ φ₂ (New.uniformizer v₂) 1
  let F : DoubleCoset.DecompQuotient K K g₂ → (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) :=
    fun w ↦ quatRightTranslate ((w.out : D.QuatAdelic) * g₂)
  have hcomm_op : quatRightTranslate (V := V) s ∘ₗ ∑ᶠ w, F w =
      (∑ᶠ w, F w) ∘ₗ quatRightTranslate (V := V) s := by
    by_cases hfin : (Function.support F).Finite
    · change LinearMap.mulLeft ℂ (quatRightTranslate (V := V) s) (∑ᶠ w, F w) =
        LinearMap.mulRight ℂ (quatRightTranslate (V := V) s) (∑ᶠ w, F w)
      rw [map_finsum (LinearMap.mulLeft ℂ (quatRightTranslate (V := V) s)) hfin,
        map_finsum (LinearMap.mulRight ℂ (quatRightTranslate (V := V) s)) hfin]
      refine finsum_congr fun w ↦ LinearMap.ext fun φ ↦ funext fun x ↦ ?_
      have hcomm : s * ((w.out : D.QuatAdelic) * g₂) = ((w.out : D.QuatAdelic) * g₂) * s :=
        (diagAtPlace_diag_comm D v₁ φ₁ (New.uniformizer v₁) ((w.out : D.QuatAdelic) * g₂)).eq
      simp [F, quatRightTranslate, mul_assoc, hcomm]
    · rw [finsum_of_infinite_support hfin, LinearMap.comp_zero, LinearMap.zero_comp]
  ext z x
  exact congrFun (LinearMap.congr_fun hcomm_op (f z)) x

end QuatOperators

section CohomologyEquivariance

/-- Any correspondence operator `T` pulled back along an injective `π₁^*` commutes with the
Galois action on `New.Variety.ellAdicCohom`. -/
theorem isCorrespondenceOperator_comm_galois {ℓ : ℕ} [New.ThePrime ℓ] (R : CommRingCat)
    (Ω : Type) [CommRing Ω] [Algebra R Ω]
    (Γ : Type*) [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
    (n : ℕ) {W X : Over (Spec R)} {ι : Type*} [Fintype ι]
    (π₁ : W ⟶ X) (u : ι → (W ⟶ X))
    (h_inj : Function.Injective ((New.Variety.ellAdicCohom (ℓ := ℓ) R Ω n).map π₁.op).hom)
    {T : Module.End ℚ_[ℓ] ((New.Variety.ellAdicCohom (ℓ := ℓ) R Ω n).obj (.op X))}
    (hT : IsCorrespondenceOperator (ℓ := ℓ) R Ω n π₁ u T) (g : Γ) :
    Commute T (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R Ω Γ X n g) := by
  ext x
  apply h_inj
  have h1 := congrArg (fun L ↦ L (New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R Ω Γ X n g x)) hT
  have h2 := congrArg (fun L ↦ New.Variety.ellAdicCohom.galoisAction (ℓ := ℓ) R Ω Γ W n g (L x)) hT
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
    New.Variety.ellAdicCohom.map_galoisAction] at h1 h2 ⊢
  exact h1.trans (h2.symm.trans (New.Variety.ellAdicCohom.map_galoisAction (ℓ := ℓ) R Ω Γ π₁ g (T x)).symm)

end CohomologyEquivariance

end Lib.HilbertGalois.Carayol
