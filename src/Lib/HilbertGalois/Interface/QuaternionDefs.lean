module

public import Lib.Adelic.Adeles.Basic
public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Mathlib.Algebra.Quaternion
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.NumberTheory.HeckeRing.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Global quaternion algebras and quaternionic modular forms

Core definitions for global quaternion algebras `QuatAlg`, reduced norm and trace `nrd`/`trd`,
ramification places, `IsDefiniteQuat`/`IsIndefiniteCurveQuat`, orders, `QuatAdelic`, non-parallel
`QuatWeight`, `DefiniteQuatForms`, `IndefQuatForms`, and Hecke operators.
-/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section QuatBasic
variable {R S : Type*} [CommRing R] [CommRing S] {a b : R}

/-- Base-change ring homomorphism `ℍ[R, a, b] →+* ℍ[S, φ a, φ b]` induced by `φ : R →+* S`. -/
def quatMap (φ : R →+* S) : ℍ[R, a, b] →+* ℍ[S, φ a, φ b] :=
  { toFun x := ⟨φ x.re, φ x.imI, φ x.imJ, φ x.imK⟩, map_one' := by ext <;> simp
    map_mul' _ _ := by ext <;> simp, map_zero' := by ext <;> simp, map_add' _ _ := by ext <;> simp }
/-- Reduced trace `trd(x) = 2 x.re` and reduced norm `nrd(x) = (x * star x).re` on `ℍ[R, a, b]`. -/
def quatTrd : ℍ[R, a, b] →ₗ[R] R :=
  { toFun x := 2 * x.re, map_add' _ _ := by simp [mul_add], map_smul' _ _ := by simp; ring }
def quatNrd : ℍ[R, a, b] →*₀ R :=
  { toFun x := (x * star x).re, map_zero' := by simp, map_one' := by simp
    map_mul' x y := QuaternionAlgebra.coe_injective (c₁ := a) (c₂ := 0) (c₃ := b) <| by
      conv_lhs => rw [← QuaternionAlgebra.mul_star_eq_coe, star_mul, mul_assoc, ← mul_assoc y,
        y.mul_star_eq_coe, QuaternionAlgebra.coe_commutes, ← mul_assoc, x.mul_star_eq_coe,
        ← QuaternionAlgebra.coe_mul] }
/-- Product topology on `QuaternionAlgebra T c₁ c₂ c₃` induced from its 4 coordinates in `T`. -/
scoped instance instTopologicalSpaceQuat {T : Type*} [TopologicalSpace T] {c₁ c₂ c₃ : T} :
    TopologicalSpace (QuaternionAlgebra T c₁ c₂ c₃) :=
  TopologicalSpace.induced (QuaternionAlgebra.equivTuple c₁ c₂ c₃) inferInstance
/-- Explicit splitting `ℍ[ℂ, a, b] ≃ₐ[ℂ] M₂(ℂ)` for nonzero `a, b : ℂ`. -/
def quatComplexSplit (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ℍ[ℂ, a, b] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := (IsAlgClosed.exists_pow_nat_eq a two_pos).choose
  have hs2 : s ^ 2 = a := (IsAlgClosed.exists_pow_nat_eq a two_pos).choose_spec
  have hs : s ≠ 0 := fun h ↦ ha (by rw [← hs2, h, zero_pow two_ne_zero])
  { toFun x := !![x.re + s * x.imI, b * (x.imJ + s * x.imK); x.imJ - s * x.imK, x.re - s * x.imI]
    invFun M := ⟨(M 0 0 + M 1 1) / 2, (M 0 0 - M 1 1) / (2 * s),
                 (M 0 1 / b + M 1 0) / 2, (M 0 1 / b - M 1 0) / (2 * s)⟩
    left_inv x := by rcases x with ⟨_, _, _, _⟩; ext <;> dsimp <;> field_simp [hs, hb] <;> ring
    right_inv M := by ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs, hb] <;> ring
    map_mul' x y := by
      rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩
      ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply, Fin.sum_univ_two]; rw [← hs2]; ring)
    map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
    commutes' _ := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal] }
end QuatBasic

/-- A global quaternion algebra `(a, b)_F` over a field `F` (`a, b ∈ Fˣ`). -/
structure QuatAlg (F : Type*) [Field F] where
  a : F
  b : F
  ha : a ≠ 0
  hb : b ≠ 0
namespace QuatAlg
variable {F : Type*} [Field F] (D : QuatAlg F)
abbrev Carrier : Type _ := ℍ[F, D.a, D.b]
abbrev Over {R : Type*} [CommRing R] (φ : F →+* R) : Type _ := ℍ[R, φ D.a, φ D.b]
abbrev nrd : D.Carrier →*₀ F := quatNrd
abbrev trd : D.Carrier →ₗ[F] F := quatTrd
abbrev atComplex (τ : InfinitePlace F) : Type _ := D.Over τ.embedding

section Real
variable [NumberField F] [NumberField.IsTotallyReal F]
abbrev atInfPlace (τ : InfinitePlace F) : Type _ := D.Over (realEmb τ)
def IsSplitAtInfPlace (τ : InfinitePlace F) : Prop := Nonempty (D.atInfPlace τ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
def ramInfPlaces : Set (InfinitePlace F) := {τ | ¬ D.IsSplitAtInfPlace τ}
/-- `D` is totally definite: ramified at every real place of `F`. -/
def IsDefiniteQuat : Prop := ∀ τ : InfinitePlace F, ¬ D.IsSplitAtInfPlace τ
/-- `D` is an indefinite Shimura-curve quaternion algebra: split at `τ₀`, ramified elsewhere. -/
def IsIndefiniteCurveQuat (τ₀ : InfinitePlace F) : Prop :=
  D.IsSplitAtInfPlace τ₀ ∧ ∀ τ : InfinitePlace F, τ ≠ τ₀ → ¬ D.IsSplitAtInfPlace τ
end Real

variable [NumberField F]
abbrev atFinPlace (v : New.FinPlace F) : Type _ := D.Over (algebraMap F (New.LocField v))
def IsSplitAtFinPlace (v : New.FinPlace F) : Prop :=
  Nonempty (D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
def ramFinPlaces : Set (New.FinPlace F) := {v | ¬ D.IsSplitAtFinPlace v}
abbrev AdelicRing : Type _ := D.Over (algebraMap F (New.𝔸f F))
abbrev QuatAdelic : Type _ := D.AdelicRingˣ
def diagEmb : D.Carrierˣ →* D.QuatAdelic := Units.map (quatMap (algebraMap F (New.𝔸f F))).toMonoidHom
def evalAt (v : New.FinPlace F) : D.QuatAdelic →* (D.atFinPlace v)ˣ :=
  Units.map (quatMap (New.evalAt v)).toMonoidHom

/-- Local embedding `D_vˣ →* Dˣ(𝔸_F^f)` placing `x` at `v` and `1` at all `w ≠ v`. -/
def singleQuatUnit (v : New.FinPlace F) : (D.atFinPlace v)ˣ →* D.QuatAdelic :=
  let toAd (x : D.atFinPlace v) : D.AdelicRing :=
    ⟨1 + New.singleAdele v (x.re - 1), New.singleAdele v x.imI, New.singleAdele v x.imJ, New.singleAdele v x.imK⟩
  have hev_eq (x : D.atFinPlace v) : (quatMap (New.evalAt v) (toAd x) : D.atFinPlace v) = x :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.re - 1)) v = x.re; simp)
      (by change (New.singleAdele v x.imI) v = x.imI; simp)
      (by change (New.singleAdele v x.imJ) v = x.imJ; simp) (by change (New.singleAdele v x.imK) v = x.imK; simp)
  have hev_ne {w : New.FinPlace F} (h : w ≠ v) (x : D.atFinPlace v) :
      (quatMap (New.evalAt w) (toAd x) : D.atFinPlace w) = 1 :=
    QuaternionAlgebra.ext (by change (1 + New.singleAdele v (x.re - 1)) w = 1; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele v x.imI) w = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele v x.imJ) w = 0; simp [New.singleAdele_of_ne h])
      (by change (New.singleAdele v x.imK) w = 0; simp [New.singleAdele_of_ne h])
  have h_mul (x y : D.atFinPlace v) : toAd (x * y) = toAd x * toAd y := by
    have hw (w : New.FinPlace F) : (quatMap (New.evalAt w) (toAd (x * y)) : D.atFinPlace w) =
        quatMap (New.evalAt w) (toAd x * toAd y) := by
      by_cases h : w = v
      · subst h; rw [map_mul, hev_eq, hev_eq, hev_eq]; rfl
      · rw [map_mul, hev_ne h, hev_ne h, hev_ne h, mul_one]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> (ext1 w; first
      | exact congrArg QuaternionAlgebra.re (hw w) | exact congrArg QuaternionAlgebra.imI (hw w)
      | exact congrArg QuaternionAlgebra.imJ (hw w) | exact congrArg QuaternionAlgebra.imK (hw w))
  Units.map { toFun := toAd, map_one' := by ext <;> simp [toAd], map_mul' := h_mul }

def diagAtPlace (v : New.FinPlace F)
    (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (a b : (New.LocField v)ˣ) : D.QuatAdelic :=
  D.singleQuatUnit v (Units.map φ_v.symm.toMonoidHom (TauCeti.diagGL ![a, b]))

/-- An `𝓞_F`-order in `D`: a finitely generated `𝓞_F`-subring spanning `D` over `F`. -/
structure QuatOrder where
  carrier : Subring D.Carrier
  int_mem : ∀ r : 𝓞 F, algebraMap F D.Carrier (r : F) ∈ carrier
  exists_fg : ∃ s : Finset D.Carrier, (∀ x ∈ s, x ∈ carrier) ∧
    ∀ x ∈ carrier, ∃ c : s → 𝓞 F, x = ∑ y : s, (c y : F) • (y : D.Carrier)
  span_eq_top : Submodule.span F (carrier : Set D.Carrier) = ⊤

def localOrder (𝒪 : D.QuatOrder) (v : New.FinPlace F) : Subring (D.atFinPlace v) :=
  Subring.closure
    (Set.range (algebraMap (New.LocField v) (D.atFinPlace v) ∘ algebraMap (New.LocInt v) (New.LocField v)) ∪
      (quatMap (algebraMap F (New.LocField v)) '' (𝒪.carrier : Set D.Carrier)))
def IsMaximalOrder (𝒪 : D.QuatOrder) : Prop := ∀ 𝒪' : D.QuatOrder, 𝒪.carrier ≤ 𝒪'.carrier → 𝒪'.carrier ≤ 𝒪.carrier
def IsEichlerOrder (𝔫 : (Ideal (𝓞 F))⁰) (𝒪 : D.QuatOrder) : Prop :=
  ∃ 𝒪₁ 𝒪₂ : D.QuatOrder, D.IsMaximalOrder 𝒪₁ ∧ D.IsMaximalOrder 𝒪₂ ∧ 𝒪.carrier = 𝒪₁.carrier ⊓ 𝒪₂.carrier ∧
    ∀ v : New.FinPlace F, D.IsSplitAtFinPlace v →
      ∃ φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v),
        ∀ x : D.atFinPlace v, x ∈ D.localOrder 𝒪 v ↔
          ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
            M.map (algebraMap (New.LocInt v) (New.LocField v)) = φ x ∧
            M 1 0 ∈ Ideal.map (algebraMap (𝓞 F) (New.LocInt v)) 𝔫.1
def adelicOrderUnits (𝒪 : D.QuatOrder) : Subgroup D.QuatAdelic where
  carrier := {g | ∀ v : New.FinPlace F,
    ((D.evalAt v g : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v ∧
    ((D.evalAt v g⁻¹ : (D.atFinPlace v)ˣ) : D.atFinPlace v) ∈ D.localOrder 𝒪 v}
  mul_mem' {_ _} h₁ h₂ v := by
    simp only [map_mul, mul_inv_rev, Units.val_mul]
    exact ⟨Subring.mul_mem _ (h₁ v).1 (h₂ v).1, Subring.mul_mem _ (h₂ v).2 (h₁ v).2⟩
  one_mem' v := by simp
  inv_mem' {_} hg v := by simpa using ⟨(hg v).2, (hg v).1⟩
end QuatAlg

/-- Algebraic weight for quaternionic modular forms (`k : InfinitePlace F → ℕ`, `detPow : _ → ℤ`). -/
structure QuatWeight (F : Type*) [Field F] where
  k : InfinitePlace F → ℕ
  detPow : InfinitePlace F → ℤ
def QuatWeight.parallel {F : Type*} [Field F] (k : ℕ) : QuatWeight F := ⟨fun _ ↦ k, fun _ ↦ 0⟩
section SymRep
variable {R : Type*} [CommRing R]
def symExp (n : ℕ) (i : Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1
def symLinHom (g : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval fun j : Fin 2 ↦ MvPolynomial.C (g 0 j) * MvPolynomial.X 0 + MvPolynomial.C (g 1 j) * MvPolynomial.X 1
private lemma symExp_inj (n : ℕ) : Function.Injective (symExp n) := fun _ _ h ↦
  Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
/-- Matrix of `g ∈ M₂(R)` acting on `Symⁿ(R²)` in the monomial basis `X₀^{n-j} X₁^j`. -/
def symMatrix (n : ℕ) (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  fun i j ↦ (symLinHom g (MvPolynomial.monomial (symExp n j) (1 : R))).coeff (symExp n i)

theorem symMatrix_one (n : ℕ) : symMatrix n (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  have h1 : symLinHom (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ :=
    MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [symLinHom]
  ext i j; simp [symMatrix, h1, MvPolynomial.coeff_monomial, (symExp_inj n).eq_iff, Matrix.one_apply, eq_comm]

theorem symMatrix_mul (n : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) :
    symMatrix n (g₁ * g₂) = symMatrix n g₁ * symMatrix n g₂ := by
  have hlin_mul : symLinHom (g₁ * g₂) = (symLinHom g₁).comp (symLinHom g₂) :=
    MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp [symLinHom, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have hhom (k : Fin (n + 1)) : (symLinHom g₂ (MvPolynomial.monomial (symExp n k) (1 : R))).IsHomogeneous n := by
    have hlin (c : Fin 2) : (MvPolynomial.C (g₂ 0 c) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (g₂ 1 c) * MvPolynomial.X 1).IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g₂ 0 c)).mul (MvPolynomial.isHomogeneous_X R (0 : Fin 2))).add
      ((MvPolynomial.isHomogeneous_C (Fin 2) (g₂ 1 c)).mul (MvPolynomial.isHomogeneous_X R (1 : Fin 2)))
    have hmon : MvPolynomial.monomial (symExp n k) (1 : R) = MvPolynomial.X (0 : Fin 2) ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
      simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    rw [hmon, map_mul, map_pow, map_pow]; convert ((hlin 0).pow (n - k.1)).mul ((hlin 1).pow k.1) using 1
    simp [symLinHom]; omega
  ext i j
  have hexp : symLinHom g₂ (MvPolynomial.monomial (symExp n j) (1 : R)) =
      ∑ k : Fin (n + 1), symMatrix n g₂ k j • MvPolynomial.monomial (symExp n k) (1 : R) := by
    ext d; rw [MvPolynomial.coeff_sum]
    by_cases hd : d 0 + d 1 = n
    · let k₀ : Fin (n + 1) := ⟨d 1, by omega⟩
      have hd_eq : symExp n k₀ = d := by ext a; fin_cases a <;> simp [symExp, k₀]; omega
      rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by
          simp [AddMonoidAlgebra.coeff_smul, MvPolynomial.coeff_monomial, ← hd_eq, (symExp_inj n).eq_iff, hk])
        (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp [← hd_eq, AddMonoidAlgebra.coeff_smul, MvPolynomial.coeff_monomial, symMatrix]
    · have h0 : (symLinHom g₂ (MvPolynomial.monomial (symExp n j) (1 : R))).coeff d = 0 := by
        by_contra hne; have hdeg := hhom j hne
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at hdeg; exact hd hdeg
      rw [h0]; symm; exact Finset.sum_eq_zero fun k _ ↦ by
        have hne : symExp n k ≠ d := fun h ↦ hd (by
          have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [symExp] at h0' h1'; omega)
        simp [AddMonoidAlgebra.coeff_smul, MvPolynomial.coeff_monomial, hne]
  have hcomp : symLinHom (g₁ * g₂) (MvPolynomial.monomial (symExp n j) (1 : R)) =
      ∑ k : Fin (n + 1), symMatrix n g₂ k j • symLinHom g₁ (MvPolynomial.monomial (symExp n k) (1 : R)) := by
    rw [hlin_mul, AlgHom.comp_apply, hexp, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul]
  show (symLinHom (g₁ * g₂) (MvPolynomial.monomial (symExp n j) (1 : R))).coeff (symExp n i) = _
  rw [hcomp, MvPolynomial.coeff_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [AddMonoidAlgebra.coeff_smul, symMatrix, mul_comm]
end SymRep

section QuatForms
variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

abbrev QuatWeightSpace (F : Type*) [Field F] (w : QuatWeight F) : Type _ :=
  (∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) → ℂ
abbrev IndefWeightSpace (F : Type*) [Field F] (τ₀ : InfinitePlace F) (w : QuatWeight F) : Type _ :=
  (∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)) → ℂ
def QuatAlg.toGL2Complex (D : QuatAlg F) (τ : InfinitePlace F) : D.Carrierˣ →* GL (Fin 2) ℂ :=
  let φ := quatComplexSplit (τ.embedding D.a) (τ.embedding D.b)
    ((map_ne_zero_iff _ τ.embedding.injective).mpr D.ha) ((map_ne_zero_iff _ τ.embedding.injective).mpr D.hb)
  (Units.map φ.toMonoidHom).comp (Units.map (quatMap τ.embedding).toMonoidHom)

/-- Tensor-product algebraic weight representation `⨂_τ (Sym^{k(τ)-2}(ℂ²) ⊗ det^{detPow(τ)})`. -/
def QuatAlg.weightRepOn (D : QuatAlg F) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (place : ι → InfinitePlace F) (w : QuatWeight F) :
    Representation ℂ D.Carrierˣ ((∀ τ : ι, Fin (w.k (place τ) - 2 + 1)) → ℂ) :=
  let mat (γ : D.Carrierˣ) : Matrix (∀ τ : ι, Fin (w.k (place τ) - 2 + 1))
      (∀ τ : ι, Fin (w.k (place τ) - 2 + 1)) ℂ := fun idx idx' ↦
    (∏ τ : ι, ((D.toGL2Complex (place τ) γ).det.val) ^ w.detPow (place τ)) *
      ∏ τ : ι, symMatrix (w.k (place τ) - 2) (D.toGL2Complex (place τ) γ).val (idx τ) (idx' τ)
  have h1 : mat 1 = 1 := by
    ext idx idx'
    simp only [mat, map_one, Units.val_one, one_zpow, Finset.prod_const_one, one_mul, symMatrix_one, Matrix.one_apply]
    by_cases h : idx = idx'
    · subst h; simp
    · obtain ⟨τ, hτ⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]; exact Finset.prod_eq_zero (Finset.mem_univ τ) (ite_eq_right hτ)
  have hmul (γ₁ γ₂ : D.Carrierˣ) : mat (γ₁ * γ₂) = mat γ₁ * mat γ₂ := by
    ext idx idx'
    simp only [mat, Matrix.mul_apply, map_mul, Units.val_mul, mul_zpow, Finset.prod_mul_distrib, symMatrix_mul]
    rw [Fintype.prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.prod_mul_distrib]; ring
  { toFun γ := Matrix.mulVecLin (mat γ), map_one' := by simp [h1]; rfl
    map_mul' γ₁ γ₂ := by rw [hmul, Matrix.mulVecLin_mul]; rfl }

abbrev QuatAlg.weightRep (D : QuatAlg F) (w : QuatWeight F) :
    Representation ℂ D.Carrierˣ (QuatWeightSpace F w) := D.weightRepOn id w
abbrev QuatAlg.indefWeightRep (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) :
    Representation ℂ D.Carrierˣ (IndefWeightSpace F τ₀ w) := D.weightRepOn Subtype.val w
abbrev DefiniteQuatFn (D : QuatAlg F) (w : QuatWeight F) : Type _ := D.QuatAdelic → QuatWeightSpace F w

/-- **Definite algebraic quaternionic modular forms** `A_w(Dˣ, K)`. -/
def DefiniteQuatForms (D : QuatAlg F) (w : QuatWeight F) (K : Subgroup D.QuatAdelic) :
    Submodule ℂ (DefiniteQuatFn D w) where
  carrier := {f | IsLocallyConstant f ∧
    (∀ (γ : D.Carrierˣ) (g : D.QuatAdelic), f (D.diagEmb γ * g) = D.weightRep w γ (f g)) ∧
    (∀ u ∈ K, ∀ g : D.QuatAdelic, f (g * u) = f g)}
  add_mem' {_ _} h₁ h₂ := ⟨h₁.1.add h₂.1, fun γ g ↦ by simp [h₁.2.1 γ g, h₂.2.1 γ g],
    fun u hu g ↦ by simp [h₁.2.2 u hu g, h₂.2.2 u hu g]⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ ↦ by simp, fun _ _ _ ↦ rfl⟩
  smul_mem' c {_} hf := ⟨hf.1.comp (c • ·), fun γ g ↦ by simp [hf.2.1 γ g], fun u hu g ↦ by simp [hf.2.2 u hu g]⟩

def QuatAlg.toGL2Real (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀) :
    D.Carrierˣ →* GL (Fin 2) ℝ :=
  (Units.map (Classical.choice hsplit).toMonoidHom).comp (Units.map (quatMap (realEmb τ₀)).toMonoidHom)
def QuatAlg.plusGroup (D : QuatAlg F) (τ₀ : InfinitePlace F) : Subgroup D.Carrierˣ where
  carrier := {γ | 0 < realEmb τ₀ (D.nrd γ.val)}
  mul_mem' h₁ h₂ := by simpa [map_mul] using mul_pos h₁ h₂
  one_mem' := by simp
  inv_mem' {γ} hγ := by
    show 0 < realEmb τ₀ (D.nrd (γ⁻¹ : D.Carrierˣ).val)
    exact pos_of_mul_pos_right (by
      rw [← map_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, map_one]
      exact zero_lt_one) hγ.le
abbrev IndefQuatFn (D : QuatAlg F) (τ₀ : InfinitePlace F) (w : QuatWeight F) : Type _ :=
  UpperHalfPlane → D.QuatAdelic → IndefWeightSpace F τ₀ w

/-- Weight-`w` slash action at `τ₀` (`(nrd_{τ₀} γ)^{1 - detPow(τ₀)} (c z + d)^{-k(τ₀)}`). -/
def indefSlash (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (w : QuatWeight F) (γ : D.Carrierˣ) (φ : UpperHalfPlane → IndefWeightSpace F τ₀ w)
    (z : UpperHalfPlane) : IndefWeightSpace F τ₀ w :=
  let g := D.toGL2Real τ₀ hsplit γ
  (((realEmb τ₀ (D.nrd γ.val) : ℂ) ^ (1 - w.detPow τ₀)) *
    (UpperHalfPlane.denom g z) ^ (-(w.k τ₀ : ℤ))) • φ (g • z)

/-- **Indefinite quaternionic holomorphic forms** `S_w(Dˣ, K)` at a split infinite place `τ₀`. -/
def IndefQuatForms (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    (w : QuatWeight F) (K : Subgroup D.QuatAdelic) : Submodule ℂ (IndefQuatFn D τ₀ w) where
  carrier := {f |
    (∀ γ ∈ D.plusGroup τ₀, ∀ (g : D.QuatAdelic) (z : UpperHalfPlane),
      indefSlash D τ₀ hsplit w γ (fun u ↦ f u (D.diagEmb γ * g)) z = D.indefWeightRep τ₀ w γ (f z g)) ∧
    (∀ u ∈ K, ∀ (z : UpperHalfPlane) (g : D.QuatAdelic), f z (g * u) = f z g) ∧
    (∀ (g : D.QuatAdelic) (i : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)),
      DifferentiableOn ℂ (fun z : ℂ ↦ f (UpperHalfPlane.ofComplex z) g i) {z : ℂ | 0 < z.im})}
  add_mem' {_ _} h₁ h₂ :=
    ⟨fun γ hγ g z ↦ by
      rw [Pi.add_apply, Pi.add_apply, map_add, ← h₁.1 γ hγ g z, ← h₂.1 γ hγ g z]; simp [indefSlash, smul_add],
     fun u hu z g ↦ by simp [h₁.2.1 u hu z g, h₂.2.1 u hu z g], fun g i ↦ (h₁.2.2 g i).add (h₂.2.2 g i)⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ by simp [indefSlash], fun _ _ _ _ ↦ rfl, fun _ _ ↦ differentiableOn_const 0⟩
  smul_mem' c {_} hf :=
    ⟨fun γ hγ g z ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, ← hf.1 γ hγ g z]; simp [indefSlash, smul_comm _ c],
     fun u hu z g ↦ by simp [hf.2.1 u hu z g], fun g i ↦ (hf.2.2 g i).const_smul c⟩

section Hecke
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
def quatRightTranslate {D : QuatAlg F} (h : D.QuatAdelic) : (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) :=
  { toFun f g := f (g * h), map_add' _ _ := rfl, map_smul' _ _ := rfl }
def quatHeckeOp {D : QuatAlg F} (g : D.QuatAdelic) (K : Subgroup D.QuatAdelic) :
    (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) :=
  ∑ᶠ v : DecompQuotient K K g, quatRightTranslate ((v.out : D.QuatAdelic) * g)
variable (D : QuatAlg F) (v : New.FinPlace F)
  (φ_v : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) (K : Subgroup D.QuatAdelic)
def quatHeckeT : (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) :=
  quatHeckeOp (D.diagAtPlace v φ_v (New.uniformizer v) 1) K
abbrev quatHeckeU : (D.QuatAdelic → V) →ₗ[ℂ] (D.QuatAdelic → V) := quatHeckeT D v φ_v K
def indefQuatHeckeT : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) :=
  { toFun f z := quatHeckeT D v φ_v K (f z)
    map_add' _ _ := funext fun _ ↦ map_add (quatHeckeT D v φ_v K) _ _
    map_smul' c f := funext fun z ↦ map_smul (quatHeckeT D v φ_v K) c (f z) }
abbrev indefQuatHeckeU : (UpperHalfPlane → D.QuatAdelic → V) →ₗ[ℂ] (UpperHalfPlane → D.QuatAdelic → V) :=
  indefQuatHeckeT D v φ_v K
end Hecke
end QuatForms
end Lib.HilbertGalois
