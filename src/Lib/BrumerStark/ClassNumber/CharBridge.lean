module

public import Lib.BrumerStark.ClassNumber.PadicDVR
public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Character Bridge Between a `ℤ_ℓ`-DVR `O` and `ℂ`

Constructs `CharBridge O G`: simultaneous injective embeddings of a common integral domain
`baseRing` (in practice `𝓞 (CyclotomicField (Monoid.exponent G) ℚ)`) into `O` and `ℂ`, inducing
a `MulEquiv` `toComplex : (G →* Oˣ) ≃* (G →* ℂˣ)` compatible with `charEval` of every element
of `ℤ[G]`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped NumberField MonoidAlgebra

namespace Lib.BrumerStark.ClassNumber

/-- Simultaneous injective embeddings of a common integral domain `baseRing` into `O` and `ℂ`,
inducing a character bijection `toComplex : (G →* Oˣ) ≃* (G →* ℂˣ)` compatible with `charEval` of
every element of `ℤ[G]`. -/
structure CharBridge (O G : Type*) [CommRing O] [CommGroup G] where
  baseRing : Type
  [commRing : CommRing baseRing]
  [isDomain : IsDomain baseRing]
  toO : baseRing →+* O
  toO_injective : Function.Injective toO
  toC : baseRing →+* ℂ
  toC_injective : Function.Injective toC
  toComplex : (G →* Oˣ) ≃* (G →* ℂˣ)
  liftChar : (G →* Oˣ) → (G →* baseRingˣ)
  map_toO_liftChar : ∀ ψ, (Units.map toO.toMonoidHom).comp (liftChar ψ) = ψ
  map_toC_liftChar : ∀ ψ, (Units.map toC.toMonoidHom).comp (liftChar ψ) = toComplex ψ

attribute [instance] CharBridge.commRing CharBridge.isDomain

namespace CharBridge

variable {O G : Type*} [CommRing O] [CommGroup G] (B : CharBridge O G)

theorem toO_liftChar_apply (ψ : G →* Oˣ) (g : G) :
    B.toO (B.liftChar ψ g : B.baseRing) = (ψ g : O) := by
  simpa [MonoidHom.comp_apply, Units.coe_map] using
    congrArg (fun f : G →* Oˣ ↦ (f g : O)) (B.map_toO_liftChar ψ)

theorem toC_liftChar_apply (ψ : G →* Oˣ) (g : G) :
    B.toC (B.liftChar ψ g : B.baseRing) = (B.toComplex ψ g : ℂ) := by
  simpa [MonoidHom.comp_apply, Units.coe_map] using
    congrArg (fun f : G →* ℂˣ ↦ (f g : ℂ)) (B.map_toC_liftChar ψ)

theorem toO_charEval (ψ : G →* Oˣ) (a : MonoidAlgebra ℤ G) :
    B.toO ((B.liftChar ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) a)) =
      ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g z =>
    simp only [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval,
      TauCeti.DiagonalizableGroup.point_single, smul_eq_mul, map_mul, eq_intCast, map_intCast,
      B.toO_liftChar_apply]

theorem toC_charEval (ψ : G →* Oˣ) (a : MonoidAlgebra ℤ G) :
    B.toC ((B.liftChar ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) a)) =
      (B.toComplex ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℂ) a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g z =>
    simp only [MonoidAlgebra.mapRingHom_single, MonoidHom.charEval,
      TauCeti.DiagonalizableGroup.point_single, smul_eq_mul, map_mul, eq_intCast, map_intCast,
      B.toC_liftChar_apply]

theorem charEval_eq_zero_iff (ψ : G →* Oˣ) (a : MonoidAlgebra ℤ G) :
    ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a) = 0 ↔
      (B.toComplex ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℂ) a) = 0 := by
  rw [← B.toO_charEval, ← B.toC_charEval, map_eq_zero_iff _ B.toO_injective,
    map_eq_zero_iff _ B.toC_injective]

theorem toComplex_apply_eq_neg_one_iff (ψ : G →* Oˣ) (c : G) :
    B.toComplex ψ c = -1 ↔ ψ c = -1 := by
  have h1 : ∀ (f : B.baseRing →+* O) (hf : Function.Injective f) (x : B.baseRing),
      f x = -1 ↔ x = -1 := fun f hf x ↦ by rw [← map_one f, ← map_neg f, hf.eq_iff]
  have h2 : ∀ (f : B.baseRing →+* ℂ) (hf : Function.Injective f) (x : B.baseRing),
      f x = -1 ↔ x = -1 := fun f hf x ↦ by rw [← map_one f, ← map_neg f, hf.eq_iff]
  simp only [Units.ext_iff, Units.val_neg, Units.val_one]
  rw [← B.toO_liftChar_apply, ← B.toC_liftChar_apply, h1 B.toO B.toO_injective,
    h2 B.toC B.toC_injective]

theorem ker_toComplex (ψ : G →* Oˣ) : (B.toComplex ψ).ker = ψ.ker := by
  ext g
  simp only [MonoidHom.mem_ker, Units.ext_iff, Units.val_one]
  rw [← B.toO_liftChar_apply, ← B.toC_liftChar_apply, ← map_one B.toO, ← map_one B.toC,
    B.toO_injective.eq_iff, B.toC_injective.eq_iff]

/-- Transferring a rational identity `(q : ℂ) = ∏_{ψ ∈ s} (B.toComplex ψ)(a)` back to `O`:
`(q.den : O) * ∏_{ψ ∈ s} ψ(a) = (q.num : O)`. -/
theorem prod_charEval_rat_eq (s : Finset (G →* Oˣ)) (a : MonoidAlgebra ℤ G) (q : ℚ)
    (hq : (q : ℂ) = ∏ ψ ∈ s, (B.toComplex ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ ℂ) a)) :
    (q.den : O) * ∏ ψ ∈ s, ψ.charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ O) a) =
      (q.num : O) := by
  have hbase : (q.den : B.baseRing) *
      ∏ ψ ∈ s, (B.liftChar ψ).charEval (MonoidAlgebra.mapRingHom G (algebraMap ℤ B.baseRing) a) =
      (q.num : B.baseRing) := by
    apply B.toC_injective
    rw [map_mul, map_natCast, map_prod, map_intCast]
    simp_rw [B.toC_charEval]
    rw [← hq, ← Rat.cast_natCast, ← Rat.cast_mul, mul_comm (q.den : ℚ) q, Rat.mul_den_eq_num,
      Rat.cast_intCast]
  have hO := congrArg B.toO hbase
  simpa only [map_mul, map_natCast, map_prod, map_intCast, B.toO_charEval] using hO

end CharBridge

private lemma cyclotomic_dvd_of_eval₂_eq_zero {n : ℕ} (hn : 0 < n)
    (K : Type*) [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (p : Polynomial ℤ) (hp : p.eval₂ (Int.castRingHom K) ζ = 0) :
    Polynomial.cyclotomic n ℤ ∣ p := by
  rw [Polynomial.cyclotomic_eq_minpoly hζ hn]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn)
  rw [Polynomial.aeval_def, show algebraMap ℤ K = Int.castRingHom K from RingHom.ext_int _ _, hp]

private lemma exists_adjoinRoot_cyclotomic_hom {n : ℕ} (hn : 0 < n)
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] {ζ : R} (hζ : IsPrimitiveRoot ζ n) :
    ∃ f : AdjoinRoot (Polynomial.cyclotomic n ℤ) →+* R,
      Function.Injective f ∧ f (AdjoinRoot.root (Polynomial.cyclotomic n ℤ)) = ζ := by
  have : NeZero n := ⟨hn.ne'⟩
  let P := Polynomial.cyclotomic n ℤ
  have hroot : P.eval₂ (Int.castRingHom R) ζ = 0 := by
    rw [← Polynomial.eval_map, Polynomial.map_cyclotomic_int, ← Polynomial.IsRoot.def,
      Polynomial.isRoot_cyclotomic_iff]
    exact hζ
  let f : AdjoinRoot P →+* R := AdjoinRoot.lift (Int.castRingHom R) ζ hroot
  refine ⟨f, (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_, AdjoinRoot.lift_root hroot⟩
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [AdjoinRoot.lift_mk] at hx
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  have heval : p.eval₂ (Int.castRingHom K) (algebraMap R K ζ) = 0 := by
    rw [show Int.castRingHom K = (algebraMap R K).comp (Int.castRingHom R) from
      RingHom.ext_int _ _, ← Polynomial.hom_eval₂, hx, map_zero]
  rw [AdjoinRoot.mk_eq_zero]
  exact cyclotomic_dvd_of_eval₂_eq_zero hn K
    (hζ.map_of_injective (IsFractionRing.injective R K)) p heval

/-- Any finite `ℤ_[ℓ]`-DVR `O` with enough `exponent G`-th roots of unity admits a `CharBridge O G`
(built from the ring of integers of `CyclotomicField (Monoid.exponent G) ℚ`). -/
theorem exists_charBridge {ℓ : ℕ} [Fact ℓ.Prime] (O G : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [CommGroup G] [Finite G] [HasEnoughRootsOfUnity O (Monoid.exponent G)] :
    Nonempty (CharBridge O G) := by
  classical
  let n := Monoid.exponent G
  have hn_ne : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn_ne
  have : NeZero n := ⟨hn_ne⟩
  have : CharZero O := charZero_of_isDVR_padicInt ℓ O
  let P := Polynomial.cyclotomic n ℤ
  have : IsDomain (AdjoinRoot P) :=
    AdjoinRoot.isDomain_of_prime (Polynomial.cyclotomic.irreducible hn_pos).prime
  let ζB : AdjoinRoot P := AdjoinRoot.root P
  have hζB_pow : ζB ^ n = 1 := by
    rw [← sub_eq_zero]
    change (AdjoinRoot.mk P Polynomial.X) ^ n - 1 = 0
    rw [← map_pow, ← map_one (AdjoinRoot.mk P), ← map_sub, AdjoinRoot.mk_eq_zero]
    exact Polynomial.cyclotomic.dvd_X_pow_sub_one n ℤ
  let uB : (AdjoinRoot P)ˣ := ⟨ζB, ζB ^ (n - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hn_pos, hζB_pow],
    by rw [← pow_succ, Nat.sub_add_cancel hn_pos, hζB_pow]⟩
  let rB : rootsOfUnity n (AdjoinRoot P) := ⟨uB, (mem_rootsOfUnity' n uB).mpr hζB_pow⟩
  obtain ⟨ζO, hζO⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot O n
  obtain ⟨ζC, hζC⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ n
  obtain ⟨fO, hfO_inj, hfO_root⟩ := exists_adjoinRoot_cyclotomic_hom hn_pos O hζO
  obtain ⟨fC, hfC_inj, hfC_root⟩ := exists_adjoinRoot_cyclotomic_hom hn_pos ℂ hζC
  let mkEquiv : ∀ (R : Type) [CommRing R] [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ n)
      (f : AdjoinRoot P →+* R), Function.Injective f → f ζB = ζ →
      rootsOfUnity n (AdjoinRoot P) ≃* rootsOfUnity n R := fun R _ _ ζ hζ f hf_inj hf_root ↦
    MulEquiv.ofBijective (restrictRootsOfUnity f n)
      ⟨fun a b hab ↦ Subtype.ext <| Units.ext <| hf_inj <| by
        simpa [restrictRootsOfUnity] using
          congrArg (fun x : rootsOfUnity n R ↦ ((x : Rˣ) : R)) hab,
       fun w ↦ by
         have hw : ((w : Rˣ) : R) ^ n = 1 := (mem_rootsOfUnity' n (w : Rˣ)).mp w.2
         obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hw
         refine ⟨rB ^ k, Subtype.ext <| Units.ext ?_⟩
         simp [rB, uB, restrictRootsOfUnity, hf_root, hk]⟩
  let eO := mkEquiv O hζO fO hfO_inj hfO_root
  let eC := mkEquiv ℂ hζC fC hfC_inj hfC_root
  let eOC : rootsOfUnity n O ≃* rootsOfUnity n ℂ := eO.symm.trans eC
  let toRoots : ∀ (R : Type) [CommRing R], (G →* Rˣ) → G →* rootsOfUnity n R :=
    fun R _ ψ ↦ ψ.codRestrict (rootsOfUnity n R) fun g ↦ by
      rw [mem_rootsOfUnity, ← map_pow, Monoid.pow_exponent_eq_one, map_one]
  let liftChar : (G →* Oˣ) → (G →* (AdjoinRoot P)ˣ) :=
    fun ψ ↦ (rootsOfUnity n (AdjoinRoot P)).subtype.comp (eO.symm.toMonoidHom.comp (toRoots O ψ))
  let toComplex : (G →* Oˣ) ≃* (G →* ℂˣ) := {
    toFun := fun ψ ↦ (rootsOfUnity n ℂ).subtype.comp (eOC.toMonoidHom.comp (toRoots O ψ))
    invFun := fun χ ↦ (rootsOfUnity n O).subtype.comp (eOC.symm.toMonoidHom.comp (toRoots ℂ χ))
    left_inv := fun ψ ↦ MonoidHom.ext fun g ↦ Units.ext <| by simp [eOC, toRoots]
    right_inv := fun χ ↦ MonoidHom.ext fun g ↦ Units.ext <| by simp [eOC, toRoots]
    map_mul' := fun ψ₁ ψ₂ ↦ MonoidHom.ext fun g ↦ Units.ext <| by
      have hmul : toRoots O (ψ₁ * ψ₂) g = toRoots O ψ₁ g * toRoots O ψ₂ g := rfl
      simp [hmul] }
  refine ⟨⟨AdjoinRoot P, fO, hfO_inj, fC, hfC_inj, toComplex, liftChar, ?_, ?_⟩⟩
  · intro ψ
    ext g
    change ((eO (eO.symm (toRoots O ψ g)) : Oˣ) : O) = (ψ g : O)
    rw [eO.apply_symm_apply]
    rfl
  · intro ψ
    ext g
    rfl

end Lib.BrumerStark.ClassNumber
