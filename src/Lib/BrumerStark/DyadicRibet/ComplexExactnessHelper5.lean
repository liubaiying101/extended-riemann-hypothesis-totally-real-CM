module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper4
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 5 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma exteriorPower_fin_flat (R : Type) [CommRing R] (n k : ℕ) :
    Module.Flat R (⋀[R]^k (Fin n → R)) := by
  have := Module.Free.of_basis ((Pi.basisFun R (Fin n)).exteriorPower k)
  exact Module.Flat.of_free

lemma exteriorPower_dual_fin2_flat (R : Type) [CommRing R] (k : ℕ) :
    Module.Flat R (⋀[R]^k (Module.Dual R (Fin 2 → R))) := by
  have := Module.Free.of_basis ((Pi.basisFun R (Fin 2)).dualBasis.exteriorPower k)
  exact Module.Flat.of_free

lemma barWordMod_flat (R : Type) [CommRing R] :
    ∀ (n : ℕ) (s : Fin n → Fin 2),
      Module.Flat R (Lib.General.Algebra.Determinantal.barWordMod R (Fin 2 → R) n s)
  | 0, _ => show Module.Flat R R from inferInstance
  | n + 1, s => by
    have := barWordMod_flat R n (Fin.init s)
    have := exteriorPower_dual_fin2_flat R ((s (Fin.last n)).val + 1)
    change Module.Flat R (_ ⊗[R] _)
    infer_instance

lemma pi_flat_of_fintype (R : Type) [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hM : ∀ i, Module.Flat R (M i)) : Module.Flat R (∀ i, M i) := by
  have := hM
  exact Module.Flat.of_linearEquiv (DFinsupp.linearEquivFunOnFintype (R := R) (M := M)).symm

lemma barBRObj_flat (R : Type) [CommRing R] {m : ℕ} (q : ℕ) :
    Module.Flat R (Lib.General.Algebra.Determinantal.barBRObj R (Fin 2 → R) (Fin m → R) q) := by
  cases q with
  | zero => exact exteriorPower_fin_flat R 2 2
  | succ n =>
    refine pi_flat_of_fintype R _ fun s ↦ ?_
    have := barWordMod_flat R n s
    have := exteriorPower_fin_flat R m (Lib.General.Algebra.Determinantal.barWeight2 s)
    infer_instance

lemma tensorChainComplex_flat (R : Type) [CommRing R]
    {P Q : ChainComplex (ModuleCat.{0} R) ℕ}
    (hP : ∀ q, Module.Flat R (P.X q)) (hQ : ∀ q, Module.Flat R (Q.X q)) (q : ℕ) :
    Module.Flat R ((tensorChainComplex R P Q).X q) := by
  refine pi_flat_of_fintype R _ fun p ↦ ?_
  have := hP p.1
  have := hQ (q - p.1)
  infer_instance

def qCast (R : Type) [CommRing R] (M : ℕ → ModuleCat.{0} R) {a b : ℕ} (h : a = b) :
    M a →ₗ[R] M b :=
  h ▸ (LinearMap.id : M a →ₗ[R] M a)

lemma qCast_symm_apply {R : Type} [CommRing R] (M : ℕ → ModuleCat.{0} R) {a b : ℕ}
    (h : a = b) (x : M a) : qCast R M h.symm (qCast R M h x) = x := by
  subst h; rfl

lemma tensorChainDiff_apply (R : Type) [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : tensorChainObj R P Q (n + 1)) (p : Fin (n + 1)) :
    ((tensorChainDiff R P Q n).hom x) p =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
        (x ⟨p.1 + 1, by omega⟩) +
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n - p.1) + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
        (x ⟨p.1, by omega⟩) := by
  have hx : ((tensorChainDiff R P Q n).hom x) p =
      (TensorProduct.map (P.d (p.1 + 1) p.1).hom LinearMap.id)
        ((TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1)))
          (x ⟨p.1 + 1, by omega⟩)) +
      ((-1 : R) ^ p.1) • (TensorProduct.map LinearMap.id (Q.d ((n - p.1) + 1) (n - p.1)).hom)
        ((TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
          (x ⟨p.1, by omega⟩)) := rfl
  rw [hx, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]

lemma chainComplex_exactAt_iff_exact {R : Type} [CommRing R]
    (C : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    C.ExactAt (n + 1) ↔
      Function.Exact (C.d (n + 2) (n + 1)).hom (C.d (n + 1) n).hom := by
  rw [HomologicalComplex.exactAt_iff' C (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

lemma tensorChainDiff_single_above {R : Type} [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (i : Fin (n + 3)) (w : P.X i.1 ⊗[R] Q.X (n + 2 - i.1))
    (p : Fin (n + 2)) (hip : i.1 < p.1) :
    ((tensorChainDiff R P Q (n + 1)).hom (Pi.single i w : tensorChainObj R P Q (n + 2))) p = 0 := by
  let u : tensorChainObj R P Q ((n + 1) + 1) := Pi.single i w
  change ((tensorChainDiff R P Q (n + 1)).hom u) p = 0
  rw [tensorChainDiff_apply]
  have h1 : u ⟨p.1 + 1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))) _
  have h2 : u ⟨p.1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))) _
  rw [h1, h2, map_zero, map_zero, smul_zero, add_zero]

lemma tensorChainDiff_single_same {R : Type} [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (i : Fin (n + 2)) (w : P.X i.1 ⊗[R] Q.X (n + 2 - i.1)) :
    ((tensorChainDiff R P Q (n + 1)).hom
        (Pi.single ⟨i.1, by omega⟩ w : tensorChainObj R P Q (n + 2))) i =
      ((-1 : R) ^ i.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n + 1 - i.1) + 1) (n + 1 - i.1)).hom.comp
          (qCast R Q.X (by omega : n + 2 - i.1 = (n + 1 - i.1) + 1))) w := by
  let u : tensorChainObj R P Q ((n + 1) + 1) := Pi.single ⟨i.1, by omega⟩ w
  change ((tensorChainDiff R P Q (n + 1)).hom u) i = _
  rw [tensorChainDiff_apply]
  have h1 : u ⟨i.1 + 1, by omega⟩ = 0 :=
    Pi.single_eq_of_ne (Fin.ne_of_gt (Fin.mk_lt_mk.mpr (by omega))) _
  rw [h1, map_zero, zero_add]
  have h2 : u ⟨i.1, by omega⟩ = w := by
    dsimp only [u]
    rw [Pi.single_eq_same]
  rw [h2]

lemma tensorChainComplex_d_hom_apply (R : Type) [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (z : (tensorChainComplex R P Q).X (n + 1)) (p : Fin (n + 1)) :
    ((tensorChainComplex R P Q).d (n + 1) n).hom z p =
      ((tensorChainDiff R P Q n).hom (z : tensorChainObj R P Q (n + 1))) p := by
  dsimp only [tensorChainComplex]
  rw [ChainComplex.of_d]
  rfl

lemma tensorChainComplex_d_hom_apply' (R : Type) [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : (tensorChainComplex R P Q).X (n + 1)) (p : Fin (n + 1)) :
    ((tensorChainComplex R P Q).d (n + 1) n).hom x p =
      TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
        (x ⟨p.1 + 1, by omega⟩) +
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n - p.1) + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
        (x ⟨p.1, by omega⟩) := by
  let x0 : tensorChainObj R P Q (n + 1) := x
  change ((tensorChainComplex R P Q).d (n + 1) n).hom x0 p = _
  rw [tensorChainComplex_d_hom_apply]
  exact tensorChainDiff_apply R P Q n x0 p

lemma tensorChainComplex_d_hom_eq_zero (R : Type) [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (x : (tensorChainComplex R P Q).X (n + 1))
    (hx : ((tensorChainComplex R P Q).d (n + 1) n).hom x = 0)
    (p : Fin (n + 1)) :
    TensorProduct.map (P.d (p.1 + 1) p.1).hom
        (qCast R Q.X (by omega : n + 1 - (p.1 + 1) = n - p.1))
        (x ⟨p.1 + 1, by omega⟩) +
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n - p.1) + 1) (n - p.1)).hom.comp
          (qCast R Q.X (by omega : n + 1 - p.1 = (n - p.1) + 1)))
        (x ⟨p.1, by omega⟩) = 0 := by
  rw [← tensorChainComplex_d_hom_apply', hx]; rfl

lemma tensorChainComplex_d_single_same {R : Type} [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (i : Fin (n + 2)) (w : P.X i.1 ⊗[R] Q.X (n + 2 - i.1)) :
    ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom
        (Pi.single ⟨i.1, by omega⟩ w : (tensorChainComplex R P Q).X (n + 2)) i =
      ((-1 : R) ^ i.1) • TensorProduct.map LinearMap.id
        ((Q.d ((n + 1 - i.1) + 1) (n + 1 - i.1)).hom.comp
          (qCast R Q.X (by omega : n + 2 - i.1 = (n + 1 - i.1) + 1))) w := by
  let u : tensorChainObj R P Q ((n + 1) + 1) := Pi.single ⟨i.1, by omega⟩ w
  trans ((tensorChainDiff R P Q (n + 1)).hom u) i
  · exact tensorChainComplex_d_hom_apply R P Q (n + 1) u i
  · exact tensorChainDiff_single_same P Q n i w

lemma qCast_self {R : Type} [CommRing R] (M : ℕ → ModuleCat.{0} R) {a : ℕ}
    (h : a = a) (x : M a) : qCast R M h x = x := rfl

lemma qCast_Q_d_eq {R : Type} [CommRing R] (Q : ChainComplex (ModuleCat.{0} R) ℕ)
    {a b : ℕ} (h : a = b) (x : Q.X (a + 1)) :
    (Q.d (b + 1) b).hom (qCast R Q.X (by omega : a + 1 = b + 1) x) =
      qCast R Q.X h ((Q.d (a + 1) a).hom x) := by
  subst h; rfl

lemma qCast_comp {R : Type} [CommRing R] (M : ℕ → ModuleCat.{0} R) {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (x : M a) :
    qCast R M h2 (qCast R M h1 x) = qCast R M (h1.trans h2) x := by
  subst h1; subst h2; rfl

lemma qCast_Q_d_zero {R : Type} [CommRing R] (Q : ChainComplex (ModuleCat.{0} R) ℕ)
    {k : ℕ} (hk : k = 0) (hk1 : k + 1 = 1) (b : Q.X (k + 1)) :
    qCast R Q.X hk ((Q.d (k + 1) k).hom b) = (Q.d 1 0).hom (qCast R Q.X hk1 b) := by
  subst hk; rfl

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
