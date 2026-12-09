module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Lib.General.Algebra.Determinantal.BarBRHomotopy
import Mathlib.Tactic.TypeStar

/-!
# Chain Homotopy Equivalence Between Eagon–Northcott and Bar-Expanded Buchsbaum–Rim

Constructs the symmetric-tensor shuffle chain map
`eagonNorthcottToBarBR φ : eagonNorthcottComplex φ ⟶ barBRComplex φ` (`BS2_selfcontained_lead.md`
§7.6, L800), and proves the chain homotopy equivalence and exactness equivalence between
`eagonNorthcottComplex φ` and `barBRComplex φ` over every commutative ring `R`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section ShuffleMap

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

/-- The all-degree-1 tuple `0 : Fin n → Fin 2` has `barWeight2 0 = n + 2`. -/
theorem barWeight2_zero : ∀ n : ℕ, barWeight2 (0 : Fin n → Fin 2) = n + 2
  | 0 => rfl
  | n + 1 => by
      change barWeight2 (Fin.init (0 : Fin (n + 1) → Fin 2)) + 1 = n + 3
      have hinit : Fin.init (0 : Fin (n + 1) → Fin 2) = (0 : Fin n → Fin 2) := rfl
      rw [hinit, barWeight2_zero n]

/-- Pure basis element `1 ⊗ e*_{w 0} ⊗ ⋯ ⊗ e*_{w (n-1)}` in `barWordMod R (Fin 2 → R) n 0`. -/
noncomputable def barPureDualWord (R : Type u) [CommRing R] :
    ∀ (n : ℕ), (Fin n → Fin 2) → barWordMod R (Fin 2 → R) n 0
  | 0, _ => (1 : R)
  | n + 1, w =>
      let bDual := (Pi.basisFun R (Fin 2)).dualBasis
      let v : ⋀[R]^1 (Module.Dual R (Fin 2 → R)) :=
        (exteriorPower.oneEquiv R (Module.Dual R (Fin 2 → R))).symm (bDual (w (Fin.last n)))
      barPureDualWord R n (Fin.init w) ⊗ₜ[R] v

/-- Number of entries equal to `0` in `w : Fin n → Fin 2`, as an element of `Fin (n + 1)`. -/
def countZero {n : ℕ} (w : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i : Fin n => w i = 0).card,
    Nat.lt_succ_of_le <| (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩

/-- Component map of the symmetric-tensor shuffle inclusion
`Ψ : eagonNorthcottComplex φ ⟶ barBRComplex φ` (`BS2` L800). -/
noncomputable def eagonNorthcottToBarBRMap (R F : Type u) [CommRing R]
    [AddCommGroup F] [Module R F] :
    ∀ q : ℕ, eagonNorthcottObj R F q ⟶ barBRObj R (Fin 2 → R) F q
  | 0 => ModuleCat.ofHom (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.symm.toLinearMap
  | n + 1 => ModuleCat.ofHom <| LinearMap.pi fun s : Fin n → Fin 2 =>
      if hs : s = 0 then
        let sign : R := (-1 : R) ^ (n * (n + 1) / 2)
        let castW : ⋀[R]^(n + 2) F →ₗ[R] ⋀[R]^(barWeight2 (0 : Fin n → Fin 2)) F :=
          extCast (barWeight2_zero n).symm
        let f0 : (Fin (n + 1) → ⋀[R]^(n + 2) F) →ₗ[R]
            barWordMod R (Fin 2 → R) n 0 ⊗[R] ⋀[R]^(barWeight2 (0 : Fin n → Fin 2)) F :=
          sign • ∑ w : Fin n → Fin 2,
            ((TensorProduct.mk R _ _ (barPureDualWord R n w)).comp castW).comp
              (LinearMap.proj (countZero w))
        hs.symm ▸ f0
      else 0

private noncomputable def finSnocEquiv (n : ℕ) (α : Type*) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2; invFun w := (Fin.init w, w (Fin.last n))
  left_inv _ := Prod.ext (by ext i; simp) (by simp); right_inv w := Fin.snoc_init_self w

private theorem countZero_snoc {n : ℕ} (w : Fin n → Fin 2) (b : Fin 2) :
    countZero (Fin.snoc w b) = if b = 0 then (countZero w).succ else (countZero w).castSucc := by
  ext; simp only [countZero, Fin.val_mk, Finset.card_filter, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last]; split_ifs <;> simp

private theorem wedge11_self {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (v : ⋀[R]^1 M) : wedge11 M v v = 0 := Subtype.ext <| by
  change (exteriorPower.ιMulti R 2 ![exteriorPower.oneEquiv R M v, exteriorPower.oneEquiv R M v] : ExteriorAlgebra R M) = 0
  rw [exteriorPower.ιMulti_apply_coe]; simp [ExteriorAlgebra.ιMulti_apply]

private theorem wedge11_anticomm {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    (u v : ⋀[R]^1 M) : wedge11 M u v + wedge11 M v u = 0 := by
  have h := wedge11_self (R := R) (u + v)
  simp only [map_add, LinearMap.add_apply, wedge11_self, zero_add, add_zero] at h; rwa [add_comm] at h

private theorem sum_wedge11_fin2 {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : ⋀[R]^2 (Module.Dual R (Fin 2 → R)) →ₗ[R] M)
    (y : Fin 2 → Fin 2 → N) (hy : y 0 1 = y 1 0) :
    ∑ a : Fin 2, ∑ b : Fin 2, f (wedge11 _ ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis a))
        ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis b))) ⊗ₜ[R] y a b = 0 := by
  simp_rw [Fin.sum_univ_two, wedge11_self, map_zero, TensorProduct.zero_tmul, zero_add, add_zero, hy]
  rw [← TensorProduct.add_tmul, ← map_add, wedge11_anticomm, map_zero, TensorProduct.zero_tmul]

private theorem barWordCast_apply {R : Type u} [CommRing R] {n : ℕ} {a b : Fin n → Fin 2} (h : a = b)
    (x : barWordMod R (Fin 2 → R) n a) : ((h ▸ (LinearMap.id : barWordMod R (Fin 2 → R) n a →ₗ[R] _) :
      barWordMod R (Fin 2 → R) n a →ₗ[R] barWordMod R (Fin 2 → R) n b) x) = h ▸ x := by subst h; rfl

private theorem barWordDiffComp_zero_pure {R : Type u} [CommRing R] (t : Fin 1 → Fin 2) (w : Fin 2 → Fin 2) :
    barWordDiffComp R (Fin 2 → R) 0 0 t (barPureDualWord R 2 w) =
      if ht : t 0 = 1 then ((-1 : R) • ((barPureDualWord R 0 (Fin.init t)) ⊗ₜ[R] extCast (by simp [ht])
        (wedge11 (Module.Dual R (Fin 2 → R)) ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w 0)))
          ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w 1)))))) else 0 := by
  dsimp only [barWordDiffComp]; by_cases ht : t 0 = 1
  · erw [dite_eq_left ⟨rfl, rfl, ht⟩, dite_eq_left ht]; rfl
  · erw [dite_eq_right (fun hc => ht hc.2.2), dite_eq_right ht]; rfl

private theorem barWordDiffComp_succ_pure {R : Type u} [CommRing R] (n : ℕ)
    (t : Fin (n + 2) → Fin 2) (w : Fin (n + 3) → Fin 2) :
    barWordDiffComp R (Fin 2 → R) (n + 1) 0 t (barPureDualWord R (n + 3) w) =
      (if hlast : (0 : Fin (n + 3) → Fin 2) (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
        ((barWordDiffComp R (Fin 2 → R) n 0 (Fin.init t) (barPureDualWord R (n + 2) (Fin.init w)) ⊗ₜ[R]
          extCast (congrArg (fun x : Fin 2 => x.val + 1) hlast)
            ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 2)))))) :
          barWordMod R (Fin 2 → R) (n + 2) t) else 0) +
      (if htail : (0 : Fin (n + 1) → Fin 2) = Fin.init t ∧ t (Fin.last (n + 1)) = 1 then
        ((((-1 : R) ^ (n + 2)) • ((htail.1 ▸ barPureDualWord R (n + 1) (Fin.init (Fin.init w)) :
            barWordMod R (Fin 2 → R) (n + 1) (Fin.init t)) ⊗ₜ[R] extCast (by simp [htail.2])
          (wedge11 (Module.Dual R (Fin 2 → R))
            ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 1)).castSucc)))
            ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 2)))))))) :
          barWordMod R (Fin 2 → R) (n + 2) t) else 0) := by
  dsimp only [barWordDiffComp]; erw [LinearMap.add_apply]; congr 1
  · by_cases hlast : (0 : Fin (n + 3) → Fin 2) (Fin.last (n + 2)) = t (Fin.last (n + 1))
    · erw [dite_eq_left hlast, dite_eq_left hlast]; exact TensorProduct.map_tmul _ _ _ _
    · erw [dite_eq_right hlast, dite_eq_right hlast]; rfl
  · by_cases htail : (0 : Fin (n + 1) → Fin 2) = Fin.init t ∧ t (Fin.last (n + 1)) = 1
    · erw [dite_eq_left ⟨htail.1, rfl, rfl, htail.2⟩, dite_eq_left htail]
      exact congrArg (((-1 : R) ^ (n + 2)) • ·) (congrArg (· ⊗ₜ[R] _) (barWordCast_apply htail.1 _))
    · erw [dite_eq_right (fun hc => htail ⟨hc.1, hc.2.2.2⟩), dite_eq_right htail]; rfl

private theorem barWordDiffComp_sum_eq_zero {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] :
    ∀ (n : ℕ) (t : Fin (n + 1) → Fin 2) (y : Fin (n + 3) → M),
      ∑ w : Fin (n + 2) → Fin 2, (barWordDiffComp R (Fin 2 → R) n 0 t (barPureDualWord R (n + 2) w)) ⊗ₜ[R] y (countZero w) = 0
  | 0, t, y => by
      refine (Finset.sum_congr rfl fun w _ => congrArg (· ⊗ₜ[R] y (countZero w)) (barWordDiffComp_zero_pure t w)).trans ?_
      by_cases ht : t 0 = 1
      · simp only [dite_eq_left ht]
        refine (Finset.sum_congr rfl fun w _ => (TensorProduct.smul_tmul' (-1 : R) _ _).symm).trans ?_
        rw [← Finset.smul_sum, ← Fintype.sum_equiv (finSnocEquiv 1 (Fin 2)) _ _ (fun _ => rfl),
          Fintype.sum_prod_type, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm _ _ (fun _ => rfl)]
        refine smul_eq_zero_of_right _ (sum_wedge11_fin2 ((TensorProduct.mk R (barWordMod R (Fin 2 → R) 0 (Fin.init t)) _
          (barPureDualWord R 0 (Fin.init t))).comp (extCast (by simp [ht])))
          (fun a b => y (countZero (Fin.snoc (fun _ : Fin 1 => a) b))) ?_)
        rw [countZero_snoc, countZero_snoc]
        have hcz0 : countZero (fun _ : Fin 1 => (0 : Fin 2)) = 1 := rfl
        have hcz1 : countZero (fun _ : Fin 1 => (1 : Fin 2)) = 0 := rfl
        simp [hcz0, hcz1]
      · simp only [dite_eq_right ht]; exact Finset.sum_eq_zero fun _ _ => TensorProduct.zero_tmul _ _
  | n + 1, t, y => by
      let T1 (w : Fin (n + 3) → Fin 2) : barWordMod R (Fin 2 → R) (n + 2) t :=
        if hlast : (0 : Fin (n + 3) → Fin 2) (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
          barWordDiffComp R (Fin 2 → R) n 0 (Fin.init t) (barPureDualWord R (n + 2) (Fin.init w)) ⊗ₜ[R]
            extCast (congrArg (fun x : Fin 2 => x.val + 1) hlast)
              ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 2))))) else 0
      let T2 (w : Fin (n + 3) → Fin 2) : barWordMod R (Fin 2 → R) (n + 2) t :=
        if htail : (0 : Fin (n + 1) → Fin 2) = Fin.init t ∧ t (Fin.last (n + 1)) = 1 then
          ((((-1 : R) ^ (n + 2)) • ((htail.1 ▸ barPureDualWord R (n + 1) (Fin.init (Fin.init w)) :
              barWordMod R (Fin 2 → R) (n + 1) (Fin.init t)) ⊗ₜ[R] extCast (by simp [htail.2])
            (wedge11 (Module.Dual R (Fin 2 → R))
              ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 1)).castSucc)))
              ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 2)))))))) :
            barWordMod R (Fin 2 → R) (n + 2) t) else 0
      have hsplit : (∑ w, (barWordDiffComp R (Fin 2 → R) (n + 1) 0 t (barPureDualWord R (n + 3) w)) ⊗ₜ[R] y (countZero w)) =
          (∑ w, T1 w ⊗ₜ[R] y (countZero w)) + (∑ w, T2 w ⊗ₜ[R] y (countZero w)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun w _ => by rw [barWordDiffComp_succ_pure]; exact TensorProduct.add_tmul _ _ _
      have hpref : ∑ w, T1 w ⊗ₜ[R] y (countZero w) = 0 := by
        by_cases hlast : (0 : Fin (n + 3) → Fin 2) (Fin.last (n + 2)) = t (Fin.last (n + 1))
        · simp only [T1, hlast, ↓reduceDIte]
          rw [← Fintype.sum_equiv (finSnocEquiv (n + 2) (Fin 2)) _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_eq_zero fun b _ => ?_
          let vb : ⋀[R]^((t (Fin.last (n + 1))).val + 1) (Module.Dual R (Fin 2 → R)) :=
            extCast (congrArg (fun x : Fin 2 => x.val + 1) hlast) ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis b))
          let ins : barWordMod R (Fin 2 → R) (n + 1) (Fin.init t) ⊗[R] M →ₗ[R] barWordMod R (Fin 2 → R) (n + 2) t ⊗[R] M :=
            (TensorProduct.assoc R _ _ M).symm.toLinearMap.comp (TensorProduct.map LinearMap.id (TensorProduct.mk R _ M vb))
          refine (Finset.sum_congr rfl fun w' _ => ?_).trans ((map_sum ins (fun w' : Fin (n + 2) → Fin 2 =>
            (barWordDiffComp R (Fin 2 → R) n 0 (Fin.init t) (barPureDualWord R (n + 2) w')) ⊗ₜ[R]
              (fun i => y (if b = 0 then i.succ else i.castSucc)) (countZero w')) Finset.univ).symm.trans ?_)
          · dsimp only [finSnocEquiv, Equiv.coe_fn_mk]; rw [Fin.init_snoc, Fin.snoc_last, countZero_snoc]; rfl
          · rw [barWordDiffComp_sum_eq_zero n (Fin.init t) (fun i => y (if b = 0 then i.succ else i.castSucc))]; exact map_zero ins
        · simp only [T1, hlast, ↓reduceDIte, TensorProduct.zero_tmul, Finset.sum_const_zero]
      have htail : ∑ w, T2 w ⊗ₜ[R] y (countZero w) = 0 := by
        by_cases ht : (0 : Fin (n + 1) → Fin 2) = Fin.init t ∧ t (Fin.last (n + 1)) = 1
        · let f (w : Fin (n + 3) → Fin 2) : barWordMod R (Fin 2 → R) (n + 2) t :=
            (ht.1 ▸ barPureDualWord R (n + 1) (Fin.init (Fin.init w)) :
              barWordMod R (Fin 2 → R) (n + 1) (Fin.init t)) ⊗ₜ[R] extCast (by simp [ht.2])
              (wedge11 (Module.Dual R (Fin 2 → R))
                ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 1)).castSucc)))
                ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last (n + 2))))))
          have hT2 (w : Fin (n + 3) → Fin 2) : T2 w ⊗ₜ[R] y (countZero w) =
              ((-1 : R) ^ (n + 2)) • (f w ⊗ₜ[R] y (countZero w)) := by
            dsimp only [T2]; erw [dite_eq_left ht]; exact (TensorProduct.smul_tmul' _ (f w) _).symm
          refine (Finset.sum_congr rfl fun w _ => hT2 w).trans ?_
          rw [← Finset.smul_sum, ← Fintype.sum_equiv (((finSnocEquiv (n + 1) (Fin 2)).prodCongr (Equiv.refl _)).trans
            (finSnocEquiv (n + 2) (Fin 2))) _ _ (fun _ => rfl), Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun w0 _ => ?_)
          let x0 : barWordMod R (Fin 2 → R) (n + 1) (Fin.init t) := ht.1 ▸ barPureDualWord R (n + 1) w0
          refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_).trans
            (sum_wedge11_fin2 ((TensorProduct.mk R _ _ x0).comp (extCast (by simp [ht.2])))
              (fun a b => y (countZero (Fin.snoc (Fin.snoc w0 a) b))) ?_)
          · simp only [f, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply,
              finSnocEquiv, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last]; rfl
          · rw [countZero_snoc, countZero_snoc, countZero_snoc, countZero_snoc]; simp
        · exact Finset.sum_eq_zero fun w _ => by dsimp only [T2]; erw [dite_eq_right ht, TensorProduct.zero_tmul]
      rw [hsplit, hpref, htail, zero_add]

private theorem extAct_zero_bDual (φ : F →ₗ[R] (Fin 2 → R)) (k : ℕ) (i : Fin 2) :
    extAct φ 0 k ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis i)) =
      TauCeti.koszulDifferential ((LinearMap.proj i).comp φ) k := by ext x; simp [extAct]; rfl
private theorem barBRRightMapGen_pure {R : Type u} [CommRing R] (M : ℕ → ModuleCat.{u} R)
    (act : ∀ (s : Fin 2) (k : ℕ), ⋀[R]^(s.val + 1) (Module.Dual R (Fin 2 → R)) →ₗ[R] (M (k + (s.val + 1)) →ₗ[R] M k))
    (n : ℕ) (w : Fin (n + 1) → Fin 2) (y : M (barWeight2 (0 : Fin (n + 1) → Fin 2))) :
    barBRRightMapGen M act n 0 ((barPureDualWord R (n + 1) w) ⊗ₜ[R] y) =
      ((-1 : R) ^ (n + 1)) • (barPureDualWord R n (Fin.init w) ⊗ₜ[R] act 0 (barWeight2 (0 : Fin n → Fin 2))
        ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis (w (Fin.last n)))) y) := rfl
private theorem eagonNorthcottToBarBRMap_succ_ne {R F : Type u} [CommRing R] [AddCommGroup F]
    [Module R F] (n : ℕ) (g : Fin (n + 1) → ⋀[R]^(n + 2) F) {s : Fin n → Fin 2} (hs : s ≠ 0) :
    (eagonNorthcottToBarBRMap R F (n + 1)).hom g s = 0 := by simp [eagonNorthcottToBarBRMap, hs]
private theorem eqRec_id_extCast {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {a b c : ℕ} (h1 : a = b) (h2 : c = a) (x : ⋀[R]^c M) :
    ((h1 ▸ (LinearMap.id : ⋀[R]^a M →ₗ[R] _) : ⋀[R]^a M →ₗ[R] ⋀[R]^b M) (extCast h2 x)) = extCast (h2.trans h1) x := by subst h1; rfl

/-- The shuffle inclusion commutes with differentials (`BS2` L800):
`d_bar ∘ Ψ = 0` and `d_right ∘ Ψ = Ψ ∘ d^EN`. -/
theorem eagonNorthcottToBarBRMap_comm (φ : F →ₗ[R] (Fin 2 → R)) (q : ℕ) :
    eagonNorthcottDiff φ q ≫ eagonNorthcottToBarBRMap R F q =
      eagonNorthcottToBarBRMap R F (q + 1) ≫ barBRDiff φ q := by
  cases q with
  | zero =>
    refine ModuleCat.hom_ext (LinearMap.ext fun g => ?_)
    have hg : g = fun _ => g 0 := funext fun i => congrArg g (Fin.eq_zero i)
    rw [hg]
    refine LinearMap.congr_fun (LinearMap.ext_on (exteriorPower.ιMulti_span R 2 F)
      (f := ((eagonNorthcottToBarBRMap R F 0).hom ∘ₗ ((exteriorPower.zeroEquiv R F).toLinearMap.comp
        (TauCeti.koszulDifferential (coord1 φ) 0 ∘ₗ TauCeti.koszulDifferential (coord0 φ) 1))))
      (g := ((barBRDiff φ 0).hom ∘ₗ (eagonNorthcottToBarBRMap R F 1).hom).comp
        (LinearMap.pi fun _ => LinearMap.id)) ?_) (g 0)
    rintro _ ⟨v, rfl⟩
    apply (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.injective
    have h1 : (Finset.univ : Finset (Fin 0 → Fin 2)) = {0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x 0
    have hmap1 : (eagonNorthcottToBarBRMap R F 1).hom (fun _ => exteriorPower.ιMulti R 2 v) Fin.elim0 =
        (1 : R) ⊗ₜ[R] exteriorPower.ιMulti R 2 v := by
      dsimp only [eagonNorthcottToBarBRMap, ModuleCat.hom_ofHom]; rw [LinearMap.pi_apply]
      have h0 : (Fin.elim0 : Fin 0 → Fin 2) = 0 := Subsingleton.elim _ _
      rw [dite_eq_left h0]
      have hcast0 : ∀ (a : Fin 0 → Fin 2) (ha : a = 0)
          (f : (Fin 1 → ⋀[R]^2 F) →ₗ[R] barWordMod R (Fin 2 → R) 0 0 ⊗[R] ⋀[R]^(barWeight2 (0 : Fin 0 → Fin 2)) F)
          (x : Fin 1 → ⋀[R]^2 F), ((ha.symm ▸ f : (Fin 1 → ⋀[R]^2 F) →ₗ[R]
            barWordMod R (Fin 2 → R) 0 a ⊗[R] ⋀[R]^(barWeight2 a) F) x) = (f x : R ⊗[R] ⋀[R]^2 F) := by
        rintro a rfl f x; rfl
      rw [hcast0 _ h0]; simp only [h1, Finset.sum_singleton, barPureDualWord, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.proj_apply]; simp [extCast]; rfl
    change (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv ((Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.symm
        ((exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
          (TauCeti.koszulDifferential (coord0 φ) 1 (exteriorPower.ιMulti R 2 v))))) =
      (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv (exteriorPower.map 2 φ ((TensorProduct.lid R (⋀[R]^2 F))
        ((eagonNorthcottToBarBRMap R F 1).hom (fun _ => exteriorPower.ιMulti R 2 v) Fin.elim0)))
    rw [hmap1, TensorProduct.lid_tmul, one_smul, LinearEquiv.apply_symm_apply,
      TauCeti.zeroEquiv_koszulDifferential_zero, TauCeti.oneEquiv_koszulDifferential_one,
      exteriorPower.map_apply_ιMulti, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
      Pi.basisFun_det_apply, Matrix.det_fin_two]; simp [coord0, coord1]; ring
  | succ q =>
    cases q with
    | zero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun g => funext fun t => ?_)
      have ht0 : t = 0 := Subsingleton.elim t 0; subst ht0
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, barBRDiff, barBRDiffGen,
        ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single (0 : Fin 1 → Fin 2) (fun s _ hs => by rw [eagonNorthcottToBarBRMap_succ_ne 1 g hs, map_zero])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [eagonNorthcottDiff, eagonNorthcottToBarBRMap, ModuleCat.hom_ofHom, LinearMap.pi_apply,
        dite_true, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        TensorProduct.mk_apply, ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2)).symm _ _ (fun _ => rfl),
        Fin.sum_univ_two, Equiv.funUnique_symm_apply]
      have hcz0 : countZero (uniqueElim (0 : Fin 2) : Fin 1 → Fin 2) = 1 := rfl
      have hcz1 : countZero (uniqueElim (1 : Fin 2) : Fin 1 → Fin 2) = 0 := rfl
      have h00 : (Finset.univ : Finset (Fin 0 → Fin 2)) = {0} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x 0
      have hcz_empty : countZero (0 : Fin 0 → Fin 2) = 0 := rfl
      rw [hcz0, hcz1, h00, Finset.sum_singleton, hcz_empty]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.mk_apply]
      have hsub : ∀ (s₀ : Fin 0 → Fin 2) (hs : Fin.init (0 : Fin 1 → Fin 2) = s₀) (v : _),
          (hs ▸ barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) 0 0) v =
            barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) 0 0 v := by rintro _ rfl _; rfl
      have hstep : barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) 0 0
          ((-1 : R) ^ (1 * (1 + 1) / 2) •
            (barPureDualWord R 1 (uniqueElim (0 : Fin 2) : Fin 1 → Fin 2) ⊗ₜ[R] extCast (barWeight2_zero 1).symm (g 1) +
              barPureDualWord R 1 (uniqueElim (1 : Fin 2) : Fin 1 → Fin 2) ⊗ₜ[R] extCast (barWeight2_zero 1).symm (g 0))) =
          (-1 : R) ^ (1 * (1 + 1) / 2) •
            (((-1 : R) ^ 1) • (barPureDualWord R 0 (Fin.init (uniqueElim (0 : Fin 2) : Fin 1 → Fin 2)) ⊗ₜ[R]
              extAct φ 0 (barWeight2 (0 : Fin 0 → Fin 2))
                ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis ((uniqueElim (0 : Fin 2) : Fin 1 → Fin 2) (Fin.last 0))))
                (extCast (barWeight2_zero 1).symm (g 1))) +
             ((-1 : R) ^ 1) • (barPureDualWord R 0 (Fin.init (uniqueElim (1 : Fin 2) : Fin 1 → Fin 2)) ⊗ₜ[R]
              extAct φ 0 (barWeight2 (0 : Fin 0 → Fin 2))
                ((exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis ((uniqueElim (1 : Fin 2) : Fin 1 → Fin 2) (Fin.last 0))))
                (extCast (barWeight2_zero 1).symm (g 0)))) := by
        rw [map_smul, map_add, barBRRightMapGen_pure, barBRRightMapGen_pure]; rfl
      erw [hsub _ rfl _, hstep]
      simp only [show 1 * (1 + 1) / 2 = 1 from rfl, show 0 * (0 + 1) / 2 = 0 from rfl, Fin.last_zero,
        extAct_zero_bDual, coord0, coord1, smul_add, smul_smul, pow_zero, pow_one, neg_mul, one_mul,
        neg_neg, one_smul, Fin.succ_zero_eq_one, Fin.castSucc_zero, map_add, TensorProduct.tmul_add]
      rfl
    | succ n =>
      refine ModuleCat.hom_ext (LinearMap.ext fun g => funext fun t => ?_)
      have hbar_apply : ((barBRDiff φ (n + 2)).hom ((eagonNorthcottToBarBRMap R F (n + 3)).hom g)) t =
          (∑ s : Fin (n + 2) → Fin 2, if hw : barWeight2 s = barWeight2 t then
              TensorProduct.map (barWordDiffComp R (Fin 2 → R) n s t)
                ((hw ▸ (LinearMap.id : ⋀[R]^(barWeight2 s) F →ₗ[R] ⋀[R]^(barWeight2 s) F) :
                  ⋀[R]^(barWeight2 s) F →ₗ[R] ⋀[R]^(barWeight2 t) F))
                ((eagonNorthcottToBarBRMap R F (n + 3)).hom g s) else 0) +
          (∑ s : Fin (n + 2) → Fin 2, if hi : Fin.init s = t then
              (hi ▸ barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (n + 1) s)
                ((eagonNorthcottToBarBRMap R F (n + 3)).hom g s) else 0) := by
        dsimp only [barBRDiff, barBRDiffGen, ModuleCat.hom_ofHom]; simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun s _ => ?_ <;> (split_ifs <;> rfl)
      change (eagonNorthcottToBarBRMap R F (n + 2)).hom ((eagonNorthcottDiff φ (n + 2)).hom g) t =
        ((barBRDiff φ (n + 2)).hom ((eagonNorthcottToBarBRMap R F (n + 3)).hom g)) t
      rw [hbar_apply, Finset.sum_eq_single (0 : Fin (n + 2) → Fin 2)
          (fun s _ hs => by split_ifs; rw [eagonNorthcottToBarBRMap_succ_ne (n + 2) g hs, map_zero]; rfl) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (0 : Fin (n + 2) → Fin 2)
          (fun s _ hs => by split_ifs with hi; cases hi; rw [eagonNorthcottToBarBRMap_succ_ne (n + 2) g hs, map_zero]; rfl) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases ht : t = 0
      · subst ht
        have hne : barWeight2 (0 : Fin (n + 2) → Fin 2) ≠ barWeight2 (0 : Fin (n + 1) → Fin 2) := by rw [barWeight2_zero, barWeight2_zero]; omega
        have hinit0 : Fin.init (0 : Fin (n + 2) → Fin 2) = (0 : Fin (n + 1) → Fin 2) := rfl
        rw [dite_eq_right (fun h => absurd h hne), dite_eq_left hinit0, zero_add]
        change (eagonNorthcottToBarBRMap R F (n + 2)).hom ((eagonNorthcottDiff φ (n + 2)).hom g) 0 =
          barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (n + 1) 0 ((eagonNorthcottToBarBRMap R F (n + 3)).hom g 0)
        simp only [eagonNorthcottToBarBRMap, ModuleCat.hom_ofHom, LinearMap.pi_apply, dite_true,
          LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.mk_apply]
        erw [map_smul, map_sum]
        rw [← Fintype.sum_equiv (finSnocEquiv (n + 1) (Fin 2)) _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [Fin.sum_univ_two]; simp only [finSnocEquiv, Equiv.coe_fn_mk, countZero_snoc, Finset.sum_add_distrib, smul_add]
        have hsign : ((-1 : R) ^ ((n + 2) * (n + 3) / 2)) * ((-1 : R) ^ (n + 2)) = (-1 : R) ^ ((n + 1) * (n + 2) / 2) := by
          have hm : (n + 2) * (n + 3) / 2 + (n + 2) = (n + 1) * (n + 2) / 2 + 2 * (n + 2) := by
            have : (n + 2) * (n + 3) = (n + 1) * (n + 2) + 2 * (n + 2) := by ring
            omega
          rw [← pow_add, hm, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hkCast : ∀ (u : Module.Dual R F) {a b : ℕ} (h : a = b) (h1 : a + 1 = b + 1) (x : ⋀[R]^(a + 1) F),
            extCast h (TauCeti.koszulDifferential u a x) = TauCeti.koszulDifferential u b (extCast h1 x) := by rintro u _ _ rfl _ x; rfl
        simp only [eagonNorthcottDiff, ModuleCat.hom_ofHom, LinearMap.pi_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, smul_add]
        congr 1
        · rw [← hsign, ← smul_smul]; congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
          erw [barBRRightMapGen_pure, Fin.init_snoc, Fin.snoc_last, extAct_zero_bDual, coord0]; simp only [↓reduceIte]
          exact congrArg (((-1 : R) ^ (n + 2)) • ·) (congrArg (barPureDualWord R (n + 1) w ⊗ₜ[R] ·)
            (hkCast _ (barWeight2_zero (n + 1)).symm (barWeight2_zero (n + 2)).symm _))
        · rw [← hsign, ← smul_smul]; congr 1; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
          erw [barBRRightMapGen_pure, Fin.init_snoc, Fin.snoc_last, extAct_zero_bDual, coord1]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
          exact congrArg (((-1 : R) ^ (n + 2)) • ·) (congrArg (barPureDualWord R (n + 1) w ⊗ₜ[R] ·)
            (hkCast _ (barWeight2_zero (n + 1)).symm (barWeight2_zero (n + 2)).symm _))
      · have hinit0 : Fin.init (0 : Fin (n + 2) → Fin 2) ≠ t := fun h => ht (h.symm.trans rfl)
        rw [eagonNorthcottToBarBRMap_succ_ne (n + 1) _ ht, dite_eq_right (fun h => absurd h hinit0), add_zero]
        by_cases hw : barWeight2 (0 : Fin (n + 2) → Fin 2) = barWeight2 t
        · rw [dite_eq_left hw]; simp only [eagonNorthcottToBarBRMap, ModuleCat.hom_ofHom, LinearMap.pi_apply, dite_true,
            LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.mk_apply,
            map_smul, map_sum, TensorProduct.map_tmul]
          simp_rw [eqRec_id_extCast hw (barWeight2_zero (n + 2)).symm]
          rw [barWordDiffComp_sum_eq_zero n t (fun i => extCast ((barWeight2_zero (n + 2)).symm.trans hw) (g i)), smul_zero]
        · rw [dite_eq_right (fun h => absurd h hw)]

/-- The symmetric-tensor shuffle chain map `Ψ : eagonNorthcottComplex φ ⟶ barBRComplex φ`. -/
noncomputable def eagonNorthcottToBarBR (φ : F →ₗ[R] (Fin 2 → R)) :
    eagonNorthcottComplex φ ⟶ barBRComplex φ :=
  ChainComplex.ofHom (eagonNorthcottToBarBRMap R F)
    (fun q => by simp [eagonNorthcottComplex, barBRComplex, eagonNorthcottToBarBRMap_comm φ])

end ShuffleMap

section HomotopyEquivalence

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

/-- **Chain homotopy equivalence** between the minimal Eagon–Northcott complex and the
bar-expanded Buchsbaum–Rim complex over any commutative ring `R` and any `R`-module `F`. -/
theorem exists_homotopyEquiv_eagonNorthcott_barBR (φ : F →ₗ[R] (Fin 2 → R)) :
    Nonempty (HomotopyEquiv (eagonNorthcottComplex φ) (barBRComplex φ)) :=
  exists_homotopyEquiv_eagonNorthcott_barBR_aux φ

/-- Exactness of the bar-expanded Buchsbaum–Rim complex in positive degrees is equivalent to
exactness of the minimal Eagon–Northcott complex. -/
theorem barBRComplex_exactAt_iff_eagonNorthcottComplex_exactAt
    (φ : F →ₗ[R] (Fin 2 → R)) (q : ℕ) :
    (barBRComplex φ).ExactAt (q + 1) ↔ (eagonNorthcottComplex φ).ExactAt (q + 1) := by
  obtain ⟨e⟩ := exists_homotopyEquiv_eagonNorthcott_barBR φ
  rw [HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun h => h.of_iso (e.toHomologyIso (q + 1)), fun h => h.of_iso (e.toHomologyIso (q + 1)).symm⟩

end HomotopyEquivalence

end Lib.General.Algebra.Determinantal
