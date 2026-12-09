module

public import Lib.General.Algebra.Determinantal.BarBRHomotopyRes
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Tactic.Lemma

/-!
# Explicit Basis Isomorphism `barObjEquiv` for `barBRObj`

Constructs the `R`-linear basis equivalence
`barObjEquiv R F n : barBRObj R (Fin 2 → R) F (n + 1) ≃ₗ[R] (∀ w : Fin n → Fin 3, ⋀[R]^(Bw n w + 2) F)`
and proves that `barCoord` extracts the `Bd_bar` matrix coefficients of `barWordDiffComp`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section BasisModel

variable {R : Type u} [CommRing R]

def wordShape {n : ℕ} (w : Fin n → Fin 3) : Fin n → Fin 2 := fun i => symShape (w i)

lemma barWeight2_wordShape : ∀ {n : ℕ} (w : Fin n → Fin 3), barWeight2 (wordShape w) = Bw n w + 2
  | 0, _ => rfl
  | n + 1, w => by
    change barWeight2 (wordShape (Fin.init w)) + ((symShape (w (Fin.last n))).val + 1) =
      Bw n (Fin.init w) + ((symShape (w (Fin.last n))).val + 1) + 2
    rw [barWeight2_wordShape (Fin.init w)]; omega

noncomputable def symVec (R : Type u) [CommRing R] :
    (c : Fin 3) → ⋀[R]^((symShape c).val + 1) (Module.Dual R (Fin 2 → R))
  | 0 => (exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis 0)
  | 1 => (exteriorPower.oneEquiv R _).symm ((Pi.basisFun R (Fin 2)).dualBasis 1)
  | 2 => exteriorPower.ιMulti R 2 ![(Pi.basisFun R (Fin 2)).dualBasis 0, (Pi.basisFun R (Fin 2)).dualBasis 1]

noncomputable def symCoord (R : Type u) [CommRing R] :
    (c : Fin 3) → ⋀[R]^((symShape c).val + 1) (Module.Dual R (Fin 2 → R)) →ₗ[R] R
  | 0 => ((Pi.basisFun R (Fin 2)).dualBasis.coord 0).comp (exteriorPower.oneEquiv R _).toLinearMap
  | 1 => ((Pi.basisFun R (Fin 2)).dualBasis.coord 1).comp (exteriorPower.oneEquiv R _).toLinearMap
  | 2 => (Pi.basisFun R (Fin 2)).dualBasis.exteriorPowerTopEquiv.toLinearMap

private lemma extCast_rfl' {M : Type u} [AddCommGroup M] [Module R M] {a : ℕ}
    (h : a = a) (x : ⋀[R]^a M) : extCast h x = x := rfl

private lemma extCast_inv' {M : Type u} [AddCommGroup M] [Module R M] {a b : ℕ}
    (h1 : a = b) (h2 : b = a) (x : ⋀[R]^a M) : extCast h2 (extCast h1 x) = x := by subst h1; rfl

private lemma bw_ind {n : ℕ} {s : Fin (n + 1) → Fin 2}
    {P : barWordMod R (Fin 2 → R) (n + 1) s → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ (a : barWordMod R (Fin 2 → R) n (Fin.init s))
      (b : ⋀[R]^((s (Fin.last n)).val + 1) (Module.Dual R (Fin 2 → R))), P (a ⊗ₜ[R] b)) :
    ∀ u, P u := fun u => TensorProduct.inductionOn u ht hadd

lemma symCoord_symVec : ∀ {a b : Fin 3} (_h : symShape a = symShape b),
    symCoord R b (extCast (by rw [_h]) (symVec R a)) = if a = b then 1 else 0
  | 0, 0, _ | 0, 1, _ | 1, 0, _ | 1, 1, _ => by
      dsimp only [symCoord, symVec]
      erw [extCast_rfl', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, Module.Basis.coord_apply, Module.Basis.repr_self]; simp
  | 2, 2, _ => by
      dsimp only [symCoord, symVec]
      have hb : ![(Pi.basisFun R (Fin 2)).dualBasis 0, (Pi.basisFun R (Fin 2)).dualBasis 1] =
          (Pi.basisFun R (Fin 2)).dualBasis := funext fun i => by fin_cases i <;> rfl
      erw [extCast_rfl', LinearEquiv.coe_toLinearMap, hb,
        Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_self]; rfl
  | 0, 2, h | 1, 2, h | 2, 0, h | 2, 1, h => absurd h (by decide)

lemma symVec_decomp : ∀ (s : Fin 2) (α : ⋀[R]^(s.val + 1) (Module.Dual R (Fin 2 → R))),
    α = ∑ c : Fin 3, if h : symShape c = s then
      symCoord R c (extCast (by rw [h]) α) • extCast (by rw [h]) (symVec R c) else 0
  | 0, α => by
      have h0 : symShape 0 = 0 := rfl; have h1 : symShape 1 = 0 := rfl; have h2 : symShape 2 ≠ 0 := by decide
      rw [Fin.sum_univ_three, dite_eq_left h0, dite_eq_left h1, dite_eq_right h2, add_zero]
      apply (exteriorPower.oneEquiv R (Module.Dual R (Fin 2 → R))).injective
      dsimp only [symCoord, symVec]; erw [extCast_rfl', extCast_rfl', extCast_rfl']
      simp only [map_add, map_smul, LinearEquiv.apply_symm_apply]
      have hsum := ((Pi.basisFun R (Fin 2)).dualBasis.sum_repr (exteriorPower.oneEquiv R _ α)).symm
      rwa [Fin.sum_univ_two] at hsum
  | 1, α => by
      have h0 : symShape 0 ≠ 1 := (by decide); have h1 : symShape 1 ≠ 1 := (by decide); have h2 : symShape 2 = 1 := rfl
      rw [Fin.sum_univ_three, dite_eq_right h0, dite_eq_right h1, dite_eq_left h2, zero_add, zero_add]
      apply (Pi.basisFun R (Fin 2)).dualBasis.exteriorPowerTopEquiv.injective
      dsimp only [symCoord, symVec]; erw [extCast_rfl', extCast_rfl']
      have hb : ![(Pi.basisFun R (Fin 2)).dualBasis 0, (Pi.basisFun R (Fin 2)).dualBasis 1] =
          (Pi.basisFun R (Fin 2)).dualBasis := funext fun i => by fin_cases i <;> rfl
      simp only [map_smul, hb, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
        Module.Basis.det_self, smul_eq_mul, mul_one]; rfl

lemma wedge11_symVec : ∀ (a b : Fin 3) (ha : symShape a = 0) (hb : symShape b = 0),
    wedge11 (Module.Dual R (Fin 2 → R))
      (extCast (by simp [ha]) (symVec R a)) (extCast (by simp [hb]) (symVec R b)) =
      wedgeCoeff R a b • symVec R 2
  | 0, 0, _, _ | 1, 1, _, _ => by
      dsimp [wedge11, symVec, wedgeCoeff]; erw [extCast_rfl', zero_smul]
      simp only [LinearEquiv.apply_symm_apply]
      exact Subtype.ext (by simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply])
  | 0, 1, _, _ => by
      dsimp [wedge11, symVec, wedgeCoeff]; erw [extCast_rfl', extCast_rfl']
      simp only [LinearEquiv.apply_symm_apply]; exact (one_smul R _).symm
  | 1, 0, _, _ => by
      dsimp [wedge11, symVec, wedgeCoeff]; erw [extCast_rfl', extCast_rfl', neg_smul, one_smul]
      simp only [LinearEquiv.apply_symm_apply]; refine Subtype.ext ?_; erw [Submodule.coe_neg]
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply, List.ofFn_succ,
        List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_succ]
      have hsq := ExteriorAlgebra.ι_sq_zero (R := R)
        ((Pi.basisFun R (Fin 2)).dualBasis 0 + (Pi.basisFun R (Fin 2)).dualBasis 1)
      simp only [map_add, add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
      exact eq_neg_of_add_eq_zero_left hsq
  | 0, 2, _, hb | 1, 2, _, hb => absurd hb (by decide)
  | 2, 0, ha, _ | 2, 1, ha, _ | 2, 2, ha, _ => absurd ha (by decide)

private lemma dualMap_dualBasis {F : Type u} [AddCommGroup F] [Module R F]
    (φ : F →ₗ[R] (Fin 2 → R)) (i : Fin 2) :
    φ.dualMap ((Pi.basisFun R (Fin 2)).dualBasis i) = (LinearMap.proj i).comp φ :=
  LinearMap.ext fun x => by
    change (Pi.basisFun R (Fin 2)).dualBasis i (φ x) = φ x i
    conv_lhs => rw [← (Pi.basisFun R (Fin 2)).sum_repr (φ x)]
    simp only [Pi.basisFun_repr]; fin_cases i <;> simp [Fin.sum_univ_two]

lemma extAct_symVec {F : Type u} [AddCommGroup F] [Module R F] (φ : F →ₗ[R] (Fin 2 → R)) :
    ∀ (c : Fin 3) (k : ℕ),
      extAct φ (symShape c) k (symVec R c) = ext2Act φ ((symShape c).val + 1) k (symExt2 R c)
  | 0, k => LinearMap.ext fun y => by
      dsimp only [symShape, extAct, symVec, symExt2, ext2Act, Ext2.e0]
      erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, one_smul, zero_smul, add_zero, dualMap_dualBasis]; rfl
  | 1, k => LinearMap.ext fun y => by
      dsimp only [symShape, extAct, symVec, symExt2, ext2Act, Ext2.e1]
      erw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, one_smul, zero_smul, dualMap_dualBasis]
      exact (zero_add _).symm
  | 2, k => LinearMap.ext fun y => by
      change contractLeft2 k (exteriorPower.map 2 φ.dualMap (exteriorPower.ιMulti R 2
        ![(Pi.basisFun R (Fin 2)).dualBasis 0, (Pi.basisFun R (Fin 2)).dualBasis 1])) y =
        ((1 : R) • (TauCeti.koszulDifferential (coord0 φ) k ∘ₗ TauCeti.koszulDifferential (coord1 φ) (k + 1))) y
      rw [exteriorPower.map_apply_ιMulti]
      have hvec : (⇑φ.dualMap ∘ ![(Pi.basisFun R (Fin 2)).dualBasis 0,
          (Pi.basisFun R (Fin 2)).dualBasis 1]) = ![coord0 φ, coord1 φ] :=
        funext fun i => by fin_cases i; exact dualMap_dualBasis φ 0; exact dualMap_dualBasis φ 1
      rw [hvec, contractLeft2_ιMulti]; simp

noncomputable def bwCast' {n : ℕ} {s₁ s₂ : Fin n → Fin 2} (h : s₁ = s₂) :
    barWordMod R (Fin 2 → R) n s₁ →ₗ[R] barWordMod R (Fin 2 → R) n s₂ := h ▸ LinearMap.id

lemma bwCast'_rfl {n : ℕ} {s : Fin n → Fin 2} (h : s = s) (u : barWordMod R (Fin 2 → R) n s) :
    bwCast' h u = u := rfl

lemma bwCast'_tmul {n : ℕ} {s₁ s₂ : Fin (n + 1) → Fin 2} (h : s₁ = s₂)
    (a : barWordMod R (Fin 2 → R) n (Fin.init s₁))
    (b : ⋀[R]^((s₁ (Fin.last n)).val + 1) (Module.Dual R (Fin 2 → R))) :
    bwCast' h (a ⊗ₜ[R] b : barWordMod R (Fin 2 → R) (n + 1) s₁) =
      (bwCast' (congrArg Fin.init h) a ⊗ₜ[R] extCast (by rw [h]) b : barWordMod R (Fin 2 → R) (n + 1) s₂) := by
  subst h; rfl

noncomputable def barVec (R : Type u) [CommRing R] :
    ∀ (n : ℕ) (w : Fin n → Fin 3), barWordMod R (Fin 2 → R) n (wordShape w)
  | 0, _ => (1 : R)
  | n + 1, w => barVec R n (Fin.init w) ⊗ₜ[R] symVec R (w (Fin.last n))

noncomputable def barCoord (R : Type u) [CommRing R] :
    ∀ (n : ℕ) (w : Fin n → Fin 3), barWordMod R (Fin 2 → R) n (wordShape w) →ₗ[R] R
  | 0, _ => LinearMap.id
  | n + 1, w => (TensorProduct.lid R R).toLinearMap.comp
      (TensorProduct.map (barCoord R n (Fin.init w)) (symCoord R (w (Fin.last n))))

lemma barCoord_tmul (n : ℕ) (w : Fin (n + 1) → Fin 3)
    (a : barWordMod R (Fin 2 → R) n (Fin.init (wordShape w)))
    (b : ⋀[R]^((wordShape w (Fin.last n)).val + 1) (Module.Dual R (Fin 2 → R))) :
    barCoord R (n + 1) w (a ⊗ₜ[R] b) = barCoord R n (Fin.init w) a * symCoord R (w (Fin.last n)) b := rfl

lemma barCoord_barVec : ∀ (n : ℕ) (w w' : Fin n → Fin 3) (h : wordShape w = wordShape w'),
    barCoord R n w' (bwCast' h (barVec R n w)) = if w = w' then 1 else 0
  | 0, w, w', _ => by have heq : w = w' := Subsingleton.elim w w'; subst heq; rfl
  | n + 1, w, w', h => by
    change barCoord R (n + 1) w' (bwCast' h (barVec R n (Fin.init w) ⊗ₜ[R] symVec R (w (Fin.last n)))) = _
    erw [bwCast'_tmul h, barCoord_tmul, barCoord_barVec n (Fin.init w) (Fin.init w') (congrArg Fin.init h),
      symCoord_symVec (congrFun h (Fin.last n))]
    by_cases hw : w = w'
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      by_cases hi : Fin.init w = Fin.init w'
      · have hl : w (Fin.last n) ≠ w' (Fin.last n) := fun hlast => hw (by rw [← Fin.snoc_init_self w, ← Fin.snoc_init_self w', hi, hlast])
        simp [hl]
      · simp [hi]

lemma barVec_decomp : ∀ (n : ℕ) (s : Fin n → Fin 2) (u : barWordMod R (Fin 2 → R) n s),
    u = ∑ w : Fin n → Fin 3, if h : wordShape w = s then
      barCoord R n w (bwCast' h.symm u) • bwCast' h (barVec R n w) else 0
  | 0, s, u => by
    have h0 : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by ext x; simp [eq_iff_true_of_subsingleton]
    rw [h0, Finset.sum_singleton]
    have hs : wordShape (Fin.elim0 : Fin 0 → Fin 3) = s := Subsingleton.elim _ _
    subst hs; let u' : R := u; change u' = u' * (1 : R); ring
  | n + 1, s, u => by
    revert u; refine bw_ind (fun x y hx hy => ?_) (fun a b => ?_)
    · conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with h; rw [map_add, map_add, add_smul]; exact (add_zero 0).symm
    · rw [sum_fin3_snoc]
      have ha := barVec_decomp n (Fin.init s) a; have hb := symVec_decomp (s (Fin.last n)) b
      conv_lhs => rw [ha, hb]
      rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun w₀ _ => ?_
      rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h0 : wordShape w₀ = Fin.init s
      · by_cases hc : symShape c = s (Fin.last n)
        · have htot : wordShape (Fin.snoc (α := fun _ => Fin 3) w₀ c) = s := by
            rw [← Fin.snoc_init_self s]; funext i
            refine Fin.lastCases (by simp [wordShape, hc]) (fun j => ?_) i
            simp only [wordShape, Fin.snoc_castSucc]; exact congrFun h0 j
          rw [dite_eq_left h0, dite_eq_left hc, dite_eq_left htot]
          have htmul : ((barCoord R n w₀ (bwCast' h0.symm a) • bwCast' h0 (barVec R n w₀)) ⊗ₜ[R]
              (symCoord R c (extCast (by rw [hc]) b) • extCast (by rw [hc]) (symVec R c)) :
                barWordMod R (Fin 2 → R) n (Fin.init s) ⊗[R] _) =
              (barCoord R n w₀ (bwCast' h0.symm a) * symCoord R c (extCast (by rw [hc]) b)) •
                (bwCast' h0 (barVec R n w₀) ⊗ₜ[R] extCast (by rw [hc]) (symVec R c)) := by
            rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]
          refine htmul.trans ?_
          have hinit : Fin.init (Fin.snoc (α := fun _ => Fin 3) w₀ c) = w₀ := by simp
          have hlast : Fin.snoc (α := fun _ => Fin 3) w₀ c (Fin.last n) = c := by simp
          have hcoord : barCoord R (n + 1) (Fin.snoc (α := fun _ => Fin 3) w₀ c)
                (bwCast' htot.symm ((a ⊗ₜ[R] b : barWordMod R (Fin 2 → R) (n + 1) s))) =
              barCoord R n w₀ (bwCast' h0.symm a) * symCoord R c (extCast (by rw [hc]) b) := by
            erw [bwCast'_tmul htot.symm, barCoord_tmul]
            have hL : ∀ (w₁ w₂ : Fin n → Fin 3) (_ : w₁ = w₂) (hs : Fin.init s = wordShape w₁) (hs' : Fin.init s = wordShape w₂),
                barCoord R n w₁ (bwCast' hs a) = barCoord R n w₂ (bwCast' hs' a) := by rintro _ _ rfl _ _; rfl
            have hR : ∀ (c₁ c₂ : Fin 3) (_ : c₁ = c₂) (he1 : (s (Fin.last n)).val + 1 = (symShape c₁).val + 1)
                (he2 : (s (Fin.last n)).val + 1 = (symShape c₂).val + 1),
                symCoord R c₁ (extCast he1 b) = symCoord R c₂ (extCast he2 b) := by rintro _ _ rfl _ _; rfl
            erw [hL _ w₀ hinit _ h0.symm, hR _ c hlast _ (by rw [hc])]
          erw [hcoord]; congr 1
          change _ = bwCast' htot (barVec R n (Fin.init (Fin.snoc (α := fun _ => Fin 3) w₀ c)) ⊗ₜ[R]
            symVec R (Fin.snoc (α := fun _ => Fin 3) w₀ c (Fin.last n)))
          erw [bwCast'_tmul htot]
          have hV : ∀ (w₁ w₂ : Fin n → Fin 3) (_ : w₁ = w₂) (hs1 : wordShape w₁ = Fin.init s) (hs2 : wordShape w₂ = Fin.init s),
              bwCast' hs1 (barVec R n w₁) = bwCast' hs2 (barVec R n w₂) := by rintro _ _ rfl _ _; rfl
          have hS : ∀ (c₁ c₂ : Fin 3) (_ : c₁ = c₂) (he1 : (symShape c₁).val + 1 = (s (Fin.last n)).val + 1)
              (he2 : (symShape c₂).val + 1 = (s (Fin.last n)).val + 1),
              extCast he1 (symVec R c₁) = extCast he2 (symVec R c₂) := by rintro _ _ rfl _ _; rfl
          erw [hV _ w₀ hinit _ h0, hS _ c hlast _ (by rw [hc])]
        · have hne : wordShape (Fin.snoc (α := fun _ => Fin 3) w₀ c) ≠ s := fun h =>
            hc (by simpa [wordShape, Fin.snoc_last] using congrFun h (Fin.last n))
          rw [dite_eq_left h0, dite_eq_right hc, dite_eq_right hne, TensorProduct.tmul_zero]; rfl
      · have hne : wordShape (Fin.snoc (α := fun _ => Fin 3) w₀ c) ≠ s := fun h =>
          h0 (funext fun j => by simpa [wordShape, Fin.init_def, Fin.snoc_castSucc] using congrFun h j.castSucc)
        rw [dite_eq_right h0, dite_eq_right hne, TensorProduct.zero_tmul]; rfl

private lemma symCoord_two_eq_one {c : Fin 3} (hc : c = 2)
    (he : (symShape 2).val + 1 = (symShape c).val + 1) :
    symCoord R c (extCast he (symVec R 2)) = 1 := by
  subst hc; exact symCoord_symVec (R := R) (a := 2) (b := 2) rfl

lemma barCoord_barWordDiffComp : ∀ (n : ℕ) (w : Fin (n + 2) → Fin 3) (t : Fin (n + 1) → Fin 3),
    barCoord R (n + 1) t (barWordDiffComp R (Fin 2 → R) n (wordShape w) (wordShape t) (barVec R (n + 2) w)) =
      (Bd_bar R n w t).c0
  | 0, w, t => by
    dsimp only [barWordDiffComp, Bd_bar]
    by_cases h : wordShape w 0 = 0 ∧ wordShape w 1 = 0 ∧ wordShape t 0 = 1
    · rw [dite_eq_left h]
      have ht2 : t 0 = 2 := by
        have h' : symShape (t 0) = 1 := h.2.2
        generalize t 0 = c at h' ⊢; fin_cases c <;> first | rfl | exact absurd h' (by decide)
      simp only [ht2, ↓reduceIte]
      change barCoord R 1 t ((-1 : R) • ((1 : R) ⊗ₜ[R] extCast (congrArg (fun x : Fin 2 => x.val + 1) h.2.2).symm
        (wedge11 (Module.Dual R (Fin 2 → R))
          (extCast (congrArg (fun x : Fin 2 => x.val + 1) h.1) (symVec R (w 0)))
          (extCast (congrArg (fun x : Fin 2 => x.val + 1) h.2.1) (symVec R (w 1)))))) = _
      erw [map_smul, barCoord_tmul, wedge11_symVec (w 0) (w 1) h.1 h.2.1, map_smul, map_smul,
        symCoord_two_eq_one ht2]
      change (-1 : R) • ((1 : R) * (wedgeCoeff R (w 0) (w 1) • (1 : R))) = _; simp
    · rw [dite_eq_right h, LinearMap.zero_apply, map_zero]
      by_cases ht2 : t 0 = 2
      · simp only [ht2, ↓reduceIte]
        have hwc : wedgeCoeff R (w 0) (w 1) = 0 := by
          generalize hw0 : w 0 = a; generalize hw1 : w 1 = b
          fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; apply h; refine ⟨?_, ?_, ?_⟩ <;> simp [wordShape, symShape, hw0, hw1, ht2])
        simp [hwc]
      · simp only [ht2, ↓reduceIte]; rfl
  | n + 1, w, t => by
    have hsplit : barWordDiffComp R (Fin 2 → R) (n + 1) (wordShape w) (wordShape t) (barVec R (n + 3) w) =
        ((if hlast : wordShape w (Fin.last (n + 2)) = wordShape t (Fin.last (n + 1)) then
          (barWordDiffComp R (Fin 2 → R) n (wordShape (Fin.init w)) (wordShape (Fin.init t)) (barVec R (n + 2) (Fin.init w)) ⊗ₜ[R]
            extCast (congrArg (fun x : Fin 2 => x.val + 1) hlast) (symVec R (w (Fin.last (n + 2))))) else 0) :
          barWordMod R (Fin 2 → R) (n + 2) (wordShape t)) +
        ((if htail : Fin.init (Fin.init (wordShape w)) = Fin.init (wordShape t) ∧
            wordShape w (Fin.last (n + 1)).castSucc = 0 ∧ wordShape w (Fin.last (n + 2)) = 0 ∧
            wordShape t (Fin.last (n + 1)) = 1 then
          ((-1 : R) ^ (n + 2)) • (bwCast' htail.1 (barVec R (n + 1) (Fin.init (Fin.init w))) ⊗ₜ[R]
            extCast (congrArg (fun x : Fin 2 => x.val + 1) htail.2.2.2).symm (wedge11 (Module.Dual R (Fin 2 → R))
              (extCast (congrArg (fun x : Fin 2 => x.val + 1) htail.2.1) (symVec R (w (Fin.last (n + 1)).castSucc)))
              (extCast (congrArg (fun x : Fin 2 => x.val + 1) htail.2.2.1) (symVec R (w (Fin.last (n + 2))))))) else 0) :
          barWordMod R (Fin 2 → R) (n + 2) (wordShape t)) := by
      dsimp only [barWordDiffComp]; erw [LinearMap.add_apply]; congr 1
      · by_cases hlast : wordShape w (Fin.last (n + 2)) = wordShape t (Fin.last (n + 1)) <;>
          [erw [dite_eq_left hlast, dite_eq_left hlast]; erw [dite_eq_right hlast, dite_eq_right hlast]] <;> rfl
      · by_cases htail : Fin.init (Fin.init (wordShape w)) = Fin.init (wordShape t) ∧
            wordShape w (Fin.last (n + 1)).castSucc = 0 ∧ wordShape w (Fin.last (n + 2)) = 0 ∧
            wordShape t (Fin.last (n + 1)) = 1 <;>
          [erw [dite_eq_left htail, dite_eq_left htail]; erw [dite_eq_right htail, dite_eq_right htail]] <;> rfl
    rw [hsplit, map_add]; dsimp only [Bd_bar]
    change _ + _ = (if w (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init w) (Fin.init t) else 0).c0 +
      (if Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
        ((-1 : R) ^ (n + 2) * wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • (1 : Ext2 R) else 0).c0
    congr 1
    · by_cases hlast : wordShape w (Fin.last (n + 2)) = wordShape t (Fin.last (n + 1))
      · erw [dite_eq_left hlast, barCoord_tmul, barCoord_barWordDiffComp n (Fin.init w) (Fin.init t),
          symCoord_symVec hlast]; split_ifs <;> simp
      · have hne : w (Fin.last (n + 2)) ≠ t (Fin.last (n + 1)) := fun h => hlast (congrArg symShape h)
        erw [dite_eq_right hlast, map_zero]; simp [hne]
    · by_cases htail : Fin.init (Fin.init (wordShape w)) = Fin.init (wordShape t) ∧
          wordShape w (Fin.last (n + 1)).castSucc = 0 ∧ wordShape w (Fin.last (n + 2)) = 0 ∧
          wordShape t (Fin.last (n + 1)) = 1
      · erw [dite_eq_left htail, map_smul, barCoord_tmul, barCoord_barVec (n + 1) (Fin.init (Fin.init w)) (Fin.init t) htail.1,
          wedge11_symVec _ _ htail.2.1 htail.2.2.1, map_smul, map_smul]
        have ht2 : t (Fin.last (n + 1)) = 2 := by
          have h' : symShape (t (Fin.last (n + 1))) = 1 := htail.2.2.2
          generalize t (Fin.last (n + 1)) = c at h' ⊢; fin_cases c <;> first | rfl | exact absurd h' (by decide)
        erw [symCoord_two_eq_one ht2]; by_cases hi : Fin.init (Fin.init w) = Fin.init t <;> simp [hi, ht2]
      · erw [dite_eq_right htail, map_zero]
        by_cases ht : Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (n + 1)) = 2
        · simp only [ht, and_self, ↓reduceIte]
          have hwc : wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2))) = 0 := by
            generalize ha : w (Fin.last (n + 1)).castSucc = a; generalize hb : w (Fin.last (n + 2)) = b
            fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; apply htail; refine ⟨funext fun i => congrArg symShape (congrFun ht.1 i), ?_, ?_, ?_⟩ <;> simp [wordShape, symShape, ht.2, ha, hb])
          simp [hwc]
        · simp only [ht, ↓reduceIte]; rfl

noncomputable def barObjEquiv (R F : Type u) [CommRing R] [AddCommGroup F] [Module R F] (n : ℕ) :
    barBRObj R (Fin 2 → R) F (n + 1) ≃ₗ[R] (∀ w : Fin n → Fin 3, ⋀[R]^(Bw n w + 2) F) :=
  LinearEquiv.ofLinearMap
    (LinearMap.pi fun w => (extCast (barWeight2_wordShape w)).comp <| (TensorProduct.lid R _).toLinearMap.comp <|
      (TensorProduct.map (barCoord R n w) LinearMap.id).comp (LinearMap.proj (wordShape w)))
    (LinearMap.pi fun s => ∑ w : Fin n → Fin 3, if h : wordShape w = s then
      ((TensorProduct.mk R _ _ (bwCast' h (barVec R n w))).comp (extCast (by rw [← h, barWeight2_wordShape]))).comp (LinearMap.proj w) else 0)
    (LinearMap.ext fun y => funext fun w' => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.proj_apply]
      rw [map_sum, map_sum, map_sum, Finset.sum_eq_single w']
      · simp only [↓reduceDIte, LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.mk_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, bwCast'_rfl, LinearEquiv.coe_toLinearMap]
        have h1 : barCoord R n w' (barVec R n w') = 1 := by simpa [bwCast'_rfl] using barCoord_barVec (R := R) n w' w' rfl
        rw [h1, TensorProduct.lid_tmul, one_smul]; exact extCast_inv' _ _ (y w')
      · intro w _ hne; split_ifs with hs
        · simp only [LinearMap.comp_apply, LinearMap.proj_apply, TensorProduct.mk_apply,
            TensorProduct.map_tmul, LinearMap.id_apply, barCoord_barVec n w w' hs, hne, ↓reduceIte, TensorProduct.zero_tmul, map_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ _) h)
    (LinearMap.ext fun x => funext fun s => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.pi_apply, LinearMap.sum_apply]
      let L (w : Fin n → Fin 3) (h : wordShape w = s) :
          barWordMod R (Fin 2 → R) n s ⊗[R] ⋀[R]^(barWeight2 s) F →ₗ[R] barWordMod R (Fin 2 → R) n s ⊗[R] ⋀[R]^(barWeight2 s) F :=
        TensorProduct.map ((LinearMap.toSpanSingleton R _ (bwCast' h (barVec R n w))).comp ((barCoord R n w).comp (bwCast' h.symm))) LinearMap.id
      have hterm (w : Fin n → Fin 3) :
          (if h : wordShape w = s then ((TensorProduct.mk R _ _ (bwCast' h (barVec R n w))).comp
            (extCast (by rw [← h, barWeight2_wordShape]))).comp (LinearMap.proj w) else 0)
            ((LinearMap.pi fun w => (extCast (barWeight2_wordShape w)).comp <| (TensorProduct.lid R _).toLinearMap.comp <|
              (TensorProduct.map (barCoord R n w) LinearMap.id).comp (LinearMap.proj (wordShape w))) x) =
          if h : wordShape w = s then L w h (x s) else 0 := by
        split_ifs with h
        · subst h
          have heq : ((TensorProduct.mk R _ _ (barVec R n w)).comp (extCast (barWeight2_wordShape w).symm)).comp
              ((extCast (barWeight2_wordShape w)).comp ((TensorProduct.lid R _).toLinearMap.comp (TensorProduct.map (barCoord R n w) LinearMap.id))) = L w rfl :=
            TensorProduct.ext' fun a b => by
              simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap,
                TensorProduct.lid_tmul, TensorProduct.mk_apply, L, LinearMap.toSpanSingleton_apply, bwCast'_rfl]
              rw [extCast_inv', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          simpa only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.pi_apply, bwCast'_rfl] using LinearMap.congr_fun heq (x (wordShape w))
        · rfl
      simp_rw [hterm]
      have hsum : (∑ w : Fin n → Fin 3, if h : wordShape w = s then L w h else 0) = LinearMap.id :=
        TensorProduct.ext' fun a b => by
          simp only [LinearMap.sum_apply, LinearMap.id_apply]; conv_rhs => rw [barVec_decomp n s a]
          rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs with h; · dsimp only [L]; rw [TensorProduct.map_tmul]; rfl
          · simp only [LinearMap.zero_apply, TensorProduct.zero_tmul]
      have hx := LinearMap.congr_fun hsum (x s); simp only [LinearMap.sum_apply, LinearMap.id_apply] at hx
      refine (Finset.sum_congr rfl fun w _ => ?_).trans hx; split_ifs <;> rfl)

end BasisModel

end Lib.General.Algebra.Determinantal
