module

public import Lib.General.Algebra.Determinantal.BuchsbaumRimComplex
import Lib.General.Algebra.Determinantal.BarBRHomotopyBasis
import Lib.General.Algebra.Determinantal.BarBRHomotopyLift
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Chain Homotopy Equivalence `eagonNorthcottComplex φ ≃ barBRComplex φ`

Matches `realize φ (Kd R n)` with `eagonNorthcottDiff φ (n + 1)` and `realize φ (Bd R n)` with
`barBRDiff φ (n + 1)` via `barObjEquiv`, and assembles
`exists_homotopyEquiv_eagonNorthcott_barBR_aux`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace Lib.General.Algebra.Determinantal

universe u

section HomotopyAssembly

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F]

private lemma extCast_rfl'' {a : ℕ} (h : a = a) (z : ⋀[R]^a F) : extCast h z = z := rfl

private lemma realize_Kd (φ : F →ₗ[R] (Fin 2 → R)) (n : ℕ) :
    realize φ (Kd R n) = (eagonNorthcottDiff φ (n + 1)).hom :=
  LinearMap.ext fun x => funext fun j => by
    let x' : Fin (n + 2) → ⋀[R]^(n + 3) F := x
    rw [realize_apply]
    have hterm (i : Fin (n + 2)) :
        (if h : Kw n j ≤ Kw (n + 1) i then ext2Act φ (Kw (n + 1) i - Kw n j) (Kw n j + 2)
          ((Kd R n).mat i j) (extCast (by omega) (x i)) else 0) =
        ext2Act φ 1 (n + 2) ((if i = j.succ then Ext2.e0 else 0) + (if i = j.castSucc then Ext2.e1 else 0)) (x' i) := by
      have hle : Kw n j ≤ Kw (n + 1) i := Nat.le_succ n
      rw [dite_eq_left hle]
      have hact : ∀ (a : ℕ) (_ : a = 1) (h : n + 2 + a = n + 1 + 2) (u : Ext2 R) (v : ⋀[R]^(n + 1 + 2) F),
          ext2Act φ a (n + 2) u (extCast h.symm v) = ext2Act φ 1 (n + 2) u v := by rintro _ rfl _ _ _; rfl
      exact hact _ (Nat.add_sub_cancel_left n 1) (by omega) _ _
    have hsum : (∑ i : Fin (n + 2), if h : Kw n j ≤ Kw (n + 1) i then
          ext2Act φ (Kw (n + 1) i - Kw n j) (Kw n j + 2) ((Kd R n).mat i j) (extCast (by omega) (x i)) else 0) =
        ∑ i : Fin (n + 2), ext2Act φ 1 (n + 2)
          ((if i = j.succ then Ext2.e0 else 0) + (if i = j.castSucc then Ext2.e1 else 0)) (x' i) :=
      Finset.sum_congr rfl fun i _ => hterm i
    refine hsum.trans ?_
    simp_rw [map_add, LinearMap.add_apply]; rw [Finset.sum_add_distrib]
    change _ + _ = TauCeti.koszulDifferential (coord0 φ) (n + 2) (x' j.succ) +
      TauCeti.koszulDifferential (coord1 φ) (n + 2) (x' j.castSucc)
    congr 1
    · rw [Finset.sum_eq_single j.succ (fun _ _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [ext2Act, Ext2.e0]
    · rw [Finset.sum_eq_single j.castSucc (fun _ _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]
      simp [ext2Act, Ext2.e1]

private lemma barObjEquiv_symm_single (n : ℕ) (w : Fin n → Fin 3) (z : ⋀[R]^(Bw n w + 2) F) :
    (barObjEquiv R F n).symm (Pi.single w z) =
      Pi.single (wordShape w) (barVec R n w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z) := funext fun s => by
  change (∑ u : Fin n → Fin 3, if h : wordShape u = s then
      ((TensorProduct.mk R (barWordMod R (Fin 2 → R) n s) (⋀[R]^(barWeight2 s) F) (bwCast' h (barVec R n u))).comp
        (extCast (by rw [← h, barWeight2_wordShape u]))).comp
        (LinearMap.proj (φ := fun u : Fin n → Fin 3 => ⋀[R]^(Bw n u + 2) F) u) else 0) (Pi.single w z) = _
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single w (fun u _ hu => by split_ifs; simp [Pi.single_eq_of_ne hu]; rfl)
    (fun h => absurd (Finset.mem_univ _) h)]
  by_cases h : wordShape w = s; · subst h; simp [bwCast'_rfl]
  · simp [h]

private lemma barObjEquiv_apply_tmul (n : ℕ) (x : barBRObj R (Fin 2 → R) F (n + 1)) (t : Fin n → Fin 3) :
    barObjEquiv R F n x t = extCast (barWeight2_wordShape t) (TensorProduct.lid R _
      (TensorProduct.map (barCoord R n t) LinearMap.id (x (wordShape t)))) := rfl

private lemma pi_eq_sum_single' {I : Type*} [Fintype I] [DecidableEq I] {M : I → Type*}
    [∀ i, AddCommMonoid (M i)] (x : ∀ i, M i) : x = ∑ i, Pi.single i (x i) := funext fun j => by
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun c _ hc => Pi.single_eq_of_ne' hc _)
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]

private lemma extCast_extCast' {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : ⋀[R]^a F) :
    extCast h2 (extCast h1 z) = extCast (h1.trans h2) z := by subst h1; subst h2; rfl

private lemma eqRec_id_extCast' {a b c : ℕ} (h1 : a = b) (h2 : c = a) (z : ⋀[R]^c F) :
    ((h1 ▸ (LinearMap.id : ⋀[R]^a F →ₗ[R] ⋀[R]^a F) : ⋀[R]^a F →ₗ[R] ⋀[R]^b F) (extCast h2 z)) =
      extCast (h2.trans h1) z := by subst h1; rfl

private lemma extAct_cast_match (φ : F →ₗ[R] (Fin 2 → R)) (c : Fin 3) {a b k : ℕ} (hab : a = b)
    (h1 : k = a + ((symShape c).val + 1)) (h2 : k = b + ((symShape c).val + 1)) (z : ⋀[R]^k F) :
    extCast hab (extAct φ (symShape c) a (symVec R c) (extCast h1 z)) =
      ext2Act φ ((symShape c).val + 1) b (symExt2 R c) (extCast h2 z) := by
  subst hab; rw [extAct_symVec]; rfl

private lemma barBRRightMapGen_barVec (φ : F →ₗ[R] (Fin 2 → R)) (n : ℕ) (w : Fin (n + 1) → Fin 3)
    {s : Fin n → Fin 2} (hs : Fin.init (wordShape w) = s) (z : ⋀[R]^(Bw (n + 1) w + 2) F) :
    (hs ▸ barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) n (wordShape w))
      (barVec R (n + 1) w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z) =
    ((-1 : R) ^ (n + 1)) • (bwCast' hs (barVec R n (Fin.init w)) ⊗ₜ[R]
      extCast (by rw [← hs]; exact (barWeight2_wordShape (Fin.init w)).symm)
        (ext2Act φ ((symShape (w (Fin.last n))).val + 1) (Bw n (Fin.init w) + 2)
          (symExt2 R (w (Fin.last n))) (extCast (by change Bw n (Fin.init w) + _ + 2 = _; omega) z))) := by
  subst hs
  change ((-1 : R) ^ (n + 1)) • (barVec R n (Fin.init w) ⊗ₜ[R]
    extAct φ (symShape (w (Fin.last n))) (barWeight2 (wordShape (Fin.init w))) (symVec R (w (Fin.last n)))
      (extCast (barWeight2_wordShape w).symm z)) = _
  congr 2
  have h1 := extAct_cast_match φ (w (Fin.last n)) (barWeight2_wordShape (Fin.init w))
    (by rw [barWeight2_wordShape (Fin.init w)]; change Bw n (Fin.init w) + _ + 2 = _; omega)
    (by change Bw n (Fin.init w) + _ + 2 = _; omega) z
  rw [← h1, extCast_extCast']; rfl

private lemma barObjEquiv_d (φ : F →ₗ[R] (Fin 2 → R)) (n : ℕ) :
    (barObjEquiv R F n).toLinearMap.comp
      ((barBRDiff φ (n + 1)).hom.comp (barObjEquiv R F (n + 1)).symm.toLinearMap) =
      realize φ (Bd R n) := by
  refine LinearMap.ext fun y => ?_
  rw [pi_eq_sum_single' y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => funext fun t => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, realize_apply]
  rw [Finset.sum_eq_single w (fun u _ hu => by split_ifs <;> simp [Pi.single_eq_of_ne hu])
    (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  set z := y w
  rw [barObjEquiv_symm_single]
  cases n with
  | zero =>
    have ht : t = Fin.elim0 := Subsingleton.elim _ _; subst ht
    have hle0 : Bw 0 Fin.elim0 ≤ Bw 1 w := Nat.zero_le _
    rw [dite_eq_left hle0, barObjEquiv_apply_tmul]
    have hcoord : ((barBRDiff φ 1).hom (Pi.single (wordShape w)
        (barVec R 1 w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z))) (wordShape Fin.elim0) =
        (Subsingleton.elim (Fin.init (wordShape w)) (wordShape Fin.elim0) ▸
          barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) 0 (wordShape w))
          (barVec R 1 w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z) := by
      dsimp only [barBRDiff, barBRDiffGen, ModuleCat.hom_ofHom]
      simp only [LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single (wordShape w) (fun s' _ hs' => by rw [Pi.single_eq_of_ne hs', map_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    rw [hcoord, barBRRightMapGen_barVec, map_smul, map_smul, map_smul, TensorProduct.map_tmul,
      LinearMap.id_apply, TensorProduct.lid_tmul]
    erw [barCoord_barVec 0 (Fin.init w) Fin.elim0 _]
    rw [ite_eq_left (Subsingleton.elim _ _), one_smul, extCast_extCast']
    simp only [Bd, map_smul, LinearMap.smul_apply]
    rw [show ((-1 : R) ^ (0 + 1)) = -1 from pow_one (-1)]; congr 1
    have hsub : Bw 1 w - Bw 0 Fin.elim0 = (symShape (w 0)).val + 1 := by simp [Bw]
    have hmatch : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h1 : Bw 1 w + 2 = 2 + d₁) (h2 : Bw 1 w + 2 = 2 + d₂) (u : Ext2 R),
        ext2Act φ d₁ 2 u (extCast h1 z) = ext2Act φ d₂ 2 u (extCast h2 z) := by rintro _ _ rfl _ _ _; rfl
    exact hmatch hsub.symm _ _ _
  | succ m =>
    rw [barObjEquiv_apply_tmul]
    have hcoord : ((barBRDiff φ (m + 1 + 1)).hom (Pi.single (wordShape w)
        (barVec R (m + 1 + 1) w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z))) (wordShape t) =
        (if hw : barWeight2 (wordShape w) = barWeight2 (wordShape t) then
          barWordDiffComp R (Fin 2 → R) m (wordShape w) (wordShape t) (barVec R (m + 1 + 1) w) ⊗ₜ[R]
            extCast ((barWeight2_wordShape w).symm.trans hw) z else 0) +
        (if hi : Fin.init (wordShape w) = wordShape t then
          (hi ▸ barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (m + 1) (wordShape w))
            (barVec R (m + 1 + 1) w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z) else 0) := by
      dsimp only [barBRDiff, barBRDiffGen, ModuleCat.hom_ofHom]
      simp only [LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · rw [Finset.sum_eq_single (wordShape w) (fun s' _ hs' => by split_ifs; simp [Pi.single_eq_of_ne hs']; rfl)
          (fun h => absurd (Finset.mem_univ _) h)]
        split_ifs with hw
        · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same, TensorProduct.map_tmul]
          rw [eqRec_id_extCast' hw]
        · rfl
      · rw [Finset.sum_eq_single (wordShape w) (fun s' _ hs' => by split_ifs; simp [Pi.single_eq_of_ne hs']; rfl)
          (fun h => absurd (Finset.mem_univ _) h)]
        split_ifs with hi
        · simp only [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
        · rfl
    rw [hcoord, map_add, map_add, map_add]
    have hT1 : extCast (barWeight2_wordShape t) (TensorProduct.lid R _ (TensorProduct.map (barCoord R (m + 1) t) LinearMap.id
        (if hw : barWeight2 (wordShape w) = barWeight2 (wordShape t) then
          barWordDiffComp R (Fin 2 → R) m (wordShape w) (wordShape t) (barVec R (m + 1 + 1) w) ⊗ₜ[R]
            extCast ((barWeight2_wordShape w).symm.trans hw) z else 0))) =
        if h : Bw (m + 1) t ≤ Bw (m + 1 + 1) w then
          ext2Act φ (Bw (m + 1 + 1) w - Bw (m + 1) t) (Bw (m + 1) t + 2) (Bd_bar R m w t) (extCast (by omega) z) else 0 := by
      by_cases heq : Bw (m + 1 + 1) w = Bw (m + 1) t
      · have hw : barWeight2 (wordShape w) = barWeight2 (wordShape t) := by
          rw [barWeight2_wordShape, barWeight2_wordShape, heq]
        rw [dite_eq_left hw, dite_eq_left (le_of_eq heq.symm), TensorProduct.map_tmul, LinearMap.id_apply,
          TensorProduct.lid_tmul, map_smul, extCast_extCast', barCoord_barWordDiffComp]
        have hsub : Bw (m + 1 + 1) w - Bw (m + 1) t = 0 := by omega
        have hmatch : ∀ {d : ℕ} (hd : d = 0) (h1 : Bw (m + 1 + 1) w + 2 = Bw (m + 1) t + 2 + d)
            (h2 : Bw (m + 1 + 1) w + 2 = Bw (m + 1) t + 2),
            ext2Act φ d (Bw (m + 1) t + 2) (Bd_bar R m w t) (extCast h1 z) =
              (Bd_bar R m w t).c0 • extCast h2 z := by rintro _ rfl _ _; simp [ext2Act]
        exact (hmatch hsub _ _).symm
      · have hnw : barWeight2 (wordShape w) ≠ barWeight2 (wordShape t) := by
          rw [barWeight2_wordShape, barWeight2_wordShape]; omega
        rw [dite_eq_right hnw, map_zero, map_zero, map_zero, (Bd_bar_isDeg R m w t).2 heq]
        split_ifs <;> simp
    have hT2 : extCast (barWeight2_wordShape t) (TensorProduct.lid R _ (TensorProduct.map (barCoord R (m + 1) t) LinearMap.id
        (if hi : Fin.init (wordShape w) = wordShape t then
          (hi ▸ barBRRightMapGen (fun k => ModuleCat.of R (⋀[R]^k F)) (extAct φ) (m + 1) (wordShape w))
            (barVec R (m + 1 + 1) w ⊗ₜ[R] extCast (barWeight2_wordShape w).symm z) else 0))) =
        if h : Bw (m + 1) t ≤ Bw (m + 1 + 1) w then
          ext2Act φ (Bw (m + 1 + 1) w - Bw (m + 1) t) (Bw (m + 1) t + 2)
            (if Fin.init w = t then ((-1 : R) ^ (m + 2)) • symExt2 R (w (Fin.last (m + 1))) else 0)
            (extCast (by omega) z) else 0 := by
      by_cases hiw : Fin.init w = t
      · subst hiw
        have hle : Bw (m + 1) (Fin.init w) ≤ Bw (m + 1 + 1) w := by change _ ≤ Bw (m + 1) (Fin.init w) + _; omega
        have hi0 : Fin.init (wordShape w) = wordShape (Fin.init w) := rfl
        rw [dite_eq_left hi0, dite_eq_left hle, ite_eq_left rfl]
        erw [barBRRightMapGen_barVec φ (m + 1) w hi0]
        rw [map_smul, map_smul, map_smul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
        erw [barCoord_barVec (m + 1) _ _ rfl]
        rw [ite_eq_left rfl, one_smul, extCast_extCast', map_smul, LinearMap.smul_apply]
        congr 1
        have hsub : Bw (m + 1 + 1) w - Bw (m + 1) (Fin.init w) = (symShape (w (Fin.last (m + 1)))).val + 1 := by
          change Bw (m + 1) (Fin.init w) + _ - _ = _; omega
        have hmatch : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (h1 : Bw (m + 1 + 1) w + 2 = Bw (m + 1) (Fin.init w) + 2 + d₁)
            (h2 : Bw (m + 1 + 1) w + 2 = Bw (m + 1) (Fin.init w) + 2 + d₂) (u : Ext2 R),
            ext2Act φ d₁ (Bw (m + 1) (Fin.init w) + 2) u (extCast h1 z) =
              ext2Act φ d₂ (Bw (m + 1) (Fin.init w) + 2) u (extCast h2 z) := by rintro _ _ rfl _ _ _; rfl
        exact hmatch hsub.symm _ _ _
      · rw [ite_eq_right hiw]
        by_cases hi : Fin.init (wordShape w) = wordShape t
        · rw [dite_eq_left hi, barBRRightMapGen_barVec, map_smul, map_smul, map_smul, TensorProduct.map_tmul,
            LinearMap.id_apply]
          erw [barCoord_barVec (m + 1) (Fin.init w) t hi]
          rw [ite_eq_right hiw, TensorProduct.zero_tmul, map_zero, map_zero, smul_zero]; split_ifs <;> simp
        · rw [dite_eq_right hi, map_zero, map_zero, map_zero]; split_ifs <;> simp
    rw [hT1, hT2]
    by_cases h : Bw (m + 1) t ≤ Bw (m + 1 + 1) w
    · simp only [h, ↓reduceDIte, Bd, map_add, LinearMap.add_apply]
    · simp only [h, ↓reduceDIte, add_zero]

private lemma deg0_comm (φ : F →ₗ[R] (Fin 2 → R)) (z : ⋀[R]^2 F) :
    (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.symm
      ((exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
        (TauCeti.koszulDifferential (coord0 φ) 1 z))) = exteriorPower.map 2 φ z := by
  refine Submodule.span_induction (fun _ ⟨v, hv⟩ => ?_) (by simp)
    (fun _ _ _ _ h1 h2 => by simp only [map_add]; rw [h1, h2])
    (fun r _ _ h1 => by simp only [map_smul]; rw [h1]) (exteriorPower.mem_span_ιMulti z)
  rw [← hv]; apply (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.injective
  rw [LinearEquiv.apply_symm_apply, TauCeti.zeroEquiv_koszulDifferential_zero,
    TauCeti.oneEquiv_koszulDifferential_one, exteriorPower.map_apply_ιMulti,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply, Matrix.det_fin_two]
  simp [coord0, coord1]; ring

private def mkChainHomotopy {C D : ChainComplex (ModuleCat.{u} R) ℕ} {f g : C ⟶ D}
    (s : ∀ q, C.X q ⟶ D.X (q + 1))
    (h0 : f.f 0 = s 0 ≫ D.d 1 0 + g.f 0)
    (hs : ∀ n, f.f (n + 1) = C.d (n + 1) n ≫ s n + s (n + 1) ≫ D.d (n + 2) (n + 1) + g.f (n + 1)) :
    Homotopy f g where
  hom i j := if h : i + 1 = j then h ▸ s i else 0
  zero i j h := dite_eq_right (fun heq => h (by simp [heq]))
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq_zero _ 0 (by simp), prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 by simp),
        dite_eq_left rfl, zero_add]; exact h0
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n by simp),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 2) (n + 1) by simp),
        dite_eq_left rfl, dite_eq_left rfl]; exact hs n

theorem exists_homotopyEquiv_eagonNorthcott_barBR_aux (φ : F →ₗ[R] (Fin 2 → R)) :
    Nonempty (HomotopyEquiv (eagonNorthcottComplex φ) (barBRComplex φ)) := by
  let e0 : R ≃ₗ[R] ⋀[R]^2 (Fin 2 → R) := (Pi.basisFun R (Fin 2)).exteriorPowerTopEquiv.symm
  let fMap : ∀ q, eagonNorthcottObj R F q ⟶ barBRObj R (Fin 2 → R) F q
    | 0 => ModuleCat.ofHom e0.toLinearMap
    | n + 1 => ModuleCat.ofHom ((barObjEquiv R F n).symm.toLinearMap.comp (realize φ (liftF R n)))
  let gMap : ∀ q, barBRObj R (Fin 2 → R) F q ⟶ eagonNorthcottObj R F q
    | 0 => ModuleCat.ofHom e0.symm.toLinearMap
    | n + 1 => ModuleCat.ofHom ((realize φ (liftG R n)).comp (barObjEquiv R F n).toLinearMap)
  have hf_comm : ∀ q, eagonNorthcottDiff φ q ≫ fMap q = fMap (q + 1) ≫ barBRDiff φ q
    | 0 => ModuleCat.hom_ext <| LinearMap.ext fun x => by
        change e0 ((exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
          (TauCeti.koszulDifferential (coord0 φ) 1 (x 0)))) =
          exteriorPower.map 2 φ (TensorProduct.lid R (⋀[R]^2 F) (((barObjEquiv R F 0).symm (realize φ (liftF R 0) x)) Fin.elim0))
        have h1 : ((barObjEquiv R F 0).symm (realize φ (liftF R 0) x)) Fin.elim0 = (1 : R) ⊗ₜ[R] (x 0) := by
          have hr : realize φ (liftF R 0) x = fun _ => x 0 := funext fun _ => by
            erw [realize_apply]
            change (∑ i : Fin 1, ext2Act φ 0 2 1 (extCast rfl (x i))) = x 0
            rw [Fin.sum_univ_one, extCast_rfl'']; simp [ext2Act]
          rw [hr, show (fun _ : Fin 0 → Fin 3 => x 0) = Pi.single Fin.elim0 (x 0) from funext fun u => by
            cases Subsingleton.elim u Fin.elim0; simp]
          erw [barObjEquiv_symm_single]
          have hs0 : wordShape (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 := Subsingleton.elim _ _
          rw [hs0, Pi.single_eq_same]; rfl
        rw [h1, TensorProduct.lid_tmul, one_smul]; exact deg0_comm φ (x 0)
    | n + 1 => ModuleCat.hom_ext <| by
        change ((barObjEquiv R F n).symm.toLinearMap.comp (realize φ (liftF R n))).comp (eagonNorthcottDiff φ (n + 1)).hom =
          (barBRDiff φ (n + 1)).hom.comp ((barObjEquiv R F (n + 1)).symm.toLinearMap.comp (realize φ (liftF R (n + 1))))
        erw [← realize_Kd, LinearMap.comp_assoc, ← realize_comp, ← liftF_comm, realize_comp]
        have hd := congrArg (fun L => (barObjEquiv R F n).symm.toLinearMap.comp L) (barObjEquiv_d φ n)
        simp only [← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp] at hd
        erw [← LinearMap.comp_assoc, ← hd, LinearMap.comp_assoc]
  have hg_comm : ∀ q, barBRDiff φ q ≫ gMap q = gMap (q + 1) ≫ eagonNorthcottDiff φ q
    | 0 => ModuleCat.hom_ext <| LinearMap.ext fun x => by
        change e0.symm (exteriorPower.map 2 φ (TensorProduct.lid R (⋀[R]^2 F) (x Fin.elim0))) =
          (exteriorPower.zeroEquiv R F) (TauCeti.koszulDifferential (coord1 φ) 0
            (TauCeti.koszulDifferential (coord0 φ) 1 (realize φ (liftG R 0) (barObjEquiv R F 0 x) 0)))
        have h1 : realize φ (liftG R 0) (barObjEquiv R F 0 x) 0 = TensorProduct.lid R (⋀[R]^2 F) (x Fin.elim0) := by
          rw [realize_apply, show (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} by ext u; simp [eq_iff_true_of_subsingleton],
            Finset.sum_singleton]
          simp only [Bw, Kw, le_rfl, ↓reduceDIte, liftG]
          change ext2Act φ 0 2 1 (extCast rfl (barObjEquiv R F 0 x Fin.elim0)) = _
          erw [extCast_rfl'', barObjEquiv_apply_tmul]
          simp only [ext2Act, LinearMap.coe_mk, AddHom.coe_mk, Ext2.c0_one, one_smul]
          erw [LinearMap.id_apply]
          let x0 : (Fin 0 → Fin 2) → R ⊗[R] ⋀[R]^2 F := x
          have hxe : x0 (wordShape (Fin.elim0 : Fin 0 → Fin 3)) = x0 Fin.elim0 :=
            congrArg x0 (Subsingleton.elim _ _)
          change extCast rfl (TensorProduct.lid R (⋀[R]^2 F)
            (TensorProduct.map (LinearMap.id : R →ₗ[R] R) LinearMap.id (x0 (wordShape Fin.elim0)))) = _
          rw [hxe, TensorProduct.map_id, LinearMap.id_apply]; rfl
        rw [h1, ← deg0_comm φ, LinearEquiv.symm_apply_apply]
    | n + 1 => ModuleCat.hom_ext <| by
        change ((realize φ (liftG R n)).comp (barObjEquiv R F n).toLinearMap).comp (barBRDiff φ (n + 1)).hom =
          (eagonNorthcottDiff φ (n + 1)).hom.comp ((realize φ (liftG R (n + 1))).comp (barObjEquiv R F (n + 1)).toLinearMap)
        have hd := congrArg (fun L => L.comp (barObjEquiv R F (n + 1)).toLinearMap) (barObjEquiv_d φ n)
        simp only [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id] at hd
        erw [← realize_Kd, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc, ← realize_comp, ← liftG_comm,
          realize_comp, LinearMap.comp_assoc]
  have hENd (q : ℕ) : (eagonNorthcottComplex φ).d (q + 1) q = eagonNorthcottDiff φ q := ChainComplex.of_d _ _ q
  have hBRd (q : ℕ) : (barBRComplex φ).d (q + 1) q = barBRDiff φ q := ChainComplex.of_d _ _ q
  let f : eagonNorthcottComplex φ ⟶ barBRComplex φ := ChainComplex.ofHom fMap fun q => by rw [hENd q, hBRd q]; exact (hf_comm q).symm
  let g : barBRComplex φ ⟶ eagonNorthcottComplex φ := ChainComplex.ofHom gMap fun q => by rw [hBRd q, hENd q]; exact (hg_comm q).symm
  let hMap : ∀ q, (barBRComplex φ).X q ⟶ (barBRComplex φ).X (q + 1)
    | 0 => 0 | n + 1 => ModuleCat.ofHom ((barObjEquiv R F (n + 1)).symm.toLinearMap.comp ((realize φ (liftH R n)).comp (barObjEquiv R F n).toLinearMap))
  let kMap : ∀ q, (eagonNorthcottComplex φ).X q ⟶ (eagonNorthcottComplex φ).X (q + 1)
    | 0 => 0 | n + 1 => ModuleCat.ofHom (realize φ (liftK R n))
  have hBR : Homotopy (𝟙 (barBRComplex φ)) (g ≫ f) :=
    mkChainHomotopy hMap
      (by dsimp only [hMap, g, f]; rw [Limits.zero_comp, zero_add]; exact ModuleCat.hom_ext <| LinearMap.ext fun x => (e0.apply_symm_apply x).symm)
      (fun k => by
        cases k with
        | zero =>
          dsimp only [hMap, g, f]; rw [Limits.comp_zero, show (0 : (barBRComplex φ).X 1 ⟶ (barBRComplex φ).X 1) + _ = _ from zero_add _]
          rw [show (barBRComplex φ).d (0 + 2) (0 + 1) = barBRDiff φ 1 from hBRd 1]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
          change x = (barBRDiff φ 1).hom ((barObjEquiv R F 1).symm (realize φ (liftH R 0) (barObjEquiv R F 0 x))) +
            (barObjEquiv R F 0).symm (realize φ (liftF R 0) (realize φ (liftG R 0) (barObjEquiv R F 0 x)))
          rw [show liftH R 0 = HomGr.zero _ _ from rfl, realize_zero, LinearMap.zero_apply, map_zero, map_zero,
            zero_add ((barObjEquiv R F 0).symm _), ← LinearMap.comp_apply, ← realize_comp, liftF_comp_liftG_zero, realize_id, LinearMap.id_apply]
          exact ((barObjEquiv R F 0).symm_apply_apply x).symm
        | succ n =>
          rw [hBRd (n + 1), hBRd (n + 2)]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
          have hd1 := congrArg (fun L => L.comp (barObjEquiv R F (n + 1)).toLinearMap) (barObjEquiv_d φ n)
          simp only [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id] at hd1
          have hd2 := congrArg (fun L => (barObjEquiv R F (n + 1)).symm.toLinearMap.comp L) (barObjEquiv_d φ (n + 1))
          simp only [← LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.id_comp] at hd2
          have hd1x : barObjEquiv R F n ((barBRDiff φ (n + 1)).hom x) = realize φ (Bd R n) (barObjEquiv R F (n + 1) x) := LinearMap.congr_fun hd1 x
          have hd2x (y) : (barBRDiff φ (n + 2)).hom ((barObjEquiv R F (n + 2)).symm y) =
              (barObjEquiv R F (n + 1)).symm (realize φ (Bd R (n + 1)) y) := LinearMap.congr_fun hd2 y
          change x = (barObjEquiv R F (n + 1)).symm (realize φ (liftH R n) (barObjEquiv R F n ((barBRDiff φ (n + 1)).hom x))) +
            (barBRDiff φ (n + 2)).hom ((barObjEquiv R F (n + 2)).symm (realize φ (liftH R (n + 1)) (barObjEquiv R F (n + 1) x))) +
            (barObjEquiv R F (n + 1)).symm (realize φ (liftF R (n + 1)) (realize φ (liftG R (n + 1)) (barObjEquiv R F (n + 1) x)))
          rw [hd1x, hd2x, ← map_add, ← map_add]
          have hsum : realize φ (liftH R n) (realize φ (Bd R n) (barObjEquiv R F (n + 1) x)) +
              realize φ (Bd R (n + 1)) (realize φ (liftH R (n + 1)) (barObjEquiv R F (n + 1) x)) +
              realize φ (liftF R (n + 1)) (realize φ (liftG R (n + 1)) (barObjEquiv R F (n + 1) x)) = barObjEquiv R F (n + 1) x := by
            have h := LinearMap.congr_fun (congrArg (realize φ) (liftH_spec R n)) (barObjEquiv R F (n + 1) x)
            simp only [realize_add, realize_sub, realize_id, realize_comp, LinearMap.add_apply,
              LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at h
            rw [add_comm (realize φ (liftH R n) _), h, sub_add_cancel]
          rw [hsum]; exact ((barObjEquiv R F (n + 1)).symm_apply_apply x).symm)
  have hEN : Homotopy (𝟙 (eagonNorthcottComplex φ)) (f ≫ g) :=
    mkChainHomotopy kMap
      (by dsimp only [kMap, f, g]; rw [Limits.zero_comp, zero_add]; exact ModuleCat.hom_ext <| LinearMap.ext fun x => (e0.symm_apply_apply x).symm)
      (fun k => by
        cases k with
        | zero =>
          dsimp only [kMap, f, g]; rw [Limits.comp_zero, show (0 : (eagonNorthcottComplex φ).X 1 ⟶ (eagonNorthcottComplex φ).X 1) + _ = _ from zero_add _]
          rw [show (eagonNorthcottComplex φ).d (0 + 2) (0 + 1) = eagonNorthcottDiff φ 1 from hENd 1]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
          let x' : (i : Fin 1) → ⋀[R]^(Kw 0 i + 2) F := x
          have h1 : realize φ (Kd R 0) (realize φ (liftK R 0) x') +
              realize φ (liftG R 0) (barObjEquiv R F 0 ((barObjEquiv R F 0).symm (realize φ (liftF R 0) x'))) = x' := by
            rw [show liftK R 0 = HomGr.zero _ _ from rfl, realize_zero, LinearMap.zero_apply, map_zero,
              zero_add (realize φ (liftG R 0) _), LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply,
              ← realize_comp, liftG_comp_liftF_zero, realize_id, LinearMap.id_apply]
          rw [realize_Kd] at h1; exact h1.symm
        | succ n =>
          rw [hENd (n + 1), hENd (n + 2)]
          refine ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
          let x' : (i : Fin (n + 1 + 1)) → ⋀[R]^(Kw (n + 1) i + 2) F := x
          have h1 : realize φ (liftK R n) (realize φ (Kd R n) x') + realize φ (Kd R (n + 1)) (realize φ (liftK R (n + 1)) x') +
              realize φ (liftG R (n + 1)) (barObjEquiv R F (n + 1) ((barObjEquiv R F (n + 1)).symm (realize φ (liftF R (n + 1)) x'))) = x' := by
            rw [LinearEquiv.apply_symm_apply]
            have h := LinearMap.congr_fun (congrArg (realize φ) (liftK_spec R n)) x'
            simp only [realize_add, realize_sub, realize_id, realize_comp, LinearMap.add_apply,
              LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] at h
            rw [add_comm (realize φ (liftK R n) _), h, sub_add_cancel]
          rw [realize_Kd, realize_Kd] at h1; exact h1.symm)
  exact ⟨{ hom := f, inv := g, homotopyHomInvId := hEN.symm, homotopyInvHomId := hBR.symm }⟩

end HomotopyAssembly

end Lib.General.Algebra.Determinantal
