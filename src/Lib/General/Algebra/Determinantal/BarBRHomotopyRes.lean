module

public import Lib.General.Algebra.Determinantal.BarBRHomotopyEngine
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Resolutions `K` and `B` over `Ext2 R`

Pure-`Ext2` graded matrix models of the Eagon–Northcott resolution (`Kd`, `sK`) and bar-expanded
Buchsbaum–Rim resolution (`Bd`), with `d ∘ d = 0` and contracting homotopy `sK`.
-/

@[expose] public section

namespace Lib.General.Algebra.Determinantal
universe u
section HomGrAlgebra
variable {R : Type u} [CommRing R]
lemma HomGr.comp_assoc {I J K L : Type} [Fintype J] [Fintype K] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} {wL : L → ℕ} (a : HomGr R wK wL) (b : HomGr R wJ wK) (c : HomGr R wI wJ) : a.comp (b.comp c) = (a.comp b).comp c :=
  HomGr.ext fun i l => by simp only [HomGr.comp, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
lemma HomGr.id_comp {I J : Type} [Fintype J] [DecidableEq J] {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) : (HomGr.id wJ).comp f = f :=
  HomGr.ext fun i j => by simp only [HomGr.comp, HomGr.id]; rw [Finset.sum_eq_single j (fun _ _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]; simp
lemma HomGr.comp_id {I J : Type} [Fintype I] [DecidableEq I] {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) : f.comp (HomGr.id wI) = f :=
  HomGr.ext fun i j => by simp only [HomGr.comp, HomGr.id]; rw [Finset.sum_eq_single i (fun _ _ hc => by simp [Ne.symm hc]) (fun h => absurd (Finset.mem_univ _) h)]; simp
lemma HomGr.comp_zero {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (g : HomGr R wJ wK) : g.comp (HomGr.zero wI wJ) = HomGr.zero wI wK := HomGr.ext fun _ _ => by simp [HomGr.comp, HomGr.zero]
lemma HomGr.zero_comp {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (f : HomGr R wI wJ) : (HomGr.zero wJ wK).comp f = HomGr.zero wI wK := HomGr.ext fun _ _ => by simp [HomGr.comp, HomGr.zero]
lemma HomGr.comp_sub {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (g : HomGr R wJ wK) (f₁ f₂ : HomGr R wI wJ) : g.comp (f₁.sub f₂) = (g.comp f₁).sub (g.comp f₂) := HomGr.ext fun _ _ => by simp [HomGr.comp, HomGr.sub, mul_sub, Finset.sum_sub_distrib]
lemma HomGr.sub_comp {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (g₁ g₂ : HomGr R wJ wK) (f : HomGr R wI wJ) : (g₁.sub g₂).comp f = (g₁.comp f).sub (g₂.comp f) := HomGr.ext fun _ _ => by simp [HomGr.comp, HomGr.sub, sub_mul, Finset.sum_sub_distrib]
lemma HomGr.add_comp {I J K : Type} [Fintype J] {wI : I → ℕ} {wJ : J → ℕ} {wK : K → ℕ} (g₁ g₂ : HomGr R wJ wK) (f : HomGr R wI wJ) : (g₁.add g₂).comp f = (g₁.comp f).add (g₂.comp f) := HomGr.ext fun _ _ => by simp [HomGr.comp, HomGr.add, add_mul, Finset.sum_add_distrib]
lemma HomGr.add_zero {I J : Type} {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) : f.add (HomGr.zero wI wJ) = f := HomGr.ext fun _ _ => by simp [HomGr.add, HomGr.zero]
lemma HomGr.sub_zero {I J : Type} {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) : f.sub (HomGr.zero wI wJ) = f := HomGr.ext fun _ _ => by simp [HomGr.sub, HomGr.zero]
lemma HomGr.sub_self {I J : Type} {wI : I → ℕ} {wJ : J → ℕ} (f : HomGr R wI wJ) : f.sub f = HomGr.zero wI wJ := HomGr.ext fun _ _ => by simp [HomGr.sub, HomGr.zero]
end HomGrAlgebra
section KResolution
variable (R : Type u) [CommRing R]
def Kw (n : ℕ) : Fin (n + 1) → ℕ := fun _ => n
def Kd (n : ℕ) : HomGr R (Kw (n + 1)) (Kw n) where
  mat i j := (if i = j.succ then Ext2.e0 else 0) + (if i = j.castSucc then Ext2.e1 else 0)
  homog i j := by
    dsimp only [IsHomog, Kw]
    simp only [Nat.le_succ, ↓reduceIte, Nat.add_sub_cancel_left]
    refine Ext2.isDeg_add (R := R) ?_ ?_ <;> (split_ifs <;> simp [Ext2.IsDeg, Ext2.e0, Ext2.e1])
lemma Kd_apply {n : ℕ} (x : Fin (n + 2) → Ext2 R) (j : Fin (n + 1)) :
    (Kd R n).apply x j = Ext2.e0 * x j.succ + Ext2.e1 * x j.castSucc := by
  simp only [HomGr.apply, Kd, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single j.succ (fun _ _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  · rw [Finset.sum_eq_single j.castSucc (fun _ _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h)]; simp
lemma Kd_comp_Kd (n : ℕ) : (Kd R n).comp (Kd R (n + 1)) = HomGr.zero _ _ :=
  HomGr.ext fun i k => by
    have h := congrFun (HomGr.apply_comp (Kd R n) (Kd R (n + 1)) (fun a => if a = i then 1 else 0)) k
    have hL : ((Kd R n).comp (Kd R (n + 1))).apply (fun a => if a = i then 1 else 0) k =
        ((Kd R n).comp (Kd R (n + 1))).mat i k := by
      simp only [HomGr.apply]
      rw [Finset.sum_eq_single i (fun _ _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [hL, Kd_apply, Kd_apply, Kd_apply] at h; rw [h]; simp only [HomGr.zero]
    rw [show k.succ.castSucc = k.castSucc.succ from rfl]
    ext <;> simp [Ext2.e0, Ext2.e1] <;> split_ifs <;> simp
def sK (n : ℕ) (x : Fin (n + 1) → Ext2 R) : Fin (n + 2) → Ext2 R :=
  Fin.cases ⟨(x 0).c11, 0, 0, 0⟩ (fun a => ⟨(x a).c10, 0, (x a).c2, 0⟩)
lemma sK_zero (n : ℕ) : sK R n 0 = 0 := funext fun a => by
  refine Fin.cases ?_ (fun _ => ?_) a <;> (ext <;> simp [sK])
lemma sK_homog {n m : ℕ} {x : Fin (n + 1) → Ext2 R} (hx : IsHomog (Kw n) m x) :
    IsHomog (Kw (n + 1)) m (sK R n x) := fun i => by
  dsimp only [IsHomog, Kw] at hx ⊢
  refine Fin.cases ?_ (fun a => ?_) i
  · have h0 := hx 0; simp only [sK, Fin.cases_zero]
    by_cases h1 : n + 1 ≤ m
    · simp only [h1, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
      have hle : n ≤ n + 1 + k := by omega
      simp only [hle, ↓reduceIte] at h0
      rw [show n + 1 + k - (n + 1) = k by omega]; rw [show n + 1 + k - n = k + 1 by omega] at h0
      rcases k with _ | _ | k
      · simp [Ext2.IsDeg]
      · simp [Ext2.IsDeg] at h0 ⊢; exact h0.2.2
      · simp only [Ext2.IsDeg] at h0; rw [h0]; exact Ext2.isDeg_zero _
    · simp only [h1, ↓reduceIte]
      by_cases hle : n ≤ m
      · simp only [hle, ↓reduceIte] at h0
        have hm : m = n := by omega
        subst hm; simp only [Nat.sub_self, Ext2.IsDeg] at h0; ext <;> simp [h0.2.1]
      · simp only [hle, ↓reduceIte] at h0; ext <;> simp [h0]
  · have ha := hx a; simp only [sK, Fin.cases_succ]
    by_cases h1 : n + 1 ≤ m
    · simp only [h1, ↓reduceIte]
      obtain ⟨k, rfl⟩ : ∃ k, m = n + 1 + k := ⟨m - (n + 1), by omega⟩
      have hle : n ≤ n + 1 + k := by omega
      simp only [hle, ↓reduceIte] at ha
      rw [show n + 1 + k - (n + 1) = k by omega]; rw [show n + 1 + k - n = k + 1 by omega] at ha
      rcases k with _ | _ | k
      · simp [Ext2.IsDeg] at ha ⊢; exact ha.2
      · simp [Ext2.IsDeg] at ha ⊢; exact ha.2.1
      · simp only [Ext2.IsDeg] at ha; rw [ha]; exact Ext2.isDeg_zero _
    · simp only [h1, ↓reduceIte]
      by_cases hle : n ≤ m
      · simp only [hle, ↓reduceIte] at ha
        have hm : m = n := by omega
        subst hm; simp only [Nat.sub_self, Ext2.IsDeg] at ha; ext <;> simp [ha.1, ha.2.2]
      · simp only [hle, ↓reduceIte] at ha; ext <;> simp [ha]
lemma Kd_sK_zero (x : Fin 1 → Ext2 R) (h0 : (x 0).c0 = 0) : (Kd R 0).apply (sK R 0 x) = x :=
  funext fun j => by
    fin_cases j; rw [Kd_apply]
    simp only [sK, Fin.cases_succ]
    ext <;> simp [Ext2.e0, Ext2.e1, h0]
lemma Kd_sK_add_sK_Kd (n : ℕ) (x : Fin (n + 2) → Ext2 R) :
    (Kd R (n + 1)).apply (sK R (n + 1) x) + sK R n ((Kd R n).apply x) = x := funext fun j => by
  simp only [Pi.add_apply, Kd_apply]
  refine Fin.cases ?_ (fun a => ?_) j
  · simp only [sK, Fin.cases_zero, Fin.cases_succ, Fin.castSucc_zero, Kd_apply]
    ext <;> simp [Ext2.e0, Ext2.e1]
  · rw [show a.succ.castSucc = a.castSucc.succ from rfl]
    simp only [sK, Fin.cases_succ, Kd_apply]; ext <;> simp [Ext2.e0, Ext2.e1]
end KResolution
section BResolution
variable (R : Type u) [CommRing R]
def symShape : Fin 3 → Fin 2 | 0 => 0 | 1 => 0 | 2 => 1
def Bw : ∀ n : ℕ, (Fin n → Fin 3) → ℕ
  | 0, _ => 0
  | n + 1, w => Bw n (Fin.init w) + ((symShape (w (Fin.last n))).val + 1)
def symExt2 : Fin 3 → Ext2 R | 0 => Ext2.e0 | 1 => Ext2.e1 | 2 => Ext2.eω
lemma symExt2_isDeg (c : Fin 3) : (symExt2 R c).IsDeg ((symShape c).val + 1) := by
  fin_cases c <;> simp [symExt2, symShape, Ext2.IsDeg, Ext2.e0, Ext2.e1, Ext2.eω]
def wedgeCoeff : Fin 3 → Fin 3 → R | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
def Bd_bar : ∀ (n : ℕ), (Fin (n + 2) → Fin 3) → (Fin (n + 1) → Fin 3) → Ext2 R
  | 0, w, t => if t 0 = 2 then (-(wedgeCoeff R (w 0) (w 1))) • (1 : Ext2 R) else 0
  | n + 1, w, t =>
      (if w (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar n (Fin.init w) (Fin.init t) else 0) +
      (if Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
        (((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • (1 : Ext2 R)
      else 0)
private lemma Bd_bar_succ (n : ℕ) (w : Fin (n + 3) → Fin 3) (t : Fin (n + 2) → Fin 3) :
    Bd_bar R (n + 1) w t =
      (if w (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init w) (Fin.init t) else 0) +
      (if Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
        (((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • (1 : Ext2 R)
      else 0) := rfl
lemma Bd_bar_isDeg : ∀ (n : ℕ) (w : Fin (n + 2) → Fin 3) (t : Fin (n + 1) → Fin 3),
    (Bd_bar R n w t).IsDeg 0 ∧ (Bw (n + 2) w ≠ Bw (n + 1) t → Bd_bar R n w t = 0)
  | 0, w, t => ⟨by dsimp [Bd_bar]; split_ifs; exact Ext2.isDeg_smul _ (by simp [Ext2.IsDeg]); exact Ext2.isDeg_zero 0,
    fun hne => by
      dsimp [Bd_bar]; split_ifs with ht
      · have h0 : wedgeCoeff R (w 0) (w 1) = 0 := by
          rcases h : w 0 with ⟨_ | _ | _ | _, _⟩ <;> rcases h' : w 1 with ⟨_ | _ | _ | _, _⟩
          all_goals try omega
          all_goals try rfl
          all_goals exfalso; apply hne; simp [Bw, Fin.init_def, symShape, ht, h, h']
        simp [h0]
      · rfl⟩
  | n + 1, w, t => by
    have ih := Bd_bar_isDeg n (Fin.init w) (Fin.init t)
    refine ⟨by rw [Bd_bar_succ]; refine Ext2.isDeg_add ?_ ?_ <;> (split_ifs <;> first | exact ih.1 | exact Ext2.isDeg_smul _ (by simp [Ext2.IsDeg]) | exact Ext2.isDeg_zero 0), fun hne => ?_⟩
    rw [Bd_bar_succ]
    have h1 : (if w (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init w) (Fin.init t) else 0) = 0 := by
      split_ifs with hlast
      · exact ih.2 fun heq => hne (by
          change Bw (n + 2) (Fin.init w) + ((symShape (w (Fin.last (n + 2)))).val + 1) =
            Bw (n + 1) (Fin.init t) + ((symShape (t (Fin.last (n + 1)))).val + 1)
          rw [heq, hlast])
      · rfl
    have h2 : (if Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
        (((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) = 0 := by
      split_ifs with htail
      · have h0 : wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2))) = 0 := by
          rcases h : w (Fin.last (n + 1)).castSucc with ⟨_ | _ | _ | _, _⟩ <;> rcases h' : w (Fin.last (n + 2)) with ⟨_ | _ | _ | _, _⟩
          all_goals try omega
          all_goals try rfl
          all_goals (exfalso; apply hne; change Bw (n + 1) (Fin.init (Fin.init w)) + ((symShape (Fin.init w (Fin.last (n + 1)))).val + 1) + ((symShape (w (Fin.last (n + 2)))).val + 1) = Bw (n + 1) (Fin.init t) + ((symShape (t (Fin.last (n + 1)))).val + 1); rw [show Fin.init w (Fin.last (n + 1)) = w (Fin.last (n + 1)).castSucc from rfl, htail.1, htail.2, h, h']; rfl)
        simp [h0]
      · rfl
    rw [h1, h2, add_zero]
def Bd : ∀ n : ℕ, HomGr R (Bw (n + 1)) (Bw n)
  | 0 => { mat := fun w _ => (-1 : R) • symExt2 R (w 0)
           homog := fun w t => by
             dsimp only [IsHomog]
             simp only [Bw, Nat.zero_le, ↓reduceIte, zero_add, Nat.sub_zero]
             exact Ext2.isDeg_smul _ (symExt2_isDeg R (w 0)) }
  | n + 1 => {
      mat := fun w t => Bd_bar R n w t +
        (if Fin.init w = t then ((-1 : R) ^ (n + 2)) • symExt2 R (w (Fin.last (n + 1))) else 0)
      homog := fun w t => by
        dsimp only [IsHomog]
        have hbar := Bd_bar_isDeg R n w t
        by_cases hle : Bw (n + 1) t ≤ Bw (n + 2) w
        · simp only [hle, ↓reduceIte]
          by_cases hi : Fin.init w = t
          · subst hi; simp only [↓reduceIte]
            have hne : Bw (n + 2) w ≠ Bw (n + 1) (Fin.init w) := by
              change Bw (n + 1) (Fin.init w) + _ ≠ Bw (n + 1) (Fin.init w); omega
            rw [hbar.2 hne, zero_add,
              show Bw (n + 2) w - Bw (n + 1) (Fin.init w) = (symShape (w (Fin.last (n + 1)))).val + 1 by
                change Bw (n + 1) (Fin.init w) + _ - _ = _; omega]
            exact Ext2.isDeg_smul _ (symExt2_isDeg R _)
          · simp only [hi, ↓reduceIte, add_zero]
            by_cases heq : Bw (n + 2) w = Bw (n + 1) t
            · rw [heq, Nat.sub_self]; exact hbar.1
            · rw [hbar.2 heq]; exact Ext2.isDeg_zero _
        · simp only [hle, ↓reduceIte]
          have hi : Fin.init w ≠ t := fun h => hle (by subst h; change _ ≤ Bw (n + 1) (Fin.init w) + _; omega)
          simp only [hi, ↓reduceIte, add_zero]; exact hbar.2 (by omega) }
lemma sum_fin3_snoc {n : ℕ} {A : Type*} [AddCommMonoid A] (f : (Fin (n + 1) → Fin 3) → A) :
    ∑ w : Fin (n + 1) → Fin 3, f w = ∑ w₀ : Fin n → Fin 3, ∑ c : Fin 3, f (Fin.snoc w₀ c) := by
  let e : (Fin (n + 1) → Fin 3) ≃ (Fin n → Fin 3) × Fin 3 :=
    { toFun := fun w => (Fin.init w, w (Fin.last n)), invFun := fun p => Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self, right_inv := fun p => by ext; simp [Fin.init_snoc]; simp [Fin.snoc_last] }
  exact (Fintype.sum_equiv e f (fun p => f (Fin.snoc p.1 p.2))
    (fun w => congrArg f (Fin.snoc_init_self w).symm)).trans (Fintype.sum_prod_type _)
private lemma Bd_bar_comp : ∀ (n : ℕ) (w : Fin (n + 3) → Fin 3) (t : Fin (n + 1) → Fin 3),
    ∑ u : Fin (n + 2) → Fin 3, Bd_bar R n u t * Bd_bar R (n + 1) w u = 0
  | 0, w, t => Finset.sum_eq_zero fun u _ => by
    rw [Bd_bar_succ R 0]; dsimp only [Bd_bar]
    by_cases ht : t 0 = 2
    · simp only [ht, ↓reduceIte]
      have h0 : wedgeCoeff R (u 0) (u 1) = 0 ∨ (u 0 ≠ 2 ∧ u 1 ≠ 2) := by
        generalize u 0 = a; generalize u 1 = b
        fin_cases a <;> fin_cases b <;> first | (left; rfl) | (right; decide)
      rcases h0 with hw | ⟨hu0, hu1⟩
      · simp [hw]
      · have h1 : Fin.init u 0 ≠ 2 := hu0
        simp [h1, hu1]
    · simp [ht]
  | n + 1, w, t => by
    have hexp (u : Fin (n + 3) → Fin 3) : Bd_bar R (n + 1) u t * Bd_bar R (n + 2) w u =
        ((if u (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init u) (Fin.init t) else 0) *
         (if w (Fin.last (n + 3)) = u (Fin.last (n + 2)) then Bd_bar R (n + 1) (Fin.init w) (Fin.init u) else 0)) +
        ((if Fin.init (Fin.init u) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
           (((-1 : R) ^ (n + 2)) * wedgeCoeff R (u (Fin.last (n + 1)).castSucc) (u (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) *
         (if Fin.init (Fin.init w) = Fin.init u ∧ u (Fin.last (n + 2)) = 2 then
           (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) • (1 : Ext2 R) else 0)) +
        (((if u (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init u) (Fin.init t) else 0) *
          (if Fin.init (Fin.init w) = Fin.init u ∧ u (Fin.last (n + 2)) = 2 then
            (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) • (1 : Ext2 R) else 0)) +
         ((if Fin.init (Fin.init u) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
           (((-1 : R) ^ (n + 2)) * wedgeCoeff R (u (Fin.last (n + 1)).castSucc) (u (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) *
          (if w (Fin.last (n + 3)) = u (Fin.last (n + 2)) then Bd_bar R (n + 1) (Fin.init w) (Fin.init u) else 0))) := by
      rw [Bd_bar_succ R n u t, Bd_bar_succ R (n + 1) w u, add_mul, mul_add, mul_add]; abel
    simp_rw [hexp, Finset.sum_add_distrib]
    have hPP : ∑ u : Fin (n + 3) → Fin 3,
        (if u (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init u) (Fin.init t) else 0) *
        (if w (Fin.last (n + 3)) = u (Fin.last (n + 2)) then Bd_bar R (n + 1) (Fin.init w) (Fin.init u) else 0) = 0 := by
      rw [sum_fin3_snoc]
      by_cases hwt : w (Fin.last (n + 3)) = t (Fin.last (n + 1))
      · have h1 (u₀ : Fin (n + 2) → Fin 3) : ∑ c : Fin 3,
            (if Fin.snoc (α := fun _ => Fin 3) u₀ c (Fin.last (n + 2)) = t (Fin.last (n + 1)) then
              Bd_bar R n (Fin.init (Fin.snoc (α := fun _ => Fin 3) u₀ c)) (Fin.init t) else 0) *
            (if w (Fin.last (n + 3)) = Fin.snoc (α := fun _ => Fin 3) u₀ c (Fin.last (n + 2)) then
              Bd_bar R (n + 1) (Fin.init w) (Fin.init (Fin.snoc (α := fun _ => Fin 3) u₀ c)) else 0) =
            Bd_bar R n u₀ (Fin.init t) * Bd_bar R (n + 1) (Fin.init w) u₀ := by
          rw [Finset.sum_eq_single (t (Fin.last (n + 1)))
            (fun c _ hc => by simp [Fin.snoc_last, hc]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [Fin.snoc_last, Fin.init_snoc, hwt]
        simp_rw [h1]; exact Bd_bar_comp n (Fin.init w) (Fin.init t)
      · exact Finset.sum_eq_zero fun u₀ _ => Finset.sum_eq_zero fun c _ => by
          by_cases hc : c = t (Fin.last (n + 1))
          · simp [Fin.snoc_last, hc, hwt]
          · simp [Fin.snoc_last, hc]
    have hTT : ∑ u : Fin (n + 3) → Fin 3,
        (if Fin.init (Fin.init u) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
          (((-1 : R) ^ (n + 2)) * wedgeCoeff R (u (Fin.last (n + 1)).castSucc) (u (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) *
        (if Fin.init (Fin.init w) = Fin.init u ∧ u (Fin.last (n + 2)) = 2 then
          (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) • (1 : Ext2 R) else 0) = 0 :=
      Finset.sum_eq_zero fun u _ => by
        split_ifs with h1 h2
        · have hwc : wedgeCoeff R (u (Fin.last (n + 1)).castSucc) 2 = 0 := by
            rcases u (Fin.last (n + 1)).castSucc with ⟨_ | _ | _ | _, _⟩ <;> first | omega | rfl
          rw [h2.2, hwc, mul_zero, zero_smul, zero_mul]
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
    have hPT : (∑ u : Fin (n + 3) → Fin 3,
        (if u (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init u) (Fin.init t) else 0) *
          (if Fin.init (Fin.init w) = Fin.init u ∧ u (Fin.last (n + 2)) = 2 then
            (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) • (1 : Ext2 R) else 0)) +
        (∑ u : Fin (n + 3) → Fin 3,
        (if Fin.init (Fin.init u) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
          (((-1 : R) ^ (n + 2)) * wedgeCoeff R (u (Fin.last (n + 1)).castSucc) (u (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) *
          (if w (Fin.last (n + 3)) = u (Fin.last (n + 2)) then Bd_bar R (n + 1) (Fin.init w) (Fin.init u) else 0)) = 0 := by
      by_cases ht : t (Fin.last (n + 1)) = 2
      · let u₂ : Fin (n + 3) → Fin 3 := Fin.snoc (Fin.init (Fin.init w)) (2 : Fin 3)
        have h1 : ∑ u : Fin (n + 3) → Fin 3,
            (if u (Fin.last (n + 2)) = t (Fin.last (n + 1)) then Bd_bar R n (Fin.init u) (Fin.init t) else 0) *
            (if Fin.init (Fin.init w) = Fin.init u ∧ u (Fin.last (n + 2)) = 2 then
              (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) • (1 : Ext2 R) else 0) =
            (((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) •
              Bd_bar R n (Fin.init (Fin.init w)) (Fin.init t) := by
          rw [Finset.sum_eq_single u₂ (fun u _ hu => by
            split_ifs with h1 h2
            · exfalso; apply hu; rw [← Fin.snoc_init_self u, h2.2, ← h2.1]
            · simp
            · simp
            · simp) (fun h => absurd (Finset.mem_univ _) h)]
          simp [u₂, ht, Ext2.mul_smul]
        have h2 : ∑ u : Fin (n + 3) → Fin 3,
            (if Fin.init (Fin.init u) = Fin.init t ∧ t (Fin.last (n + 1)) = 2 then
              (((-1 : R) ^ (n + 2)) * wedgeCoeff R (u (Fin.last (n + 1)).castSucc) (u (Fin.last (n + 2)))) • (1 : Ext2 R) else 0) *
            (if w (Fin.last (n + 3)) = u (Fin.last (n + 2)) then Bd_bar R (n + 1) (Fin.init w) (Fin.init u) else 0) =
            (((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3)))) •
              Bd_bar R n (Fin.init (Fin.init w)) (Fin.init t) := by
          rw [sum_fin3_snoc, sum_fin3_snoc, Finset.sum_eq_single (Fin.init t)
            (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [Fin.init_snoc, ha])
            (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_comm, Finset.sum_eq_single (w (Fin.last (n + 3)))
            (fun c _ hc => Finset.sum_eq_zero fun b _ => by simp [Fin.snoc_last, Ne.symm hc])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [Fin.init_snoc, ↓reduceIte, ht, and_self, Fin.snoc_last, Fin.snoc_castSucc, Bd_bar_succ]
          have hsub : ∀ b : Fin 3,
              (((-1 : R) ^ (n + 2)) * wedgeCoeff R b (w (Fin.last (n + 3)))) • (1 : Ext2 R) *
              ((if Fin.init w (Fin.last (n + 2)) = b then Bd_bar R n (Fin.init (Fin.init w)) (Fin.init t) else 0) +
               (if Fin.init (Fin.init (Fin.init w)) = Fin.init t ∧ b = 2 then
                 (((-1 : R) ^ (n + 2)) * wedgeCoeff R (Fin.init w (Fin.last (n + 1)).castSucc) (Fin.init w (Fin.last (n + 2)))) • (1 : Ext2 R) else 0)) =
              if Fin.init w (Fin.last (n + 2)) = b then
                (((-1 : R) ^ (n + 2)) * wedgeCoeff R b (w (Fin.last (n + 3)))) • Bd_bar R n (Fin.init (Fin.init w)) (Fin.init t) else 0 := fun b => by
            by_cases hb : b = 2
            · subst hb; have hwc : wedgeCoeff R 2 (w (Fin.last (n + 3))) = 0 := rfl; simp [hwc]
            · simp [hb, Ext2.smul_mul]
          simp_rw [hsub]
          rw [Finset.sum_eq_single (Fin.init w (Fin.last (n + 2)))
            (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [↓reduceIte]; rfl
        rw [h1, h2, ← add_smul, show ((-1 : R) ^ (n + 3)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3))) +
          ((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 2)).castSucc) (w (Fin.last (n + 3))) = 0 by ring, zero_smul]
      · rw [Finset.sum_eq_zero fun u _ => by split_ifs with h1 h2; exact absurd (h1.symm.trans h2.2) ht; simp; simp; simp,
            Finset.sum_eq_zero fun u _ => by simp [ht], add_zero]
    rw [hPP, hTT, zero_add, hPT, add_zero]
lemma Bd_comp_Bd : ∀ n : ℕ, (Bd R n).comp (Bd R (n + 1)) = HomGr.zero _ _
  | 0 => HomGr.ext fun w t => by
    simp only [HomGr.comp, HomGr.zero, Bd, mul_add, Finset.sum_add_distrib]
    have hsn : Fin.snoc (α := fun _ => Fin 3) Fin.elim0 (2 : Fin 3) 0 = 2 := Fin.snoc_last 2 _
    rw [Finset.sum_eq_single (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 (2 : Fin 3))
      (fun u _ hu => by
        have hne : u 0 ≠ 2 := fun h2 => hu (funext fun i => by fin_cases i; exact h2.trans hsn.symm)
        simp [Bd_bar, hne]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (Fin.init w)
      (fun u _ hu => by simp [Ne.symm hu]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [hsn, Bd_bar, ↓reduceIte, Ext2.smul_mul, Ext2.mul_smul, mul_one, smul_smul, neg_mul]
    rw [show ((-1 : R) ^ (0 + 2) * (-1 : R)) = -1 by ring, show -(wedgeCoeff R (w 0) (w 1) * (-1 : R)) = wedgeCoeff R (w 0) (w 1) by ring]
    change (wedgeCoeff R (w 0) (w 1)) • Ext2.eω + (-1 : R) • (symExt2 R (w 0) * symExt2 R (w 1)) = 0
    rcases w 0 with ⟨_ | _ | _ | _, _⟩ <;> rcases w 1 with ⟨_ | _ | _ | _, _⟩ <;>
      first | omega | (ext <;> simp [wedgeCoeff, symExt2, Ext2.e0, Ext2.e1, Ext2.eω])
  | n + 1 => HomGr.ext fun w t => by
    simp only [HomGr.comp, HomGr.zero, Bd, add_mul, mul_add, Finset.sum_add_distrib]
    rw [Bd_bar_comp R n w t, zero_add]
    have hRR : ∑ u : Fin (n + 2) → Fin 3,
        (if Fin.init u = t then ((-1 : R) ^ (n + 2)) • symExt2 R (u (Fin.last (n + 1))) else 0) *
        (if Fin.init w = u then ((-1 : R) ^ (n + 3)) • symExt2 R (w (Fin.last (n + 2))) else 0) =
        if Fin.init (Fin.init w) = t then
          (-1 : R) • (symExt2 R (w (Fin.last (n + 1)).castSucc) * symExt2 R (w (Fin.last (n + 2)))) else 0 := by
      rw [Finset.sum_eq_single (Fin.init w) (fun u _ hu => by simp [Ne.symm hu]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      by_cases hi : Fin.init (Fin.init w) = t
      · simp only [hi, ↓reduceIte]
        rw [Ext2.smul_mul, Ext2.mul_smul, smul_smul, show ((-1 : R) ^ (n + 2)) * ((-1 : R) ^ (n + 3)) = -1 by
          rw [← pow_add, show (n + 2) + (n + 3) = 2 * (n + 2) + 1 by omega, pow_succ, pow_mul]; simp]; rfl
      · simp only [hi, ↓reduceIte, zero_mul]
    have hRB : ∑ u : Fin (n + 2) → Fin 3,
        (if Fin.init u = t then ((-1 : R) ^ (n + 2)) • symExt2 R (u (Fin.last (n + 1))) else 0) * Bd_bar R (n + 1) w u =
        ((-1 : R) ^ (n + 2)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t) +
        if Fin.init (Fin.init w) = t then
          (wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • Ext2.eω else 0 := by
      rw [sum_fin3_snoc, Finset.sum_eq_single t (fun u₀ _ hu => Finset.sum_eq_zero fun c _ => by simp [Fin.init_snoc, hu])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Fin.init_snoc, ↓reduceIte, Fin.snoc_last, Bd_bar_succ, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (w (Fin.last (n + 2))) (fun c _ hc => by simp [Ne.symm hc])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [Ext2.smul_mul]
      · rw [Finset.sum_eq_single (2 : Fin 3) (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [and_true]
        by_cases hi : Fin.init (Fin.init w) = t
        · simp only [hi, ↓reduceIte, Ext2.mul_smul, mul_one, smul_smul]
          rw [show ((-1 : R) ^ (n + 2)) * wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2))) * ((-1 : R) ^ (n + 2)) =
            wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2))) by
              rw [mul_comm _ ((-1 : R) ^ (n + 2)), ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp]; rfl
        · simp only [hi, ↓reduceIte, mul_zero]
    have hBR : ∑ u : Fin (n + 2) → Fin 3,
        Bd_bar R n u t * (if Fin.init w = u then ((-1 : R) ^ (n + 3)) • symExt2 R (w (Fin.last (n + 2))) else 0) =
        ((-1 : R) ^ (n + 3)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t) := by
      rw [Finset.sum_eq_single (Fin.init w) (fun u _ hu => by simp [Ne.symm hu]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, Ext2.mul_smul]; congr 1
      have h0 := (Bd_bar_isDeg R n (Fin.init w) t).1
      ext <;> simp [h0.1, h0.2.1, h0.2.2, mul_comm]
    rw [hBR, hRB, hRR]
    have h1 : ((-1 : R) ^ (n + 3)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t) +
        ((-1 : R) ^ (n + 2)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t) = 0 := by
      rw [← add_smul, show (-1 : R) ^ (n + 3) + (-1 : R) ^ (n + 2) = 0 by ring, zero_smul]
    have h2 : (if Fin.init (Fin.init w) = t then (wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • Ext2.eω else 0) +
        (if Fin.init (Fin.init w) = t then (-1 : R) • (symExt2 R (w (Fin.last (n + 1)).castSucc) * symExt2 R (w (Fin.last (n + 2)))) else 0) = 0 := by
      split_ifs
      · rcases w (Fin.last (n + 1)).castSucc with ⟨_ | _ | _ | _, _⟩ <;> rcases w (Fin.last (n + 2)) with ⟨_ | _ | _ | _, _⟩ <;>
          first | omega | (ext <;> simp [wedgeCoeff, symExt2, Ext2.e0, Ext2.e1, Ext2.eω])
      · exact add_zero 0
    calc _ = (((-1 : R) ^ (n + 3)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t) +
              ((-1 : R) ^ (n + 2)) • (symExt2 R (w (Fin.last (n + 2))) * Bd_bar R n (Fin.init w) t)) +
             ((if Fin.init (Fin.init w) = t then (wedgeCoeff R (w (Fin.last (n + 1)).castSucc) (w (Fin.last (n + 2)))) • Ext2.eω else 0) +
              (if Fin.init (Fin.init w) = t then (-1 : R) • (symExt2 R (w (Fin.last (n + 1)).castSucc) * symExt2 R (w (Fin.last (n + 2)))) else 0)) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
end BResolution
end Lib.General.Algebra.Determinantal
