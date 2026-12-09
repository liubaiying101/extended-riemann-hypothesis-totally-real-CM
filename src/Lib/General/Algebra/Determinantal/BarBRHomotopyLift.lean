module

public import Lib.General.Algebra.Determinantal.BarBRHomotopyRes
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Contracting Homotopy `sB` and Inductive Chain-Homotopy Lifting

Constructs the contracting homotopy `sB` for the pure-`Ext2` bar resolution `Bd` and lifts the
mutually inverse graded chain maps (`liftF`, `liftG`) and chain homotopies (`liftH`, `liftK`).
-/

@[expose] public section

namespace Lib.General.Algebra.Determinantal

universe u

section BHomotopy

variable (R : Type u) [CommRing R]

def ext2Proj : Fin 3 → Ext2 R → Ext2 R | 0, p => ⟨p.c10, 0, 0, 0⟩ | 1, p => ⟨p.c11, 0, 0, 0⟩ | 2, p => ⟨p.c2, 0, 0, 0⟩

lemma ext2Proj_add (c : Fin 3) (a b : Ext2 R) : ext2Proj R c (a + b) = ext2Proj R c a + ext2Proj R c b := by fin_cases c <;> ext <;> simp [ext2Proj]
lemma ext2Proj_smul (c : Fin 3) (r : R) (a : Ext2 R) : ext2Proj R c (r • a) = r • ext2Proj R c a := by fin_cases c <;> ext <;> simp [ext2Proj]
lemma ext2Proj_sum {ι : Type*} (c : Fin 3) (s : Finset ι) (f : ι → Ext2 R) : ext2Proj R c (∑ i ∈ s, f i) = ∑ i ∈ s, ext2Proj R c (f i) := by
  classical induction s using Finset.induction_on with | empty => fin_cases c <;> rfl | insert _ _ ha ih => rw [Finset.sum_insert ha, ext2Proj_add, ih, Finset.sum_insert ha]
lemma ext2Proj_mul_deg0 (c : Fin 3) {a : Ext2 R} (ha : a.IsDeg 0) (b : Ext2 R) : a * ext2Proj R c b = ext2Proj R c (a * b) := by
  fin_cases c <;> ext <;> simp [ext2Proj, ha.1, ha.2.1, ha.2.2]

def sB (n : ℕ) (x : (Fin n → Fin 3) → Ext2 R) (w : Fin (n + 1) → Fin 3) : Ext2 R :=
  ((-1 : R) ^ (n + 1)) • ext2Proj R (w (Fin.last n)) (x (Fin.init w))

lemma sB_zero (n : ℕ) : sB R n 0 = 0 := funext fun u => by
  simp only [sB, Pi.zero_apply]; generalize u (Fin.last n) = c; fin_cases c <;> (ext <;> simp [ext2Proj])

lemma sB_homog {n m : ℕ} {x : (Fin n → Fin 3) → Ext2 R} (hx : IsHomog (Bw n) m x) :
    IsHomog (Bw (n + 1)) m (sB R n x) := fun w => by
  dsimp only [IsHomog] at hx ⊢
  have hi := hx (Fin.init w); simp only [sB]
  rw [show Bw (n + 1) w = Bw n (Fin.init w) + ((symShape (w (Fin.last n))).val + 1) from rfl]
  generalize w (Fin.last n) = c
  by_cases h1 : Bw n (Fin.init w) + ((symShape c).val + 1) ≤ m
  · simp only [h1, ↓reduceIte]
    have hle : Bw n (Fin.init w) ≤ m := by omega
    simp only [hle, ↓reduceIte] at hi
    refine Ext2.isDeg_smul _ ?_
    fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rcases hd : m - Bw n (Fin.init w) with _ | _ | _ | d
      · dsimp [symShape] at h1; omega
      · rw [show m - (Bw n (Fin.init w) + ((symShape 0).val + 1)) = 0 by dsimp [symShape]; omega]
        simp [ext2Proj, Ext2.IsDeg]
      · rw [hd] at hi; simp only [Ext2.IsDeg] at hi
        rw [show ext2Proj R 0 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.2.1]]; exact Ext2.isDeg_zero _
      · rw [hd] at hi; simp only [Ext2.IsDeg] at hi
        rw [hi, show ext2Proj R 0 (0 : Ext2 R) = 0 by rfl]; exact Ext2.isDeg_zero _
    · rcases hd : m - Bw n (Fin.init w) with _ | _ | _ | d
      · dsimp [symShape] at h1; omega
      · rw [show m - (Bw n (Fin.init w) + ((symShape 1).val + 1)) = 0 by dsimp [symShape]; omega]
        simp [ext2Proj, Ext2.IsDeg]
      · rw [hd] at hi; simp only [Ext2.IsDeg] at hi
        rw [show ext2Proj R 1 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.2.2]]; exact Ext2.isDeg_zero _
      · rw [hd] at hi; simp only [Ext2.IsDeg] at hi
        rw [hi, show ext2Proj R 1 (0 : Ext2 R) = 0 by rfl]; exact Ext2.isDeg_zero _
    · rcases hd : m - Bw n (Fin.init w) with _ | _ | _ | d
      · dsimp [symShape] at h1; omega
      · dsimp [symShape] at h1; omega
      · rw [show m - (Bw n (Fin.init w) + ((symShape 2).val + 1)) = 0 by dsimp [symShape]; omega]
        simp [ext2Proj, Ext2.IsDeg]
      · rw [hd] at hi; simp only [Ext2.IsDeg] at hi
        rw [hi, show ext2Proj R 2 (0 : Ext2 R) = 0 by rfl]; exact Ext2.isDeg_zero _
  · simp only [h1, ↓reduceIte]
    by_cases hle : Bw n (Fin.init w) ≤ m
    · simp only [hle, ↓reduceIte] at hi
      fin_cases c <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 ⊢
      · rw [show m = Bw n (Fin.init w) by dsimp [symShape] at h1; omega, Nat.sub_self] at hi
        simp only [Ext2.IsDeg] at hi
        rw [show ext2Proj R 0 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.1], smul_zero]
      · rw [show m = Bw n (Fin.init w) by dsimp [symShape] at h1; omega, Nat.sub_self] at hi
        simp only [Ext2.IsDeg] at hi
        rw [show ext2Proj R 1 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.2.1], smul_zero]
      · rcases (show m - Bw n (Fin.init w) = 0 ∨ m - Bw n (Fin.init w) = 1 by dsimp [symShape] at h1; omega) with h0 | h1'
        · rw [h0] at hi; simp only [Ext2.IsDeg] at hi
          rw [show ext2Proj R 2 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.2.2], smul_zero]
        · rw [h1'] at hi; simp only [Ext2.IsDeg] at hi
          rw [show ext2Proj R 2 (x (Fin.init w)) = 0 by ext <;> simp [ext2Proj, hi.2], smul_zero]
    · simp only [hle, ↓reduceIte] at hi
      rw [hi]; fin_cases c <;> (ext <;> simp [ext2Proj])

lemma sum_symExt2_proj (p : Ext2 R) : ∑ c : Fin 3, symExt2 R c * ext2Proj R c p = ⟨0, p.c10, p.c11, p.c2⟩ := by
  rw [Fin.sum_univ_three]; ext <;> simp [symExt2, ext2Proj, Ext2.e0, Ext2.e1, Ext2.eω]

private lemma fin0_univ : (Finset.univ : Finset (Fin 0 → Fin 3)) = {Fin.elim0} := by
  ext u; simp [eq_iff_true_of_subsingleton]

private lemma snoc_elim0_zero (c : Fin 3) : Fin.snoc (α := fun _ => Fin 3) Fin.elim0 c 0 = c := by
  rw [← Fin.last_zero, Fin.snoc_last]

lemma Bd_sB_zero (x : (Fin 0 → Fin 3) → Ext2 R) (h0 : (x Fin.elim0).c0 = 0) : (Bd R 0).apply (sB R 0 x) = x := funext fun t => by
  have ht : t = Fin.elim0 := Subsingleton.elim _ _; subst ht
  simp only [HomGr.apply, Bd, sB]; rw [sum_fin3_snoc, fin0_univ, Finset.sum_singleton]
  have hterm (c : Fin 3) : ((-1 : R) • symExt2 R (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 c 0)) *
      ((-1 : R) ^ (0 + 1) • ext2Proj R (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 c (Fin.last 0))
        (x (Fin.init (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 c)))) =
      symExt2 R c * ext2Proj R c (x Fin.elim0) := by
    rw [Fin.init_snoc, Fin.last_zero, snoc_elim0_zero, Ext2.smul_mul, Ext2.mul_smul, smul_smul]; simp
  simp_rw [hterm, sum_symExt2_proj]; ext <;> simp [h0]

lemma Bd_sB_add_sB_Bd (n : ℕ) (x : (Fin (n + 1) → Fin 3) → Ext2 R) :
    (Bd R (n + 1)).apply (sB R (n + 1) x) + sB R n ((Bd R n).apply x) = x := funext fun t => by
  have hsplit : (Bd R (n + 1)).apply (sB R (n + 1) x) t =
      (∑ w : Fin (n + 2) → Fin 3, Bd_bar R n w t * sB R (n + 1) x w) +
      (∑ w : Fin (n + 2) → Fin 3, (if Fin.init w = t then ((-1 : R) ^ (n + 2)) • symExt2 R (w (Fin.last (n + 1))) else 0) * sB R (n + 1) x w) := by
    simp only [HomGr.apply, Bd, add_mul, Finset.sum_add_distrib]
  simp only [Pi.add_apply, hsplit]
  have hright : ∑ w : Fin (n + 2) → Fin 3,
      (if Fin.init w = t then ((-1 : R) ^ (n + 2)) • symExt2 R (w (Fin.last (n + 1))) else 0) * sB R (n + 1) x w =
      ⟨0, (x t).c10, (x t).c11, (x t).c2⟩ := by
    rw [sum_fin3_snoc, Finset.sum_eq_single t (fun w₀ _ hw₀ => Finset.sum_eq_zero fun c _ => by simp [Fin.init_snoc, hw₀])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.init_snoc, ↓reduceIte, Fin.snoc_last, sB]
    have hterm (c : Fin 3) : (((-1 : R) ^ (n + 2)) • symExt2 R c) * (((-1 : R) ^ (n + 2)) • ext2Proj R c (x t)) = symExt2 R c * ext2Proj R c (x t) := by
      rw [Ext2.smul_mul, Ext2.mul_smul, smul_smul, show ((-1 : R) ^ (n + 2)) * ((-1 : R) ^ (n + 2)) = 1 by rw [← pow_add, ← two_mul, pow_mul]; simp, one_smul]
    simp_rw [hterm]; exact sum_symExt2_proj R (x t)
  rw [hright]
  cases n with
  | zero =>
    have hbar : ∑ w : Fin 2 → Fin 3, Bd_bar R 0 w t * sB R 1 x w =
        if t 0 = 2 then ⟨(x (Fin.snoc Fin.elim0 1)).c10 - (x (Fin.snoc Fin.elim0 0)).c11, 0, 0, 0⟩ else 0 := by
      dsimp only [Bd_bar]; split_ifs with ht
      · rw [sum_fin3_snoc, sum_fin3_snoc, fin0_univ, Finset.sum_singleton]
        simp_rw [Fin.sum_univ_three]
        have hev0 (a b : Fin 3) : Fin.snoc (α := fun _ => Fin 3) (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 a) b 0 = a := by
          rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc, snoc_elim0_zero]
        have hev1 (a b : Fin 3) : Fin.snoc (α := fun _ => Fin 3) (Fin.snoc (α := fun _ => Fin 3) Fin.elim0 a) b 1 = b := by
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
        simp only [sB, Fin.init_snoc, show Fin.last 1 = (1 : Fin 2) from rfl, hev0, hev1,
          wedgeCoeff, neg_zero, zero_smul, zero_mul, add_zero, zero_add, neg_neg,
          one_smul, one_mul, neg_smul]
        ext <;> simp [ext2Proj]; ring
      · exact Finset.sum_eq_zero fun _ _ => zero_mul _
    have hsB : sB R 0 ((Bd R 0).apply x) t =
        (if t 0 = 2 then ⟨(x (Fin.snoc Fin.elim0 0)).c11 - (x (Fin.snoc Fin.elim0 1)).c10, 0, 0, 0⟩ else 0) + ⟨(x t).c0, 0, 0, 0⟩ := by
      simp only [sB, HomGr.apply, Bd, Fin.last_zero]; rw [sum_fin3_snoc, fin0_univ, Finset.sum_singleton, Fin.sum_univ_three]
      rw [show t = Fin.snoc (α := fun _ => Fin 3) Fin.elim0 (t 0) from funext fun i => by fin_cases i; exact (snoc_elim0_zero (t 0)).symm]
      simp only [snoc_elim0_zero]
      generalize t 0 = c
      fin_cases c
      · ext <;> simp [ext2Proj, symExt2, Ext2.e0, Ext2.e1, Ext2.eω]
      · ext <;> simp [ext2Proj, symExt2, Ext2.e0, Ext2.e1, Ext2.eω]
      · ext <;> simp [ext2Proj, symExt2, Ext2.e0, Ext2.e1, Ext2.eω]; ring
    rw [hbar, hsB]; split_ifs
    · ext <;> simp; ring
    · ext <;> simp
  | succ m =>
    have hbar : ∑ w : Fin (m + 3) → Fin 3, Bd_bar R (m + 1) w t * sB R (m + 2) x w =
        ((-1 : R) ^ (m + 3)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀ : Fin (m + 2) → Fin 3, Bd_bar R m w₀ (Fin.init t) * x w₀) +
        (if t (Fin.last (m + 1)) = 2 then ⟨(x (Fin.snoc (Fin.init t) 1)).c10 - (x (Fin.snoc (Fin.init t) 0)).c11, 0, 0, 0⟩ else 0) := by
      have hstep (w : Fin (m + 3) → Fin 3) : Bd_bar R (m + 1) w t =
          (if w (Fin.last (m + 2)) = t (Fin.last (m + 1)) then Bd_bar R m (Fin.init w) (Fin.init t) else 0) +
          (if Fin.init (Fin.init w) = Fin.init t ∧ t (Fin.last (m + 1)) = 2 then
            (((-1 : R) ^ (m + 2)) * wedgeCoeff R (w (Fin.last (m + 1)).castSucc) (w (Fin.last (m + 2)))) • (1 : Ext2 R) else 0) := rfl
      simp_rw [hstep, add_mul, Finset.sum_add_distrib]; congr 1
      · rw [sum_fin3_snoc, ext2Proj_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun w₀ _ => ?_
        rw [Finset.sum_eq_single (t (Fin.last (m + 1))) (fun c _ hc => by simp [Fin.snoc_last, hc]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Fin.snoc_last, ↓reduceIte, Fin.init_snoc, sB, Ext2.mul_smul]; congr 1
        exact ext2Proj_mul_deg0 R _ (Bd_bar_isDeg R m w₀ (Fin.init t)).1 (x w₀)
      · split_ifs with ht
        · rw [sum_fin3_snoc, sum_fin3_snoc, Finset.sum_eq_single (Fin.init t) (fun w0 _ hw0 => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [Fin.init_snoc, hw0]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [Fin.init_snoc, ↓reduceIte, ht, and_self, sB, Fin.snoc_last, Fin.snoc_castSucc]; simp_rw [Fin.sum_univ_three]
          have hsign : ((-1 : R) ^ (m + 2)) * ((-1 : R) ^ (m + 3)) = -1 := by rw [← pow_add, show (m + 2) + (m + 3) = 2 * (m + 2) + 1 by omega, pow_succ, pow_mul]; simp
          simp only [wedgeCoeff, mul_zero, zero_smul, zero_mul, add_zero, zero_add, mul_one, mul_neg, Ext2.smul_mul, Ext2.mul_smul, smul_smul, neg_mul, one_mul, neg_smul]
          ext <;> simp [ext2Proj, mul_comm _ ((-1 : R) ^ (m + 2)), hsign]; ring
        · exact Finset.sum_eq_zero fun _ _ => by simp [ht]
    have hsB : sB R (m + 1) ((Bd R (m + 1)).apply x) t =
        ((-1 : R) ^ (m + 2)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀ : Fin (m + 2) → Fin 3, Bd_bar R m w₀ (Fin.init t) * x w₀) +
        (if t (Fin.last (m + 1)) = 2 then ⟨(x (Fin.snoc (Fin.init t) 0)).c11 - (x (Fin.snoc (Fin.init t) 1)).c10, 0, 0, 0⟩ else 0) + ⟨(x t).c0, 0, 0, 0⟩ := by
      simp only [sB, HomGr.apply, Bd, add_mul, Finset.sum_add_distrib, ext2Proj_add, smul_add, add_assoc]; congr 1
      have hR : ∑ w₀ : Fin (m + 2) → Fin 3, (if Fin.init w₀ = Fin.init t then ((-1 : R) ^ (m + 2)) • symExt2 R (w₀ (Fin.last (m + 1))) else 0) * x w₀ =
          ((-1 : R) ^ (m + 2)) • (Ext2.e0 * x (Fin.snoc (Fin.init t) 0) + Ext2.e1 * x (Fin.snoc (Fin.init t) 1) + Ext2.eω * x (Fin.snoc (Fin.init t) 2)) := by
        rw [sum_fin3_snoc, Finset.sum_eq_single (Fin.init t) (fun u _ hu => Finset.sum_eq_zero fun c _ => by simp [Fin.init_snoc, hu]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [Fin.init_snoc, ↓reduceIte, Fin.snoc_last, Fin.sum_univ_three, Ext2.smul_mul, smul_add]; rfl
      rw [hR, ext2Proj_smul, smul_smul, show ((-1 : R) ^ (m + 2)) * ((-1 : R) ^ (m + 2)) = 1 by rw [← pow_add, ← two_mul, pow_mul]; simp, one_smul]
      conv_rhs => rw [(Fin.snoc_init_self t).symm]
      generalize t (Fin.last (m + 1)) = c
      fin_cases c
      · ext <;> simp [ext2Proj, Ext2.e0, Ext2.e1, Ext2.eω]
      · ext <;> simp [ext2Proj, Ext2.e0, Ext2.e1, Ext2.eω]
      · ext <;> simp [ext2Proj, Ext2.e0, Ext2.e1, Ext2.eω]; ring
    have hsum_bar : ((-1 : R) ^ (m + 3)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀, Bd_bar R m w₀ (Fin.init t) * x w₀) +
        ((-1 : R) ^ (m + 2)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀, Bd_bar R m w₀ (Fin.init t) * x w₀) = 0 := by
      rw [← add_smul, show ((-1 : R) ^ (m + 3)) + ((-1 : R) ^ (m + 2)) = 0 by ring, zero_smul]
    rw [hbar, hsB]; split_ifs <;>
      · calc _ = (((-1 : R) ^ (m + 3)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀, Bd_bar R m w₀ (Fin.init t) * x w₀) +
              ((-1 : R) ^ (m + 2)) • ext2Proj R (t (Fin.last (m + 1))) (∑ w₀, Bd_bar R m w₀ (Fin.init t) * x w₀)) + x t := by ext <;> simp <;> ring
          _ = x t := by rw [hsum_bar, zero_add]

end BHomotopy

section InductiveLifting

variable (R : Type u) [CommRing R]

def liftF : ∀ n : ℕ, HomGr R (Kw n) (Bw n)
  | 0 => { mat := fun _ _ => 1, homog := fun _ _ => by simp [Kw, Bw, Ext2.IsDeg] }
  | n + 1 => { mat := fun i => sB R n ((liftF n).apply ((Kd R n).mat i)), homog := fun i => sB_homog R ((liftF n).apply_homog ((Kd R n).homog i)) }

def liftG : ∀ n : ℕ, HomGr R (Bw n) (Kw n)
  | 0 => { mat := fun _ _ => 1, homog := fun _ _ => by simp [Kw, Bw, Ext2.IsDeg] }
  | n + 1 => { mat := fun w => sK R n ((liftG n).apply ((Bd R n).mat w)), homog := fun w => sK_homog R ((liftG n).apply_homog ((Bd R n).homog w)) }

lemma liftF_comm : ∀ n : ℕ, (Bd R n).comp (liftF R (n + 1)) = (liftF R n).comp (Kd R n)
  | 0 => HomGr.ext fun i t => congrFun (Bd_sB_zero R ((liftF R 0).apply ((Kd R 0).mat i)) (by
      simp only [HomGr.apply, liftF, Kd, one_mul]
      rw [Ext2.c0_sum]; refine Finset.sum_eq_zero fun a _ => by simp only [Ext2.c0_add]; split_ifs <;> simp [Ext2.e0, Ext2.e1])) t
  | n + 1 => HomGr.ext fun i t => by
    have h := congrFun (Bd_sB_add_sB_Bd R n ((liftF R (n + 1)).apply ((Kd R (n + 1)).mat i))) t
    have h0 : (Bd R n).apply ((liftF R (n + 1)).apply ((Kd R (n + 1)).mat i)) = 0 := by
      rw [← HomGr.apply_comp, liftF_comm n]
      funext u
      change (((liftF R n).comp (Kd R n)).comp (Kd R (n + 1))).mat i u = 0
      rw [← HomGr.comp_assoc, Kd_comp_Kd, HomGr.comp_zero]; rfl
    rw [h0, sB_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h; exact h

lemma liftG_comm : ∀ n : ℕ, (Kd R n).comp (liftG R (n + 1)) = (liftG R n).comp (Bd R n)
  | 0 => HomGr.ext fun w j => congrFun (Kd_sK_zero R ((liftG R 0).apply ((Bd R 0).mat w)) (by
      simp only [HomGr.apply, liftG, Bd, one_mul, Finset.univ_unique, Finset.sum_singleton]
      generalize w 0 = c; fin_cases c <;> simp [symExt2, Ext2.e0, Ext2.e1, Ext2.eω])) j
  | n + 1 => HomGr.ext fun w j => by
    have h := congrFun (Kd_sK_add_sK_Kd R n ((liftG R (n + 1)).apply ((Bd R (n + 1)).mat w))) j
    have h0 : (Kd R n).apply ((liftG R (n + 1)).apply ((Bd R (n + 1)).mat w)) = 0 := by
      rw [← HomGr.apply_comp, liftG_comm n]
      funext u
      change (((liftG R n).comp (Bd R n)).comp (Bd R (n + 1))).mat w u = 0
      rw [← HomGr.comp_assoc, Bd_comp_Bd, HomGr.comp_zero]; rfl
    rw [h0, sK_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h; exact h

def liftH : ∀ n : ℕ, HomGr R (Bw n) (Bw (n + 1))
  | 0 => HomGr.zero _ _
  | n + 1 =>
      let rem := ((HomGr.id (Bw (n + 1))).sub ((liftF R (n + 1)).comp (liftG R (n + 1)))).sub ((liftH n).comp (Bd R n))
      { mat := fun w => sB R (n + 1) (rem.mat w), homog := fun w => sB_homog R (rem.homog w) }

def liftK : ∀ n : ℕ, HomGr R (Kw n) (Kw (n + 1))
  | 0 => HomGr.zero _ _
  | n + 1 =>
      let rem := ((HomGr.id (Kw (n + 1))).sub ((liftG R (n + 1)).comp (liftF R (n + 1)))).sub ((liftK n).comp (Kd R n))
      { mat := fun i => sK R (n + 1) (rem.mat i), homog := fun i => sK_homog R (rem.homog i) }

lemma liftF_comp_liftG_zero : (liftF R 0).comp (liftG R 0) = HomGr.id (Bw 0) :=
  HomGr.ext fun w t => by cases Subsingleton.elim w t; simp [HomGr.comp, HomGr.id, liftF, liftG]

lemma liftG_comp_liftF_zero : (liftG R 0).comp (liftF R 0) = HomGr.id (Kw 0) :=
  HomGr.ext fun i j => by fin_cases i; fin_cases j; simp [HomGr.comp, HomGr.id, liftF, liftG]

lemma liftH_spec : ∀ n : ℕ,
    ((Bd R (n + 1)).comp (liftH R (n + 1))).add ((liftH R n).comp (Bd R n)) =
      (HomGr.id (Bw (n + 1))).sub ((liftF R (n + 1)).comp (liftG R (n + 1)))
  | 0 => HomGr.ext fun w t => by
    set rem := ((HomGr.id (Bw 1)).sub ((liftF R 1).comp (liftG R 1))).sub ((liftH R 0).comp (Bd R 0))
    have hrem : (Bd R 0).comp rem = HomGr.zero _ _ := by
      simp only [rem, liftH, HomGr.zero_comp, HomGr.sub_zero, HomGr.comp_sub, HomGr.comp_id]
      rw [HomGr.comp_assoc, liftF_comm R 0, ← HomGr.comp_assoc, liftG_comm R 0, HomGr.comp_assoc,
        liftF_comp_liftG_zero, HomGr.id_comp, HomGr.sub_self]
    have h := congrFun (Bd_sB_add_sB_Bd R 0 (rem.mat w)) t
    have h0 : (Bd R 0).apply (rem.mat w) = 0 := funext fun u => congrArg (fun M => M.mat w u) hrem
    rw [h0, sB_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h
    show ((Bd R 1).apply (sB R 1 (rem.mat w)) t) + ((liftH R 0).comp (Bd R 0)).mat w t =
      ((HomGr.id (Bw 1)).sub ((liftF R 1).comp (liftG R 1))).mat w t
    rw [h]; simp [rem, HomGr.sub]
  | n + 1 => HomGr.ext fun w t => by
    set rem := ((HomGr.id (Bw (n + 2))).sub ((liftF R (n + 2)).comp (liftG R (n + 2)))).sub ((liftH R (n + 1)).comp (Bd R (n + 1)))
    have hrem : (Bd R (n + 1)).comp rem = HomGr.zero _ _ := by
      have hH := congrArg (fun M => M.comp (Bd R (n + 1))) (liftH_spec n)
      rw [HomGr.add_comp, ← HomGr.comp_assoc (liftH R n), Bd_comp_Bd, HomGr.comp_zero, HomGr.add_zero,
        HomGr.sub_comp, HomGr.id_comp] at hH
      simp only [rem, HomGr.comp_sub, HomGr.comp_id, HomGr.comp_assoc]
      rw [liftF_comm R (n + 1), ← HomGr.comp_assoc, liftG_comm R (n + 1), HomGr.comp_assoc, hH, HomGr.sub_self]
    have h := congrFun (Bd_sB_add_sB_Bd R (n + 1) (rem.mat w)) t
    have h0 : (Bd R (n + 1)).apply (rem.mat w) = 0 := funext fun u => congrArg (fun M => M.mat w u) hrem
    rw [h0, sB_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h
    show ((Bd R (n + 2)).apply (sB R (n + 2) (rem.mat w)) t) + ((liftH R (n + 1)).comp (Bd R (n + 1))).mat w t =
      ((HomGr.id (Bw (n + 2))).sub ((liftF R (n + 2)).comp (liftG R (n + 2)))).mat w t
    rw [h]; simp [rem, HomGr.sub]

lemma liftK_spec : ∀ n : ℕ,
    ((Kd R (n + 1)).comp (liftK R (n + 1))).add ((liftK R n).comp (Kd R n)) =
      (HomGr.id (Kw (n + 1))).sub ((liftG R (n + 1)).comp (liftF R (n + 1)))
  | 0 => HomGr.ext fun i j => by
    set rem := ((HomGr.id (Kw 1)).sub ((liftG R 1).comp (liftF R 1))).sub ((liftK R 0).comp (Kd R 0))
    have hrem : (Kd R 0).comp rem = HomGr.zero _ _ := by
      simp only [rem, liftK, HomGr.zero_comp, HomGr.sub_zero, HomGr.comp_sub, HomGr.comp_id]
      rw [HomGr.comp_assoc, liftG_comm R 0, ← HomGr.comp_assoc, liftF_comm R 0, HomGr.comp_assoc,
        liftG_comp_liftF_zero, HomGr.id_comp, HomGr.sub_self]
    have h := congrFun (Kd_sK_add_sK_Kd R 0 (rem.mat i)) j
    have h0 : (Kd R 0).apply (rem.mat i) = 0 := funext fun u => congrArg (fun M => M.mat i u) hrem
    rw [h0, sK_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h
    show ((Kd R 1).apply (sK R 1 (rem.mat i)) j) + ((liftK R 0).comp (Kd R 0)).mat i j =
      ((HomGr.id (Kw 1)).sub ((liftG R 1).comp (liftF R 1))).mat i j
    rw [h]; simp [rem, HomGr.sub]
  | n + 1 => HomGr.ext fun i j => by
    set rem := ((HomGr.id (Kw (n + 2))).sub ((liftG R (n + 2)).comp (liftF R (n + 2)))).sub ((liftK R (n + 1)).comp (Kd R (n + 1)))
    have hrem : (Kd R (n + 1)).comp rem = HomGr.zero _ _ := by
      have hK := congrArg (fun M => M.comp (Kd R (n + 1))) (liftK_spec n)
      rw [HomGr.add_comp, ← HomGr.comp_assoc (liftK R n), Kd_comp_Kd, HomGr.comp_zero, HomGr.add_zero,
        HomGr.sub_comp, HomGr.id_comp] at hK
      simp only [rem, HomGr.comp_sub, HomGr.comp_id, HomGr.comp_assoc]
      rw [liftG_comm R (n + 1), ← HomGr.comp_assoc, liftF_comm R (n + 1), HomGr.comp_assoc, hK, HomGr.sub_self]
    have h := congrFun (Kd_sK_add_sK_Kd R (n + 1) (rem.mat i)) j
    have h0 : (Kd R (n + 1)).apply (rem.mat i) = 0 := funext fun u => congrArg (fun M => M.mat i u) hrem
    rw [h0, sK_zero, Pi.add_apply, Pi.zero_apply, add_zero] at h
    show ((Kd R (n + 2)).apply (sK R (n + 2) (rem.mat i)) j) + ((liftK R (n + 1)).comp (Kd R (n + 1))).mat i j =
      ((HomGr.id (Kw (n + 2))).sub ((liftG R (n + 2)).comp (liftF R (n + 2)))).mat i j
    rw [h]; simp [rem, HomGr.sub]

end InductiveLifting

end Lib.General.Algebra.Determinantal
