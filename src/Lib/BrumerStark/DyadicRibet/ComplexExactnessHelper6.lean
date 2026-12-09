module

public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper5
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum

/-!
# Helper part 6 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma tensorChainComplex_exactAt_of_right_exact {R : Type} [CommRing R]
    (P Q : ChainComplex (ModuleCat.{0} R) ℕ)
    {M : Type} [AddCommGroup M] [Module R M]
    (π : Q.X 0 →ₗ[R] M)
    (hπ_surj : Function.Surjective π)
    (hπ_exact : Function.Exact (Q.d 1 0).hom π)
    (hPflat : ∀ p, Module.Flat R (P.X p))
    (hQex : ∀ q, Q.ExactAt (q + 1))
    {n : ℕ}
    (hPM : Function.Exact ((P.d (n + 2) (n + 1)).hom.rTensor M)
      ((P.d (n + 1) n).hom.rTensor M)) :
    (tensorChainComplex R P Q).ExactAt (n + 1) := by
  rw [chainComplex_exactAt_iff_exact]
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have htop : ∃ ztop : (tensorChainComplex R P Q).X (n + 2),
        (x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom ztop) ⟨n + 1, by omega⟩ = 0 := by
      have hd0 := tensorChainComplex_d_hom_eq_zero R P Q n x hx ⟨n, by omega⟩
      dsimp only [Fin.val_mk] at hd0
      have h00 : n + 1 - (n + 1) = 0 := by omega
      have h10 : n + 1 - n = 1 := by omega
      have hnn : n - n = 0 := by omega
      have hmap := congrArg ((π.lTensor (P.X n)).comp
        (TensorProduct.map LinearMap.id (qCast R Q.X hnn))) hd0
      rw [map_zero, map_add, map_smul] at hmap
      have hterm2 : ((π.lTensor (P.X n)).comp
          (TensorProduct.map LinearMap.id (qCast R Q.X hnn)))
          (TensorProduct.map LinearMap.id
            ((Q.d (n - n + 1) (n - n)).hom.comp
              (qCast R Q.X (by omega : n + 1 - n = n - n + 1)))
            (x ⟨n, by omega⟩)) = 0 := by
        rw [← LinearMap.comp_apply]
        have hcomp : ((π.lTensor (P.X n)).comp
            (TensorProduct.map LinearMap.id (qCast R Q.X hnn))).comp
            (TensorProduct.map LinearMap.id
              ((Q.d (n - n + 1) (n - n)).hom.comp
                (qCast R Q.X (by omega : n + 1 - n = n - n + 1)))) = 0 := by
          apply TensorProduct.ext'
          intro a b
          dsimp only [LinearMap.comp_apply, LinearMap.zero_apply]
          rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
            TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul]
          have hq0' : π (qCast R Q.X hnn ((Q.d (n - n + 1) (n - n)).hom
              (qCast R Q.X (by omega : n + 1 - n = n - n + 1) b))) = 0 := by
            rw [qCast_Q_d_zero Q hnn (by omega), qCast_comp]
            exact (hπ_exact _).2 ⟨_, rfl⟩
          rw [hq0', TensorProduct.tmul_zero]
        rw [hcomp, LinearMap.zero_apply]
      rw [hterm2, smul_zero, add_zero] at hmap
      have hker : ((P.d (n + 1) n).hom.rTensor M)
          ((π.lTensor (P.X (n + 1)))
            (TensorProduct.map LinearMap.id (qCast R Q.X h00) (x ⟨n + 1, by omega⟩))) = 0 := by
        rw [← hmap]
        clear hmap hterm2 hd0 hx
        generalize x ⟨n + 1, by omega⟩ = u
        induction u using TensorProduct.inductionOn with
        | add _ _ h1 h2 =>
          simp only [map_add]
          rw [h1, h2]
        | tmul a b =>
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
            LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
          congr 2
          rw [qCast_comp]
      obtain ⟨w, hw⟩ := (hPM _).1 hker
      have hlift : ∃ z0 : P.X (n + 2) ⊗[R] Q.X 0, π.lTensor (P.X (n + 2)) z0 = w := by
        clear hw
        induction w using TensorProduct.inductionOn with
        | add _ _ h1 h2 =>
          obtain ⟨a1, ha1⟩ := h1; obtain ⟨a2, ha2⟩ := h2
          exact ⟨a1 + a2, by rw [map_add, ha1, ha2]⟩
        | tmul a m =>
          obtain ⟨q0, hq0⟩ := hπ_surj m
          exact ⟨a ⊗ₜ[R] q0, by simp [LinearMap.lTensor_tmul, hq0]⟩
      obtain ⟨z0, hz0⟩ := hlift
      let z1 : (tensorChainComplex R P Q).X (n + 2) :=
        Pi.single (Fin.last (n + 2))
          (TensorProduct.map LinearMap.id (qCast R Q.X (by omega : 0 = n + 2 - (n + 2))) z0)
      let y1 := x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z1
      have hy1_top : π.lTensor (P.X (n + 1))
          (TensorProduct.map LinearMap.id (qCast R Q.X h00) (y1 ⟨n + 1, by omega⟩)) = 0 := by
        have hdz1 : ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z1 ⟨n + 1, by omega⟩ =
            TensorProduct.map (P.d (n + 2) (n + 1)).hom
              (qCast R Q.X (by omega : n + 2 - (n + 2) = n + 1 - (n + 1)))
              (z1 (Fin.last (n + 2))) := by
          rw [tensorChainComplex_d_hom_apply']
          have hzero2 : z1 ⟨n + 1, by omega⟩ = 0 :=
            Pi.single_eq_of_ne (Fin.ne_of_lt (by simp [Fin.last])) _
          rw [hzero2, map_zero, smul_zero, add_zero]
          dsimp only [Fin.val_mk]
          rfl
        have hy1_eq : y1 ⟨n + 1, Nat.lt_succ_self _⟩ =
            x ⟨n + 1, Nat.lt_succ_self _⟩ - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z1 ⟨n + 1, Nat.lt_succ_self _⟩ :=
          rfl
        rw [hy1_eq, map_sub, map_sub, hdz1]
        have hdz1_pi : π.lTensor (P.X (n + 1))
            (TensorProduct.map LinearMap.id (qCast R Q.X h00)
              (TensorProduct.map (P.d (n + 2) (n + 1)).hom
                (qCast R Q.X (by omega : n + 2 - (n + 2) = n + 1 - (n + 1)))
                (z1 (Fin.last (n + 2))))) =
            π.lTensor (P.X (n + 1))
              (TensorProduct.map LinearMap.id (qCast R Q.X h00) (x ⟨n + 1, by omega⟩)) := by
          rw [← hw, ← hz0]
          dsimp only [z1]; rw [Pi.single_eq_same]
          clear hw hz0 hdz1 hy1_eq y1 z1 hd0 hx hPM hker
          induction z0 using TensorProduct.inductionOn with
          | add _ _ h1 h2 =>
            rw [map_add, map_add, map_add, map_add, map_add, map_add, h1, h2]
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
              LinearMap.rTensor_tmul]
            congr 2
            rw [qCast_comp, qCast_comp, qCast_self]
        rw [hdz1_pi, sub_self]
      have hy1_exact : ∃ w1 : P.X (n + 1) ⊗[R] Q.X 1,
          TensorProduct.map LinearMap.id (Q.d 1 0).hom w1 =
            TensorProduct.map LinearMap.id (qCast R Q.X h00) (y1 ⟨n + 1, by omega⟩) := by
        have := hPflat (n + 1)
        exact ((Module.Flat.lTensor_exact (P.X (n + 1)) hπ_exact) _).1 hy1_top
      obtain ⟨w1, hw1⟩ := hy1_exact
      let z2 : (tensorChainComplex R P Q).X (n + 2) :=
        Pi.single ⟨n + 1, by omega⟩
          (((-1 : R) ^ (n + 1)) • TensorProduct.map LinearMap.id
            (qCast R Q.X (by omega : 1 = n + 2 - (n + 1))) w1)
      have hdz2 : ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z2 ⟨n + 1, by omega⟩ =
          y1 ⟨n + 1, by omega⟩ := by
        have hstep : ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z2 ⟨n + 1, by omega⟩ =
            ((-1 : R) ^ (n + 1)) • TensorProduct.map LinearMap.id
              ((Q.d ((n + 1 - (n + 1)) + 1) (n + 1 - (n + 1))).hom.comp
                (qCast R Q.X (by omega : n + 2 - (n + 1) = (n + 1 - (n + 1)) + 1)))
              (((-1 : R) ^ (n + 1)) • TensorProduct.map LinearMap.id
                (qCast R Q.X (by omega : 1 = n + 2 - (n + 1))) w1) :=
          tensorChainComplex_d_single_same P Q n ⟨n + 1, by omega⟩ _
        rw [hstep, map_smul, smul_smul,
          show (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1) = 1 by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num,
          one_smul]
        have hcomp : TensorProduct.map LinearMap.id
            ((Q.d (n + 1 - (n + 1) + 1) (n + 1 - (n + 1))).hom.comp
              (qCast R Q.X (by omega : n + 2 - (n + 1) = n + 1 - (n + 1) + 1)))
            (TensorProduct.map LinearMap.id (qCast R Q.X (by omega : 1 = n + 2 - (n + 1))) w1) =
            TensorProduct.map LinearMap.id (qCast R Q.X h00.symm)
              (TensorProduct.map LinearMap.id (Q.d 1 0).hom w1) := by
          rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
          congr 1
          apply TensorProduct.ext'
          intro b x
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          congr 1
          rw [qCast_comp, qCast_Q_d_eq Q (by omega : 0 = n + 1 - (n + 1))]
        rw [hcomp, hw1, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
        have hid : (qCast R Q.X h00.symm).comp (qCast R Q.X h00) = LinearMap.id := by
          ext b; exact qCast_symm_apply Q.X h00 b
        rw [hid, TensorProduct.map_id, LinearMap.id_apply]
      refine ⟨z1 + z2, ?_⟩
      have hsub : (x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom (z1 + z2)) ⟨n + 1, by omega⟩ =
          (x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z1) ⟨n + 1, Nat.lt_succ_self _⟩ -
            ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z2 ⟨n + 1, Nat.lt_succ_self _⟩ := by
        rw [map_add, ← sub_sub]
        rfl
      change (x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom (z1 + z2)) ⟨n + 1, by omega⟩ = 0
      rw [hsub]
      change y1 ⟨n + 1, Nat.lt_succ_self _⟩ - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z2 ⟨n + 1, Nat.lt_succ_self _⟩ = 0
      rw [hdz2, sub_self]
    have hdown : ∀ m : ℕ, m ≤ n + 1 →
        ∀ y : (tensorChainComplex R P Q).X (n + 1),
          ((tensorChainComplex R P Q).d (n + 1) n).hom y = 0 →
          (∀ p : Fin (n + 2), m ≤ p.1 → y p = 0) →
          ∃ z : (tensorChainComplex R P Q).X (n + 2),
            ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom z = y := by
      intro m
      induction m with
      | zero =>
        intro _ y _ hvan
        have hy0 : y = 0 := funext fun p ↦ hvan p (Nat.zero_le _)
        exact ⟨0, by rw [map_zero, hy0]⟩
      | succ k ih =>
        intro hk y hy hvan
        have hd_k := tensorChainComplex_d_hom_eq_zero R P Q n y hy ⟨k, by omega⟩
        dsimp only [Fin.val_mk] at hd_k
        have hy_next : y ⟨k + 1, by omega⟩ = 0 := hvan ⟨k + 1, by omega⟩ (by simp)
        rw [hy_next, map_zero, zero_add] at hd_k
        have hd_k' : TensorProduct.map LinearMap.id
            ((Q.d ((n - k) + 1) (n - k)).hom.comp
              (qCast R Q.X (by omega : n + 1 - k = (n - k) + 1))) (y ⟨k, by omega⟩) = 0 := by
          have := congrArg (fun v ↦ ((-1 : R) ^ k) • v) hd_k
          rwa [smul_smul, show (-1 : R) ^ k * (-1 : R) ^ k = 1 by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num, one_smul, smul_zero] at this
        have hqk : TensorProduct.map LinearMap.id (Q.d ((n - k) + 1) (n - k)).hom
            (TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - k = (n - k) + 1))
              (y ⟨k, by omega⟩)) = 0 := by
          rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
        have hexQ := (chainComplex_exactAt_iff_exact Q (n - k)).1 (hQex (n - k))
        have := hPflat k
        obtain ⟨wk, hwk⟩ := ((Module.Flat.lTensor_exact (P.X k) hexQ) _).1 hqk
        let zk : (tensorChainComplex R P Q).X (n + 2) :=
          Pi.single ⟨k, by omega⟩
            (((-1 : R) ^ k) • TensorProduct.map LinearMap.id
              (qCast R Q.X (by omega : (n - k) + 2 = n + 2 - k)) wk)
        have hdzk_k : ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom zk ⟨k, by omega⟩ =
            y ⟨k, by omega⟩ := by
          have hstep : ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom zk ⟨k, by omega⟩ =
              ((-1 : R) ^ k) • TensorProduct.map LinearMap.id
                ((Q.d ((n + 1 - k) + 1) (n + 1 - k)).hom.comp
                  (qCast R Q.X (by omega : n + 2 - k = (n + 1 - k) + 1)))
                (((-1 : R) ^ k) • TensorProduct.map LinearMap.id
                  (qCast R Q.X (by omega : (n - k) + 2 = n + 2 - k)) wk) :=
            tensorChainComplex_d_single_same P Q n ⟨k, by omega⟩ _
          rw [hstep, map_smul, smul_smul,
            show (-1 : R) ^ k * (-1 : R) ^ k = 1 by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num,
            one_smul]
          have hcomp : TensorProduct.map LinearMap.id
              ((Q.d (n + 1 - k + 1) (n + 1 - k)).hom.comp
                (qCast R Q.X (by omega : n + 2 - k = n + 1 - k + 1)))
              (TensorProduct.map LinearMap.id (qCast R Q.X (by omega : (n - k) + 2 = n + 2 - k)) wk) =
              TensorProduct.map LinearMap.id (qCast R Q.X (by omega : (n - k) + 1 = n + 1 - k))
                (TensorProduct.map LinearMap.id (Q.d ((n - k) + 2) ((n - k) + 1)).hom wk) := by
            rw [← LinearMap.comp_apply, ← LinearMap.comp_apply]
            congr 1
            apply TensorProduct.ext'
            intro b x
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
            congr 1
            rw [qCast_comp, qCast_Q_d_eq Q (by omega : (n - k) + 1 = n + 1 - k)]
          have hwk' : TensorProduct.map LinearMap.id (Q.d ((n - k) + 2) ((n - k) + 1)).hom wk =
              TensorProduct.map LinearMap.id (qCast R Q.X (by omega : n + 1 - k = (n - k) + 1))
                (y ⟨k, by omega⟩) := hwk
          rw [hcomp, hwk', ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]
          have hid : (qCast R Q.X (by omega : (n - k) + 1 = n + 1 - k)).comp
              (qCast R Q.X (by omega : n + 1 - k = (n - k) + 1)) = LinearMap.id := by
            ext b; exact qCast_symm_apply Q.X _ b
          rw [hid, TensorProduct.map_id, LinearMap.id_apply]
        have hdzk_above : ∀ p : Fin (n + 2), k + 1 ≤ p.1 →
            ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom zk p = 0 := fun p hp ↦ by
          rw [tensorChainComplex_d_hom_apply]
          exact tensorChainDiff_single_above P Q n ⟨k, by omega⟩ _ p (by simp; omega)
        let y' := y - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom zk
        have hy'_d : ((tensorChainComplex R P Q).d (n + 1) n).hom y' = 0 := by
          rw [map_sub, hy, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
            HomologicalComplex.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
        have hy'_van : ∀ p : Fin (n + 2), k ≤ p.1 → y' p = 0 := fun p hp ↦ by
          have hy'_eq : ∀ q : Fin (n + 2),
              y' q = y q - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom zk q := fun _ ↦ rfl
          rw [hy'_eq]
          by_cases hpk : p.1 = k
          · have : p = ⟨k, by omega⟩ := Fin.ext hpk
            rw [this, hdzk_k, sub_self]
          · rw [hvan p (by omega), hdzk_above p (by omega), sub_zero]
        obtain ⟨z', hz'⟩ := ih (by omega) y' hy'_d hy'_van
        exact ⟨z' + zk, by rw [map_add, hz', sub_add_cancel]⟩
    obtain ⟨ztop, hztop⟩ := htop
    let x1 := x - ((tensorChainComplex R P Q).d (n + 2) (n + 1)).hom ztop
    have hx1_d : ((tensorChainComplex R P Q).d (n + 1) n).hom x1 = 0 := by
      rw [map_sub, hx, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        HomologicalComplex.d_comp_d, ModuleCat.hom_zero, LinearMap.zero_apply, sub_zero]
    have hx1_van : ∀ p : Fin (n + 2), n + 1 ≤ p.1 → x1 p = 0 := fun p hp ↦ by
      have : p = ⟨n + 1, by omega⟩ := Fin.ext (by dsimp only [Fin.val_mk]; omega)
      exact this ▸ hztop
    obtain ⟨z', hz'⟩ := hdown (n + 1) le_rfl x1 hx1_d hx1_van
    exact ⟨z' + ztop, by rw [map_add, hz', sub_add_cancel]⟩
  · rintro ⟨z, rfl⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d,
      ModuleCat.hom_zero, LinearMap.zero_apply]

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
