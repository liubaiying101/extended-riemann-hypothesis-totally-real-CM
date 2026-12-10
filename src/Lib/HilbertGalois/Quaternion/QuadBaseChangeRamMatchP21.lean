module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP18
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP05
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP07
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP12
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP15
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP17
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP19
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section IwahoriAlgebra
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma localIwahoriU1Pow_conv_U2Pow {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (a b : ℕ)
    (g : GL (Fin 2) (New.LocField (w.below F))) :
    let v := w.below F
    localConv v (localIwahori v)
      (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ b) g =
      (v.q : ℂ) ^ min a b *
        (shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[min a b]
          (if b ≤ a then localIwahoriU1Pow F d w hwσ (a - b)
           else localIwahoriU2Pow F d w hwσ (b - a)) g := by
  intro v
  let I_v := localIwahori v
  let m := min a b
  have hm : ∀ k a' b', min a' b' = k →
      localConv v I_v (localIwahoriU1Pow F d w hwσ a') (localIwahoriU2Pow F d w hwσ b') g =
        (v.q : ℂ) ^ k *
          (shiftOp v (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v)))^[k]
            (if b' ≤ a' then localIwahoriU1Pow F d w hwσ (a' - b')
             else localIwahoriU2Pow F d w hwσ (b' - a')) g := by
    intro k
    induction k generalizing g with
    | zero =>
      intro a' b' hmin
      rcases Nat.min_eq_zero_iff.mp hmin with rfl | rfl
      · obtain ⟨hb_bi, -, -⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram b'
        rw [localIwahoriU1Pow, localConv_iwahori_unit_left hd hd8 hσ w hwσ hram _
          (fun u hu x ↦ (hb_bi u x hu).1)]
        simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero]
        by_cases hb0 : b' = 0
        · subst hb0; simp [localIwahoriU1Pow, localIwahoriU2Pow]
        · have hnot : ¬(b' ≤ 0) := by omega
          simp [hnot]
      · obtain ⟨ha_bi, -, -⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a'
        rw [localIwahoriU2Pow, localConv_iwahori_unit_right hd hd8 hσ w hwσ hram _
          (fun u hu x ↦ (ha_bi u x hu).2)]
        simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Nat.sub_zero, Nat.zero_le, ↓reduceIte]
    | succ k ih =>
      intro a' b' hmin
      have ha_pos : 1 ≤ a' := by omega
      have hb_pos : 1 ≤ b' := by omega
      obtain ⟨a₁, rfl⟩ := Nat.exists_eq_add_of_le' ha_pos
      obtain ⟨b₁, rfl⟩ := Nat.exists_eq_add_of_le' hb_pos
      have hmin1 : min a₁ b₁ = k := by omega
      obtain ⟨ha1_bi, Sa1, hSa1c, hSa1s⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a₁
      obtain ⟨hb1_bi, Sb1, hSb1c, hSb1s⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram (b₁ + 1)
      obtain ⟨⟨hS1c, hS1s⟩, -⟩ := localIwahoriU_support w hwσ
      have heqL : localIwahoriU1Pow F d w hwσ (a₁ + 1) =
          fun x ↦ localConv v I_v (localIwahoriU1Pow F d w hwσ a₁) (localIwahoriU1 F d w hwσ) x :=
        (funext (localIwahoriU1Pow_comm hd hd8 hσ w hwσ hram a₁)).symm
      rw [heqL,
        localConv_iwahori_assoc hd hd8 hσ w hwσ hram _ _ _
          (fun u hu x ↦ (ha1_bi u x hu).1) (fun u hu x ↦ (ha1_bi u x hu).2)
          (fun u hu x ↦ (localIwahoriU_biEquiv hd hd8 hσ w hwσ hram u x hu).1)
          (fun u hu x ↦ (localIwahoriU_biEquiv hd hd8 hσ w hwσ hram u x hu).2.1)
          (fun u hu x ↦ (hb1_bi u x hu).1) hSa1c hS1c hSa1s hS1s]
      have heq : localConv v I_v (localIwahoriU1 F d w hwσ) (localIwahoriU2Pow F d w hwσ (b₁ + 1)) =
          fun x ↦ (v.q : ℂ) * shiftOp v
            (localQuadCharVal F d w hwσ (New.uniformizer v : New.LocField v))
            (localIwahoriU2Pow F d w hwσ b₁) x :=
        funext (iwahoriU1_conv_U2Pow_succ hd hd8 hσ w hwσ hram b₁)
      rw [heq, localConv_iwahori_smul_right, localConv_iwahori_shift_right]
      dsimp only [shiftOp]
      rw [ih _ a₁ b₁ hmin1, Function.iterate_succ_apply']
      have h_sub_le : b₁ ≤ a₁ ↔ b₁ + 1 ≤ a₁ + 1 := by omega
      have h_sub_a : a₁ + 1 - (b₁ + 1) = a₁ - b₁ := by omega
      have h_sub_b : b₁ + 1 - (a₁ + 1) = b₁ - a₁ := by omega
      simp only [h_sub_le, h_sub_a, h_sub_b, shiftOp]
      ring
  exact hm m a b rfl

lemma iwahoriPsi_biEquiv_support {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2) (k : ℕ) :
    let v := w.below F
    let I_v := localIwahori v
    (∀ u g, u ∈ I_v →
      iwahoriPsi F d w hwσ k (u * g) =
        localQuadCharVal F d w hwσ (u.1 0 0) * iwahoriPsi F d w hwσ k g ∧
      iwahoriPsi F d w hwσ k (g * u) =
        iwahoriPsi F d w hwσ k g * localQuadCharVal F d w hwσ (u.1 0 0)) ∧
    (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
      ∀ g, iwahoriPsi F d w hwσ k g ≠ 0 → g ∈ S) := by
  intro v I_v
  let χ (u : GL (Fin 2) (New.LocField v)) : ℂ := localQuadCharVal F d w hwσ (u.1 0 0)
  have hχ_mul : ∀ u₁ u₂, u₁ ∈ I_v → u₂ ∈ I_v → χ (u₁ * u₂) = χ u₁ * χ u₂ :=
    fun u₁ u₂ h₁ h₂ ↦ localQuadCharVal_iwahori_mul hd hd8 hσ w hwσ hram h₁ h₂
  have hχ_sq : ∀ u ∈ I_v, χ u * χ u⁻¹ = 1 := fun u hu ↦ by
    rw [← hχ_mul u u⁻¹ hu (I_v.inv_mem hu), mul_inv_cancel]
    change localQuadCharVal F d w hwσ ((1 : GL (Fin 2) (New.LocField v)).1 0 0) = 1
    simp [localQuadCharVal_one w hwσ]
  have hterm (a : ℕ) :
      (∀ u g, u ∈ I_v →
        localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) (u * g) =
          χ u * localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) g ∧
        localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) (g * u) =
          localConv v I_v (localIwahoriU1Pow F d w hwσ a) (localIwahoriU2Pow F d w hwσ (k - a)) g * χ u) ∧
      (∃ S : Set (GL (Fin 2) (New.LocField v)), IsCompact S ∧
        ∀ g, localConv v I_v (localIwahoriU1Pow F d w hwσ a)
          (localIwahoriU2Pow F d w hwσ (k - a)) g ≠ 0 → g ∈ S) := by
    obtain ⟨ha_bi, Sa, hSac, hSas⟩ := localIwahoriU1Pow_biEquiv_support hd hd8 hσ w hwσ hram a
    obtain ⟨hb_bi, Sb, hSbc, hSbs⟩ := localIwahoriU2Pow_biEquiv_support hd hd8 hσ w hwσ hram (k - a)
    refine ⟨fun u g hu ↦ ⟨localConv_left_equivariant v I_v χ hχ_mul hχ_sq _ _
        (fun l x hl ↦ (ha_bi l x hl).1) (fun x r hr ↦ (ha_bi r x hr).2)
        (fun l x hl ↦ (hb_bi l x hl).1) u g hu, ?_⟩,
      ⟨Sa * Sb, hSac.mul hSbc, fun g hg ↦ localConv_support_mul v I_v _ _ hSas hSbs hg⟩⟩
    calc localConv v I_v _ _ (g * u)
        = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            localIwahoriU1Pow F d w hwσ a r.out *
              (localIwahoriU2Pow F d w hwσ (k - a) (r.out⁻¹ * g) * χ u) :=
            tsum_congr fun r ↦ by rw [← mul_assoc r.out⁻¹ g u, (hb_bi u (r.out⁻¹ * g) hu).2]
      _ = ∑' r : GL (Fin 2) (New.LocField v) ⧸ I_v,
            (localIwahoriU1Pow F d w hwσ a r.out * localIwahoriU2Pow F d w hwσ (k - a) (r.out⁻¹ * g)) * χ u :=
            tsum_congr fun r ↦ by ring
      _ = localConv v I_v _ _ g * χ u := tsum_mul_right
  refine ⟨fun u g hu ↦ ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [iwahoriPsi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ (hterm a).1 u g hu |>.1
    · simp only [iwahoriPsi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ (hterm a).1 u g hu |>.2
  · choose S hSc hSs using fun a ↦ (hterm a).2
    refine ⟨⋃ a ∈ Finset.range (k + 1), S a, Finset.finite_toSet _ |>.isCompact_biUnion fun a _ ↦ hSc a,
      fun g hg ↦ ?_⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hnot
    apply hg
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    by_contra h0
    exact hnot a (Finset.mem_range.mp ha) (hSs a g h0)

end IwahoriAlgebra

section RecurrenceAndShift

open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

/-- Recurrence coefficients expanding `n`-fold Hecke powers in terms of shifted `matBallFn`/`iwahoriPsi`. -/
noncomputable def recC (q : ℂ) : ℕ → ℕ → ℂ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j =>
    if 2 * j ≤ n + 1 then
      recC q n j + (if 1 ≤ j then q * recC q n (j - 1) else 0)
    else 0

lemma recC_eq_zero_of_gt (q : ℂ) : ∀ n j : ℕ, n < 2 * j → recC q n j = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, j, h => by
    simp only [recC]
    exact ite_eq_right_iff.mpr fun hle ↦ False.elim (by omega)

lemma hecke_recurrence_decomp {G : Type*} (q : ℂ)
    (T S : (G → ℂ) → (G → ℂ)) (M B : ℕ → G → ℂ)
    (hT_add : ∀ f₁ f₂ g, T (fun x ↦ f₁ x + f₂ x) g = T f₁ g + T f₂ g)
    (hT_smul : ∀ (c : ℂ) f g, T (fun x ↦ c * f x) g = c * T f g)
    (hTS : ∀ f g, T (S f) g = S (T f) g)
    (hS_add : ∀ f₁ f₂ g, S (fun x ↦ f₁ x + f₂ x) g = S f₁ g + S f₂ g)
    (hS_smul : ∀ (c : ℂ) f g, S (fun x ↦ c * f x) g = c * S f g)
    (hM0 : ∀ g, M 0 g = B 0 g)
    (hM_succ : ∀ n g, M (n + 1) g = T (M n) g)
    (hB0 : ∀ g, T (B 0) g = B 1 g)
    (hB_succ : ∀ k g, T (B (k + 1)) g = B (k + 2) g + q * S (B k) g) :
    ∀ n g, M n g = ∑ j ∈ Finset.range (n / 2 + 1), recC q n j * (S^[j] (B (n - 2 * j))) g := by
  have hT_zero (g : G) : T (fun _ ↦ 0) g = 0 := by
    have h := hT_smul 0 (fun _ ↦ 0) g
    simpa using h
  have hS_zero (g : G) : S (fun _ ↦ 0) g = 0 := by
    have h := hS_smul 0 (fun _ ↦ 0) g
    simpa using h
  have hT_sum (s : Finset ℕ) (f : ℕ → G → ℂ) (g : G) :
      T (fun x ↦ ∑ i ∈ s, f i x) g = ∑ i ∈ s, T (f i) g := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using hT_zero g
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [hT_add _ _ g, ih]
  have hTS_iter : ∀ m f g, T (S^[m] f) g = S^[m] (T f) g := fun m ↦ by
    induction m with
    | zero => intro f g; rfl
    | succ m ih =>
      intro f g
      simp only [Function.iterate_succ_apply']
      rw [hTS]
      exact congrArg (fun φ ↦ S φ g) (funext (ih f))
  have hS_iter_add : ∀ m f₁ f₂ g, S^[m] (fun x ↦ f₁ x + f₂ x) g = S^[m] f₁ g + S^[m] f₂ g := fun m ↦ by
    induction m with
    | zero => intro f₁ f₂ g; rfl
    | succ m ih =>
      intro f₁ f₂ g
      simp only [Function.iterate_succ_apply']
      have hfun : (S^[m] fun y ↦ f₁ y + f₂ y) = fun x ↦ S^[m] f₁ x + S^[m] f₂ x :=
        funext (ih f₁ f₂)
      rw [hfun, hS_add]
  have hS_iter_smul : ∀ m (c : ℂ) f g, S^[m] (fun x ↦ c * f x) g = c * S^[m] f g := fun m ↦ by
    induction m with
    | zero => intro c f g; rfl
    | succ m ih =>
      intro c f g
      simp only [Function.iterate_succ_apply']
      have hfun : (S^[m] fun y ↦ c * f y) = fun x ↦ c * S^[m] f x :=
        funext (ih c f)
      rw [hfun, hS_smul]
  have _ := hS_zero
  intro n
  induction n with
  | zero =>
    intro g
    simp [hM0, recC]
  | succ n ih =>
    intro g
    rw [hM_succ, show M n = fun x ↦ ∑ j ∈ Finset.range (n / 2 + 1),
        recC q n j * (S^[j] (B (n - 2 * j))) x from funext ih,
      hT_sum]
    have hstep (j : ℕ) (hj : j ∈ Finset.range (n / 2 + 1)) :
        T (fun x ↦ recC q n j * (S^[j] (B (n - 2 * j))) x) g =
          recC q n j * (S^[j] (B (n + 1 - 2 * j))) g +
            (if 2 * j < n then q * recC q n j * (S^[j + 1] (B (n + 1 - 2 * (j + 1)))) g else 0) := by
      have hj_le : 2 * j ≤ n := by have := Finset.mem_range.mp hj; omega
      rw [hT_smul, hTS_iter]
      by_cases hlt : 2 * j < n
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        obtain ⟨k, hk⟩ : ∃ k, n - 2 * j = k + 1 := ⟨n - 2 * j - 1, by omega⟩
        have hTfun : T (B (n - 2 * j)) = fun x ↦ B (n + 1 - 2 * j) x + q * S (B k) x := by
          ext x
          rw [hk, hB_succ, show k + 2 = n + 1 - 2 * j by omega]
        rw [hTfun, hS_iter_add, hS_iter_smul]
        have hSk : S^[j] (S (B k)) g = S^[j + 1] (B (n + 1 - 2 * (j + 1))) g := by
          rw [Function.iterate_succ_apply, show k = n + 1 - 2 * (j + 1) by omega]
        rw [hSk]; ring
      · have heq : n - 2 * j = 0 := by omega
        have h1 : n + 1 - 2 * j = 1 := by omega
        have hTfun : T (B (n - 2 * j)) = B (n + 1 - 2 * j) := by
          ext x; rw [heq, h1, hB0]
        rw [hTfun, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hRHS_split :
        ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
          recC q (n + 1) j * (S^[j] (B (n + 1 - 2 * j))) g =
        (∑ j ∈ Finset.range ((n + 1) / 2 + 1), recC q n j * (S^[j] (B (n + 1 - 2 * j))) g) +
          ∑ j ∈ Finset.range ((n + 1) / 2 + 1),
            (if 1 ≤ j then q * recC q n (j - 1) else 0) * (S^[j] (B (n + 1 - 2 * j))) g := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : 2 * j ≤ n + 1 := by have := Finset.mem_range.mp hj; omega
      simp only [recC, hj_le, ↓reduceIte]
      ring
    rw [hRHS_split]
    congr 1
    · have hle : n / 2 + 1 ≤ (n + 1) / 2 + 1 := by omega
      have hsub := Finset.range_mono hle
      refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
      have hj_gt : n < 2 * j := by
        have := Finset.mem_range.mp hj
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      rw [recC_eq_zero_of_gt q n j hj_gt, zero_mul]
    · conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, Nat.add_sub_cancel]
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 : (m + m) / 2 + 1 = m + 1 := by omega
        have h2 : (m + m + 1) / 2 = m := by omega
        rw [h1, h2, Finset.sum_range_succ, ite_eq_right_iff.mpr fun h ↦ False.elim (by omega),
          add_zero]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : 2 * j < m + m := by have := Finset.mem_range.mp hj; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]
      · have h1 : (2 * m + 1) / 2 + 1 = m + 1 := by omega
        have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
        rw [h1, h2]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : 2 * j < 2 * m + 1 := by have := Finset.mem_range.mp hj; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hjlt h]

lemma localConv_spherical_finite_support {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (φ₁ : GL (Fin 2) (New.LocField u) → ℂ)
    {S : Set (GL (Fin 2) (New.LocField u))} (hSc : IsCompact S)
    (hSs : ∀ g, φ₁ g ≠ 0 → g ∈ S) :
    {r : GL (Fin 2) (New.LocField u) ⧸ New.localIntGL (Fin 2) u | φ₁ r.out ≠ 0}.Finite := by
  let K_u := New.localIntGL (Fin 2) u
  have hfin_cos := finite_coset_of_isCompact_isOpen K_u (New.isOpen_localIntGL u) hSc
  refine hfin_cos.subset fun r hr ↦ ⟨1, K_u.one_mem, ?_⟩
  simpa using hSs r.out hr

lemma localConvPow_eq_recC {K : Type} [Field K] [NumberField K]
    (u : New.FinPlace K) (n : ℕ) (g : GL (Fin 2) (New.LocField u)) :
    localConvPow u (New.localIntGL (Fin 2) u) (localSphericalHeckeT u) n g =
      ∑ j ∈ Finset.range (n / 2 + 1),
        recC (u.q : ℂ) n j * ((shiftOp u 1)^[j] (matBallFn u (n - 2 * j))) g := by
  let K_u := New.localIntGL (Fin 2) u
  obtain ⟨-, S₁, hS1c, hS1s⟩ := localSphericalHeckeT_biinv_support u
  let F₁ := (localConv_spherical_finite_support u (localSphericalHeckeT u) hS1c hS1s).toFinset
  have hzero (f : GL (Fin 2) (New.LocField u) → ℂ) (x : GL (Fin 2) (New.LocField u))
      (r : GL (Fin 2) (New.LocField u) ⧸ K_u) (hr : r ∉ F₁) :
      localSphericalHeckeT u r.out * f (r.out⁻¹ * x) = 0 := by
    have h0 : localSphericalHeckeT u r.out = 0 := by
      by_contra hne; exact hr ((Set.Finite.mem_toFinset _).mpr hne)
    simp [h0]
  have hT_add (f₁ f₂ : GL (Fin 2) (New.LocField u) → ℂ) (x : GL (Fin 2) (New.LocField u)) :
      localConv u K_u (localSphericalHeckeT u) (fun y ↦ f₁ y + f₂ y) x =
        localConv u K_u (localSphericalHeckeT u) f₁ x +
          localConv u K_u (localSphericalHeckeT u) f₂ x := by
    dsimp only [localConv, K_u] at *
    conv_lhs => rw [tsum_eq_sum (s := F₁) (fun r hr ↦ by simpa using hzero (fun y ↦ f₁ y + f₂ y) x r hr)]
    conv_rhs => arg 1; rw [tsum_eq_sum (s := F₁) (fun r hr ↦ hzero f₁ x r hr)]
    conv_rhs => arg 2; rw [tsum_eq_sum (s := F₁) (fun r hr ↦ hzero f₂ x r hr)]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hT_smul (c : ℂ) (f : GL (Fin 2) (New.LocField u) → ℂ) (x : GL (Fin 2) (New.LocField u)) :
      localConv u K_u (localSphericalHeckeT u) (fun y ↦ c * f y) x =
        c * localConv u K_u (localSphericalHeckeT u) f x := by
    simp only [localConv, ← tsum_mul_left]
    exact tsum_congr fun r ↦ by ring
  have hTS (f : GL (Fin 2) (New.LocField u) → ℂ) (x : GL (Fin 2) (New.LocField u)) :
      localConv u K_u (localSphericalHeckeT u) (shiftOp u 1 f) x =
        shiftOp u 1 (localConv u K_u (localSphericalHeckeT u) f) x := by
    let s_u : GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.scalar (Fin 2) (New.uniformizer u)
    have hs_comm : ∀ y : GL (Fin 2) (New.LocField u), y * s_u⁻¹ = s_u⁻¹ * y := fun y ↦ by
      have h := scalar_comm_gl u (New.uniformizer u) y⁻¹
      calc y * s_u⁻¹ = (s_u * y⁻¹)⁻¹ := by group
        _ = (y⁻¹ * s_u)⁻¹ := by rw [h]
        _ = s_u⁻¹ * y := by group
    simp only [localConv, shiftOp, one_mul]
    exact tsum_congr fun r ↦ by
      rw [show r.out⁻¹ * (s_u⁻¹ * x) = (r.out⁻¹ * s_u⁻¹) * x by group, hs_comm r.out⁻¹, mul_assoc]
  have hrec := matBallFn_recurrence u
  exact hecke_recurrence_decomp (u.q : ℂ) (localConv u K_u (localSphericalHeckeT u)) (shiftOp u 1)
    (localConvPow u K_u (localSphericalHeckeT u)) (matBallFn u)
    hT_add hT_smul hTS
    (fun f₁ f₂ x ↦ by simp [shiftOp]) (fun c f x ↦ by simp [shiftOp])
    (fun x ↦ by simp [localConvPow, matBallFn_zero]; rfl) (fun m x ↦ rfl)
    hrec.1 (fun k x ↦ hrec.2 (k + 1) (by omega) x) n g

end RecurrenceAndShift

end Lib.HilbertGalois.QBCR
