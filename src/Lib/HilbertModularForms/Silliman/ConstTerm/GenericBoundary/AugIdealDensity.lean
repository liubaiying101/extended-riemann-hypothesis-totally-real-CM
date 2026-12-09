module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.Lemma

/-!
# Augmentation-Ideal Density via Nakayama (`AugIdealDensity`)

Abstract commutative-algebra lemma: if `T` is a Noetherian local `O`-algebra (`O` local) with an
augmentation `ε : T →+* O` splitting `algebraMap O T`, `maximalIdeal T ≤ m_O · T + ker ε`, and
`ψ : R →+* T` is an `O`-algebra map dense in the `m_T`-adic topology, then `ψ` is surjective modulo
`(ker ε)^k` for every `k : ℕ`.
-/

@[expose] public section

noncomputable section

open IsLocalRing

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

private lemma moduleFinite_quot_ker_pow {O T : Type} [CommRing O] [CommRing T]
    [IsNoetherianRing T] [Algebra O T] (ε : T →+* O)
    (hε : ∀ o : O, ε (algebraMap O T o) = o) :
    ∀ k : ℕ, Module.Finite O (T ⧸ (RingHom.ker ε) ^ k)
  | 0 => by
    have _ : Subsingleton (T ⧸ (RingHom.ker ε) ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  | k + 1 => by
    classical
    let I := RingHom.ker ε
    have _ : Module.Finite O (T ⧸ I ^ k) := moduleFinite_quot_ker_pow ε hε k
    let hle : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right k.le_succ
    let mk_s := Ideal.Quotient.mk (I ^ (k + 1))
    let q : (T ⧸ I ^ (k + 1)) →ₗ[O] (T ⧸ I ^ k) :=
      { toFun := Ideal.Quotient.factor hle
        map_add' := map_add _
        map_smul' := fun o x ↦ by
          obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
          simp only [RingHom.id_apply, Ideal.Quotient.factor_mk, Algebra.smul_def, map_mul]
          rfl }
    have hq_surj : Function.Surjective q := fun y ↦ by
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨mk_s t, Ideal.Quotient.factor_mk hle t⟩
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (I ^ k) : (I ^ k).FG)
    have hker_le : LinearMap.ker q ≤ Submodule.span O (mk_s '' (s : Set T)) := by
      intro x hx
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      have ht_mem : t ∈ I ^ k := by
        have h0 : Ideal.Quotient.mk (I ^ k) t = 0 := by
          simpa only [LinearMap.mem_ker, q, LinearMap.coe_mk, AddHom.coe_mk,
            Ideal.Quotient.factor_mk] using hx
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0
      rw [← hs] at ht_mem
      clear hx
      induction ht_mem using Submodule.span_induction with
      | mem u hu => exact Submodule.subset_span ⟨u, hu, rfl⟩
      | zero => simpa only [map_zero] using Submodule.zero_mem _
      | add u v _ _ hiu hiv =>
        simpa only [map_add] using Submodule.add_mem _ hiu hiv
      | smul a u hu hiu =>
        have hdiff : a - algebraMap O T (ε a) ∈ I := by
          rw [RingHom.mem_ker, map_sub, hε, sub_self]
        have hu' : u ∈ I ^ k := hs ▸ hu
        have hprod : (a - algebraMap O T (ε a)) * u ∈ I ^ (k + 1) := by
          rw [pow_succ']
          exact Ideal.mul_mem_mul hdiff hu'
        have hmk_eq : mk_s (a * u) = ε a • mk_s u := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply O T (T ⧸ I ^ (k + 1)),
            Ideal.Quotient.algebraMap_eq, ← map_mul]
          exact Ideal.Quotient.eq.mpr (by rw [← sub_mul]; exact hprod)
        change mk_s (a * u) ∈ _
        rw [hmk_eq]
        exact Submodule.smul_mem _ (ε a) hiu
    obtain ⟨t_fin, ht_fin⟩ := (Module.Finite.fg_top : (⊤ : Submodule O (T ⧸ I ^ k)).FG)
    let lift : (T ⧸ I ^ k) → (T ⧸ I ^ (k + 1)) := fun y ↦ (hq_surj y).choose
    refine ⟨⟨t_fin.image lift ∪ s.image mk_s, eq_top_iff.mpr fun x _ ↦ ?_⟩⟩
    have hqx : q x ∈ Submodule.span O (t_fin : Set (T ⧸ I ^ k)) := ht_fin ▸ Submodule.mem_top
    have hspan_q : ∀ y ∈ Submodule.span O (t_fin : Set (T ⧸ I ^ k)),
        ∃ x₀ ∈ Submodule.span O (↑(t_fin.image lift ∪ s.image mk_s) : Set (T ⧸ I ^ (k + 1))),
          q x₀ = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        exact ⟨lift z, Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_union_left _ (Finset.mem_image_of_mem lift hz))), (hq_surj z).choose_spec⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero q⟩
      | add _ _ _ _ h₁ h₂ =>
        obtain ⟨x₁, hx₁, hq₁⟩ := h₁; obtain ⟨x₂, hx₂, hq₂⟩ := h₂
        exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [map_add, hq₁, hq₂]⟩
      | smul o _ _ h₁ =>
        obtain ⟨x₁, hx₁, hq₁⟩ := h₁
        exact ⟨o • x₁, Submodule.smul_mem _ o hx₁, by rw [map_smul, hq₁]⟩
    obtain ⟨x₀, hx₀, hqx₀⟩ := hspan_q (q x) hqx
    have hdiff_ker : x - x₀ ∈ LinearMap.ker q := by rw [LinearMap.mem_ker, map_sub, hqx₀, sub_self]
    have hdiff_sp : x - x₀ ∈
        Submodule.span O (↑(t_fin.image lift ∪ s.image mk_s) : Set (T ⧸ I ^ (k + 1))) :=
      Submodule.span_mono (by
        rintro _ ⟨a, ha, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem mk_s ha)))
        (hker_le hdiff_ker)
    have hx_eq : x = x₀ + (x - x₀) := (add_sub_cancel x₀ x).symm
    exact hx_eq ▸ Submodule.add_mem _ hx₀ hdiff_sp

private lemma sup_pow_le_left_sup_pow {T : Type} [CommRing T] (J I : Ideal T) :
    ∀ k : ℕ, (J ⊔ I) ^ k ≤ J ⊔ I ^ k
  | 0 => by rw [pow_zero, pow_zero, Ideal.one_eq_top, sup_top_eq]
  | k + 1 => by
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left (sup_pow_le_left_sup_pow J I k)).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup (I ^ k)]
    refine sup_le ((Ideal.mul_le.mpr fun _ ha _ _ ↦ J.mul_mem_right _ ha).trans le_sup_left)
      (sup_le ((Ideal.mul_le.mpr fun _ _ _ hb ↦ J.mul_mem_left _ hb).trans le_sup_left)
        le_sup_right)

/-- If `ψ : R →+* T` is an `O`-algebra map dense for the `m_T`-adic topology and
`m_T ≤ m_O · T + ker ε` for an `O`-algebra augmentation `ε : T →+* O` (`O` local, `T` Noetherian
local), then `ψ` is surjective modulo `(ker ε)^k` for all `k`. -/
theorem exists_sub_mem_ker_pow_of_nakayama {O R T : Type}
    [CommRing O] [IsLocalRing O] [CommRing R] [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (cR : O →+* R) (cT : O →+* T) (ε : T →+* O) (ψ : R →+* T)
    (hψc : ∀ o : O, ψ (cR o) = cT o) (hεc : ∀ o : O, ε (cT o) = o)
    (hmax : maximalIdeal T ≤ (maximalIdeal O).map cT ⊔ RingHom.ker ε)
    (hmod : ∀ (x : T) (k : ℕ), ∃ r : R, x - ψ r ∈ maximalIdeal T ^ k)
    (x : T) (k : ℕ) :
    ∃ r : R, x - ψ r ∈ (RingHom.ker ε) ^ k := by
  let _ : Algebra O R := cR.toAlgebra
  let _ : Algebra O T := cT.toAlgebra
  let I := RingHom.ker ε
  let Q := T ⧸ I ^ k
  have _ : Module.Finite O Q := moduleFinite_quot_ker_pow ε hεc k
  let φ : R →ₗ[O] Q :=
    { toFun := fun r ↦ Ideal.Quotient.mk (I ^ k) (ψ r)
      map_add' := fun r₁ r₂ ↦ by rw [map_add, map_add]
      map_smul' := fun o r ↦ by
        change Ideal.Quotient.mk (I ^ k) (ψ (cR o * r)) =
          Ideal.Quotient.mk (I ^ k) (cT o * ψ r)
        rw [map_mul, hψc] }
  have htop_le : (⊤ : Submodule O Q) ≤ LinearMap.range φ ⊔ maximalIdeal O • (⊤ : Submodule O Q) := by
    intro y _
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨r, hr⟩ := hmod t k
    have hpow : maximalIdeal T ^ k ≤ (maximalIdeal O).map cT ⊔ I ^ k :=
      (Ideal.pow_right_mono hmax k).trans (sup_pow_le_left_sup_pow _ _ k)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hpow hr)
    have hmk_u : Ideal.Quotient.mk (I ^ k) u ∈ maximalIdeal O • (⊤ : Submodule O Q) := by
      clear huv
      induction hu using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨o, ho, rfl⟩ := hm
        have heq : Ideal.Quotient.mk (I ^ k) (cT o) = o • (1 : Q) := by
          change Ideal.Quotient.mk (I ^ k) (cT o) = Ideal.Quotient.mk (I ^ k) (cT o * 1)
          rw [mul_one]
        rw [heq]
        exact Submodule.smul_mem_smul ho Submodule.mem_top
      | zero => simpa only [map_zero] using Submodule.zero_mem _
      | add a b _ _ ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
      | smul a b _ hb =>
        have hmul_mem : ∀ z : Q, z ∈ maximalIdeal O • (⊤ : Submodule O Q) →
            Ideal.Quotient.mk (I ^ k) a * z ∈ maximalIdeal O • (⊤ : Submodule O Q) := by
          intro z hz
          refine Submodule.smul_induction_on hz (fun o ho w _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
          · rw [mul_comm, smul_mul_assoc]
            exact Submodule.smul_mem_smul ho Submodule.mem_top
          · rw [mul_add]
            exact Submodule.add_mem _ hz₁ hz₂
        change Ideal.Quotient.mk (I ^ k) (a * b) ∈ _
        rw [map_mul]
        exact hmul_mem _ hb
    have hmk_t : Ideal.Quotient.mk (I ^ k) t = φ r + Ideal.Quotient.mk (I ^ k) u := by
      change Ideal.Quotient.mk (I ^ k) t = Ideal.Quotient.mk (I ^ k) (ψ r + u)
      apply Ideal.Quotient.eq.mpr
      have ht : t - (ψ r + u) = v := by
        rw [← sub_sub, ← huv, add_sub_cancel_left]
      exact ht ▸ hv
    rw [hmk_t]
    exact Submodule.add_mem_sup ⟨r, rfl⟩ hmk_u
  have hjac : maximalIdeal O ≤ Ring.jacobson O := by
    rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal O) bot_ne_top]
  have hrange : (⊤ : Submodule O Q) ≤ LinearMap.range φ :=
    Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top hjac htop_le
  obtain ⟨r, hr⟩ := hrange (Submodule.mem_top : Ideal.Quotient.mk (I ^ k) x ∈ ⊤)
  exact ⟨r, Ideal.Quotient.eq.mp hr.symm⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
