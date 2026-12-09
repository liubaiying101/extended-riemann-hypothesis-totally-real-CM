module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP03
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import Lib.HilbertModularForms.Analytic.Forms

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn

omit [IsTotallyReal F] in
lemma char_proj_idemp {G I : Type*} [Group G] [Fintype G] [Fintype I]
    (χ : I → G →* ℂˣ) (hχ : Function.Injective χ) (g : G) :
    (∑ q : G, (∑ i : I, ((χ i q)⁻¹ : ℂ)) * (∑ i : I, ((χ i (q⁻¹ * g))⁻¹ : ℂ))) =
      (Fintype.card G : ℂ) * ∑ i : I, ((χ i g)⁻¹ : ℂ) := by
  classical
  have h1 : ∀ q : G,
      (∑ i : I, ((χ i q)⁻¹ : ℂ)) * (∑ i : I, ((χ i (q⁻¹ * g))⁻¹ : ℂ)) =
      ∑ i₁ : I, ∑ i₂ : I, ((χ i₁ q)⁻¹ : ℂ) * (χ i₂ q : ℂ) * ((χ i₂ g)⁻¹ : ℂ) := by
    intro q
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, _root_.mul_inv, inv_inv]
    ring
  calc (∑ q : G, (∑ i : I, ((χ i q)⁻¹ : ℂ)) * (∑ i : I, ((χ i (q⁻¹ * g))⁻¹ : ℂ)))
      = ∑ q : G, ∑ i₁ : I, ∑ i₂ : I, ((χ i₁ q)⁻¹ : ℂ) * (χ i₂ q : ℂ) * ((χ i₂ g)⁻¹ : ℂ) :=
          Finset.sum_congr rfl fun q _ ↦ h1 q
    _ = ∑ i₁ : I, ∑ i₂ : I, ∑ q : G, ((χ i₁ q)⁻¹ : ℂ) * (χ i₂ q : ℂ) * ((χ i₂ g)⁻¹ : ℂ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_comm
    _ = ∑ i₁ : I, ∑ i₂ : I,
          (if i₁ = i₂ then (Fintype.card G : ℂ) else 0) * ((χ i₂ g)⁻¹ : ℂ) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [← Finset.sum_mul, char_ortho_finite (χ i₁) (χ i₂)]
          by_cases h : i₁ = i₂
          · subst h; simp
          · simp [h, hχ.ne h]
    _ = ∑ i₁ : I, (Fintype.card G : ℂ) * ((χ i₁ g)⁻¹ : ℂ) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          simp [ite_mul]
    _ = (Fintype.card G : ℂ) * ∑ i : I, ((χ i g)⁻¹ : ℂ) := (Finset.mul_sum _ _ _).symm

omit [IsTotallyReal F] in
lemma complex_idemp_cancel {a b S : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b * (a⁻¹ ^ 2 * (b * S)) = a⁻¹ * S := by
  rw [sq]; field_simp [ha, hb]

omit [IsTotallyReal F] in
lemma fGL2_idemp_core (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    [Fintype (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀))]
    [Fintype (H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m))]
    [((New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)).Normal]
    (ι_fun : H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m) →
      New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀))
    (hι_mem : ∀ q, (ι_fun q).out.1 ∈ H_GL2 v₀ m)
    (hι_mk : ∀ q, (QuotientGroup.mk (⟨(ι_fun q).out.1, hι_mem q⟩ : H_GL2 v₀ m) :
        H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) = q)
    (hι_inv : ∀ r : New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
      (hr : r.out.1 ∈ H_GL2 v₀ m) →
      ι_fun (QuotientGroup.mk (⟨r.out.1, hr⟩ : H_GL2 v₀ m)) = r)
    (g : GL (Fin 2) (New.LocField v₀)) :
    (((ObGL2 v₀ c₀).card : ℂ) /
      (Fintype.card (H_GL2 v₀ m ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) : ℂ)) *
      (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        fGL2 v₀ m hm ω u hu c₀ r.out.1 * fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g)) =
      fGL2 v₀ m hm ω u hu c₀ g := by
  have hcard_Ob : ((ObGL2 v₀ c₀).card : ℂ) ≠ 0 := by
    rw [ObGL2_card v₀ c₀ hc₀]
    exact_mod_cast mul_ne_zero v₀.q_ne_zero v₀.q_sub_one_pos.ne'
  have hcard_GH :
      (Fintype.card (H_GL2 v₀ m ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) : ℂ) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  rw [tsum_fintype]
  by_cases hg : g ∈ H_GL2 v₀ m
  · let χ : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀} →
        (H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) →* ℂˣ :=
      fun B ↦ QuotientGroup.lift
        ((New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m))
        (psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2))
        fun x hx ↦ (psiGL2_triv_succ v₀ m hm ω u hu (ObGL2_trace B.2) hx).2
    have hχ (B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀})
        (x : H_GL2 v₀ m) :
        χ B (QuotientGroup.mk x) = psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) x := rfl
    have hχ_inj : Function.Injective χ := by
      intro B₁ B₂ hB
      apply Subtype.ext
      refine psiGL2_inj v₀ m hm ω u hu hu_ne (ObGL2_trace B₁.2)
        (ObGL2_trace B₂.2) (MonoidHom.ext fun x ↦ ?_)
      rw [← hχ B₁ x, ← hχ B₂ x, hB]
    let S_H : Finset (New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
      Finset.univ.filter fun r ↦ r.out.1 ∈ H_GL2 v₀ m
    have h_zero_off : ∀ r ∈ Finset.univ, r ∉ S_H →
        fGL2 v₀ m hm ω u hu c₀ r.out.1 * fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g) = 0 := by
      intro r _ hr
      have hrH : r.out.1 ∉ H_GL2 v₀ m := by simpa [S_H] using hr
      rw [show fGL2 v₀ m hm ω u hu c₀ r.out.1 = 0 from by rw [fGL2, dite_eq_right hrH], zero_mul]
    have hsum_GH : ∑ r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        fGL2 v₀ m hm ω u hu c₀ r.out.1 * fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g) =
        ∑ q : H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m),
          ((ObGL2 v₀ c₀).card : ℂ)⁻¹ ^ 2 *
            ((∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
                ((χ B q)⁻¹ : ℂ)) *
             (∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
                ((χ B (q⁻¹ * QuotientGroup.mk ⟨g, hg⟩))⁻¹ : ℂ))) := by
      rw [← Finset.sum_subset (Finset.subset_univ S_H) h_zero_off]
      refine Finset.sum_bij'
        (fun r hr ↦ (QuotientGroup.mk (⟨r.out.1, (Finset.mem_filter.mp hr).2⟩ : H_GL2 v₀ m) :
          H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)))
        (fun q _ ↦ ι_fun q)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hι_mem q⟩)
        (fun r hr ↦ hι_inv r (Finset.mem_filter.mp hr).2)
        (fun q _ ↦ hι_mk q)
        (fun r hr ↦ ?_)
      have hrH : r.out.1 ∈ H_GL2 v₀ m := (Finset.mem_filter.mp hr).2
      have hrgH : r.out.1⁻¹ * g ∈ H_GL2 v₀ m :=
        (H_GL2 v₀ m).mul_mem ((H_GL2 v₀ m).inv_mem hrH) hg
      rw [fGL2, dite_eq_left hrH, fGL2, dite_eq_left hrgH]
      have hq : (QuotientGroup.mk (⟨r.out.1, hrH⟩ : H_GL2 v₀ m) :
            H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m))⁻¹ *
            QuotientGroup.mk (⟨g, hg⟩ : H_GL2 v₀ m) =
          QuotientGroup.mk (⟨r.out.1⁻¹ * g, hrgH⟩ : H_GL2 v₀ m) := rfl
      rw [hq]
      have hs1 : (∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
            ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) ⟨r.out.1, hrH⟩)⁻¹ : ℂ)) =
          ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
            ((χ B (QuotientGroup.mk (⟨r.out.1, hrH⟩ : H_GL2 v₀ m)))⁻¹ : ℂ) :=
        Finset.sum_congr rfl fun B _ ↦ by rw [hχ]
      have hs2 : (∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
            ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) ⟨r.out.1⁻¹ * g, hrgH⟩)⁻¹ : ℂ)) =
          ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
            ((χ B (QuotientGroup.mk (⟨r.out.1⁻¹ * g, hrgH⟩ : H_GL2 v₀ m)))⁻¹ : ℂ) :=
        Finset.sum_congr rfl fun B _ ↦ by rw [hχ]
      rw [hs1, hs2, sq]
      ring
    have hcp : (∑ q : H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m),
        (∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
          ((χ B q)⁻¹ : ℂ)) *
        (∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
          ((χ B (q⁻¹ * QuotientGroup.mk (⟨g, hg⟩ : H_GL2 v₀ m)))⁻¹ : ℂ))) =
        (Fintype.card (H_GL2 v₀ m ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) : ℂ) *
        ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
          ((χ B (QuotientGroup.mk (⟨g, hg⟩ : H_GL2 v₀ m)))⁻¹ : ℂ) :=
      char_proj_idemp χ hχ_inj (QuotientGroup.mk (⟨g, hg⟩ : H_GL2 v₀ m))
    have hsg : (∑ i : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
          ((χ i (QuotientGroup.mk (⟨g, hg⟩ : H_GL2 v₀ m)))⁻¹ : ℂ)) =
        ∑ B : {B : Matrix (Fin 2) (Fin 2) (New.ResField v₀) // B ∈ ObGL2 v₀ c₀},
          ((psiGL2 v₀ m hm ω u hu (ObGL2_trace B.2) ⟨g, hg⟩)⁻¹ : ℂ) :=
      Finset.sum_congr rfl fun B _ ↦ by rw [hχ]
    rw [hsum_GH, ← Finset.mul_sum, hcp, hsg, fGL2, dite_eq_left hg]
    exact complex_idemp_cancel hcard_Ob hcard_GH
  · have hterm_zero : ∀ r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        fGL2 v₀ m hm ω u hu c₀ r.out.1 * fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g) = 0 := by
      intro r
      by_cases hr : r.out.1 ∈ H_GL2 v₀ m
      · have hrg : r.out.1⁻¹ * g ∉ H_GL2 v₀ m := fun h ↦
          hg (by simpa using (H_GL2 v₀ m).mul_mem hr h)
        rw [show fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g) = 0 from by rw [fGL2, dite_eq_right hrg],
          mul_zero]
      · rw [show fGL2 v₀ m hm ω u hu c₀ r.out.1 = 0 from by rw [fGL2, dite_eq_right hr], zero_mul]
    rw [Finset.sum_eq_zero (fun r _ ↦ hterm_zero r), mul_zero, fGL2, dite_eq_right hg]

omit [IsTotallyReal F] in
lemma quotK0_finite (v₀ : New.FinPlace F) (m : ℕ) :
    Finite (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
  Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index_eq_card]
    exact (New.isCompact_localIntGL v₀).relIndex_ne_zero New.isOpen_localCongruence)

def quotH_to_K0 (v₀ : New.FinPlace F) (m : ℕ) :
    H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m) →
      New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀) :=
  Quotient.lift (fun x : H_GL2 v₀ m ↦ QuotientGroup.mk ⟨x.1, H_GL2_le_localIntGL v₀ m x.2⟩)
    fun _ _ hab ↦ QuotientGroup.eq.mpr
      ((QuotientGroup.leftRel_apply
        (s := (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m))).mp hab)

omit [IsTotallyReal F] in
lemma quotH_to_K0_inj (v₀ : New.FinPlace F) (m : ℕ) :
    Function.Injective (quotH_to_K0 v₀ m) := by
  intro q₁ q₂ hq
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q₂
  have h1 : (QuotientGroup.mk (⟨a.1, H_GL2_le_localIntGL v₀ m a.2⟩ : New.localIntGL (Fin 2) v₀) :
      New.localIntGL (Fin 2) v₀ ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) =
      QuotientGroup.mk (⟨b.1, H_GL2_le_localIntGL v₀ m b.2⟩ : New.localIntGL (Fin 2) v₀) := hq
  rw [QuotientGroup.eq] at h1 ⊢
  exact h1

omit [IsTotallyReal F] in
lemma quotH_finite (v₀ : New.FinPlace F) (m : ℕ) :
    Finite (H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) :=
  let _ := quotK0_finite v₀ m
  Finite.of_injective _ (quotH_to_K0_inj v₀ m)

omit [IsTotallyReal F] in
lemma quotH_normal (v₀ : New.FinPlace F) (m : ℕ) :
    ((New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)).Normal := ⟨fun _ hn g ↦ by
  change g.1 * _ * g.1⁻¹ ∈ New.localCongruence (Fin 2) v₀ m
  have h1 := localCongruence_conj_mem v₀ m
    ((New.localIntGL (Fin 2) v₀).inv_mem (H_GL2_le_localIntGL v₀ m g.2)) hn
  rwa [inv_inv] at h1⟩

omit [IsTotallyReal F] in
lemma quotH_to_K0_mem (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (q : H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) :
    (quotH_to_K0 v₀ m q).out.1 ∈ H_GL2 v₀ m := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hKm1_le_H : New.localCongruence (Fin 2) v₀ m ≤ H_GL2 v₀ m := fun k hk ↦
    Subgroup.mem_sup_right (localCongruence_antitone v₀ (by omega : m - 1 ≤ m) hk)
  have hmk : QuotientGroup.mk (quotH_to_K0 v₀ m (QuotientGroup.mk x)).out =
      (QuotientGroup.mk (⟨x.1, H_GL2_le_localIntGL v₀ m x.2⟩ : New.localIntGL (Fin 2) v₀) :
        New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
    QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at hmk
  have hdiff : ((quotH_to_K0 v₀ m (QuotientGroup.mk x)).out.1)⁻¹ * x.1 ∈
      New.localCongruence (Fin 2) v₀ m := hmk
  have heq : (quotH_to_K0 v₀ m (QuotientGroup.mk x)).out.1 =
      x.1 * (((quotH_to_K0 v₀ m (QuotientGroup.mk x)).out.1)⁻¹ * x.1)⁻¹ := by
    rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [heq]
  exact (H_GL2 v₀ m).mul_mem x.2 ((H_GL2 v₀ m).inv_mem (hKm1_le_H hdiff))

omit [IsTotallyReal F] in
lemma quotH_to_K0_mk (v₀ : New.FinPlace F) (m : ℕ) (hm : 1 ≤ m)
    (q : H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) :
    (QuotientGroup.mk (⟨(quotH_to_K0 v₀ m q).out.1, quotH_to_K0_mem v₀ m hm q⟩ : H_GL2 v₀ m) :
      H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) = q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hmk : QuotientGroup.mk (quotH_to_K0 v₀ m (QuotientGroup.mk x)).out =
      (QuotientGroup.mk (⟨x.1, H_GL2_le_localIntGL v₀ m x.2⟩ : New.localIntGL (Fin 2) v₀) :
        New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
    QuotientGroup.out_eq' _
  rw [QuotientGroup.eq] at hmk ⊢
  exact hmk

omit [IsTotallyReal F] in
lemma quotH_to_K0_inv (v₀ : New.FinPlace F) (m : ℕ)
    (r : New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀))
    (hr : r.out.1 ∈ H_GL2 v₀ m) :
    quotH_to_K0 v₀ m (QuotientGroup.mk (⟨r.out.1, hr⟩ : H_GL2 v₀ m)) = r :=
  QuotientGroup.out_eq' r

omit [IsTotallyReal F] in
lemma fGL2_idemp (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)] (m : ℕ) (hm : 1 ≤ m)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (u : New.ResField v₀ →+ Additive ℂˣ)
    (hu : ∀ (x : New.LocInt v₀) (ux : (New.LocInt v₀)ˣ),
      (ux : New.LocField v₀) = 1 + (New.uniformizer v₀ : New.LocField v₀) ^ (m : ℤ) * x →
      (u (IsLocalRing.residue (New.LocInt v₀) x)).toMul = ω ux)
    (hu_ne : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0) :
    ∃ c_idemp : ℂ, c_idemp ≠ 0 ∧ ∀ g : GL (Fin 2) (New.LocField v₀),
      c_idemp * (∑' r : New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀),
        fGL2 v₀ m hm ω u hu c₀ r.out.1 * fGL2 v₀ m hm ω u hu c₀ (r.out.1⁻¹ * g)) =
      fGL2 v₀ m hm ω u hu c₀ g := by
  have : Finite (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
    quotK0_finite v₀ m
  have : Fintype (New.localIntGL (Fin 2) v₀ ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) :=
    Fintype.ofFinite _
  have : Finite (H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) :=
    quotH_finite v₀ m
  have : Fintype (H_GL2 v₀ m ⧸ (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) :=
    Fintype.ofFinite _
  have : ((New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)).Normal :=
    quotH_normal v₀ m
  have hcard_Ob : ((ObGL2 v₀ c₀).card : ℂ) ≠ 0 := by
    rw [ObGL2_card v₀ c₀ hc₀]
    exact_mod_cast mul_ne_zero v₀.q_ne_zero v₀.q_sub_one_pos.ne'
  have hcard_GH :
      (Fintype.card (H_GL2 v₀ m ⧸
        (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) : ℂ) ≠ 0 :=
    by exact_mod_cast Fintype.card_ne_zero
  exact ⟨((ObGL2 v₀ c₀).card : ℂ) /
    (Fintype.card (H_GL2 v₀ m ⧸
      (New.localCongruence (Fin 2) v₀ m).subgroupOf (H_GL2 v₀ m)) : ℂ),
    div_ne_zero hcard_Ob hcard_GH,
    fGL2_idemp_core v₀ m hm ω u hu hu_ne c₀ hc₀ (quotH_to_K0 v₀ m)
      (quotH_to_K0_mem v₀ m hm) (quotH_to_K0_mk v₀ m hm) (quotH_to_K0_inv v₀ m)⟩

structure QuadPair {k : Type*} (t d : k) where
  fst : k
  snd : k
  deriving DecidableEq

omit [IsTotallyReal F] in
@[ext]
lemma QuadPair.ext {k : Type*} {t d : k} {a b : QuadPair t d}
    (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp only at h1 h2; subst h1 h2; rfl

section QuadPairInst

def quadNorm {k : Type*} [CommRing k] (t d : k) (x y : k) : k :=
  x ^ 2 + t * x * y + d * y ^ 2

lemma quadNorm_ne_zero {k : Type*} [Field k] {t d : k}
    (hirr : ∀ x : k, x ^ 2 - t * x + d ≠ 0) {x y : k} (hxy : ¬ (x = 0 ∧ y = 0)) :
    quadNorm t d x y ≠ 0 := by
  dsimp [quadNorm]
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := fun hx0 ↦ hxy ⟨hx0, rfl⟩
    simpa using pow_ne_zero 2 hx
  · intro h0
    apply hirr (-x / y)
    have h1 : (-x / y) ^ 2 - t * (-x / y) + d = (x ^ 2 + t * x * y + d * y ^ 2) / y ^ 2 := by
      field_simp [hy]; ring
    rw [h1, h0, zero_div]

def qpMul {k : Type*} [CommRing k] (t d : k) (a b : QuadPair t d) : QuadPair t d :=
  ⟨a.fst * b.fst - d * a.snd * b.snd,
    a.fst * b.snd + a.snd * b.fst + t * a.snd * b.snd⟩

def qpPow {k : Type*} [CommRing k] (t d : k) : ℕ → QuadPair t d → QuadPair t d
  | 0, _ => ⟨1, 0⟩
  | n + 1, a => qpMul t d (qpPow t d n a) a

end QuadPairInst
end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
