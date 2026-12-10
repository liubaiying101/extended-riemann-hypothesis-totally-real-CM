module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP19
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP21
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section SplitVanish

omit [NumberField.IsTotallyReal F] in
lemma localGL2SplitOrbitalFn_conj (v₀ : New.FinPlace F)
    (f : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hf_conj : ∀ k ∈ K_tree v₀, ∀ g, f (k⁻¹ * g * k) = f g)
    (γ₀ P : GL (Fin 2) (New.LocField v₀))
    (h_abel : ∀ a b, a ∈ Subgroup.centralizer ({γ₀} : Set _) →
      b ∈ Subgroup.centralizer ({γ₀} : Set _) → a * b = b * a) :
    ∃ c_P : ℂ,
      localGL2SplitOrbitalFn v₀ f (P * γ₀ * P⁻¹) = c_P * localGL2SplitOrbitalFn v₀ f γ₀ := by
  let G := GL (Fin 2) (New.LocField v₀)
  let K := K_tree v₀
  let γ := P * γ₀ * P⁻¹
  let Z₀ : Subgroup G := Subgroup.centralizer {γ₀}
  let Z : Subgroup G := Subgroup.centralizer {γ}
  have hZ_eq : ∀ g : G, g ∈ Z ↔ P⁻¹ * g * P ∈ Z₀ := by
    intro g
    simp only [Z, Z₀, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro hg
      calc γ₀ * (P⁻¹ * g * P) = P⁻¹ * (γ * g) * P := by dsimp [γ]; group
        _ = P⁻¹ * (g * γ) * P := by rw [hg]
        _ = (P⁻¹ * g * P) * γ₀ := by dsimp [γ]; group
    · intro hg
      calc γ * g = P * (γ₀ * (P⁻¹ * g * P)) * P⁻¹ := by dsimp [γ]; group
        _ = P * ((P⁻¹ * g * P) * γ₀) * P⁻¹ := by rw [hg]
        _ = g * γ := by dsimp [γ]; group
  let H0 : Subgroup G := Z ⊓ K
  let A : Subgroup G := Z₀ ⊓ K.map (MulAut.conj P⁻¹).toMonoidHom
  let B : Subgroup G := Z₀ ⊓ K
  let B1 : Subgroup G := Z₀ ⊓ K.map (MulAut.conj (1 : G)).toMonoidHom
  have hB1 : B = B1 := by ext x; simp [B, B1]
  have hfin_fun : ∀ (X Y X' Y' : Subgroup G), X = X' → Y = Y' →
      Finite (X ⧸ (X ⊓ Y).subgroupOf X) → Finite (X' ⧸ (X' ⊓ Y').subgroupOf X') := by
    rintro X Y X' Y' rfl rfl h; exact h
  have _ : Finite (A ⧸ (A ⊓ B).subgroupOf A) :=
    hfin_fun A B1 A B rfl hB1.symm (finite_subgroup_inter_K_tree v₀ Z₀ P⁻¹ 1)
  have _ : Finite (B ⧸ (A ⊓ B).subgroupOf B) := by
    rw [inf_comm A B]
    exact hfin_fun B1 A B A hB1.symm rfl (finite_subgroup_inter_K_tree v₀ Z₀ 1 P⁻¹)
  let c_P : ℂ := (Nat.card (A ⧸ (A ⊓ B).subgroupOf A) : ℂ) /
    (Nat.card (B ⧸ (A ⊓ B).subgroupOf B) : ℂ)
  refine ⟨c_P, ?_⟩
  let e_fn : DoubleCoset.Quotient (Z₀ : Set G) (K : Set G) → DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    fun q => Quotient.liftOn' q (fun g => DoubleCoset.mk Z K (P * g)) fun g₁ g₂ h => by
      obtain ⟨h₀, hh₀, k, hk, hg⟩ := DoubleCoset.rel_iff.mp h
      apply DoubleCoset.eq.mpr
      refine ⟨P * h₀ * P⁻¹, (hZ_eq _).mpr (by simpa [mul_assoc] using hh₀), k, hk, ?_⟩
      calc P * g₂ = P * (h₀ * g₁ * k) := by rw [hg]
        _ = (P * h₀ * P⁻¹) * (P * g₁) * k := by group
  let e_inv : DoubleCoset.Quotient (Z : Set G) (K : Set G) → DoubleCoset.Quotient (Z₀ : Set G) (K : Set G) :=
    fun q => Quotient.liftOn' q (fun g => DoubleCoset.mk Z₀ K (P⁻¹ * g)) fun g₁ g₂ h => by
      obtain ⟨h₁, hh₁, k, hk, hg⟩ := DoubleCoset.rel_iff.mp h
      apply DoubleCoset.eq.mpr
      refine ⟨P⁻¹ * h₁ * P, (hZ_eq _).mp hh₁, k, hk, ?_⟩
      calc P⁻¹ * g₂ = P⁻¹ * (h₁ * g₁ * k) := by rw [hg]
        _ = (P⁻¹ * h₁ * P) * (P⁻¹ * g₁) * k := by group
  let e : DoubleCoset.Quotient (Z₀ : Set G) (K : Set G) ≃ DoubleCoset.Quotient (Z : Set G) (K : Set G) :=
    { toFun := e_fn
      invFun := e_inv
      left_inv := fun q => by
        induction q using Quotient.inductionOn' with | h g =>
        change DoubleCoset.mk Z₀ K (P⁻¹ * (P * g)) = DoubleCoset.mk Z₀ K g
        rw [inv_mul_cancel_left]
      right_inv := fun q => by
        induction q using Quotient.inductionOn' with | h g =>
        change DoubleCoset.mk Z K (P * (P⁻¹ * g)) = DoubleCoset.mk Z K g
        rw [mul_inv_cancel_left] }
  let H_eq (g : G) : Subgroup G := Z ⊓ K.map (MulAut.conj g).toMonoidHom
  let H_q0 (g : G) : Subgroup G := Z₀ ⊓ K.map (MulAut.conj g).toMonoidHom
  have hterm (q₀ : DoubleCoset.Quotient (Z₀ : Set G) (K : Set G)) :
      ((Nat.card (H0 ⧸ (H0 ⊓ H_eq (e q₀).out).subgroupOf H0) : ℂ) /
        (Nat.card (H_eq (e q₀).out ⧸ (H0 ⊓ H_eq (e q₀).out).subgroupOf (H_eq (e q₀).out)) : ℂ)) *
        f ((e q₀).out⁻¹ * γ * (e q₀).out) =
      c_P * (((Nat.card (B ⧸ (B ⊓ H_q0 q₀.out).subgroupOf B) : ℂ) /
        (Nat.card (H_q0 q₀.out ⧸ (B ⊓ H_q0 q₀.out).subgroupOf (H_q0 q₀.out)) : ℂ)) *
        f (q₀.out⁻¹ * γ₀ * q₀.out)) := by
    have hq_rel : DoubleCoset.mk Z K (e q₀).out = DoubleCoset.mk Z K (P * q₀.out) := by
      rw [DoubleCoset.out_eq']
      conv_lhs => rw [← DoubleCoset.out_eq' q₀]
      rfl
    obtain ⟨h₁, hh₁, k, hk, hq_eq⟩ := DoubleCoset.eq.mp hq_rel.symm
    let h₀ : G := P⁻¹ * h₁ * P
    have hh₀ : h₀ ∈ Z₀ := (hZ_eq h₁).mp hh₁
    have hq_prod : (e q₀).out = P * h₀ * q₀.out * k := by
      calc (e q₀).out = h₁ * (P * q₀.out) * k := hq_eq
        _ = P * (P⁻¹ * h₁ * P) * q₀.out * k := by group
    have hf_eq : f ((e q₀).out⁻¹ * γ * (e q₀).out) = f (q₀.out⁻¹ * γ₀ * q₀.out) := by
      have hh₀_comm : h₀⁻¹ * γ₀ * h₀ = γ₀ := by
        have hc := Subgroup.mem_centralizer_iff.mp hh₀ γ₀ rfl
        calc h₀⁻¹ * γ₀ * h₀ = h₀⁻¹ * (γ₀ * h₀) := by group
          _ = h₀⁻¹ * (h₀ * γ₀) := by rw [hc]
          _ = γ₀ := by group
      have hconj_eq : (e q₀).out⁻¹ * γ * (e q₀).out = k⁻¹ * (q₀.out⁻¹ * γ₀ * q₀.out) * k := by
        rw [hq_prod]
        calc (P * h₀ * q₀.out * k)⁻¹ * (P * γ₀ * P⁻¹) * (P * h₀ * q₀.out * k)
            = k⁻¹ * q₀.out⁻¹ * (h₀⁻¹ * γ₀ * h₀) * q₀.out * k := by group
          _ = k⁻¹ * (q₀.out⁻¹ * γ₀ * q₀.out) * k := by rw [hh₀_comm]; group
      rw [hconj_eq]
      exact hf_conj k hk _
    let C : Subgroup G := H_q0 q₀.out
    let Hq : Subgroup G := H_eq (e q₀).out
    have hconj_A : H0.map (MulAut.conj P⁻¹).toMonoidHom = A := by
      ext x
      simp only [H0, A, Subgroup.mem_map, Subgroup.mem_inf]
      constructor
      · rintro ⟨y, ⟨hyZ, hyK⟩, rfl⟩
        refine ⟨(hZ_eq y).mp hyZ, y, hyK, rfl⟩
      · rintro ⟨hxZ, y, hyK, rfl⟩
        exact ⟨y, ⟨(hZ_eq y).mpr hxZ, hyK⟩, rfl⟩
    have hconj_C : Hq.map (MulAut.conj P⁻¹).toMonoidHom = C := by
      ext x
      simp only [Hq, C, H_eq, H_q0, Subgroup.mem_map, Subgroup.mem_inf]
      constructor
      · rintro ⟨y, ⟨hyZ, u, huK, rfl⟩, rfl⟩
        have hyZ' : P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P ∈ Z₀ := (hZ_eq _).mp hyZ
        have hcomm_x : h₀⁻¹ * (P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P) * h₀ =
            P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P := by
          calc h₀⁻¹ * (P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P) * h₀
              = h₀⁻¹ * ((P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P) * h₀) := by group
            _ = h₀⁻¹ * (h₀ * (P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P)) := by
                rw [h_abel _ _ hyZ' hh₀]
            _ = P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P := by group
        refine ⟨hyZ', k * u * k⁻¹, K.mul_mem (K.mul_mem hk huK) (K.inv_mem hk), ?_⟩
        change q₀.out * (k * u * k⁻¹) * q₀.out⁻¹ =
          P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P
        calc q₀.out * (k * u * k⁻¹) * q₀.out⁻¹
            = h₀⁻¹ * (P⁻¹ * ((P * h₀ * q₀.out * k) * u * (P * h₀ * q₀.out * k)⁻¹) * P) * h₀ := by group
          _ = h₀⁻¹ * (P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P) * h₀ := by rw [hq_prod]
          _ = P⁻¹ * ((e q₀).out * u * (e q₀).out⁻¹) * P := hcomm_x
      · rintro ⟨hxZ, u, huK, rfl⟩
        change q₀.out * u * q₀.out⁻¹ ∈ Z₀ at hxZ
        have hcomm_x : h₀ * (q₀.out * u * q₀.out⁻¹) * h₀⁻¹ = q₀.out * u * q₀.out⁻¹ := by
          calc h₀ * (q₀.out * u * q₀.out⁻¹) * h₀⁻¹
              = (h₀ * (q₀.out * u * q₀.out⁻¹)) * h₀⁻¹ := by group
            _ = ((q₀.out * u * q₀.out⁻¹) * h₀) * h₀⁻¹ := by rw [h_abel _ _ hh₀ hxZ]
            _ = q₀.out * u * q₀.out⁻¹ := by group
        refine ⟨P * (q₀.out * u * q₀.out⁻¹) * P⁻¹, ⟨?_, k⁻¹ * u * k,
            K.mul_mem (K.mul_mem (K.inv_mem hk) huK) hk, ?_⟩, ?_⟩
        · rw [hZ_eq]
          change P⁻¹ * (P * (q₀.out * u * q₀.out⁻¹) * P⁻¹) * P ∈ Z₀
          convert hxZ using 1; group
        · change (e q₀).out * (k⁻¹ * u * k) * (e q₀).out⁻¹ = P * (q₀.out * u * q₀.out⁻¹) * P⁻¹
          rw [hq_prod]
          calc (P * h₀ * q₀.out * k) * (k⁻¹ * u * k) * (P * h₀ * q₀.out * k)⁻¹
              = P * (h₀ * (q₀.out * u * q₀.out⁻¹) * h₀⁻¹) * P⁻¹ := by group
            _ = P * (q₀.out * u * q₀.out⁻¹) * P⁻¹ := by rw [hcomm_x]
        · change P⁻¹ * (P * (q₀.out * u * q₀.out⁻¹) * P⁻¹) * P = q₀.out * u * q₀.out⁻¹
          group
    have hc1 := quotient_inf_congr_mulAut (MulAut.conj P⁻¹) H0 Hq A C hconj_A hconj_C
    have hc2 := quotient_inf_congr_mulAut (MulAut.conj P⁻¹) Hq H0 C A hconj_C hconj_A
    rw [inf_comm Hq H0] at hc2
    rw [inf_comm C A] at hc2
    have _ : Finite (B ⧸ (B ⊓ C).subgroupOf B) :=
      hfin_fun B1 C B C hB1.symm rfl (finite_subgroup_inter_K_tree v₀ Z₀ 1 q₀.out)
    have _ : Finite (C ⧸ (B ⊓ C).subgroupOf C) := by
      rw [inf_comm B C]
      exact hfin_fun C B1 C B rfl hB1.symm (finite_subgroup_inter_K_tree v₀ Z₀ q₀.out 1)
    have _ : Finite (A ⧸ (A ⊓ C).subgroupOf A) :=
      finite_subgroup_inter_K_tree v₀ Z₀ P⁻¹ q₀.out
    have _ : Finite (C ⧸ (A ⊓ C).subgroupOf C) := by
      rw [inf_comm]; exact finite_subgroup_inter_K_tree v₀ Z₀ q₀.out P⁻¹
    have hcoc := subgroup_commens_cocycle A B C ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
    change ((Nat.card (H0 ⧸ (H0 ⊓ Hq).subgroupOf H0) : ℂ) /
        (Nat.card (Hq ⧸ (H0 ⊓ Hq).subgroupOf Hq) : ℂ)) * f ((e q₀).out⁻¹ * γ * (e q₀).out) =
      c_P * (((Nat.card (B ⧸ (B ⊓ C).subgroupOf B) : ℂ) /
        (Nat.card (C ⧸ (B ⊓ C).subgroupOf C) : ℂ)) * f (q₀.out⁻¹ * γ₀ * q₀.out))
    rw [hc1, hc2, hf_eq, ← hcoc]
    dsimp [c_P]
    ring
  dsimp only [localGL2SplitOrbitalFn]
  change (∑' q : DoubleCoset.Quotient (Z : Set G) (K : Set G),
      ((Nat.card (H0 ⧸ (H0 ⊓ H_eq q.out).subgroupOf H0) : ℂ) /
        (Nat.card (H_eq q.out ⧸ (H0 ⊓ H_eq q.out).subgroupOf (H_eq q.out)) : ℂ)) *
        f (q.out⁻¹ * γ * q.out)) =
    c_P * (∑' q₀ : DoubleCoset.Quotient (Z₀ : Set G) (K : Set G),
      ((Nat.card (B ⧸ (B ⊓ H_q0 q₀.out).subgroupOf B) : ℂ) /
        (Nat.card (H_q0 q₀.out ⧸ (B ⊓ H_q0 q₀.out).subgroupOf (H_q0 q₀.out)) : ℂ)) *
        f (q₀.out⁻¹ * γ₀ * q₀.out))
  rw [← Equiv.tsum_eq e]
  simp_rw [hterm, tsum_mul_left]

end SplitVanish

end Lib.HilbertGalois.LCO
