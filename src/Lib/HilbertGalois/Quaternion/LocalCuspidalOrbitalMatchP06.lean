module

public import Lib.Adelic.Adeles.Basic
public import Lib.Adelic.Hecke.ClassSums
public import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def IndSpace {G : Type} [Group G] (H : Subgroup G) (η : H →* ℂˣ) :
    Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ (g : G) (h : H), f (g * h.1) = ((η h)⁻¹ : ℂ) * f g}
  zero_mem' := fun _ _ => by simp
  add_mem' hf₁ hf₂ := fun g h => by
    simp only [Pi.add_apply, hf₁ g h, hf₂ g h, mul_add]
  smul_mem' c f hf := fun g h => by
    simp only [Pi.smul_apply, smul_eq_mul, hf g h]
    ring

def indRep {G : Type} [Group G] (H : Subgroup G) (η : H →* ℂˣ) :
    Representation ℂ G (IndSpace H η) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (g⁻¹ * x), fun x h => by
        have hx := f.2 (g⁻¹ * x) h
        rwa [mul_assoc] at hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_assoc]

noncomputable def indBasisFun {G : Type} [Group G] (H : Subgroup G) (η : H →* ℂˣ)
    (c : G ⧸ H) : IndSpace H η :=
  ⟨fun x => if hx : c.out⁻¹ * x ∈ H then ((η ⟨c.out⁻¹ * x, hx⟩)⁻¹ : ℂ) else 0, by
    intro g h
    by_cases hg : c.out⁻¹ * g ∈ H
    · have hgh : c.out⁻¹ * (g * h.1) ∈ H := by
        rw [← mul_assoc]; exact H.mul_mem hg h.2
      simp only [hg, ↓reduceDIte, hgh]
      have hmul : (⟨c.out⁻¹ * (g * h.1), hgh⟩ : H) = ⟨c.out⁻¹ * g, hg⟩ * h :=
        Subtype.ext (by simp [mul_assoc])
      rw [hmul, map_mul, Units.val_mul, mul_inv]
      ring
    · have hgh : c.out⁻¹ * (g * h.1) ∉ H := by
        intro hm
        apply hg
        have : c.out⁻¹ * g = (c.out⁻¹ * (g * h.1)) * (h⁻¹).1 := by
          simp [mul_assoc]
        rw [this]
        exact H.mul_mem hm (H.inv_mem h.2)
      simp only [hg, ↓reduceDIte, hgh, mul_zero]⟩

noncomputable def indSpaceBasis {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (η : H →* ℂˣ) :
    Module.Basis (G ⧸ H) ℂ (IndSpace H η) := by
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine Module.Basis.mk (v := indBasisFun H η) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro a ha c
    have hpt := congrArg (fun f : IndSpace H η => f.1 c.out) ha
    simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hpt
    have hterm : ∀ c' : G ⧸ H, (indBasisFun H η c').1 c.out = if c' = c then 1 else 0 := by
      intro c'
      by_cases hcc' : c' = c
      · subst hcc'
        have hm : c'.out⁻¹ * c'.out ∈ H := by rw [inv_mul_cancel]; exact H.one_mem
        simp only [indBasisFun, hm, ↓reduceDIte, ↓reduceIte]
        have h1 : (⟨c'.out⁻¹ * c'.out, hm⟩ : H) = 1 := Subtype.ext (inv_mul_cancel _)
        rw [h1, map_one, Units.val_one, inv_one]
      · have hnm : c'.out⁻¹ * c.out ∉ H := by
          intro hm
          apply hcc'
          have hq : (c'.out : G ⧸ H) = (c.out : G ⧸ H) :=
            QuotientGroup.eq.mpr hm
          simpa [QuotientGroup.out_eq'] using hq
        simp only [indBasisFun, hnm, ↓reduceDIte, hcc', ↓reduceIte]
    simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hpt
    exact hpt
  · intro f _
    have hf_eq : f = ∑ c : G ⧸ H, f.1 c.out • indBasisFun H η c := by
      ext x
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul]
      let c₀ : G ⧸ H := (x : G ⧸ H)
      have hc₀_mem : c₀.out⁻¹ * x ∈ H := by
        change ((x : G ⧸ H).out)⁻¹ * x ∈ H
        exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : G ⧸ H))
      have hterm : ∀ c : G ⧸ H,
          f.1 c.out * (indBasisFun H η c).1 x = if c = c₀ then f.1 x else 0 := by
        intro c
        by_cases hc : c = c₀
        · rw [hc]
          simp only [indBasisFun, hc₀_mem, ↓reduceDIte, ↓reduceIte]
          have hf' := f.2 c₀.out ⟨c₀.out⁻¹ * x, hc₀_mem⟩
          have hmul_x : c₀.out * (c₀.out⁻¹ * x) = x := mul_inv_cancel_left _ _
          rw [hmul_x] at hf'
          rw [hf']
          ring
        · have hnm : c.out⁻¹ * x ∉ H := by
            intro hm
            apply hc
            have hq : (c.out : G ⧸ H) = (x : G ⧸ H) := QuotientGroup.eq.mpr hm
            simpa [c₀, QuotientGroup.out_eq'] using hq
          simp only [indBasisFun, hnm, ↓reduceDIte, mul_zero, hc, ↓reduceIte]
      simp [hterm]
    rw [hf_eq]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

lemma indRep_character {G : Type} [Group G] [Fintype G] (H : Subgroup G) (η : H →* ℂˣ)
    (g : G) :
    (indRep H η).character g =
      (Nat.card H : ℂ)⁻¹ * ∑ y : G,
        if h : y⁻¹ * g * y ∈ H then (η ⟨y⁻¹ * g * y, h⟩ : ℂ) else 0 := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite _
  have : Fintype H := Fintype.ofFinite _
  let B := indSpaceBasis H η
  have hrepr : ∀ (f : IndSpace H η) (c : G ⧸ H), B.repr f c = f.1 c.out := by
    intro f c
    have hf_eq : f = ∑ c' : G ⧸ H, f.1 c'.out • B c' := by
      ext x
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul]
      let c₀ : G ⧸ H := (x : G ⧸ H)
      have hc₀_mem : c₀.out⁻¹ * x ∈ H := by
        change ((x : G ⧸ H).out)⁻¹ * x ∈ H
        exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : G ⧸ H))
      have hterm : ∀ c' : G ⧸ H, f.1 c'.out * (B c').1 x = if c' = c₀ then f.1 x else 0 := by
        intro c'
        by_cases hc : c' = c₀
        · rw [hc]
          have hB : (B c₀).1 x = ((η ⟨c₀.out⁻¹ * x, hc₀_mem⟩)⁻¹ : ℂ) := by
            simp [B, indSpaceBasis, indBasisFun, hc₀_mem]
          rw [hB]
          have hf' := f.2 c₀.out ⟨c₀.out⁻¹ * x, hc₀_mem⟩
          rw [mul_inv_cancel_left] at hf'
          rw [hf', mul_comm]; simp
        · have hnm : c'.out⁻¹ * x ∉ H := by
            intro hm; apply hc
            have hq : (c'.out : G ⧸ H) = (x : G ⧸ H) := QuotientGroup.eq.mpr hm
            simpa [c₀, QuotientGroup.out_eq'] using hq
          have hB : (B c').1 x = 0 := by
            simp [B, indSpaceBasis, indBasisFun, hnm]
          rw [hB, mul_zero]; simp [hc]
      simp [hterm]
    conv_lhs => rw [hf_eq]
    simp [map_sum, map_smul, Finsupp.single_apply]
  have htr : (indRep H η).character g =
      ∑ c : G ⧸ H, if h : c.out⁻¹ * g * c.out ∈ H then (η ⟨c.out⁻¹ * g * c.out, h⟩ : ℂ) else 0 := by
    rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr]
    have hB_def : (B c).1 = (indBasisFun H η c).1 := by simp [B, indSpaceBasis]
    change (B c).1 (g⁻¹ * c.out) = _
    rw [hB_def, indBasisFun]
    by_cases hm : c.out⁻¹ * g * c.out ∈ H
    · have hminv : c.out⁻¹ * (g⁻¹ * c.out) ∈ H := by
        have heq : c.out⁻¹ * (g⁻¹ * c.out) = (c.out⁻¹ * g * c.out)⁻¹ := by group
        rw [heq]; exact H.inv_mem hm
      simp only [hm, ↓reduceDIte, hminv]
      have hsub : (⟨c.out⁻¹ * (g⁻¹ * c.out), hminv⟩ : H) = (⟨c.out⁻¹ * g * c.out, hm⟩ : H)⁻¹ :=
        Subtype.ext (by change c.out⁻¹ * (g⁻¹ * c.out) = (c.out⁻¹ * g * c.out)⁻¹; group)
      rw [hsub, map_inv, Units.val_inv_eq_inv_val, inv_inv]
    · have hminv : c.out⁻¹ * (g⁻¹ * c.out) ∉ H := by
        intro h1; apply hm
        have heq : c.out⁻¹ * g * c.out = (c.out⁻¹ * (g⁻¹ * c.out))⁻¹ := by group
        rw [heq]; exact H.inv_mem h1
      simp only [hm, ↓reduceDIte, hminv]
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun ⟨c, h⟩ => c.out * h.1
      invFun := fun y => ((y : G ⧸ H), ⟨(y : G ⧸ H).out⁻¹ * y,
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (y : G ⧸ H))⟩)
      left_inv := fun ⟨c, h⟩ => by
        have hq : ((c.out * h.1 : G) : G ⧸ H) = c := by
          have h1 : ((c.out * h.1 : G) : G ⧸ H) = (c.out : G ⧸ H) := by
            rw [QuotientGroup.eq]; simp [H.inv_mem h.2]
          rw [h1]; exact QuotientGroup.out_eq' c
        refine Prod.ext hq ?_
        apply Subtype.ext
        dsimp only
        rw [hq]
        group
      right_inv := fun y => by simp [mul_inv_cancel_left] }
  have hsum_y : ∑ y : G, (if h : y⁻¹ * g * y ∈ H then (η ⟨y⁻¹ * g * y, h⟩ : ℂ) else 0) =
      (Nat.card H : ℂ) * ∑ c : G ⧸ H,
        (if h : c.out⁻¹ * g * c.out ∈ H then (η ⟨c.out⁻¹ * g * c.out, h⟩ : ℂ) else 0) := by
    rw [← Fintype.sum_equiv e (fun p =>
      if h : (e p)⁻¹ * g * e p ∈ H then (η ⟨(e p)⁻¹ * g * e p, h⟩ : ℂ) else 0)
      (fun y => if h : y⁻¹ * g * y ∈ H then (η ⟨y⁻¹ * g * y, h⟩ : ℂ) else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ (c : G ⧸ H) (h₀ : H),
        (if h : (e (c, h₀))⁻¹ * g * e (c, h₀) ∈ H then
          (η ⟨(e (c, h₀))⁻¹ * g * e (c, h₀), h⟩ : ℂ) else 0) =
        (if h : c.out⁻¹ * g * c.out ∈ H then (η ⟨c.out⁻¹ * g * c.out, h⟩ : ℂ) else 0) := by
      intro c h₀
      change (if h : (c.out * h₀.1)⁻¹ * g * (c.out * h₀.1) ∈ H then
          (η ⟨(c.out * h₀.1)⁻¹ * g * (c.out * h₀.1), h⟩ : ℂ) else 0) = _
      by_cases hm : c.out⁻¹ * g * c.out ∈ H
      · have hm' : (c.out * h₀.1)⁻¹ * g * (c.out * h₀.1) ∈ H := by
          have heq : (c.out * h₀.1)⁻¹ * g * (c.out * h₀.1) =
              h₀.1⁻¹ * (c.out⁻¹ * g * c.out) * h₀.1 := by group
          rw [heq]; exact H.mul_mem (H.mul_mem (H.inv_mem h₀.2) hm) h₀.2
        simp only [hm, ↓reduceDIte, hm']
        have hconj : (⟨(c.out * h₀.1)⁻¹ * g * (c.out * h₀.1), hm'⟩ : H) =
            h₀⁻¹ * ⟨c.out⁻¹ * g * c.out, hm⟩ * h₀ :=
          Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
        rw [hconj, map_mul, map_mul, map_inv, mul_assoc, mul_left_comm (η h₀)⁻¹,
          inv_mul_cancel, mul_one]
      · have hm' : (c.out * h₀.1)⁻¹ * g * (c.out * h₀.1) ∉ H := by
          intro h1; apply hm
          have heq : c.out⁻¹ * g * c.out =
              h₀.1 * ((c.out * h₀.1)⁻¹ * g * (c.out * h₀.1)) * h₀.1⁻¹ := by group
          rw [heq]; exact H.mul_mem (H.mul_mem h₀.2 h1) (H.inv_mem h₀.2)
        simp only [hm, ↓reduceDIte, hm']
    have hsum_inner (c : G ⧸ H) :
        (∑ h₀ : H, if h : (e (c, h₀))⁻¹ * g * e (c, h₀) ∈ H then
          (η ⟨(e (c, h₀))⁻¹ * g * e (c, h₀), h⟩ : ℂ) else 0) =
        (Nat.card H : ℂ) *
          (if h : c.out⁻¹ * g * c.out ∈ H then (η ⟨c.out⁻¹ * g * c.out, h⟩ : ℂ) else 0) := by
      calc _ = ∑ _h₀ : H, (if h : c.out⁻¹ * g * c.out ∈ H then
              (η ⟨c.out⁻¹ * g * c.out, h⟩ : ℂ) else 0) := Finset.sum_congr rfl fun h₀ _ => hinner c h₀
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    simp_rw [hsum_inner]
    rw [← Finset.mul_sum]
  rw [htr, hsum_y, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

def cuspSubgroup (k : Type) [Field k] : Subgroup (GL (Fin 2) k) where
  carrier := {M | M.val 1 0 = 0 ∧ M.val 0 0 = M.val 1 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change (a.val * b.val) 1 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, hb.1]
    · change (a.val * b.val) 0 0 = (a.val * b.val) 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by
    have ha_inv : (a⁻¹ : GL (Fin 2) k).val = a.val⁻¹ := (Matrix.inv_eq_right_inv (Units.mul_inv a)).symm
    change (a⁻¹ : GL (Fin 2) k).val 1 0 = 0 ∧
      (a⁻¹ : GL (Fin 2) k).val 0 0 = (a⁻¹ : GL (Fin 2) k).val 1 1
    rw [ha_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two]
    refine ⟨?_, ?_⟩
    · simp [ha.1]
    · simp [ha.2]

omit [NumberField.IsTotallyReal F] in
lemma exists_nontrivial_addChar (v₀ : New.FinPlace F) :
    ∃ ψ : Multiplicative (New.ResField v₀) →* ℂˣ,
      ∃ a : New.ResField v₀, ψ (Multiplicative.ofAdd a) ≠ 1 := by
  let k := New.ResField v₀
  have : Finite k := New.instFiniteResField v₀
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hchar_k, _, hp_prime, _⟩ := FiniteField.card' (K := k)
  have : CharP k p := hchar_k
  let : Algebra (ZMod p) k := ZMod.algebra k p
  have hp_pos : 0 < p := hp_prime.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  let B := Module.Free.chooseBasis (ZMod p) k
  have hne : B.repr (1 : k) ≠ 0 := fun h0 =>
    one_ne_zero (B.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp hne
  let φ : k →+ ZMod p := (B.coord i₀).toAddMonoidHom
  let ψfun : k → ℂ := fun x => Complex.exp (2 * Real.pi * Complex.I * ((φ x).val : ℂ) / p)
  have hψ_mul : ∀ x y : k, ψfun (x + y) = ψfun x * ψfun y := by
    intro x y
    dsimp only [ψfun]
    rw [← Complex.exp_add, map_add, ZMod.val_add]
    let rmod : ℕ := ((φ x).val + (φ y).val) % p
    let qdiv : ℕ := ((φ x).val + (φ y).val) / p
    have hdiv_nat : (φ x).val + (φ y).val = rmod + p * qdiv :=
      (Nat.mod_add_div ((φ x).val + (φ y).val) p).symm
    have hdiv : ((φ x).val : ℂ) + ((φ y).val : ℂ) = (rmod : ℂ) + (p : ℂ) * ((qdiv : ℤ) : ℂ) := by
      exact_mod_cast hdiv_nat
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
    have h_eq : (2 * Real.pi * Complex.I * ((φ x).val : ℂ) / p +
          2 * Real.pi * Complex.I * ((φ y).val : ℂ) / p) =
        2 * Real.pi * Complex.I * (rmod : ℂ) / p +
          (qdiv : ℤ) * (2 * Real.pi * Complex.I) := by
      calc 2 * Real.pi * Complex.I * ((φ x).val : ℂ) / p +
            2 * Real.pi * Complex.I * ((φ y).val : ℂ) / p
          = (2 * Real.pi * Complex.I / p) * (((φ x).val : ℂ) + ((φ y).val : ℂ)) := by ring
        _ = (2 * Real.pi * Complex.I / p) * ((rmod : ℂ) + (p : ℂ) * ((qdiv : ℤ) : ℂ)) := by rw [hdiv]
        _ = 2 * Real.pi * Complex.I * (rmod : ℂ) / p +
              (qdiv : ℤ) * (2 * Real.pi * Complex.I) := by
            field_simp [hp0]
    rw [h_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  refine ⟨
    { toFun := fun x => Units.mk0 (ψfun x.toAdd) (Complex.exp_ne_zero _)
      map_one' := by
        apply Units.ext
        simp [ψfun]
      map_mul' := fun x y => by
        apply Units.ext
        exact hψ_mul x.toAdd y.toAdd }, 1, ?_⟩
  intro heq
  have h1 : ψfun 1 = 1 := congrArg Units.val heq
  dsimp only [ψfun] at h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨m, hm⟩ := h1
  have hm_eq : ((φ 1).val : ℂ) / p = m := by
    have h2π : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_left_cancel₀ h2π
    calc (2 * Real.pi * Complex.I) * (((φ 1).val : ℂ) / p)
        = 2 * Real.pi * Complex.I * ((φ 1).val : ℂ) / p := by ring
      _ = m * (2 * Real.pi * Complex.I) := hm
      _ = (2 * Real.pi * Complex.I) * m := by ring
  have hm_real : ((φ 1).val : ℝ) / p = (m : ℝ) := by
    have h_eq : (((((φ 1).val : ℝ) / p : ℝ) : ℂ)) = ((m : ℝ) : ℂ) := by
      push_cast
      exact hm_eq
    exact Complex.ofReal_injective h_eq
  have h_pos : (0 : ℝ) < ((φ 1).val : ℝ) / p := by
    have hv_pos : 0 < (φ 1).val := Nat.pos_of_ne_zero (fun h0 => by
      apply hi₀
      change φ 1 = 0
      rw [← ZMod.natCast_zmod_val (φ 1), h0, Nat.cast_zero])
    positivity
  have h_lt1 : ((φ 1).val : ℝ) / p < 1 := by
    rw [div_lt_one (by exact_mod_cast hp_pos)]
    exact_mod_cast ZMod.val_lt (φ 1)
  have hm_gt : (0 : ℤ) < m := by
    exact_mod_cast (hm_real ▸ h_pos)
  have hm_lt : m < (1 : ℤ) := by
    exact_mod_cast (hm_real ▸ h_lt1)
  omega

omit [NumberField.IsTotallyReal F] in
lemma sum_nontrivial_addChar {k : Type} [Field k] [Fintype k]
    (ψ : Multiplicative k →* ℂˣ) {a : k} (ha : ψ (Multiplicative.ofAdd a) ≠ 1) :
    ∑ u : k, (ψ (Multiplicative.ofAdd u) : ℂ) = 0 := by
  let S : ℂ := ∑ u : k, (ψ (Multiplicative.ofAdd u) : ℂ)
  have hmul : (ψ (Multiplicative.ofAdd a) : ℂ) * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hstep : ∀ u : k, (ψ (Multiplicative.ofAdd a) : ℂ) * (ψ (Multiplicative.ofAdd u) : ℂ) =
        (ψ (Multiplicative.ofAdd (a + u)) : ℂ) := by
      intro u
      rw [← Units.val_mul, ← map_mul, ← ofAdd_add]
    simp_rw [hstep]
    exact Fintype.sum_equiv (Equiv.addLeft a)
      (fun u => (ψ (Multiplicative.ofAdd (a + u)) : ℂ))
      (fun u => (ψ (Multiplicative.ofAdd u) : ℂ)) (fun _ => rfl)
  have hfac : ((ψ (Multiplicative.ofAdd a) : ℂ) - 1) * S = 0 := by linear_combination hmul
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd (Units.ext (sub_eq_zero.mp h0)) ha
  · exact h0

omit [NumberField.IsTotallyReal F] in
lemma sum_units_nontrivial_addChar {k : Type} [Field k] [Fintype k]
    (ψ : Multiplicative k →* ℂˣ) {a : k} (ha : ψ (Multiplicative.ofAdd a) ≠ 1) :
    ∑ u : kˣ, (ψ (Multiplicative.ofAdd u.1) : ℂ) = -1 := by
  have h0 := sum_nontrivial_addChar ψ ha
  have hsplit : ∑ u : k, (ψ (Multiplicative.ofAdd u) : ℂ) =
      (ψ (Multiplicative.ofAdd (0 : k)) : ℂ) +
        ∑ u ∈ Finset.univ.erase (0 : k), (ψ (Multiplicative.ofAdd u) : ℂ) :=
    (Finset.add_sum_erase Finset.univ (fun u : k => (ψ (Multiplicative.ofAdd u) : ℂ))
      (Finset.mem_univ 0)).symm
  have h1 : (ψ (Multiplicative.ofAdd (0 : k)) : ℂ) = 1 := by
    rw [ofAdd_zero, map_one, Units.val_one]
  let e : kˣ ≃ {u : k // u ≠ 0} :=
    { toFun := fun u => ⟨u.1, u.ne_zero⟩
      invFun := fun u => Units.mk0 u.1 u.2
      left_inv := fun u => Units.ext rfl
      right_inv := fun u => Subtype.ext rfl }
  have hsub : ∑ u ∈ Finset.univ.erase (0 : k), (ψ (Multiplicative.ofAdd u) : ℂ) =
      ∑ u : kˣ, (ψ (Multiplicative.ofAdd u.1) : ℂ) := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : k))]
    let e2 : kˣ ≃ (Finset.univ.erase (0 : k) : Finset k) :=
      { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩⟩
        invFun := fun u => Units.mk0 u.1 (Finset.mem_erase.mp u.2).1
        left_inv := fun u => Units.ext rfl
        right_inv := fun u => Subtype.ext rfl }
    exact (Fintype.sum_equiv e2 (fun u : kˣ => (ψ (Multiplicative.ofAdd u.1) : ℂ))
      (fun u : (Finset.univ.erase (0 : k) : Finset k) => (ψ (Multiplicative.ofAdd u.1) : ℂ))
      (fun _ => rfl)).symm
  rw [hsplit, h1, hsub] at h0
  linear_combination h0

end Lib.HilbertGalois.LCO
