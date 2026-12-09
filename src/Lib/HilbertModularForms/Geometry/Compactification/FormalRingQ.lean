module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Lib.HilbertModularForms.Analytic.QExpansion
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Formal `q`-Series Rings `Q_{C, 0}(R)` and Weight-`k` Modules `Q_{C, k}(R)` (Sil24 §6.2) -/

@[expose] public section
noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The positive-or-zero support `M_+ ∪ {0}` of a fractional ideal `M`. -/
abbrev PosSupport (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Type :=
  {ν : F // ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧ (ν = 0 ∨ NumberField.IsTotallyPositive ν)}

namespace PosSupport
def zero (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : PosSupport M := ⟨0, FractionalIdeal.zero_mem _, Or.inl rfl⟩
def add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M) : PosSupport M :=
  ⟨a.1 + b.1, Submodule.add_mem _ a.2.1 b.2.1, a.2.2.elim (fun h ↦ by simpa [h] using b.2.2)
    fun ha ↦ b.2.2.elim (fun h ↦ by simpa [h] using Or.inr ha) fun hb ↦
      Or.inr (NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        rw [map_add]; exact add_pos (NumberField.isTotallyPositive_iff.mp ha w hw) (NumberField.isTotallyPositive_iff.mp hb w hw))⟩
def smulUnit {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (ν : PosSupport M) : PosSupport M :=
  ⟨((u : 𝓞 F) : F) * ν.1, by simpa [Algebra.smul_def] using Submodule.smul_mem _ (u : 𝓞 F) ν.2.1,
    ν.2.2.elim (fun h ↦ Or.inl (by simp [h])) (fun h ↦ Or.inr ((NumberField.mem_totallyPositiveIntegerUnits.mp hu).mul h))⟩
end PosSupport

theorem finite_posPairs (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ν : PosSupport M) :
    {p : PosSupport M × PosSupport M | p.1.1 + p.2.1 = ν.1}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : PosSupport M × PosSupport M ↦ p.1.1) ?_ ?_
  · refine ((Set.toFinite ({0, ν.1} : Set F)).union (finite_pos_split M ν.1)).subset ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    rcases a.2.2 with ha | ha; · exact Or.inl (Or.inl ha)
    · rcases b.2.2 with hb | hb; · exact Or.inl (Or.inr (by simpa [hb] using hab))
      · exact Or.inr ⟨a.2.1, ha, by rwa [← hab, add_sub_cancel_left]⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ (heq : a₁.1 = a₂.1)
    have h1 : a₁.1 + b₁.1 = ν.1 := h₁; have h2 : a₂.1 + b₂.1 = ν.1 := h₂; rw [heq] at h1
    exact Prod.ext (Subtype.ext heq) (Subtype.ext (add_left_cancel (h1.trans h2.symm)))

/-- Finite set of additive decompositions `a + b = ν` in `PosSupport M`. -/
def posPairs (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (ν : PosSupport M) : Finset (PosSupport M × PosSupport M) :=
  (finite_posPairs M ν).toFinset

/-- The formal `q`-series ring `R[[q^ν : ν ∈ M_+ ∪ {0}]]` with Cauchy convolution product. -/
@[ext] structure FormalQSeries (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (R : Type*) where coeff : PosSupport M → R

namespace FormalQSeries
open scoped Classical
variable {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]

lemma mem_posPairs {ν : PosSupport M} {p : PosSupport M × PosSupport M} :
    p ∈ posPairs M ν ↔ p.1.1 + p.2.1 = ν.1 := Set.Finite.mem_toFinset _

lemma posPairs_zero : posPairs M (PosSupport.zero M) = {(PosSupport.zero M, PosSupport.zero M)} := by
  ext ⟨a, b⟩; simp only [mem_posPairs, Finset.mem_singleton, Prod.ext_iff, Subtype.ext_iff, PosSupport.zero]
  refine ⟨fun hab ↦ a.2.2.elim (fun ha ↦ ⟨ha, by simpa [ha] using hab⟩) fun ha ↦ False.elim ?_, fun ⟨ha, hb⟩ ↦ by simp [ha, hb]⟩
  have w : InfinitePlace F := Classical.arbitrary _
  let emb := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have h1 : 0 < emb a.1 := NumberField.isTotallyPositive_iff.mp ha w (IsTotallyReal.isReal w)
  have h2 : 0 ≤ emb b.1 := b.2.2.elim (fun h ↦ by simp [h]) fun h ↦ (NumberField.isTotallyPositive_iff.mp h w (IsTotallyReal.isReal w)).le
  have hw := congrArg emb hab; rw [map_add, map_zero] at hw; linarith

/-- Multiplicative identity `1 · q^0` and Cauchy convolution product on `FormalQSeries`. -/
def oneOp : FormalQSeries F M R := ⟨fun ν ↦ if ν = PosSupport.zero M then 1 else 0⟩
def mulOp (f g : FormalQSeries F M R) : FormalQSeries F M R := ⟨fun ν ↦ ∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2⟩

lemma mulOp_comm (f g : FormalQSeries F M R) : mulOp f g = mulOp g f := by
  ext ν; exact Finset.sum_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ mem_posPairs.mpr (add_comm p.1.1 p.2.1 ▸ mem_posPairs.mp hp))
    (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp ↦ ⟨(p.2, p.1), mem_posPairs.mpr (add_comm p.1.1 p.2.1 ▸ mem_posPairs.mp hp), rfl⟩) fun _ _ ↦ mul_comm _ _

lemma oneOp_mulOp (f : FormalQSeries F M R) : mulOp oneOp f = f := by
  ext ν; change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then 1 else 0) * f.coeff p.2 = f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun ⟨a, b⟩ hab hne ↦ by
    by_cases ha : a = PosSupport.zero M
    · exact absurd (Prod.ext ha (Subtype.ext (by simpa [ha, PosSupport.zero] using mem_posPairs.mp hab))) hne
    · simp [ha]) fun h ↦ absurd (mem_posPairs.mpr (zero_add ν.1)) h]; simp

lemma mulOp_assoc (f g h : FormalQSeries F M R) : mulOp (mulOp f g) h = mulOp f (mulOp g h) := by
  ext ν; change ∑ p ∈ posPairs M ν, (∑ q ∈ posPairs M p.1, f.coeff q.1 * g.coeff q.2) * h.coeff p.2 =
    ∑ p ∈ posPairs M ν, f.coeff p.1 * ∑ q ∈ posPairs M p.2, g.coeff q.1 * h.coeff q.2
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma' (posPairs M ν) (fun p ↦ posPairs M p.1), Finset.sum_sigma' (posPairs M ν) (fun p ↦ posPairs M p.2)]
  refine Finset.sum_bij (fun x _ ↦ ⟨(x.2.1, PosSupport.add x.2.2 x.1.2), (x.2.2, x.1.2)⟩)
    (fun x hx ↦ by rw [Finset.mem_sigma, mem_posPairs, mem_posPairs] at hx ⊢; exact ⟨by change x.2.1.1 + (x.2.2.1 + x.1.2.1) = ν.1; rw [← add_assoc, hx.2, hx.1], rfl⟩)
    (fun ⟨⟨a₁, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨a₂, _⟩, ⟨_, _⟩⟩ h₂ hxy ↦ by
      simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq] at hxy; obtain ⟨⟨rfl, _⟩, rfl, rfl⟩ := hxy
      have ha : a₁ = a₂ := Subtype.ext ((mem_posPairs.mp (Finset.mem_sigma.mp h₁).2).symm.trans (mem_posPairs.mp (Finset.mem_sigma.mp h₂).2))
      subst ha; rfl)
    (fun y hy ↦ by
      rw [Finset.mem_sigma, mem_posPairs, mem_posPairs] at hy
      exact ⟨⟨(PosSupport.add y.1.1 y.2.1, y.2.2), (y.1.1, y.2.1)⟩,
        by rw [Finset.mem_sigma, mem_posPairs, mem_posPairs]; exact ⟨by change (y.1.1.1 + y.2.1.1) + y.2.2.1 = ν.1; rw [add_assoc, hy.2, hy.1], rfl⟩,
        Sigma.ext (Prod.ext rfl (Subtype.ext (by change y.2.1.1 + y.2.2.1 = y.1.2.1; exact hy.2))) (by simp)⟩) fun _ _ ↦ mul_assoc _ _ _

instance instCommRing : CommRing (FormalQSeries F M R) :=
  { zero := ⟨0⟩, add := fun f g ↦ ⟨f.coeff + g.coeff⟩, neg := fun f ↦ ⟨-f.coeff⟩, sub := fun f g ↦ ⟨f.coeff - g.coeff⟩,
    nsmul := fun n f ↦ ⟨n • f.coeff⟩, zsmul := fun n f ↦ ⟨n • f.coeff⟩, one := oneOp, mul := mulOp,
    add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _, zero_add := fun _ ↦ by ext; exact zero_add _,
    add_zero := fun _ ↦ by ext; exact add_zero _, add_comm := fun _ _ ↦ by ext; exact add_comm _ _,
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _, sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _,
    nsmul_zero := fun _ ↦ by ext; exact zero_nsmul _, nsmul_succ := fun _ _ ↦ by ext; exact succ_nsmul _ _,
    zsmul_zero' := fun _ ↦ by ext; exact zero_zsmul _,
    zsmul_neg' := fun n f ↦ by ext ν; change Int.negSucc n • f.coeff ν = -((n.succ : ℤ) • f.coeff ν); rw [negSucc_zsmul, natCast_zsmul],
    zsmul_succ' := fun n f ↦ by ext ν; change ((n : ℤ) + 1) • f.coeff ν = (n : ℤ) • f.coeff ν + f.coeff ν; rw [add_zsmul, one_zsmul],
    mul_comm := mulOp_comm, mul_assoc := mulOp_assoc, one_mul := oneOp_mulOp, mul_one := fun f ↦ (mulOp_comm f oneOp).trans (oneOp_mulOp f),
    zero_mul := fun f ↦ by ext ν; change ∑ p ∈ posPairs M ν, (0 : R) * f.coeff p.2 = 0; simp,
    mul_zero := fun f ↦ by ext ν; change ∑ p ∈ posPairs M ν, f.coeff p.1 * (0 : R) = 0; simp,
    left_distrib := fun f g h ↦ by ext ν; change ∑ p ∈ posPairs M ν, f.coeff p.1 * (g.coeff p.2 + h.coeff p.2) = _; simp_rw [mul_add, Finset.sum_add_distrib]; rfl,
    right_distrib := fun f g h ↦ by ext ν; change ∑ p ∈ posPairs M ν, (f.coeff p.1 + g.coeff p.1) * h.coeff p.2 = _; simp_rw [add_mul, Finset.sum_add_distrib]; rfl }

/-- Constant-term ring homomorphism `f ↦ f(0)` and constant series inclusion `r ↦ r · q^0`. -/
def constCoeffHom : FormalQSeries F M R →+* R :=
  { toFun := fun f ↦ f.coeff (PosSupport.zero M), map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    map_one' := by change (if PosSupport.zero M = PosSupport.zero M then (1 : R) else 0) = 1; simp,
    map_mul' := fun f g ↦ by change ∑ p ∈ posPairs M (PosSupport.zero M), _ = _; rw [posPairs_zero, Finset.sum_singleton] }
def constHom : R →+* FormalQSeries F M R :=
  { toFun := fun r ↦ ⟨fun ν ↦ if ν = PosSupport.zero M then r else 0⟩, map_one' := rfl, map_zero' := by ext; simp; rfl,
    map_add' := fun a b ↦ by ext ν; change (if ν = PosSupport.zero M then a + b else 0) = (if ν = PosSupport.zero M then a else 0) + (if ν = PosSupport.zero M then b else 0); split_ifs <;> simp,
    map_mul' := fun a b ↦ by
      ext ν; by_cases h0 : ν = PosSupport.zero M
      · subst h0; change _ = ∑ p ∈ posPairs M (PosSupport.zero M), _; rw [posPairs_zero, Finset.sum_singleton]; simp
      · change (if ν = PosSupport.zero M then a * b else 0) = ∑ p ∈ posPairs M ν, _
        simp only [h0, ↓reduceIte]; symm; refine Finset.sum_eq_zero fun p hp ↦ ?_
        by_cases h1 : p.1 = PosSupport.zero M <;> by_cases h2 : p.2 = PosSupport.zero M <;> simp [h1, h2]
        exact False.elim <| h0 (Subtype.ext (by have hs := mem_posPairs.mp hp; rw [← hs, h1, h2]; simp [PosSupport.zero])) }

/-- Ring automorphism induced by `u ∈ (𝓞_F)ˣ_+`: `(u • f)(ν) = f(u⁻¹ ν)`. -/
def smulUnit (u : (𝓞 F)ˣ) (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    FormalQSeries F M R →+* FormalQSeries F M R :=
  { toFun := fun f ↦ ⟨fun ν ↦ f.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν)⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
    map_one' := by
      ext ν; have hi : PosSupport.smulUnit u⁻¹ (inv_mem hu) ν = PosSupport.zero M ↔ ν = PosSupport.zero M := by
        simp [Subtype.ext_iff, PosSupport.smulUnit, PosSupport.zero, Units.ne_zero]
      change (if PosSupport.smulUnit u⁻¹ (inv_mem hu) ν = PosSupport.zero M then (1 : R) else 0) = if ν = PosSupport.zero M then 1 else 0; simp [hi],
    map_mul' := fun f g ↦ by
      ext ν; let φ := PosSupport.smulUnit (M := M) u⁻¹ (inv_mem hu); let ψ := PosSupport.smulUnit (M := M) u hu
      have hinv (a b : (𝓞 F)ˣ) (ha : a ∈ _) (hb : b ∈ _) (hab : a * b = 1) (x : PosSupport M) :
          PosSupport.smulUnit a ha (PosSupport.smulUnit b hb x) = x := Subtype.ext <| by
        change ((a : 𝓞 F) : F) * (((b : 𝓞 F) : F) * x.1) = x.1; rw [← mul_assoc]
        exact_mod_cast (show ((a : 𝓞 F) * (b : 𝓞 F)) • x.1 = x.1 by simp [← Units.val_mul, hab])
      have hψφ := hinv u u⁻¹ hu (inv_mem hu) (mul_inv_cancel u); have hφψ := hinv u⁻¹ u (inv_mem hu) hu (inv_mul_cancel u)
      refine Finset.sum_bij (fun p _ ↦ (ψ p.1, ψ p.2))
        (fun p hp ↦ mem_posPairs.mpr (by change ((u : 𝓞 F) : F) * p.1.1 + ((u : 𝓞 F) : F) * p.2.1 = ν.1; rw [← mul_add, mem_posPairs.mp hp]; exact congrArg Subtype.val (hψφ ν)))
        (fun p _ q _ h ↦ Prod.ext (by rw [← hφψ p.1, ← hφψ q.1]; exact congrArg φ (congrArg Prod.fst h)) (by rw [← hφψ p.2, ← hφψ q.2]; exact congrArg φ (congrArg Prod.snd h)))
        (fun p hp ↦ ⟨(φ p.1, φ p.2), mem_posPairs.mpr (by change ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * p.1.1) + ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * p.2.1) = _; rw [← mul_add, mem_posPairs.mp hp]; rfl), Prod.ext (hψφ _) (hψφ _)⟩)
        fun _ _ ↦ by dsimp only [φ, ψ]; rw [hφψ, hφψ] }
end FormalQSeries

/-- The formal `q`-series ring `Q_{C, 0}(R)` and weight-`k` module `Q_{C, k}(R)` (Sil24 §6.2). -/
def FormalRingQ0 (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (R : Type*) [CommRing R] : Subring (FormalQSeries F M R) :=
  { carrier := {f | ∀ u : U, FormalQSeries.smulUnit u.1 (hU u.2) f = f}, one_mem' := fun _ ↦ map_one _, zero_mem' := fun _ ↦ map_zero _,
    neg_mem' := fun ha u ↦ by rw [map_neg, ha u], mul_mem' := fun ha hb u ↦ by rw [map_mul, ha u, hb u], add_mem' := fun ha hb u ↦ by rw [map_add, ha u, hb u] }

def FormalModuleQk (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (ε : U →* ℤˣ) (k : ℤ) (R : Type*) [CommRing R] :
    Submodule (FormalRingQ0 M U hU R) (FormalQSeries F M R) :=
  { carrier := {f | ∀ u : U, FormalQSeries.smulUnit u.1 (hU u.2) f = ⟨fun ν ↦ ((ε u ^ k : ℤˣ) : R) * f.coeff ν⟩},
    zero_mem' := fun _ ↦ by ext; change (0 : R) = ((ε _ ^ k : ℤˣ) : R) * 0; simp,
    add_mem' := fun ha hb u ↦ by rw [map_add, ha u, hb u]; ext ν; exact (mul_add _ _ _).symm,
    smul_mem' := fun c f hf u ↦ by
      change FormalQSeries.smulUnit u.1 (hU u.2) (c.1 * f) = _; rw [map_mul, c.2 u, hf u]; ext ν
      change ∑ p ∈ posPairs M ν, c.1.coeff p.1 * (((ε u ^ k : ℤˣ) : R) * f.coeff p.2) = ((ε u ^ k : ℤˣ) : R) * ∑ p ∈ posPairs M ν, c.1.coeff p.1 * f.coeff p.2
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring }

def IsKAdmissible (k : ℤ) {U : Subgroup (𝓞 F)ˣ} (ε : U →* ℤˣ) : Prop := ∀ u : U, ε u ^ k = 1
def FormalRingQ0.augIdeal (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)) (R : Type*) [CommRing R] : Ideal (FormalRingQ0 M U hU R) :=
  RingHom.ker (FormalQSeries.constCoeffHom.comp (FormalRingQ0 M U hU R).subtype)

private def trPos {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M) : ℝ :=
  ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) ν.1
private lemma trPos_nonneg {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M) : 0 ≤ trPos ν :=
  Finset.sum_nonneg fun w _ ↦ ν.2.2.elim (fun h ↦ by simp [h])
    fun h ↦ (NumberField.isTotallyPositive_iff.mp h w (IsTotallyReal.isReal w)).le
private lemma trPos_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M) :
    trPos (PosSupport.add a b) = trPos a + trPos b := by simp [trPos, PosSupport.add, map_add, Finset.sum_add_distrib]

private lemma finite_posSupport_trace_le (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (B : ℝ) :
    {ν : PosSupport M | trPos ν ≤ B}.Finite := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := M.val.2
  have hd : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  let emb (w : InfinitePlace F) := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦ |emb w (d : F)| * max B 0
  refine ((Embeddings.finite_of_norm_le F ℂ C).preimage (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel₀ hd h))).subset ?_
  rintro ν (hν : trPos ν ≤ B); refine ⟨?_, fun φ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hdmem ν.1 ν.2.1; change IsIntegral ℤ ((d : F) * ν.1)
    rw [← Algebra.smul_def, ← ha]; exact NumberField.RingOfIntegers.isIntegral_coe a
  · let w : InfinitePlace F := InfinitePlace.mk φ
    have hnn : 0 ≤ emb w ν.1 := ν.2.2.elim (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    have hle : emb w ν.1 ≤ trPos ν := Finset.single_le_sum (fun w' _ ↦ ν.2.2.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w' (IsTotallyReal.isReal w')).le) (Finset.mem_univ w)
    have hnorm (x : F) : ‖φ x‖ = |emb w x| := by
      change w x = _; rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]
    change ‖φ ((d : F) * ν.1)‖ ≤ C; rw [map_mul, norm_mul, hnorm, hnorm, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (hle.trans (hν.trans (le_max_left _ _))) (abs_nonneg _)).trans
      (Finset.le_sup' (fun w : InfinitePlace F ↦ |emb w (d : F)| * max B 0) (Finset.mem_univ w))

private lemma exists_pos_trace_lower_bound (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν : PosSupport M, ν ≠ PosSupport.zero M → δ ≤ trPos ν := by
  classical
  let S : Set (PosSupport M) := {ν | ν ≠ PosSupport.zero M ∧ trPos ν ≤ 1}
  have hS : S.Finite := (finite_posSupport_trace_le M 1).subset fun _ h ↦ h.2
  by_cases hne : hS.toFinset.Nonempty
  · refine ⟨min 1 (hS.toFinset.inf' hne trPos), lt_min zero_lt_one ((Finset.lt_inf'_iff hne).mpr fun ν hν ↦
      Finset.sum_pos (fun w _ ↦ NumberField.isTotallyPositive_iff.mp
        (ν.2.2.resolve_left fun h ↦ (hS.mem_toFinset.mp hν).1 (Subtype.ext h)) w (IsTotallyReal.isReal w)) Finset.univ_nonempty),
      fun ν hν0 ↦ if h1 : trPos ν ≤ 1 then (min_le_right _ _).trans (Finset.inf'_le trPos (hS.mem_toFinset.mpr ⟨hν0, h1⟩))
        else (min_le_left _ _).trans (not_le.mp h1).le⟩
  · exact ⟨1, zero_lt_one, fun ν hν0 ↦ by by_contra! hlt; exact hne ⟨ν, hS.mem_toFinset.mpr ⟨hν0, hlt.le⟩⟩⟩

private lemma coeff_mul_zero_of_trace_lt {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    {a b : FormalQSeries F M R} {δ B : ℝ} (hδ : ∀ ν, ν ≠ PosSupport.zero M → δ ≤ trPos ν)
    (ha0 : a.coeff (PosSupport.zero M) = 0) (hb : ∀ ν, trPos ν < B → b.coeff ν = 0)
    {ν : PosSupport M} (hν : trPos ν < B + δ) : (a * b).coeff ν = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  by_cases hp1 : p.1 = PosSupport.zero M; · simp [hp1, ha0]
  have htr : trPos p.1 + trPos p.2 = trPos ν := by
    rw [← trPos_add]; exact congrArg (fun x : F ↦ ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) x) (FormalQSeries.mem_posPairs.mp hp)
  rw [hb p.2 (by linarith [hδ p.1 hp1]), mul_zero]

theorem isUnit_iff_constCoeff_formalQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R] (f : FormalQSeries F M R) : IsUnit f ↔ IsUnit (f.coeff (PosSupport.zero M)) := by
  classical
  refine ⟨fun h ↦ h.map FormalQSeries.constCoeffHom, fun ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_trace_lower_bound M
  let uinv : R := ((u⁻¹ : Rˣ) : R); let h : FormalQSeries F M R := 1 - FormalQSeries.constHom uinv * f
  have hh0 : h.coeff (PosSupport.zero M) = 0 := by
    have hc : FormalQSeries.constCoeffHom (FormalQSeries.constHom (F := F) (M := M) uinv) = uinv := ite_eq_left_iff.mpr fun hn ↦ absurd rfl hn
    change FormalQSeries.constCoeffHom h = 0; rw [map_sub, map_one, map_mul, hc]; change 1 - uinv * f.coeff (PosSupport.zero M) = 0; rw [← hu]; simp [uinv]
  have hhpow : ∀ (k : ℕ) (ν : PosSupport M), trPos ν < k * δ → (h ^ k).coeff ν = 0 := fun k ↦ by
    induction k with
    | zero => intro ν hν; exact absurd (trPos_nonneg ν) (not_le.mpr (by simpa using hν))
    | succ k ih => intro ν hν; rw [pow_succ']; exact coeff_mul_zero_of_trace_lt hδ hh0 ih (by push_cast at hν; linarith)
  let N (ν : PosSupport M) : ℕ := Nat.floor (trPos ν / δ) + 1
  have hN_gt (ν : PosSupport M) : trPos ν < N ν * δ := by rw [← div_lt_iff₀ hδpos]; push_cast [N]; exact Nat.lt_floor_add_one _
  let g : FormalQSeries F M R := ⟨fun ν ↦ ∑ k ∈ Finset.range (N ν), (h ^ k).coeff ν⟩
  have hinv : (1 - h) * g = 1 := by
    ext ν
    have hg_eq : ∀ p ∈ posPairs M ν, g.coeff p.2 = ∑ k ∈ Finset.range (N ν), (h ^ k).coeff p.2 := fun p hp ↦ by
      have hp_le : trPos p.2 ≤ trPos ν := by
        have hsum : trPos p.1 + trPos p.2 = trPos ν := by
          rw [← trPos_add]; exact congrArg (fun x : F ↦ ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) x) (FormalQSeries.mem_posPairs.mp hp)
        linarith [trPos_nonneg p.1]
      exact Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono (div_le_div_of_nonneg_right hp_le hδpos.le)) 1)) fun k _ hk ↦
        hhpow k p.2 (lt_of_lt_of_le (hN_gt p.2) (mul_le_mul_of_nonneg_right (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)) hδpos.le))
    have hmul : ((1 - h) * g).coeff ν = ((1 - h) * ∑ k ∈ Finset.range (N ν), h ^ k).coeff ν :=
      Finset.sum_congr rfl fun p hp ↦ congrArg _ ((hg_eq p hp).trans (by
        clear hg_eq hp; induction Finset.range (N ν) using Finset.induction_on with
        | empty => rfl
        | @insert k s hks ih => rw [Finset.sum_insert hks, Finset.sum_insert hks]; exact congrArg (_ + ·) ih))
    rw [hmul, mul_comm (1 - h), geom_sum_mul_neg]; change (1 : FormalQSeries F M R).coeff ν - (h ^ N ν).coeff ν = _
    rw [hhpow (N ν) ν (hN_gt ν), sub_zero]
  have h1 : FormalQSeries.constHom (u : R) * (1 - h) = f := by
    dsimp [h]; rw [mul_sub, mul_one, mul_sub, mul_one, ← mul_assoc, ← map_mul, show (u : R) * uinv = 1 from u.mul_inv, map_one, one_mul, sub_sub_cancel]
  have hfg : f * (FormalQSeries.constHom uinv * g) = 1 := by
    calc f * (FormalQSeries.constHom uinv * g) = (FormalQSeries.constHom (u : R) * FormalQSeries.constHom uinv) * ((1 - h) * g) := by rw [← h1]; ring
      _ = 1 := by rw [← map_mul, show (u : R) * uinv = 1 from u.mul_inv, map_one, hinv, one_mul]
  exact ⟨⟨f, FormalQSeries.constHom uinv * g, hfg, mul_comm f _ ▸ hfg⟩, rfl⟩

theorem isUnit_iff_constCoeff_formalRingQ0 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R : Type*} [CommRing R] (f : FormalRingQ0 M U hU R) : IsUnit f ↔ IsUnit (f.1.coeff (PosSupport.zero M)) := by
  refine ⟨fun h ↦ (isUnit_iff_constCoeff_formalQSeries f.1).mp (h.map (FormalRingQ0 M U hU R).subtype), fun h ↦ ?_⟩
  obtain ⟨g, hg⟩ := (isUnit_iff_constCoeff_formalQSeries f.1).mpr h
  have hmul : f.1 * g.inv = 1 := hg ▸ g.mul_inv; have hinv : g.inv * f.1 = 1 := hg ▸ g.inv_mul
  have hg_mem : g.inv ∈ FormalRingQ0 M U hU R := fun u ↦ by
    have h1 := congrArg (FormalQSeries.smulUnit u.1 (hU u.2)) hmul; rw [map_mul, map_one, f.2 u] at h1
    have h2 := congrArg (fun x ↦ g.inv * x) h1; rwa [← mul_assoc, hinv, one_mul, mul_one] at h2
  exact ⟨⟨f, ⟨g.inv, hg_mem⟩, Subtype.ext hmul, Subtype.ext hinv⟩, rfl⟩

theorem isDomain_formalQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R] [IsDomain R] : IsDomain (FormalQSeries F M R) := by
  classical
  have : Nontrivial (FormalQSeries F M R) := ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg FormalQSeries.constCoeffHom h)⟩⟩
  let : NoZeroDivisors (FormalQSeries F M R) := ⟨fun {f g} hfg ↦ by
    by_contra! hne; obtain ⟨hf, hg⟩ := hne
    let e := Fintype.equivFin (InfinitePlace F)
    let vec (ν : PosSupport M) : Fin (Fintype.card (InfinitePlace F) + 1) → ℝ :=
      Fin.cons (trPos ν) fun i ↦ InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm i)) ν.1
    let key (ν : PosSupport M) : Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ) := toLex (vec ν)
    have vec_inj : Function.Injective vec := fun a b hab ↦ by
      have h0 := congrFun hab (Fin.succ 0); simp only [vec, Fin.cons_succ] at h0
      exact Subtype.ext ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm 0))).injective h0)
    have key_add_lt {a₁ a₂ b₁ b₂ : PosSupport M} (h1 : key a₁ ≤ key a₂) (h2 : key b₁ ≤ key b₂) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
        key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂) := by
      let S := Finset.univ.filter fun i ↦ vec a₁ i ≠ vec a₂ i ∨ vec b₁ i ≠ vec b₂ i
      have hSne : S.Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        have hm (i) : vec a₁ i = vec a₂ i ∧ vec b₁ i = vec b₂ i := by simpa [S] using Finset.eq_empty_iff_forall_notMem.mp hmt i
        exact hne.elim (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).1))) (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).2)))
      let i₀ := S.min' hSne; have hi₀ := Finset.mem_filter.mp (S.min'_mem hSne)
      have hlt_eq : ∀ j < i₀, vec a₁ j = vec a₂ j ∧ vec b₁ j = vec b₂ j := fun j hj ↦ by
        by_contra! hnot; exact (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by tauto⟩)).not_gt hj
      have hle_at {x y : PosSupport M} (hxy : key x ≤ key y) (heq : ∀ j < i₀, vec x j = vec y j) : vec x i₀ ≤ vec y i₀ := by
        rcases eq_or_lt_of_le hxy with h | ⟨j, hj1, hj2⟩
        · exact (congrFun (congrArg ofLex h) i₀).le
        · rcases lt_trichotomy j i₀ with hj | rfl | hj
          · exact absurd (heq j hj) hj2.ne
          · exact hj2.le
          · exact (hj1 i₀ hj).le
      have hadd (x y : PosSupport M) (i) : vec (PosSupport.add x y) i = vec x i + vec y i :=
        Fin.cases (trPos_add x y) (fun j ↦ by simp [vec, PosSupport.add, map_add]) i
      refine show ∃ i, (∀ j < i, vec (PosSupport.add a₁ b₁) j = vec (PosSupport.add a₂ b₂) j) ∧
          vec (PosSupport.add a₁ b₁) i < vec (PosSupport.add a₂ b₂) i from
        ⟨i₀, fun j hj ↦ by rw [hadd, hadd, (hlt_eq j hj).1, (hlt_eq j hj).2], by
          rw [hadd, hadd]; rcases hi₀.2 with h | h
          · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne (hle_at h1 fun j hj ↦ (hlt_eq j hj).1) h) (hle_at h2 fun j hj ↦ (hlt_eq j hj).2)
          · exact add_lt_add_of_le_of_lt (hle_at h1 fun j hj ↦ (hlt_eq j hj).1) (lt_of_le_of_ne (hle_at h2 fun j hj ↦ (hlt_eq j hj).2) h)⟩
    have min_ne (s : FormalQSeries F M R) (hs : s ≠ 0) : ∃ ν₀ : PosSupport M, s.coeff ν₀ ≠ 0 ∧ ∀ ν, s.coeff ν ≠ 0 → key ν₀ ≤ key ν := by
      obtain ⟨ν₁, hν₁⟩ : ∃ ν, s.coeff ν ≠ 0 := by by_contra! h; exact hs (FormalQSeries.ext (funext h))
      let T : Set (PosSupport M) := {ν | s.coeff ν ≠ 0 ∧ trPos ν ≤ trPos ν₁}
      have hT : T.Finite := (finite_posSupport_trace_le M (trPos ν₁)).subset fun _ h ↦ h.2
      obtain ⟨ν₀, hν₀mem, hν₀min⟩ := hT.toFinset.exists_min_image key ⟨ν₁, hT.mem_toFinset.mpr ⟨hν₁, le_rfl⟩⟩
      refine ⟨ν₀, (hT.mem_toFinset.mp hν₀mem).1, fun ν hν ↦ if hle : trPos ν ≤ trPos ν₁ then hν₀min ν (hT.mem_toFinset.mpr ⟨hν, hle⟩)
        else le_of_lt (show ∃ j, (∀ k < j, vec ν₀ k = vec ν k) ∧ vec ν₀ j < vec ν j from
          ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), (hT.mem_toFinset.mp hν₀mem).2.trans_lt (not_le.mp hle)⟩)⟩
    obtain ⟨ν₁, hν₁, hmin₁⟩ := min_ne f hf; obtain ⟨ν₂, hν₂, hmin₂⟩ := min_ne g hg
    have hcoeff : (f * g).coeff (PosSupport.add ν₁ ν₂) = f.coeff ν₁ * g.coeff ν₂ := by
      refine Finset.sum_eq_single (ν₁, ν₂) (fun p hp hne' ↦ ?_) (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr rfl) h)
      by_cases hf0 : f.coeff p.1 = 0; · simp [hf0]
      by_cases hg0 : g.coeff p.2 = 0; · simp [hg0]
      have hlt := key_add_lt (hmin₁ p.1 hf0) (hmin₂ p.2 hg0) (by by_contra! h; exact hne' (Prod.ext h.1.symm h.2.symm))
      exact absurd hlt (by rw [show PosSupport.add p.1 p.2 = PosSupport.add ν₁ ν₂ from Subtype.ext (FormalQSeries.mem_posPairs.mp hp)]; exact lt_irrefl _)
    exact mul_ne_zero hν₁ hν₂ (hcoeff.symm.trans (by rw [hfg]; rfl))⟩
  exact NoZeroDivisors.to_isDomain _

theorem isDomain_formalRingQ0 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R : Type*} [CommRing R] [IsDomain R] : IsDomain (FormalRingQ0 M U hU R) :=
  letI := isDomain_formalQSeries (F := F) (M := M) (R := R); inferInstance
theorem isLocalRing_formalRingQ0 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R : Type*} [CommRing R] [IsLocalRing R] : IsLocalRing (FormalRingQ0 M U hU R) := by
  have : Nontrivial (FormalRingQ0 M U hU R) := ⟨⟨1, 0, fun h ↦ one_ne_zero (α := R) (by simpa using congrArg (fun x : FormalRingQ0 M U hU R ↦ FormalQSeries.constCoeffHom x.1) h)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f ↦ ?_
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (f.1.coeff (PosSupport.zero M)) with h | h
  · exact Or.inl ((isUnit_iff_constCoeff_formalRingQ0 f).mpr h)
  · have h1 : (1 - f).1.coeff (PosSupport.zero M) = 1 - f.1.coeff (PosSupport.zero M) := (map_sub FormalQSeries.constCoeffHom 1 f.1).trans (by rw [map_one]; rfl)
    exact Or.inr ((isUnit_iff_constCoeff_formalRingQ0 (1 - f)).mpr (h1 ▸ h))
theorem isHausdorff_augIdeal_formalRingQ0 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R : Type*} [CommRing R] : IsHausdorff (FormalRingQ0.augIdeal M U hU R) (FormalRingQ0 M U hU R) := by
  obtain ⟨δ, hδpos, hδ⟩ := exists_pos_trace_lower_bound M
  have hpow : ∀ (n : ℕ) (g : FormalRingQ0 M U hU R), g ∈ FormalRingQ0.augIdeal M U hU R ^ n → ∀ ν : PosSupport M, trPos ν < n * δ → g.1.coeff ν = 0 := fun n ↦ by
    induction n with
    | zero => intro g _ ν hν; exact absurd (trPos_nonneg ν) (not_le.mpr (by simpa using hν))
    | succ n ih =>
      intro g hg ν hν; rw [pow_succ'] at hg
      refine Submodule.mul_induction_on hg (fun a ha b hb ↦ coeff_mul_zero_of_trace_lt hδ ha (ih b hb) (by push_cast at hν; linarith))
        (fun x y hx hy ↦ by change x.1.coeff ν + y.1.coeff ν = 0; rw [hx, hy, add_zero])
  refine ⟨fun f hf ↦ Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_))⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (trPos ν / δ)
  exact hpow n f (by simpa [smul_eq_mul] using SModEq.zero.mp (hf n)) ν ((div_lt_iff₀ hδpos).mp hn)
theorem norm_eq_one_of_sub_one_mem_span_nat {m : ℕ} (hm : 3 ≤ m) {v : (𝓞 F)ˣ} (hv : (v : 𝓞 F) - 1 ∈ Ideal.span {(m : 𝓞 F)}) : Algebra.norm ℤ (v : 𝓞 F) = 1 := by
  let _ := ‹NumberField.IsTotallyReal F›
  let b := Module.Free.chooseBasis ℤ (𝓞 F); let I : Ideal ℤ := Ideal.span {(m : ℤ)}; let π := Ideal.Quotient.mk I
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hv
  have hv_eq : (v : 𝓞 F) = 1 + (m : ℤ) • c := by rw [eq_add_of_sub_eq hc, zsmul_eq_mul, Int.cast_natCast]; ring
  have hdet : π (Algebra.norm ℤ (v : 𝓞 F)) = 1 := by
    rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, show π.mapMatrix (Algebra.leftMulMatrix b (v : 𝓞 F)) = 1 from by
      ext i j; rw [RingHom.mapMatrix_apply, Matrix.map_apply, hv_eq, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
        map_one, map_add, map_zsmul, zsmul_eq_mul, show ((m : ℤ) : ℤ ⧸ I) = π (m : ℤ) from rfl,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self (m : ℤ)), zero_mul, add_zero]; simp [Matrix.one_apply],
      Matrix.det_one]
  rcases Int.isUnit_iff.mp (v.isUnit.map (Algebra.norm ℤ)) with h1 | hm1
  · exact h1
  · obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (by rw [← hm1, hdet, map_one] : π (-1) = π 1))
    have hm2 : m ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (b := (2 : ℤ)) (by norm_num) ⟨-k, by linear_combination -hk⟩); omega
theorem formalModuleQk_free_rank_one_of_admissible {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {ε : U →* ℤˣ} {k : ℤ} (hadm : IsKAdmissible k ε) (R : Type*) [CommRing R] : Nonempty (FormalRingQ0 M U hU R ≃ₗ[FormalRingQ0 M U hU R] FormalModuleQk M U hU ε k R) :=
  ⟨{ toFun := fun f ↦ ⟨f.1, fun u ↦ by simp [hadm u, f.2 u]⟩, invFun := fun f ↦ ⟨f.1, fun u ↦ by simpa [hadm u] using f.2 u⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩

end Lib.HilbertModularForms.Geometry.Compactification
