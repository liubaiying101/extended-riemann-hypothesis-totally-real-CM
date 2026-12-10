module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramStab
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveBdry
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Unramified `Γ₁`-Cusps, `cuspSgn`, and `ℤˣ`-Cocycle `cuspKappa` (`g = 1`)
Constructs `Gamma1CuspsUnram pe m`, `cuspOrbitProj`, `MulAction (ZMod (pe * m))ˣ`, `cuspSgn`,
and the `ℤˣ`-cocycle `cuspKappa`. -/

@[expose] public section

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti
open scoped Matrix MatrixGroups

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section Gamma1CuspsAndAction

def gamma1CuspSetoid (pe m : ℕ) [NeZero pe] [NeZero m] : Setoid (CuspCandidate pe) where
  r A₁ A₂ := (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₁.1 = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A₂.1
  iseqv := ⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩

/-- Finite set of `pe`-unramified `Γ₁(pe * m)`-cusps (`{±1} · Γ₁(pe * m)` orbits). -/
abbrev Gamma1CuspsUnram (pe m : ℕ) [NeZero pe] [NeZero m] : Type :=
  Quotient (gamma1CuspSetoid pe m)

instance nonempty_gamma1CuspsUnram (pe m : ℕ) [NeZero pe] [NeZero m] :
    Nonempty (Gamma1CuspsUnram pe m) :=
  ⟨Quotient.mk (gamma1CuspSetoid pe m) ⟨1, dvd_zero _⟩⟩

instance fintype_gamma1CuspsUnram (pe m : ℕ) [NeZero pe] [NeZero m] :
    Fintype (Gamma1CuspsUnram pe m) := by
  let f : CuspCandidate pe → ZMod (pe * m) × ZMod (pe * m) := fun A ↦ ((A.1 1 0 : ℤ), (A.1 1 1 : ℤ))
  let g : Set.range f → Gamma1CuspsUnram pe m := fun y ↦ Quotient.mk (gamma1CuspSetoid pe m) y.2.choose
  refine @Fintype.ofFinite _ (Finite.of_surjective g fun c ↦ ?_)
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective c
  refine ⟨⟨f A, ⟨A, rfl⟩⟩, Quotient.sound ?_⟩
  change (Gamma1 (pe * m)).cuspOrbitOfSL2Z _ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A.1
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
  have hsp := (⟨A, rfl⟩ : f A ∈ Set.range f).choose_spec
  exact ⟨0, Or.inl ⟨(congrArg Prod.fst hsp).symm, by simpa using (congrArg Prod.snd hsp).symm⟩⟩

def Gamma1CuspsUnram.rep {pe m : ℕ} [NeZero pe] [NeZero m] (z : Gamma1CuspsUnram pe m) : SL(2, ℤ) :=
  (Quotient.out (s := gamma1CuspSetoid pe m) z).1

lemma Gamma1CuspsUnram.hrep {pe m : ℕ} [NeZero pe] [NeZero m] (z : Gamma1CuspsUnram pe m) :
    (pe : ℤ) ∣ z.rep 1 0 := (Quotient.out (s := gamma1CuspSetoid pe m) z).2

lemma Gamma1CuspsUnram.mk_rep {pe m : ℕ} [NeZero pe] [NeZero m] (z : Gamma1CuspsUnram pe m) :
    Quotient.mk (gamma1CuspSetoid pe m) ⟨z.rep, z.hrep⟩ = z :=
  Quotient.out_eq (s := gamma1CuspSetoid pe m) z

def cuspOrbitProj (pe m : ℕ) [NeZero pe] [NeZero m] : Gamma1CuspsUnram pe m → CuspOrbits pe m :=
  Quotient.lift (Quotient.mk (cuspOrbitSetoid pe m)) fun a b hab ↦ Quotient.sound
    ⟨1, 1, by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL], by
      have h : (Gamma1 (pe * m)).cuspOrbitOfSL2Z a.1 = (Gamma1 (pe * m)).cuspOrbitOfSL2Z b.1 := hab
      simpa using h⟩

lemma mul_diagSL_row1_mod {N : ℕ} [NeZero N] (γ A : SL(2, ℤ)) (g : (ZMod N)ˣ)
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N g) :
    (((γ * A) 1 0 : ℤ) : ZMod N) = (g : ZMod N) * (A 1 0 : ℤ) ∧
    (((γ * A) 1 1 : ℤ) : ZMod N) = (g : ZMod N) * (A 1 1 : ℤ) := by
  have hm : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (γ * A) =
      diagSL N g * Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A := by rw [map_mul, hγ]
  constructor
  · have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 0) hm
    change (((γ * A) 1 0 : ℤ) : ZMod N) = _ at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [diagSL]
  · have h := congrArg (fun M : SL(2, ZMod N) ↦ M 1 1) hm
    change (((γ * A) 1 1 : ℤ) : ZMod N) = _ at h
    rw [h, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; simp [diagSL]

lemma cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq {N : ℕ} [NeZero N] {γ B₁ B₂ : SL(2, ℤ)}
    {g : (ZMod N)ˣ} (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N g)
    (hB : (Gamma1 N).cuspOrbitOfSL2Z B₁ = (Gamma1 N).cuspOrbitOfSL2Z B₂) :
    (Gamma1 N).cuspOrbitOfSL2Z (γ * B₁) = (Gamma1 N).cuspOrbitOfSL2Z (γ * B₂) := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff] at hB ⊢
  obtain ⟨hc1, hd1⟩ := mul_diagSL_row1_mod γ B₁ g hγ
  obtain ⟨hc2, hd2⟩ := mul_diagSL_row1_mod γ B₂ g hγ
  obtain ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := hB
  · exact ⟨j, Or.inl ⟨by rw [hc2, hc1, hc], by rw [hd2, hd1, hd, hc1]; ring⟩⟩
  · exact ⟨j, Or.inr ⟨by rw [hc2, hc1, hc]; ring, by rw [hd2, hd1, hd, hc1]; ring⟩⟩

private lemma cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq_of_eq {N : ℕ} [NeZero N] {γ₁ γ₂ B : SL(2, ℤ)}
    {g : (ZMod N)ˣ} (hγ₁ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ₁ = diagSL N g)
    (hγ₂ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ₂ = diagSL N g) :
    (Gamma1 N).cuspOrbitOfSL2Z (γ₁ * B) = (Gamma1 N).cuspOrbitOfSL2Z (γ₂ * B) := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
  obtain ⟨hc1, hd1⟩ := mul_diagSL_row1_mod γ₁ B g hγ₁
  obtain ⟨hc2, hd2⟩ := mul_diagSL_row1_mod γ₂ B g hγ₂
  exact ⟨0, Or.inl ⟨hc2.trans hc1.symm, by rw [hd2, hd1]; simp⟩⟩

instance mulActionGamma1CuspsUnram (pe m : ℕ) [NeZero pe] [NeZero m] :
    MulAction (ZMod (pe * m))ˣ (Gamma1CuspsUnram pe m) where
  smul a z :=
    let γ := (exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose
    let hγ := (exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose_spec
    Quotient.liftOn z (fun A ↦ Quotient.mk (gamma1CuspSetoid pe m)
      ⟨γ * A.1, dvd_left_mul_diagSL A.2 hγ⟩) fun _ _ (h : _ = _) ↦ Quotient.sound
      (cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq hγ h)
  one_smul z := by
    induction z using Quotient.inductionOn with | h A => ?_
    apply Quotient.sound
    have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (1 : SL(2, ℤ)) =
        diagSL (pe * m) 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
    have hγ := (exists_sl2z_lift_diagSL (pe * m) (1 : (ZMod (pe * m))ˣ)⁻¹).choose_spec
    rw [inv_one] at hγ
    change (Gamma1 (pe * m)).cuspOrbitOfSL2Z _ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z A.1
    simpa [one_mul] using cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq_of_eq hγ h1
  mul_smul a b z := by
    induction z using Quotient.inductionOn with | h A => ?_
    apply Quotient.sound
    have hmul : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m)))
        ((exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose *
          (exists_sl2z_lift_diagSL (pe * m) b⁻¹).choose) = diagSL (pe * m) (a * b)⁻¹ := by
      rw [map_mul, (exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose_spec,
        (exists_sl2z_lift_diagSL (pe * m) b⁻¹).choose_spec, ← diagSL_mul (N := pe * m),
        mul_inv_rev, mul_comm a⁻¹ b⁻¹]
    change (Gamma1 (pe * m)).cuspOrbitOfSL2Z _ = (Gamma1 (pe * m)).cuspOrbitOfSL2Z _
    simpa only [mul_assoc] using cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq_of_eq
      (exists_sl2z_lift_diagSL (pe * m) (a * b)⁻¹).choose_spec hmul

lemma smul_mk_gamma1CuspsUnram {pe m : ℕ} [NeZero pe] [NeZero m]
    (a : (ZMod (pe * m))ˣ) (A : CuspCandidate pe) {γ : SL(2, ℤ)}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ = diagSL (pe * m) a⁻¹) :
    a • Quotient.mk (gamma1CuspSetoid pe m) A =
      Quotient.mk (gamma1CuspSetoid pe m) ⟨γ * A.1, dvd_left_mul_diagSL A.2 hγ⟩ :=
  Quotient.sound (cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq_of_eq
    (exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose_spec hγ)

lemma cuspOrbitProj_smul {pe m : ℕ} [NeZero pe] [NeZero m]
    (a : (ZMod (pe * m))ˣ) (z : Gamma1CuspsUnram pe m) :
    cuspOrbitProj pe m (a • z) = cuspOrbitProj pe m z := by
  induction z using Quotient.inductionOn with | h A => ?_
  exact Eq.symm (Quotient.sound (s := cuspOrbitSetoid pe m)
    ⟨a⁻¹, _, (exists_sl2z_lift_diagSL (pe * m) a⁻¹).choose_spec, rfl⟩)

lemma exists_smul_eq_of_cuspOrbitProj_eq {pe m : ℕ} [NeZero pe] [NeZero m]
    {z₁ z₂ : Gamma1CuspsUnram pe m} (h : cuspOrbitProj pe m z₁ = cuspOrbitProj pe m z₂) :
    ∃ a : (ZMod (pe * m))ˣ, a • z₁ = z₂ := by
  induction z₁ using Quotient.inductionOn with | h A₁ => ?_
  induction z₂ using Quotient.inductionOn with | h A₂ => ?_
  have hq : Quotient.mk (cuspOrbitSetoid pe m) A₁ = Quotient.mk (cuspOrbitSetoid pe m) A₂ := h
  have hr : (cuspOrbitSetoid pe m).r A₁ A₂ := Quotient.exact hq
  obtain ⟨g, γ, hγ, horb⟩ := hr
  refine ⟨g⁻¹, ?_⟩
  rw [smul_mk_gamma1CuspsUnram g⁻¹ A₁ (γ := γ) (by simpa using hγ)]
  exact Quotient.sound horb

end Gamma1CuspsAndAction

section CuspSgnAndKappa

lemma three_le_pe_of_hpe {p pe : ℕ} (hp : p.Prime) [NeZero pe] (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) :
    3 ≤ pe := by
  by_cases hp2 : p = 2
  · exact (by omega : 3 ≤ 4).trans (Nat.le_of_dvd (NeZero.pos pe) (hpe.2 hp2))
  · exact (by have := hp.two_le; omega : 3 ≤ p).trans (Nat.le_of_dvd (NeZero.pos pe) hpe.1)

lemma three_le_mul_of_hpe {p pe : ℕ} (m : ℕ) (hp : p.Prime) [NeZero pe] [NeZero m]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) : 3 ≤ pe * m :=
  (three_le_pe_of_hpe hp hpe).trans (Nat.le_mul_of_pos_right pe (NeZero.pos m))

lemma not_irreg4_of_hpe {p pe m : ℕ} (hp : p.Prime)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (A : CuspCandidate pe) :
    ¬ (pe * m = 4 ∧ (2 : ℤ) ∣ A.1 1 0 ∧ ¬ (4 : ℤ) ∣ A.1 1 0) := by
  rintro ⟨h4, _, hnd4⟩
  by_cases hp2 : p = 2
  · exact hnd4 (dvd_trans (Int.natCast_dvd_natCast.mpr (hpe.2 hp2)) A.2)
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from dvd_trans hpe.1 ⟨m, h4.symm⟩)))

lemma gamma1CuspLabel_neg_ne_of_reg {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (A : SL(2, ℤ))
    (hreg : ¬ (N = 4 ∧ (2 : ℤ) ∣ A 1 0 ∧ ¬ (4 : ℤ) ∣ A 1 0)) :
    gamma1CuspLabel N (-A) ≠ gamma1CuspLabel N A := by
  by_cases hN4 : N = 4
  · subst hN4
    rw [Ne, gamma1CuspLabel_eq_iff]; simp only [coe_neg, Matrix.neg_apply, Int.cast_neg]
    rintro ⟨hc, j, hd⟩
    have hc' : (4 : ℤ) ∣ 2 * A 1 0 := by
      change ((4 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination hc
    have hd' : (4 : ℤ) ∣ 2 * A 1 1 + j * A 1 0 := by
      change ((4 : ℕ) : ℤ) ∣ _; rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; linear_combination hd
    have h2c : (2 : ℤ) ∣ A 1 0 := by obtain ⟨t, ht⟩ := hc'; exact ⟨t, by omega⟩
    have h4c : (4 : ℤ) ∣ A 1 0 := by by_contra hnd; exact hreg ⟨rfl, h2c, hnd⟩
    have h2d : (2 : ℤ) ∣ A 1 1 := by
      obtain ⟨t, ht⟩ := show (4 : ℤ) ∣ 2 * A 1 1 by simpa [add_sub_cancel_right] using dvd_sub hd' (dvd_mul_of_dvd_right h4c j)
      exact ⟨t, by omega⟩
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact A.det_coe
    have h21 : (2 : ℤ) ∣ 1 := hdet ▸ dvd_sub (dvd_mul_of_dvd_right h2d _) (dvd_mul_of_dvd_right h2c _)
    omega
  · exact gamma1CuspLabel_neg_ne (by omega) hN4 A

def cuspSgn (N : ℕ) [NeZero N] (A₁ A₂ : SL(2, ℤ)) : ℤˣ :=
  if gamma1CuspLabel N A₁ = gamma1CuspLabel N A₂ then 1 else -1

lemma cuspSgn_left_mul_diagSL {N : ℕ} [NeZero N] (γ A₁ A₂ : SL(2, ℤ)) {a : (ZMod N)ˣ}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a) :
    cuspSgn N (γ * A₁) (γ * A₂) = cuspSgn N A₁ A₂ := by
  have hiff : gamma1CuspLabel N (γ * A₁) = gamma1CuspLabel N (γ * A₂) ↔
      gamma1CuspLabel N A₁ = gamma1CuspLabel N A₂ := by
    rw [gamma1CuspLabel_eq_iff, gamma1CuspLabel_eq_iff]
    obtain ⟨hc1, hd1⟩ := mul_diagSL_row1_mod γ A₁ a hγ
    obtain ⟨hc2, hd2⟩ := mul_diagSL_row1_mod γ A₂ a hγ
    constructor
    · rintro ⟨hc, j, hd⟩
      refine ⟨a.isUnit.mul_left_cancel (hc1.symm.trans (hc.symm.trans hc2)).symm, j, a.isUnit.mul_left_cancel ?_⟩
      calc (a : ZMod N) * (A₂ 1 1 : ℤ) = ((γ * A₂) 1 1 : ℤ) := hd2.symm
        _ = ((γ * A₁) 1 1 : ℤ) + (j : ZMod N) * ((γ * A₁) 1 0 : ℤ) := hd
        _ = (a : ZMod N) * ((A₁ 1 1 : ℤ) + (j : ZMod N) * (A₁ 1 0 : ℤ)) := by rw [hd1, hc1]; ring
    · rintro ⟨hc, j, hd⟩
      exact ⟨by rw [hc2, hc1, hc], j, by rw [hd2, hd1, hd, hc1]; ring⟩
  simp [cuspSgn, hiff]

private lemma gamma1CuspLabel_neg_iff {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (A₁ A₂ : SL(2, ℤ))
    (hreg : ¬ (N = 4 ∧ (2 : ℤ) ∣ A₁ 1 0 ∧ ¬ (4 : ℤ) ∣ A₁ 1 0))
    (horb : (Gamma1 N).cuspOrbitOfSL2Z A₁ = (Gamma1 N).cuspOrbitOfSL2Z A₂) :
    cuspSgn N A₁ A₂ = -1 ↔ gamma1CuspLabel N (-A₁) = gamma1CuspLabel N A₂ := by
  rw [cuspOrbitOfSL2Z_Gamma1_eq_iff_gamma1CuspLabel] at horb
  have hne := gamma1CuspLabel_neg_ne_of_reg hN3 A₁ hreg
  by_cases h : gamma1CuspLabel N A₁ = gamma1CuspLabel N A₂
  · rw [cuspSgn, ite_eq_left h]
    exact ⟨fun h1 ↦ by simp at h1, fun h1 ↦ absurd (h1.trans h.symm) hne⟩
  · rw [cuspSgn, ite_eq_right h]; exact ⟨fun _ ↦ horb.resolve_left h, fun _ ↦ rfl⟩

lemma cuspSgn_trans {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (A₁ A₂ A₃ : SL(2, ℤ))
    (hreg₁ : ¬ (N = 4 ∧ (2 : ℤ) ∣ A₁ 1 0 ∧ ¬ (4 : ℤ) ∣ A₁ 1 0))
    (hreg₂ : ¬ (N = 4 ∧ (2 : ℤ) ∣ A₂ 1 0 ∧ ¬ (4 : ℤ) ∣ A₂ 1 0))
    (h12 : (Gamma1 N).cuspOrbitOfSL2Z A₁ = (Gamma1 N).cuspOrbitOfSL2Z A₂)
    (h23 : (Gamma1 N).cuspOrbitOfSL2Z A₂ = (Gamma1 N).cuspOrbitOfSL2Z A₃) :
    cuspSgn N A₁ A₂ * cuspSgn N A₂ A₃ = cuspSgn N A₁ A₃ := by
  have h13 := h12.trans h23
  have hneg {B₁ B₂ : SL(2, ℤ)} (hB : gamma1CuspLabel N B₁ = gamma1CuspLabel N B₂) :
      gamma1CuspLabel N (-B₁) = gamma1CuspLabel N (-B₂) := by rw [gamma1CuspLabel_neg, gamma1CuspLabel_neg, hB]
  by_cases p1 : gamma1CuspLabel N A₁ = gamma1CuspLabel N A₂ <;>
    by_cases p2 : gamma1CuspLabel N A₂ = gamma1CuspLabel N A₃
  · rw [cuspSgn, ite_eq_left p1, cuspSgn, ite_eq_left p2, cuspSgn, ite_eq_left (p1.trans p2), mul_one]
  · have hb := (gamma1CuspLabel_neg_iff hN3 A₂ A₃ hreg₂ h23).mp (by rw [cuspSgn, ite_eq_right p2])
    have h13m := (gamma1CuspLabel_neg_iff hN3 A₁ A₃ hreg₁ h13).mpr ((hneg p1).trans hb)
    rw [cuspSgn, ite_eq_left p1, cuspSgn, ite_eq_right p2, h13m, one_mul]
  · have ha := (gamma1CuspLabel_neg_iff hN3 A₁ A₂ hreg₁ h12).mp (by rw [cuspSgn, ite_eq_right p1])
    have h13m := (gamma1CuspLabel_neg_iff hN3 A₁ A₃ hreg₁ h13).mpr (ha.trans p2)
    rw [cuspSgn, ite_eq_right p1, cuspSgn, ite_eq_left p2, h13m, mul_one]
  · have ha := (gamma1CuspLabel_neg_iff hN3 A₁ A₂ hreg₁ h12).mp (by rw [cuspSgn, ite_eq_right p1])
    have hb := (gamma1CuspLabel_neg_iff hN3 A₂ A₃ hreg₂ h23).mp (by rw [cuspSgn, ite_eq_right p2])
    have h13y : gamma1CuspLabel N A₁ = gamma1CuspLabel N A₃ := by simpa using (hneg ha).trans hb
    rw [cuspSgn, ite_eq_right p1, cuspSgn, ite_eq_right p2, cuspSgn, ite_eq_left h13y]; simp

lemma exists_gamma1_mul_T_of_cuspOrbit_eq {N : ℕ} [NeZero N] (hN3 : 3 ≤ N) (B₁ B₂ : SL(2, ℤ))
    (hreg : ¬ (N = 4 ∧ (2 : ℤ) ∣ B₂ 1 0 ∧ ¬ (4 : ℤ) ∣ B₂ 1 0))
    (horb : (Gamma1 N).cuspOrbitOfSL2Z B₁ = (Gamma1 N).cuspOrbitOfSL2Z B₂) :
    ∃ (h : SL(2, ℤ)) (j : ℤ), h ∈ Gamma1 N ∧
      B₁ = h * (if cuspSgn N B₁ B₂ = 1 then B₂ else -B₂) * ModularGroup.T ^ j := by
  let B₂' : SL(2, ℤ) := if cuspSgn N B₁ B₂ = 1 then B₂ else -B₂
  have hlab : gamma1CuspLabel N B₂' = gamma1CuspLabel N B₁ := by
    by_cases h : cuspSgn N B₁ B₂ = 1
    · have heq : gamma1CuspLabel N B₁ = gamma1CuspLabel N B₂ := by
        by_contra hn; have hm1 : cuspSgn N B₁ B₂ = -1 := by rw [cuspSgn, ite_eq_right hn]
        simp [hm1] at h
      simp only [B₂', ite_eq_left h, heq.symm]
    · have h' : cuspSgn N B₂ B₁ = -1 := by
        rcases Int.units_eq_one_or (cuspSgn N B₁ B₂) with h1 | h1
        · exact absurd h1 h
        · have he : gamma1CuspLabel N B₁ ≠ gamma1CuspLabel N B₂ := fun heq ↦ by
            have hl : cuspSgn N B₁ B₂ = 1 := by rw [cuspSgn, ite_eq_left heq]
            simp [hl] at h1
          rw [cuspSgn, ite_eq_right (fun heq : gamma1CuspLabel N B₂ = gamma1CuspLabel N B₁ ↦ he heq.symm)]
      simp only [B₂', ite_eq_right h]; exact (gamma1CuspLabel_neg_iff hN3 B₂ B₁ hreg horb.symm).mp h'
  obtain ⟨hc, j, hd⟩ := (gamma1CuspLabel_eq_iff B₂' B₁).mp hlab
  have h10 : (B₂' * ModularGroup.T ^ j) 1 0 = B₂' 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]; simp
  have h11 : (B₂' * ModularGroup.T ^ j) 1 1 = B₂' 1 1 + j * B₂' 1 0 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]
    simp [add_comm, mul_comm]
  refine ⟨B₁ * ModularGroup.T ^ (-j) * B₂'⁻¹, j, ?_, ?_⟩
  · rw [show B₁ * ModularGroup.T ^ (-j) * B₂'⁻¹ = B₁ * (B₂' * ModularGroup.T ^ j)⁻¹ by rw [mul_inv_rev, zpow_neg, mul_assoc]]
    refine mul_inv_mem_Gamma1_iff_dvd_sub.mpr ⟨?_, ?_⟩
    · rw [h10, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hc
    · rw [h11, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hd
  · rw [mul_assoc, mul_assoc, inv_mul_cancel_left, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

def cuspKappa {pe m : ℕ} [NeZero pe] [NeZero m] (a : (ZMod (pe * m))ˣ)
    (z : Gamma1CuspsUnram pe m) : ℤˣ :=
  cuspSgn (pe * m) ((exists_sl2z_lift_diagSL (pe * m) a).choose * z.rep) ((a⁻¹ • z).rep)

lemma cuspKappa_eq_cuspSgn_any {pe m : ℕ} [NeZero pe] [NeZero m]
    {a : (ZMod (pe * m))ˣ} (z : Gamma1CuspsUnram pe m) {γ : SL(2, ℤ)}
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) γ = diagSL (pe * m) a) :
    cuspKappa a z = cuspSgn (pe * m) (γ * z.rep) ((a⁻¹ • z).rep) := by
  let γ₀ := (exists_sl2z_lift_diagSL (pe * m) a).choose
  obtain ⟨h0, h1⟩ := mul_diagSL_row1_mod γ₀ z.rep a (exists_sl2z_lift_diagSL (pe * m) a).choose_spec
  obtain ⟨h0', h1'⟩ := mul_diagSL_row1_mod γ z.rep a hγ
  have hlab : gamma1CuspLabel (pe * m) (γ₀ * z.rep) = gamma1CuspLabel (pe * m) (γ * z.rep) :=
    (gamma1CuspLabel_eq_iff _ _).mpr ⟨(h0.trans h0'.symm).symm, 0, by rw [h1', h1]; ring⟩
  rw [cuspKappa, cuspSgn, cuspSgn]; change (if gamma1CuspLabel (pe * m) (γ₀ * z.rep) = _ then _ else _) = _; rw [hlab]

lemma cuspKappa_one {pe m : ℕ} [NeZero pe] [NeZero m] (z : Gamma1CuspsUnram pe m) : cuspKappa 1 z = 1 := by
  have h1 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (1 : SL(2, ℤ)) =
      diagSL (pe * m) 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
  rw [cuspKappa_eq_cuspSgn_any z h1, one_mul, inv_one, one_smul]; simp [cuspSgn]

lemma cuspKappa_neg_one {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (z : Gamma1CuspsUnram pe m) : cuspKappa (-1) z = -1 := by
  have hm1 : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (-1 : SL(2, ℤ)) =
      diagSL (pe * m) (-1) := by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
  have hsm : ((-1 : (ZMod (pe * m))ˣ)⁻¹) • z = z := by
    have h1 := smul_mk_gamma1CuspsUnram (-1 : (ZMod (pe * m))ˣ)⁻¹ ⟨z.rep, z.hrep⟩ (γ := -1) hm1
    rw [Gamma1CuspsUnram.mk_rep] at h1
    refine h1.trans (Eq.trans (Quotient.sound ?_) (Gamma1CuspsUnram.mk_rep z))
    change (Gamma1 (pe * m)).cuspOrbitOfSL2Z (-1 * z.rep) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z z.rep
    rw [neg_one_mul]; exact Subgroup.cuspOrbitOfSL2Z_neg _ _
  rw [cuspKappa_eq_cuspSgn_any z hm1, hsm, neg_one_mul]
  exact (gamma1CuspLabel_neg_iff (three_le_mul_of_hpe m Fact.out hpe) (-z.rep) z.rep
    (not_irreg4_of_hpe Fact.out hpe ⟨-z.rep, dvd_neg.mpr z.hrep⟩)
    (Subgroup.cuspOrbitOfSL2Z_neg _ _)).mpr (by rw [neg_neg])

lemma cuspKappa_mul {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (a b : (ZMod (pe * m))ˣ) (z : Gamma1CuspsUnram pe m) :
    cuspKappa (a * b) z = cuspKappa a z * cuspKappa b (a⁻¹ • z) := by
  have hp : p.Prime := Fact.out; have hN3 := three_le_mul_of_hpe m hp hpe
  obtain ⟨γa, hγa⟩ := exists_sl2z_lift_diagSL (pe * m) a
  obtain ⟨γb, hγb⟩ := exists_sl2z_lift_diagSL (pe * m) b
  have hγba : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (pe * m))) (γb * γa) =
      diagSL (pe * m) (a * b) := by rw [map_mul, hγb, hγa, ← diagSL_mul (N := pe * m), mul_comm b a]
  rw [cuspKappa_eq_cuspSgn_any z hγba, cuspKappa_eq_cuspSgn_any z hγa, cuspKappa_eq_cuspSgn_any (a⁻¹ • z) hγb]
  have htr := cuspSgn_left_mul_diagSL γb (γa * z.rep) ((a⁻¹ • z).rep) hγb
  rw [← mul_assoc] at htr; rw [← htr]
  have horb₁ : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γa * z.rep) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z ((a⁻¹ • z).rep) := by
    have hs := smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (γ := γa) (by simpa using hγa)
    rw [Gamma1CuspsUnram.mk_rep] at hs; exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep _).symm)
  have horb₂ : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γb * (a⁻¹ • z).rep) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z ((b⁻¹ • a⁻¹ • z).rep) := by
    have hs := smul_mk_gamma1CuspsUnram b⁻¹ ⟨(a⁻¹ • z).rep, (a⁻¹ • z).hrep⟩ (γ := γb) (by simpa using hγb)
    rw [Gamma1CuspsUnram.mk_rep] at hs
    exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep _).symm)
  have hba : (a * b)⁻¹ • z = b⁻¹ • (a⁻¹ • z) := by rw [mul_inv_rev, mul_smul]
  have heq_tr := (cuspSgn_trans hN3 (γb * γa * z.rep) (γb * (a⁻¹ • z).rep) ((b⁻¹ • a⁻¹ • z).rep)
    (not_irreg4_of_hpe hp hpe ⟨_, dvd_left_mul_diagSL z.hrep hγba⟩)
    (not_irreg4_of_hpe hp hpe ⟨_, dvd_left_mul_diagSL (a⁻¹ • z).hrep hγb⟩)
    (mul_assoc γb γa z.rep ▸ cuspOrbitOfSL2Z_Gamma1_mul_diagSL_eq hγb horb₁) horb₂).symm
  conv_lhs at heq_tr => rw [← hba]
  exact heq_tr

lemma cuspOrbitOfSL2Z_Gamma1_diagSL_eq_iff_cuspKappa {p pe m : ℕ} [Fact p.Prime] [NeZero pe]
    [NeZero m] (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) {a : (ZMod (pe * m))ˣ}
    {z : Gamma1CuspsUnram pe m} (hz : a • z = z) :
    (if cuspKappa a z = 1 then a else -a) ∈ cuspStabS0 pe m := by
  have hp : p.Prime := Fact.out; have hN3 := three_le_mul_of_hpe m hp hpe
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL (pe * m) a
  have haz : a⁻¹ • z = z := by rw [inv_smul_eq_iff]; exact hz.symm
  have horb : (Gamma1 (pe * m)).cuspOrbitOfSL2Z (γ * z.rep) = (Gamma1 (pe * m)).cuspOrbitOfSL2Z z.rep := by
    have hs := smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (γ := γ) (by simpa using hγ)
    rw [Gamma1CuspsUnram.mk_rep, haz] at hs; exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep z).symm)
  have hkap : cuspKappa a z = cuspSgn (pe * m) (γ * z.rep) z.rep := by rw [cuspKappa_eq_cuspSgn_any z hγ, haz]
  obtain ⟨ε, hε_mod, hmem⟩ := cuspOrbitOfSL2Z_Gamma1_diagSL_eq_iff z.rep γ z.hrep hγ horb
  have hne := gamma1CuspLabel_neg_ne_of_reg hN3 z.rep (not_irreg4_of_hpe hp hpe ⟨z.rep, z.hrep⟩)
  have hmod_eq (ε' : ℤˣ) (j : ℤ) (hd' : (((γ * z.rep) 1 1 : ℤ) : ZMod (pe * m)) =
      (ε' : ZMod (pe * m)) * z.rep 1 1 + (ε' : ℤ) * (j * z.rep 1 0)) :
      ZMod.castHom (dvd_mul_right pe m) (ZMod pe) (a : ZMod (pe * m)) = (ε' : ZMod pe) := by
    have h10 := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.rep 1 0) pe).mpr z.hrep
    have hA11_pe : IsUnit ((z.rep 1 1 : ℤ) : ZMod pe) := by
      have hdet : (z.rep 0 0 : ZMod pe) * (z.rep 1 1 : ZMod pe) - (z.rep 0 1 : ZMod pe) * (z.rep 1 0 : ZMod pe) = 1 := by
        have h := congrArg (Int.castRingHom (ZMod pe)) z.rep.det_coe; rw [Matrix.det_fin_two] at h; simpa using h
      rw [h10, mul_zero, sub_zero, mul_comm] at hdet; exact IsUnit.of_mul_eq_one _ hdet
    have hhd := congrArg (ZMod.castHom (dvd_mul_right pe m) (ZMod pe)) hd'
    have hm1' := congrArg (ZMod.castHom (dvd_mul_right pe m) (ZMod pe)) (mul_diagSL_row1_mod γ z.rep a hγ).2
    simp only [map_mul, map_add, map_intCast, h10, mul_zero, add_zero] at hhd hm1'
    exact hA11_pe.mul_right_cancel (hm1'.symm.trans hhd)
  have two_ne_neg_self : (1 : ZMod pe) ≠ -1 := fun h ↦ by
    have hpe2 := (ZMod.natCast_eq_zero_iff 2 pe).mp <| by
      have := congrArg (1 - ·) h; simpa [sub_neg_eq_add, one_add_one_eq_two] using this.symm
    exact absurd (Nat.le_of_dvd (by decide) hpe2) (by have := three_le_pe_of_hpe hp hpe; omega)
  obtain ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := (cuspOrbitOfSL2Z_Gamma1_eq_iff z.rep (γ * z.rep)).mp horb.symm
  · have hlab := ((gamma1CuspLabel_eq_iff _ _).mpr ⟨hc, j, hd⟩).symm
    have ha_mod := hmod_eq 1 j (by simpa using hd)
    have hε_eq : ε = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> [rfl; exact absurd (by simpa using ha_mod.symm.trans hε_mod) two_ne_neg_self]
    rw [ite_eq_left (by rw [hkap, cuspSgn, ite_eq_left hlab])]; simpa [hε_eq] using hmem
  · have hlab_neg : gamma1CuspLabel (pe * m) (-z.rep) = gamma1CuspLabel (pe * m) (γ * z.rep) :=
      (gamma1CuspLabel_eq_iff _ _).mpr (by simp only [coe_neg, Matrix.neg_apply, Int.cast_neg]; exact ⟨hc, j, by rw [hd]; ring⟩)
    have hlab_ne : gamma1CuspLabel (pe * m) (γ * z.rep) ≠ gamma1CuspLabel (pe * m) z.rep := fun h ↦ hne (hlab_neg.trans h)
    have hεm1 : cuspKappa a z = -1 := by rw [hkap, cuspSgn, ite_eq_right hlab_ne]
    have ha_mod := hmod_eq (-1) j (by rw [hd]; simp only [Units.val_neg, Int.cast_neg, Units.val_one, neg_mul]; ring)
    have hε_eq : ε = -1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> [exact absurd (by simpa using hε_mod.symm.trans ha_mod) two_ne_neg_self; rfl]
    rw [ite_eq_right (by rw [hεm1]; decide)]; simpa [hε_eq] using hmem

end CuspSgnAndKappa

end Lib.HilbertModularForms.Silliman.DegreeOne
