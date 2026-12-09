module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP11
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP22
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP19
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24Aux1
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP24Aux2
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCI

section CoreIdentityElliptic

lemma ell_card_stab {K : Type} [Field K] [NumberField K] (v : New.FinPlace K)
    {p₀ q₀ : New.LocField v} {e_ram : ℕ}
    (he_ram : e_ram = 1 ∨ e_ram = 2)
    (hq₀ : Valued.v q₀ = if e_ram = 1 then 1 else WithZero.exp (-1))
    (hp₀ : Valued.v p₀ ≤ if e_ram = 1 then 1 else WithZero.exp (-1))
    (hirred : ¬ ∃ α : New.LocField v, α ^ 2 - p₀ * α + q₀ = 0)
    (hnorm : ∀ x : EllAlg p₀ q₀,
      Valued.v (ellNm x) = max (Valued.v x.re ^ 2)
        ((if e_ram = 1 then 1 else WithZero.exp (-1)) * Valued.v x.im ^ 2))
    (d : ℕ) :
    let E := New.LocField v
    let K_v := New.localIntGL (Fin 2) v
    let Z := ellCentSubgroup hirred
    let U := Z ⊓ K_v
    let h_d := diagGL2 (1 : Eˣ) (New.uniformizer v ^ d)
    commensIndex U (Z ⊓ K_v.map (MulAut.conj h_d).toMonoidHom) =
      if d = 0 then 1
      else if e_ram = 1 then ((v.q : ℂ) + 1) * (v.q : ℂ) ^ (d - 1)
      else (v.q : ℂ) ^ d := by
  intro E K_v Z U h_d
  have hmem_Kv := (ell_Z_closed_and_maxCompact v he_ram hq₀ hp₀ hirred hnorm).2.2.2.2
  let U_d := Z ⊓ K_v.map (MulAut.conj h_d).toMonoidHom
  have hUd_le : U_d ≤ U := by
    intro g ⟨hgZ, hgK⟩
    refine ⟨hgZ, ?_⟩
    obtain ⟨x, hx, rfl⟩ := hgZ
    obtain ⟨k, hk, hconj⟩ := Subgroup.mem_map.mp hgK
    have hdet : Valued.v (ellNm x) = 1 := by
      have h1 : (ellToMatGL hirred x hx).1.det = k.1.det := by
        have hconj' : h_d * k * h_d⁻¹ = ellToMatGL hirred x hx := hconj
        have h2 := congrArg (fun M : GL (Fin 2) E ↦ M.1.det) hconj'
        rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, det_val_inv_GL,
          mul_right_comm, mul_inv_cancel₀ (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact h_d.det.ne_zero),
          one_mul] at h2
        exact h2.symm
      rw [← ellToMat_det x, show (ellToMat p₀ q₀ x).det = (ellToMatGL hirred x hx).1.det from rfl, h1]
      exact ((mem_intGL_iff_det_fin2 v k).mp hk).2
    exact (hmem_Kv x hx).mpr hdet
  have hden1 : Nat.card (U_d ⧸ (U ⊓ U_d).subgroupOf U_d) = 1 := by
    rw [inf_eq_right.mpr hUd_le, Subgroup.subgroupOf_self]
    let _ : Unique (U_d ⧸ (⊤ : Subgroup U_d)) :=
      ⟨⟨1⟩, fun a ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep a; exact QuotientGroup.eq.mpr trivial⟩
    exact Nat.card_unique
  dsimp only [commensIndex]
  rw [hden1, Nat.cast_one, div_one, inf_eq_right.mpr hUd_le]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [↓reduceIte]
    have hh0 : h_d = 1 := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [h_d, diagGL2_val]
    have hUd0 : U_d = U := by
      dsimp only [U_d, U]
      rw [hh0]
      congr 1
      ext g
      simp [Subgroup.mem_map]
    rw [hUd0, Subgroup.subgroupOf_self]
    let _ : Unique (U ⧸ (⊤ : Subgroup U)) :=
      ⟨⟨1⟩, fun a ↦ by obtain ⟨x, rfl⟩ := Quotient.exists_rep a; exact QuotientGroup.eq.mpr trivial⟩
    have hcard_top : Nat.card (U ⧸ (⊤ : Subgroup U)) = 1 := Nat.card_unique
    rw [hcard_top, Nat.cast_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd0]
    have hunit_inv (z : E) (hz : Valued.v z = 1) : Valued.v z⁻¹ ≤ 1 := by
      rw [map_inv₀, hz, inv_one]
    have hcoset := fun x₁ x₂ hx₁ hx₂ hU₁ hU₂ ↦
      p24_coset_iff v he_ram hq₀ hp₀ hirred hnorm d x₁ x₂ hx₁ hx₂ hU₁ hU₂
    have hU_entry := fun g hg ↦ p24_U_entry v he_ram hq₀ hp₀ hirred hnorm g hg
    have h_elt_in_U := fun a b h1 ↦ p24_elt_in_U v he_ram hq₀ hp₀ hirred hnorm a b h1
    rcases he_ram with rfl | rfl
    · simp only [↓reduceIte, one_mul] at hq₀ hp₀ hnorm ⊢
      rw [p24_eram1_card v hq₀ hp₀ hirred hnorm d hd0]
      push_cast
      have hd1 : d = (d - 1) + 1 := by omega
      have hqd : (v.q : ℂ) ^ d = (v.q : ℂ) * (v.q : ℂ) ^ (d - 1) := by
        conv_lhs => rw [hd1, pow_succ']
      rw [hqd]
      ring
    · let Q_d := New.LocInt v ⧸ (AddMonoidHom.mulLeft (p24_varpi_pow v d)).range
      let _ := (p24_Q_card v d).1
      have hre1 (g : U) : Valued.v (g.1.1 0 0) = 1 := by
        obtain ⟨x, hx, hg, hre, him, hnm⟩ := hU_entry g.1 g.2
        have h00 : g.1.1 0 0 = x.re := by rw [hg]; rfl
        rw [h00]
        rw [hnorm] at hnm; simp only [OfNat.ofNat_ne_one, ↓reduceIte] at hnm
        have h_odd_ne : WithZero.exp (-1) * Valued.v x.im ^ 2 ≠ 1 := by
          rcases eq_or_ne (Valued.v x.im) 0 with h0 | hne0
          · rw [h0, zero_pow two_ne_zero, mul_zero]; exact zero_ne_one
          · obtain ⟨ea, hea⟩ := WithZero.ne_zero_iff_exists.mp hne0
            rw [← hea, show (ea : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd ea) from rfl,
              ← WithZero.exp_nsmul, nsmul_eq_mul, ← WithZero.exp_add, ← WithZero.exp_zero]
            exact mt WithZero.exp_inj.mp (by omega)
        have hsq1 : Valued.v x.re ^ 2 = 1 := by
          rcases max_choice (Valued.v x.re ^ 2) (WithZero.exp (-1) * Valued.v x.im ^ 2) with h | h
          · rw [← h]; exact hnm
          · exact absurd (h.symm.trans hnm) h_odd_ne
        exact le_antisymm hre (by_contra fun hlt ↦ by
          rw [not_le] at hlt; exact absurd hsq1 (ne_of_lt ((sq_lt_sq_withZero hlt).trans_eq (one_pow 2))))
      let toQ (g : U) : Q_d :=
        let r_inv : New.LocInt v := ⟨(g.1.1 0 0)⁻¹, hunit_inv _ (hre1 g)⟩
        let r_im : New.LocInt v := ⟨g.1.1 1 0, ((mem_intGL_iff_det_fin2 v g.1).mp g.2.2).1 1 0⟩
        QuotientAddGroup.mk (r_inv * r_im)
      let liftToQ : U ⧸ U_d.subgroupOf U → Q_d :=
        Quotient.lift toQ fun g₁ g₂ hrel ↦ by
          have hmem : (g₁⁻¹ * g₂ : U).1 ∈ U_d := (QuotientGroup.leftRel_apply (s := U_d.subgroupOf U)).mp hrel
          obtain ⟨x₁, hx₁, hg₁, _, _, _⟩ := hU_entry g₁.1 g₁.2
          obtain ⟨x₂, hx₂, hg₂, _, _, _⟩ := hU_entry g₂.1 g₂.2
          have hdiff_le : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
            have heq : QuotientGroup.mk (s := U_d.subgroupOf U) ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ =
                QuotientGroup.mk ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ := by
              rw [QuotientGroup.eq]; change (ellToMatGL hirred x₁ hx₁)⁻¹ * ellToMatGL hirred x₂ hx₂ ∈ U_d
              simpa [← hg₁, ← hg₂] using hmem
            exact (hcoset x₁ x₂ hx₁ hx₂ (hg₁ ▸ g₁.2) (hg₂ ▸ g₂.2)).mp heq
          have h00_1 : g₁.1.1 0 0 = x₁.re := by rw [hg₁]; rfl
          have h10_1 : g₁.1.1 1 0 = x₁.im := by rw [hg₁]; rfl
          have h00_2 : g₂.1.1 0 0 = x₂.re := by rw [hg₂]; rfl
          have h10_2 : g₂.1.1 1 0 = x₂.im := by rw [hg₂]; rfl
          have hv1 := hre1 g₁
          have hv2 := hre1 g₂
          have hne1 : x₁.re ≠ 0 := fun h0 ↦ by rw [h00_1, h0, map_zero] at hv1; exact zero_ne_one hv1
          have hne2 : x₂.re ≠ 0 := fun h0 ↦ by rw [h00_2, h0, map_zero] at hv2; exact zero_ne_one hv2
          have hv1' : Valued.v x₁.re = 1 := h00_1 ▸ hv1
          have hv2' : Valued.v x₂.re = 1 := h00_2 ▸ hv2
          dsimp only [toQ]
          rw [QuotientAddGroup.eq, p24_mulLeft_iff v d]
          change Valued.v (-((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) ≤
            WithZero.exp (-(d : ℤ))
          have heq : -((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0 =
              (x₁.re)⁻¹ * (x₂.re)⁻¹ * (x₁.re * x₂.im - x₁.im * x₂.re) := by
            rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2]; ring
          rw [heq, map_mul, map_mul, map_inv₀, map_inv₀, hv1', hv2', inv_one, mul_one, one_mul]
          exact hdiff_le
      have h_bij : Function.Bijective liftToQ := by
        constructor
        · intro q₁ q₂ h
          obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
          obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
          obtain ⟨x₁, hx₁, hg₁, _, _, _⟩ := hU_entry g₁.1 g₁.2
          obtain ⟨x₂, hx₂, hg₂, _, _, _⟩ := hU_entry g₂.1 g₂.2
          have h00_1 : g₁.1.1 0 0 = x₁.re := by rw [hg₁]; rfl
          have h10_1 : g₁.1.1 1 0 = x₁.im := by rw [hg₁]; rfl
          have h00_2 : g₂.1.1 0 0 = x₂.re := by rw [hg₂]; rfl
          have h10_2 : g₂.1.1 1 0 = x₂.im := by rw [hg₂]; rfl
          have hv1 := hre1 g₁
          have hv2 := hre1 g₂
          have hne1 : x₁.re ≠ 0 := fun h0 ↦ by rw [h00_1, h0, map_zero] at hv1; exact zero_ne_one hv1
          have hne2 : x₂.re ≠ 0 := fun h0 ↦ by rw [h00_2, h0, map_zero] at hv2; exact zero_ne_one hv2
          dsimp only [liftToQ, Quotient.lift_mk, toQ] at h
          rw [QuotientAddGroup.eq, p24_mulLeft_iff v d] at h
          have heq : x₁.re * x₂.im - x₁.im * x₂.re =
              x₁.re * x₂.re * (-((g₁.1.1 0 0)⁻¹ * g₁.1.1 1 0) + (g₂.1.1 0 0)⁻¹ * g₂.1.1 1 0) := by
            rw [h00_1, h10_1, h00_2, h10_2]; field_simp [hne1, hne2]; ring
          have hle : Valued.v (x₁.re * x₂.im - x₁.im * x₂.re) ≤ WithZero.exp (-(d : ℤ)) := by
            rw [heq, map_mul, map_mul, ← h00_1, ← h00_2, hv1, hv2, one_mul, one_mul]
            exact h
          rw [show g₁ = ⟨ellToMatGL hirred x₁ hx₁, hg₁ ▸ g₁.2⟩ from Subtype.ext hg₁,
            show g₂ = ⟨ellToMatGL hirred x₂ hx₂, hg₂ ▸ g₂.2⟩ from Subtype.ext hg₂]
          exact (hcoset x₁ x₂ hx₁ hx₂ _ _).mpr hle
        · intro q
          obtain ⟨r, rfl⟩ := Quotient.exists_rep q
          obtain ⟨hx, hxU⟩ := h_elt_in_U 1 r (Or.inl (by simp))
          refine ⟨QuotientGroup.mk ⟨ellToMatGL hirred ⟨1, r.1⟩ hx, hxU⟩, ?_⟩
          dsimp only [liftToQ, Quotient.lift_mk, toQ]
          apply QuotientAddGroup.eq.mpr; rw [p24_mulLeft_iff v d]
          change Valued.v (-((1 : E)⁻¹ * r.1) + r.1) ≤ _
          simp
      have hcard := Nat.card_congr (Equiv.ofBijective liftToQ h_bij)
      rw [hcard, (p24_Q_card v d).2]
      simp only [OfNat.ofNat_ne_one, ↓reduceIte, Nat.cast_pow]

end CoreIdentityElliptic

end Lib.HilbertGalois.QBCI
