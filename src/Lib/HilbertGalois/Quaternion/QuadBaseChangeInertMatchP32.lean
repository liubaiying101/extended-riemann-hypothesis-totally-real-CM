module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP28
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP31
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP29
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

section CoreIdentityEllipticW

lemma resField_quad_splits_inert {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    (p_b q_b : New.ResField (w.below F))
    (hirred : ¬ ∃ r : New.ResField (w.below F), r ^ 2 - p_b * r + q_b = 0) :
    ∃ r_w : New.ResField w,
      r_w ^ 2 - inertResIncl hd h2 hσ hwσ hinert p_b * r_w +
        inertResIncl hd h2 hσ hwσ hinert q_b = 0 ∧
      inertResSigma (F := F) hwσ r_w ≠ r_w := by
  let v := w.below F
  let resIncl := inertResIncl hd h2 hσ hwσ hinert
  let resSigma := inertResSigma (F := F) hwσ
  have hgal := inert_resField_galois hd h2 hσ hwσ hinert
  obtain ⟨θ, _, _, hθ_diff_v, _⟩ := hgal.2.2
  let θ_bar := New.residueOrZero θ.1
  have hθ_ne : resSigma θ_bar ≠ θ_bar := by
    intro heq
    have hσθ_int : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1) ≤ 1 := by
      rw [v_locSigma F hwσ]; exact θ.2
    have hlt : Valued.v (New.locMap (quadExtGalAut F d).toRingHom hwσ θ.1 - θ.1) < 1 :=
      (New.residueOrZero_eq_zero_iff_lt (Valued.v.map_sub_le hσθ_int θ.2)).mp (by
        rw [residueOrZero_sub_of_le hσθ_int θ.2, ← inertResSigma_residueOrZero hwσ θ, heq, sub_self])
    rw [hθ_diff_v] at hlt; exact lt_irrefl 1 hlt
  have hS_fix : resSigma (θ_bar + resSigma θ_bar) = θ_bar + resSigma θ_bar := by
    rw [map_add, inertResSigma_sq hσ hwσ, add_comm]
  have hP_fix : resSigma (θ_bar * resSigma θ_bar) = θ_bar * resSigma θ_bar := by
    rw [map_mul, inertResSigma_sq hσ hwσ, mul_comm]
  obtain ⟨S, hS⟩ := (hgal.2.1 _).mp hS_fix
  obtain ⟨P, hP⟩ := (hgal.2.1 _).mp hP_fix
  have hθ_quad : θ_bar ^ 2 - resIncl S * θ_bar + resIncl P = 0 := by
    rw [hS, hP]; ring
  have hSP_irred : ¬ ∃ r : New.ResField v, r ^ 2 - S * r + P = 0 := by
    rintro ⟨r, hr⟩
    have h0 : (resIncl r - θ_bar) * (resIncl r - resSigma θ_bar) = 0 := by
      calc (resIncl r - θ_bar) * (resIncl r - resSigma θ_bar)
          = (resIncl r) ^ 2 - (θ_bar + resSigma θ_bar) * resIncl r + θ_bar * resSigma θ_bar := by ring
        _ = resIncl (r ^ 2 - S * r + P) := by
            rw [← hS, ← hP]
            change resIncl r ^ 2 - resIncl S * resIncl r + resIncl P = _
            simp only [map_add, map_sub, map_pow, map_mul]
        _ = 0 := by rw [hr, map_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2'
    · have hfix : resSigma θ_bar = θ_bar := by
        rw [← sub_eq_zero.mp h1, inertResSigma_comp_incl]
      exact hθ_ne hfix
    · have hfix : resSigma θ_bar = θ_bar := by
        have h' := congrArg resSigma (sub_eq_zero.mp h2')
        rw [inertResSigma_comp_incl, inertResSigma_sq hσ hwσ] at h'
        exact (sub_eq_zero.mp h2').symm.trans h'
      exact hθ_ne hfix
  suffices hroot : ∃ r_w : New.ResField w,
      r_w ^ 2 - resIncl p_b * r_w + resIncl q_b = 0 by
    obtain ⟨r_w, hr_w⟩ := hroot
    refine ⟨r_w, hr_w, fun hfix ↦ hirred ?_⟩
    obtain ⟨r, rfl⟩ := (hgal.2.1 r_w).mp hfix
    refine ⟨r, resIncl.injective ?_⟩
    simpa only [map_add, map_sub, map_pow, map_mul, map_zero] using hr_w
  let _ := Fintype.ofFinite (New.ResField v)
  have h2_incl : resIncl (2 : New.ResField v) = (2 : New.ResField w) := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  by_cases h2ne : (2 : New.ResField v) ≠ 0
  · let Δ₁ := S ^ 2 - 4 * P
    let Δ₂ := p_b ^ 2 - 4 * q_b
    have hΔ₁ : Δ₁ ≠ 0 := fun h0 ↦ hSP_irred ⟨S / 2, by
      field_simp; linear_combination -h0⟩
    have hΔ₂ : Δ₂ ≠ 0 := fun h0 ↦ hirred ⟨p_b / 2, by
      field_simp; linear_combination -h0⟩
    let u₁ : (New.ResField v)ˣ := Units.mk0 Δ₁ hΔ₁
    let u₂ : (New.ResField v)ˣ := Units.mk0 Δ₂ hΔ₂
    let sqHom : (New.ResField v)ˣ →* (New.ResField v)ˣ :=
      { toFun := fun x ↦ x ^ 2, map_one' := one_pow 2, map_mul' := fun x y ↦ mul_pow x y 2 }
    have hu₁_not : u₁ ∉ sqHom.range := by
      rintro ⟨c, hc⟩
      have hc' : Δ₁ = c.1 ^ 2 := (congrArg Units.val hc).symm
      exact hSP_irred ⟨(S + c.1) / 2, by field_simp; linear_combination -hc'⟩
    have hu₂_not : u₂ ∉ sqHom.range := by
      rintro ⟨c, hc⟩
      have hc' : Δ₂ = c.1 ^ 2 := (congrArg Units.val hc).symm
      exact hirred ⟨(p_b + c.1) / 2, by field_simp; linear_combination -hc'⟩
    have hker_card : Nat.card (MonoidHom.ker sqHom) = 2 := by
      have hset : (MonoidHom.ker sqHom : Set (New.ResField v)ˣ) = {1, -1} := by
        ext x
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff,
          Units.ext_iff, Units.val_one, Units.val_neg]
        change x.1 ^ 2 = 1 ↔ x.1 = 1 ∨ x.1 = -1
        exact sq_eq_one_iff
      have hne : (1 : (New.ResField v)ˣ) ≠ -1 := fun h0 ↦ h2ne <| by
        have h' := congrArg Units.val h0
        change (1 : New.ResField v) = -1 at h'
        linear_combination h'
      have h_fin : ↥(MonoidHom.ker sqHom) ≃ ({1, -1} : Finset (New.ResField v)ˣ) :=
        Equiv.subtypeEquivRight fun x ↦ by simp [← SetLike.mem_coe, hset]
      rw [Nat.card_eq_fintype_card, Fintype.card_congr h_fin, Fintype.card_coe, Finset.card_pair hne]
    have hcoset_eq : (sqHom.range : Set (New.ResField v)ˣ) ∪
        ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ)) = Set.univ := by
      have hdisj : Disjoint (sqHom.range : Set (New.ResField v)ˣ)
          ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ)) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨y, hy, rfl⟩
        exact hu₁_not (by
          have : u₁ = (u₁ * y) * y⁻¹ := by group
          rw [this]; exact sqHom.range.mul_mem hx (sqHom.range.inv_mem hy))
      let S_u := (sqHom.range : Set (New.ResField v)ˣ) ∪
          ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ))
      have hcard_u : Nat.card S_u = Nat.card (New.ResField v)ˣ := by
        have h1 : Nat.card ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ)) =
            Nat.card (sqHom.range : Set (New.ResField v)ˣ) :=
          Nat.card_congr (Equiv.Set.image _ _ (mul_right_injective u₁)).symm
        have h2' : Nat.card S_u = Nat.card (sqHom.range : Set (New.ResField v)ˣ) +
            Nat.card ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ)) := by
          dsimp only [S_u]
          rw [Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum]
        have h3 : Nat.card (New.ResField v)ˣ = 2 * Nat.card (sqHom.range : Set (New.ResField v)ˣ) := by
          have heqv := QuotientGroup.quotientKerEquivRange sqHom
          have hidx : (MonoidHom.ker sqHom).index = Nat.card (sqHom.range : Set (New.ResField v)ˣ) :=
            Nat.card_congr heqv.toEquiv
          calc Nat.card (New.ResField v)ˣ
              = Nat.card (MonoidHom.ker sqHom) * (MonoidHom.ker sqHom).index :=
                (MonoidHom.ker sqHom).card_mul_index.symm
            _ = 2 * Nat.card (sqHom.range : Set (New.ResField v)ˣ) := by rw [hker_card, hidx]
        omega
      let _ := Fintype.ofFinite S_u
      have hcard_f : Fintype.card S_u = Fintype.card (New.ResField v)ˣ := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_u]
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨y, hy⟩, hyx⟩ := ((Fintype.bijective_iff_injective_and_card
        (Subtype.val : S_u → (New.ResField v)ˣ)).mpr ⟨Subtype.val_injective, hcard_f⟩).2 x
      rwa [← hyx]
    have hu₂_mem : u₂ ∈ ((sqHom.range : Set (New.ResField v)ˣ) ∪
        ((fun x ↦ u₁ * x) '' (sqHom.range : Set (New.ResField v)ˣ))) := by
      rw [hcoset_eq]; trivial
    rcases hu₂_mem with h_in | ⟨y, ⟨c, hc⟩, hy_eq⟩
    · exact absurd h_in hu₂_not
    · have hΔ_eq : Δ₂ = Δ₁ * c.1 ^ 2 := by
        have := congrArg Units.val hy_eq
        change u₁.1 * y.1 = u₂.1 at this
        rw [← hc] at this
        exact this.symm
      have h2w : (2 : New.ResField w) ≠ 0 := by
        rw [← h2_incl]
        exact (map_ne_zero_iff resIncl resIncl.injective).mpr h2ne
      refine ⟨(resIncl p_b + resIncl c.1 * (2 * θ_bar - resIncl S)) / 2, ?_⟩
      have hsq_θ : (2 * θ_bar - resIncl S) ^ 2 = resIncl Δ₁ := by
        calc (2 * θ_bar - resIncl S) ^ 2
            = 4 * (θ_bar ^ 2 - resIncl S * θ_bar + resIncl P) + resIncl (S ^ 2 - 4 * P) := by
              have h4 : resIncl 4 = 4 := by
                rw [show (4 : New.ResField v) = 2 * 2 by norm_num, map_mul, h2_incl]; norm_num
              change _ = 4 * (θ_bar ^ 2 - resIncl S * θ_bar + resIncl P) + resIncl (S ^ 2 - 4 * P)
              rw [map_sub, map_pow, map_mul, h4]; ring
          _ = resIncl Δ₁ := by rw [hθ_quad, mul_zero, zero_add]
      have h4_ne : (4 : New.ResField w) ≠ 0 := by
        rw [show (4 : New.ResField w) = 2 * 2 by norm_num]
        exact mul_ne_zero h2w h2w
      apply mul_left_cancel₀ h4_ne
      rw [mul_zero]
      have h_mul : (4 : New.ResField w) *
            (((resIncl p_b + resIncl c.1 * (2 * θ_bar - resIncl S)) / 2) ^ 2 -
              resIncl p_b * ((resIncl p_b + resIncl c.1 * (2 * θ_bar - resIncl S)) / 2) +
              resIncl q_b) =
          (resIncl c.1) ^ 2 * (2 * θ_bar - resIncl S) ^ 2 -
            (resIncl p_b ^ 2 - 4 * resIncl q_b) := by
        field_simp [h2w]
        ring
      rw [h_mul]
      have h4 : resIncl 4 = 4 := by
        rw [show (4 : New.ResField v) = 2 * 2 by norm_num, map_mul, h2_incl]; norm_num
      have hΔw : (resIncl c.1) ^ 2 * resIncl Δ₁ = resIncl Δ₂ := by
        rw [hΔ_eq, map_mul, map_pow]; ring
      dsimp only [Δ₁] at hsq_θ
      simp only [map_sub, map_pow, map_mul, h4] at hsq_θ
      dsimp only [Δ₁, Δ₂] at hΔw
      simp only [map_sub, map_pow, map_mul, h4] at hΔw
      linear_combination (resIncl c.1) ^ 2 * hsq_θ + hΔw
  · rw [not_not] at h2ne
    have h2w : (2 : New.ResField w) = 0 := by rw [← h2_incl, h2ne, map_zero]
    have hsq_surj : Function.Surjective (fun x : New.ResField v ↦ x ^ 2) := by
      refine Finite.injective_iff_surjective.mp fun x y hxy ↦ ?_
      have hsub : (x - y) ^ 2 = 0 := by
        have h2xy : (2 : New.ResField v) * x * y = 0 := by rw [h2ne, zero_mul, zero_mul]
        have h2y : (2 : New.ResField v) * y ^ 2 = 0 := by rw [h2ne, zero_mul]
        linear_combination hxy - h2xy + h2y
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
    have hS_ne : S ≠ 0 := fun h0 ↦ hSP_irred <| by
      obtain ⟨r, hr⟩ := hsq_surj P
      refine ⟨r, ?_⟩
      change r ^ 2 = P at hr
      rw [h0, zero_mul, sub_zero, ← hr, ← two_mul, h2ne, zero_mul]
    have hp_ne : p_b ≠ 0 := fun h0 ↦ hirred <| by
      obtain ⟨r, hr⟩ := hsq_surj q_b
      refine ⟨r, ?_⟩
      change r ^ 2 = q_b at hr
      rw [h0, zero_mul, sub_zero, ← hr, ← two_mul, h2ne, zero_mul]
    let asHom : New.ResField v →+ New.ResField v :=
      { toFun := fun z ↦ z ^ 2 + z
        map_zero' := by simp
        map_add' := fun x y ↦ by
          have h2xy : (2 : New.ResField v) * x * y = 0 := by rw [h2ne, zero_mul, zero_mul]
          linear_combination h2xy }
    let b₁ := P / S ^ 2
    let b₂ := q_b / p_b ^ 2
    have hb₁_not : b₁ ∉ asHom.range := by
      rintro ⟨z, hz⟩
      change z ^ 2 + z = b₁ at hz
      refine hSP_irred ⟨S * z, ?_⟩
      have hsub : S ^ 2 * ((z ^ 2 + z) - b₁) = 0 := by rw [hz, sub_self, mul_zero]
      dsimp only [b₁] at hsub
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hS_ne)] at hsub
      have h2sz : (2 : New.ResField v) * (S ^ 2 * z) = 0 := by rw [h2ne, zero_mul]
      have h2P : (2 : New.ResField v) * P = 0 := by rw [h2ne, zero_mul]
      linear_combination hsub - h2sz + h2P
    have hb₂_not : b₂ ∉ asHom.range := by
      rintro ⟨z, hz⟩
      change z ^ 2 + z = b₂ at hz
      refine hirred ⟨p_b * z, ?_⟩
      have hsub : p_b ^ 2 * ((z ^ 2 + z) - b₂) = 0 := by rw [hz, sub_self, mul_zero]
      dsimp only [b₂] at hsub
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hp_ne)] at hsub
      have h2pz : (2 : New.ResField v) * (p_b ^ 2 * z) = 0 := by rw [h2ne, zero_mul]
      have h2q : (2 : New.ResField v) * q_b = 0 := by rw [h2ne, zero_mul]
      linear_combination hsub - h2pz + h2q
    have hker_card : Nat.card (AddMonoidHom.ker asHom) = 2 := by
      have hset : (AddMonoidHom.ker asHom : Set (New.ResField v)) = {0, 1} := by
        ext z
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
        change z ^ 2 + z = 0 ↔ z = 0 ∨ z = 1
        have hfac : z ^ 2 + z = z * (z - 1) := by
          have : 2 * z = 0 := by rw [h2ne, zero_mul]
          linear_combination this
        rw [hfac, mul_eq_zero, sub_eq_zero]
      have h_fin : ↥(AddMonoidHom.ker asHom) ≃ ({0, 1} : Finset (New.ResField v)) :=
        Equiv.subtypeEquivRight fun z ↦ by simp [← SetLike.mem_coe, hset]
      rw [Nat.card_eq_fintype_card, Fintype.card_congr h_fin, Fintype.card_coe, Finset.card_pair zero_ne_one]
    have hcoset_eq : (asHom.range : Set (New.ResField v)) ∪
        ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v))) = Set.univ := by
      have hdisj : Disjoint (asHom.range : Set (New.ResField v))
          ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v))) := by
        rw [Set.disjoint_left]
        rintro x hx ⟨y, hy, rfl⟩
        exact hb₁_not (by
          rw [show b₁ = (b₁ + y) - y by ring]
          exact asHom.range.sub_mem hx hy)
      let S_u := (asHom.range : Set (New.ResField v)) ∪
          ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v)))
      have hcard_u : Nat.card S_u = Nat.card (New.ResField v) := by
        have h1 : Nat.card ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v))) =
            Nat.card (asHom.range : Set (New.ResField v)) :=
          Nat.card_congr (Equiv.Set.image _ _ (add_right_injective b₁)).symm
        have h2' : Nat.card S_u = Nat.card (asHom.range : Set (New.ResField v)) +
            Nat.card ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v))) := by
          dsimp only [S_u]
          rw [Nat.card_congr (Equiv.Set.union hdisj), Nat.card_sum]
        have h3 : Nat.card (New.ResField v) = 2 * Nat.card (asHom.range : Set (New.ResField v)) := by
          have heqv := QuotientAddGroup.quotientKerEquivRange asHom
          have hidx : (AddMonoidHom.ker asHom).index = Nat.card (asHom.range : Set (New.ResField v)) :=
            Nat.card_congr heqv.toEquiv
          calc Nat.card (New.ResField v)
              = Nat.card (AddMonoidHom.ker asHom) * (AddMonoidHom.ker asHom).index :=
                (AddMonoidHom.ker asHom).card_mul_index.symm
            _ = 2 * Nat.card (asHom.range : Set (New.ResField v)) := by rw [hker_card, hidx]
        omega
      let _ := Fintype.ofFinite S_u
      have hcard_f : Fintype.card S_u = Fintype.card (New.ResField v) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_u]
      ext x
      simp only [Set.mem_univ, iff_true]
      obtain ⟨⟨y, hy⟩, hyx⟩ := ((Fintype.bijective_iff_injective_and_card
        (Subtype.val : S_u → New.ResField v)).mpr ⟨Subtype.val_injective, hcard_f⟩).2 x
      rwa [← hyx]
    have hb₂_mem : b₂ ∈ ((asHom.range : Set (New.ResField v)) ∪
        ((fun x ↦ b₁ + x) '' (asHom.range : Set (New.ResField v)))) := by
      rw [hcoset_eq]; trivial
    rcases hb₂_mem with h_in | ⟨y, ⟨z, hz⟩, hy_eq⟩
    · exact absurd h_in hb₂_not
    · have hb_eq : b₂ = b₁ + (z ^ 2 + z) := by
        change b₁ + y = b₂ at hy_eq
        rw [← hy_eq, ← hz]; rfl
      have hSw : resIncl S ≠ 0 := (map_ne_zero_iff resIncl resIncl.injective).mpr hS_ne
      refine ⟨resIncl p_b * (θ_bar / resIncl S + resIncl z), ?_⟩
      have hq_rel : resIncl q_b * resIncl S ^ 2 =
          resIncl p_b ^ 2 * (resIncl P + resIncl S ^ 2 * (resIncl z ^ 2 + resIncl z)) := by
        have hb_mul : q_b * S ^ 2 = p_b ^ 2 * (P + S ^ 2 * (z ^ 2 + z)) := by
          dsimp only [b₁, b₂] at hb_eq
          have h1 : q_b / p_b ^ 2 * (p_b ^ 2 * S ^ 2) = (P / S ^ 2 + (z ^ 2 + z)) * (p_b ^ 2 * S ^ 2) := by
            rw [hb_eq]
          field_simp [hS_ne, hp_ne] at h1
          linear_combination h1
        have h' := congrArg resIncl hb_mul
        simpa only [map_add, map_mul, map_pow] using h'
      have hθ_clear : θ_bar ^ 2 - resIncl S * θ_bar + resIncl P = 0 := hθ_quad
      apply mul_left_cancel₀ (pow_ne_zero 2 hSw)
      rw [mul_zero]
      have h_mul : resIncl S ^ 2 * ((resIncl p_b * (θ_bar / resIncl S + resIncl z)) ^ 2 -
            resIncl p_b * (resIncl p_b * (θ_bar / resIncl S + resIncl z)) + resIncl q_b) =
          resIncl p_b ^ 2 * ((θ_bar + resIncl S * resIncl z) ^ 2 -
            resIncl S * (θ_bar + resIncl S * resIncl z)) + resIncl q_b * resIncl S ^ 2 := by
        field_simp [hSw]
      rw [h_mul]
      have h2_term : (2 : New.ResField w) * (resIncl p_b ^ 2 *
          (θ_bar * resIncl S * resIncl z + resIncl S ^ 2 * resIncl z ^ 2)) = 0 := by
        rw [h2w, zero_mul]
      linear_combination (resIncl p_b) ^ 2 * hθ_clear + hq_rel + h2_term

end CoreIdentityEllipticW

end Lib.HilbertGalois.QBCI
