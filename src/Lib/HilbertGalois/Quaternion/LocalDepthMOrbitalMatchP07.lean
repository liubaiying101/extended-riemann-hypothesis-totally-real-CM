module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP04
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP06
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP05
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Lib.HilbertModularForms.Analytic.Forms

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section GL2DepthMTestFn

omit [IsTotallyReal F] in
lemma obSum_nilp (v₀ : New.FinPlace F) [Fintype (New.ResField v₀)]
    (u : New.ResField v₀ →+ Additive ℂˣ) (hu : ∃ a₀ : New.ResField v₀, u a₀ ≠ 0)
    (c₀ : New.ResField v₀) (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (t : New.ResField v₀) {c : New.ResField v₀} (hc : c ≠ 0) :
    obSum v₀ u c₀ (t • (1 : Matrix (Fin 2) (Fin 2) (New.ResField v₀)) + !![0, c; 0, 0]) =
      -(v₀.q : ℂ) * ((u t).toMul : ℂ)⁻¹ := by
  let k := New.ResField v₀
  rw [obSum, Fintype.sum_equiv (obGL2ProdEquiv v₀ c₀ hc₀).symm _
    (fun p : k × kˣ ↦ ((u t).toMul : ℂ)⁻¹ *
      ((u (-(c * (p.1 - p.1 ^ 2 - c₀) / p.2.1))).toMul : ℂ)) fun B ↦ by
    have hB : B = obGL2ProdEquiv v₀ c₀ hc₀ ((obGL2ProdEquiv v₀ c₀ hc₀).symm B) :=
      ((obGL2ProdEquiv v₀ c₀ hc₀).apply_symm_apply B).symm
    conv_lhs => rw [hB]
    have htr : ((obGL2ProdEquiv v₀ c₀ hc₀ ((obGL2ProdEquiv v₀ c₀ hc₀).symm B)).1 *
        (t • (1 : Matrix (Fin 2) (Fin 2) k) + !![0, c; 0, 0])).trace =
        t + c * (((obGL2ProdEquiv v₀ c₀ hc₀).symm B).1 -
          ((obGL2ProdEquiv v₀ c₀ hc₀).symm B).1 ^ 2 - c₀) /
          ((obGL2ProdEquiv v₀ c₀ hc₀).symm B).2.1 := by
      simp only [obGL2ProdEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.isValue,
        Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [htr, map_add, toMul_add, Units.val_mul, _root_.mul_inv]
    congr 1
    simp [map_neg, toMul_neg]]
  rw [Fintype.sum_prod_type]
  have hinner (x : k) : (∑ y : kˣ, ((u t).toMul : ℂ)⁻¹ *
      ((u (-(c * (x - x ^ 2 - c₀) / y.1))).toMul : ℂ)) = -((u t).toMul : ℂ)⁻¹ := by
    rw [← Finset.mul_sum]
    have hnum : c * (x - x ^ 2 - c₀) ≠ 0 := mul_ne_zero hc fun h ↦
      hc₀ x (by linear_combination -h)
    have hx0 : x - x ^ 2 - c₀ ≠ 0 := fun h ↦ hc₀ x (by linear_combination -h)
    let e' : kˣ ≃ {z : k // z ∈ Finset.univ.erase (0 : k)} :=
      { toFun y := ⟨-(c * (x - x ^ 2 - c₀) / y.1), Finset.mem_erase.mpr
          ⟨neg_ne_zero.mpr (div_ne_zero hnum y.ne_zero), Finset.mem_univ _⟩⟩
        invFun z := Units.mk0 (-(c * (x - x ^ 2 - c₀) / z.1))
          (neg_ne_zero.mpr (div_ne_zero hnum (Finset.mem_erase.mp z.2).1))
        left_inv y := Units.ext (by
          dsimp; field_simp [hc, y.ne_zero]
          exact div_self (by convert hx0 using 1; ring))
        right_inv z := Subtype.ext (by
          have hz0 := (Finset.mem_erase.mp z.2).1
          dsimp; field_simp [hc, hz0]
          exact div_self (by convert hx0 using 1; ring)) }
    have hs : (∑ y : kˣ, ((u (-(c * (x - x ^ 2 - c₀) / y.1))).toMul : ℂ)) =
        ∑ z ∈ Finset.univ.erase (0 : k), ((u (1 * z)).toMul : ℂ) := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : k))]
      refine Fintype.sum_equiv e' _ _ fun y ↦ ?_
      change _ = ((u (1 * (e' y).1)).toMul : ℂ)
      rw [one_mul]; rfl
    rw [hs, sum_addChar_erase_zero v₀ u hu one_ne_zero, mul_neg_one]
  calc (∑ x : k, ∑ y : kˣ, ((u t).toMul : ℂ)⁻¹ *
        ((u (-(c * (x - x ^ 2 - c₀) / y.1))).toMul : ℂ))
      = ∑ _x : k, -((u t).toMul : ℂ)⁻¹ := Finset.sum_congr rfl fun x _ ↦ hinner x
    _ = -(v₀.q : ℂ) * ((u t).toMul : ℂ)⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          New.card_ResField, nsmul_eq_mul]
        ring

omit [IsTotallyReal F] in
lemma char_two_sq_surjective {k : Type*} [Field k] [Finite k] (h2 : (2 : k) = 0) :
    Function.Surjective (fun x : k ↦ x ^ 2) := by
  refine Finite.injective_iff_surjective.mp fun x y hxy ↦ ?_
  have hsq : (x - y) ^ 2 = 0 := by
    calc (x - y) ^ 2 = x ^ 2 - (2 : k) * x * y + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2]; simp
      _ = x ^ 2 - y ^ 2 := by
          have : y ^ 2 = -y ^ 2 := by
            calc y ^ 2 = y ^ 2 - (2 : k) * y ^ 2 := by rw [h2]; simp
              _ = -y ^ 2 := by ring
          rw [sub_eq_add_neg, ← this]
      _ = 0 := sub_eq_zero.mpr hxy
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

omit [IsTotallyReal F] in
lemma card_image_quad {k : Type*} [Field k] [Fintype k] (c₀ : k) {c₁ : k} (hc₁ : c₁ ≠ 0) :
    Fintype.card k + 1 ≤ 2 * (Finset.image (fun x : k ↦ c₀ + c₁ * x ^ 2) Finset.univ).card := by
  let f : k → k := fun x ↦ c₀ + c₁ * x ^ 2
  let S : Finset k := Finset.univ.erase 0
  have hle : S.card ≤ ∑ _u ∈ S.image f, 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) fun _ hx ↦ Finset.mem_image_of_mem _ hx]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hu
    refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
      ((Finset.card_le_card (t := {x₀, -x₀}) fun x hx ↦ ?_).trans Finset.card_le_two)
    have hsq : x ^ 2 = x₀ ^ 2 := mul_left_cancel₀ hc₁ (add_left_cancel (Finset.mem_filter.mp hx).2)
    simpa [Finset.mem_insert, Finset.mem_singleton] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have h0_mem : c₀ ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [f]⟩
  have h0_not : c₀ ∉ S.image f := fun h ↦ by
    obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp h
    exact (Finset.mem_erase.mp hx).1 (sq_eq_zero_iff.mp (mul_left_cancel₀ hc₁ (by simpa [f] using hfx)))
  have hsub : S.image f ⊆ (Finset.univ.image f).erase c₀ := fun u hu ↦ by
    obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hu
    exact Finset.mem_erase.mpr ⟨fun h ↦ h0_not (h ▸ hu),
      hyu ▸ Finset.mem_image_of_mem f (Finset.erase_subset _ _ hy)⟩
  have h1 : S.card = Fintype.card k - 1 := by simp [S]
  have h2 : (S.image f).card ≤ (Finset.univ.image f).card - 1 := by
    simpa [Finset.card_erase_of_mem h0_mem] using Finset.card_le_card hsub
  have h3 : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.mpr ⟨c₀, h0_mem⟩
  rw [Finset.sum_const, smul_eq_mul] at hle
  change Fintype.card k + 1 ≤ 2 * (Finset.univ.image f).card
  omega

omit [IsTotallyReal F] in
lemma quadNorm_fiber_card {k : Type*} [Field k] [Fintype k] {t d : k}
    (hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C d :
      Polynomial k)) (r : k) :
    (Finset.univ.filter fun p : k × k ↦ quadNorm t d p.1 p.2 = r).card =
      if r = 0 then 1 else Fintype.card k + 1 := by
  have hirr' : ∀ x : k, x ^ 2 - t * x + d ≠ 0 := not_isRoot_of_irreducible_quad hirr
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte]
    have huniq : Finset.univ.filter (fun p : k × k ↦ quadNorm t d p.1 p.2 = 0) = {(0, 0)} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp; by_contra hp0
        exact quadNorm_ne_zero hirr' (fun ⟨h1, h2⟩ ↦ hp0 (Prod.ext h1 h2)) hp
      · rintro rfl; simp [quadNorm]
    rw [huniq, Finset.card_singleton]
  · simp only [hr0, ↓reduceIte]
    let E := QuadPair t d
    let : Field E := quadPairField t d hirr'
    let : Fintype E := Fintype.ofEquiv (k × k) (quadPairEquivProd t d).symm
    have hEcard : Fintype.card E = Fintype.card k ^ 2 := by
      rw [Fintype.card_congr (quadPairEquivProd t d), Fintype.card_prod, sq]
    let N : Eˣ →* kˣ :=
      { toFun a := Units.mk0 (quadNorm t d a.1.fst a.1.snd) (quadNorm_ne_zero hirr' fun ⟨h1, h2⟩ ↦
          a.ne_zero (by ext <;> assumption))
        map_one' := Units.ext (by simp [quadNorm])
        map_mul' a b := Units.ext (by
          change quadNorm t d (a.1.fst * b.1.fst - d * a.1.snd * b.1.snd)
            (a.1.fst * b.1.snd + a.1.snd * b.1.fst + t * a.1.snd * b.1.snd) =
            quadNorm t d a.1.fst a.1.snd * quadNorm t d b.1.fst b.1.snd
          dsimp [quadNorm]; ring) }
    have hN_surj : Function.Surjective N := by
      intro s
      have hex : ∃ x y : k, quadNorm t d x y = s.1 := by
        by_cases h2 : (2 : k) = 0
        · obtain ⟨x, hx⟩ := char_two_sq_surjective h2 s.1
          exact ⟨x, 0, by simp [quadNorm, hx]⟩
        · have h4 : (4 : k) ≠ 0 := by
            rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
          have hdisc : t ^ 2 / 4 - d ≠ 0 := by
            intro h0; apply hirr' (t / 2)
            field_simp [h2, h4] at h0 ⊢; linear_combination -h0
          let S₁ := Finset.image (fun x : k ↦ 0 + (1 : k) * x ^ 2) Finset.univ
          let S₂ := Finset.image (fun y : k ↦ s.1 + (t ^ 2 / 4 - d) * y ^ 2) Finset.univ
          have h1 : Fintype.card k + 1 ≤ 2 * S₁.card := card_image_quad (0 : k) one_ne_zero
          have h2' : Fintype.card k + 1 ≤ 2 * S₂.card := card_image_quad s.1 hdisc
          have hnd : ¬ Disjoint S₁ S₂ := fun hd ↦ by
            have hu := Finset.card_union_of_disjoint hd
            have hle : (S₁ ∪ S₂).card ≤ Fintype.card k := Finset.card_le_univ _
            omega
          obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hw1
          obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hw2
          refine ⟨x - t * y / 2, y, ?_⟩
          dsimp [quadNorm]
          have hxy : x ^ 2 = s.1 + (t ^ 2 / 4 - d) * y ^ 2 := by linear_combination hx - hy
          field_simp [h2, h4] at hxy ⊢
          linear_combination hxy
      obtain ⟨x, y, hxy⟩ := hex
      have hne : (⟨x, y⟩ : E) ≠ 0 := fun h0 ↦ s.ne_zero <| by
        have hx0 : x = 0 := congrArg QuadPair.fst h0
        have hy0 : y = 0 := congrArg QuadPair.snd h0
        rw [← hxy, hx0, hy0]; simp [quadNorm]
      exact ⟨Units.mk0 ⟨x, y⟩ hne, Units.ext hxy⟩
    have hker : Fintype.card N.ker * Fintype.card kˣ = Fintype.card Eˣ := by
      have heq : N.ker.index = Fintype.card kˣ := by
        rw [Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective N hN_surj).toEquiv
      rw [← heq]
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_mul_index N.ker
    have hker_val : Fintype.card N.ker = Fintype.card k + 1 := by
      rw [Fintype.card_units, Fintype.card_units, hEcard] at hker
      have hq1 : 1 ≤ Fintype.card k := Fintype.card_pos
      have hq2 : 1 ≤ Fintype.card k ^ 2 := one_le_pow₀ hq1
      have hq_sub : 0 < Fintype.card k - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
      have hfact : Fintype.card k ^ 2 - 1 = (Fintype.card k + 1) * (Fintype.card k - 1) := by
        zify [hq1, hq2]; ring
      rw [hfact] at hker
      exact Nat.eq_of_mul_eq_mul_right hq_sub hker
    obtain ⟨g₀, hg₀⟩ := hN_surj (Units.mk0 r hr0)
    let e : {p : k × k // quadNorm t d p.1 p.2 = r} ≃ N.ker :=
      { toFun p := ⟨g₀⁻¹ * Units.mk0 ⟨p.1.1, p.1.2⟩ (fun h0 ↦ hr0 <| by
            have hx0 : p.1.1 = 0 := congrArg QuadPair.fst h0
            have hy0 : p.1.2 = 0 := congrArg QuadPair.snd h0
            rw [← p.2, hx0, hy0]; simp [quadNorm]),
          by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hg₀]
            apply inv_mul_eq_one.mpr
            exact Units.ext p.2.symm⟩
        invFun u := ⟨((g₀ * u.1).1.fst, (g₀ * u.1).1.snd), by
          have hu1 : ((N u.1 : kˣ) : k) = 1 := by rw [MonoidHom.mem_ker.mp u.2, Units.val_one]
          have hg1 : ((N g₀ : kˣ) : k) = r := by rw [hg₀]; rfl
          have hmul : ((N (g₀ * u.1) : kˣ) : k) = ((N g₀ : kˣ) : k) * ((N u.1 : kˣ) : k) := by
            rw [map_mul, Units.val_mul]
          rw [hu1, hg1, mul_one] at hmul
          exact hmul⟩
        left_inv p := by
          dsimp only
          have hpne : (⟨p.1.1, p.1.2⟩ : E) ≠ 0 := fun h0 ↦ hr0 <| by
            have hx0 : p.1.1 = 0 := congrArg QuadPair.fst h0
            have hy0 : p.1.2 = 0 := congrArg QuadPair.snd h0
            rw [← p.2, hx0, hy0]; simp [quadNorm]
          have h1 : (g₀ * (g₀⁻¹ * Units.mk0 (⟨p.1.1, p.1.2⟩ : E) hpne)).1 = (⟨p.1.1, p.1.2⟩ : E) := by
            rw [mul_inv_cancel_left]; rfl
          exact Subtype.ext (Prod.ext (congrArg QuadPair.fst h1) (congrArg QuadPair.snd h1))
        right_inv u := by
          have hg0 : (g₀⁻¹ : Eˣ).val * g₀.val = 1 := congrArg Units.val (inv_mul_cancel g₀)
          refine Subtype.ext (Units.ext ?_)
          change (g₀⁻¹ : Eˣ).val * ⟨(g₀.val * u.1.1).fst, (g₀.val * u.1.1).snd⟩ = u.1.1
          rw [show (⟨(g₀.val * u.1.1).fst, (g₀.val * u.1.1).snd⟩ : E) = g₀.val * u.1.1 from rfl,
            ← mul_assoc, hg0, one_mul] }
    rw [← Fintype.card_coe, Fintype.card_congr ((Equiv.subtypeEquivRight fun p ↦ by simp).trans e),
      hker_val]

end GL2DepthMTestFn

end Lib.HilbertGalois.LDM
