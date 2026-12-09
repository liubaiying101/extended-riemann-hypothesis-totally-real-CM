module

public import Lib.HilbertGalois.Quaternion.SplitQuadExtensionBase
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP14
import Lib.HilbertGalois.Quaternion.QuadBaseChangeInertMatchP15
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

section CoreIdentitySplit

lemma card_split_twisted_ker {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {w : New.FinPlace (quadExtField F d)}
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hinert : w.q = (w.below F).q ^ 2)
    {α β : New.LocField (w.below F)} (hne : α ≠ β)
    {γ₁ γ₂ : New.LocField w}
    (hγ₁_le : Valued.v γ₁ ≤ 1) (hγ₂_le : Valued.v γ₂ ≤ 1)
    (hγ₁ : γ₁ * New.locMap (quadExtGalAut F d).toRingHom hwσ γ₁ =
      New.locMap (algebraMap F (quadExtField F d)) rfl α)
    (hγ₂ : γ₂ * New.locMap (quadExtGalAut F d).toRingHom hwσ γ₂ =
      New.locMap (algebraMap F (quadExtField F d)) rfl β) :
    let v := w.below F
    let σ := New.locMap (quadExtGalAut F d).toRingHom hwσ
    let S : Set (New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :=
      {q | Valued.v (γ₁ * σ q.out - γ₂ * q.out) ≤ 1}
    S.Finite ∧ Nat.card S = v.q ^ (-(Valued.v (α - β)).log).natAbs := by
  intro v σ S
  let ι := New.locMap (algebraMap F (quadExtField F d)) (w := w) rfl
  obtain ⟨θ, hθ_val, hθ_span, hθ_ne⟩ := inert_locInt_basis (F := F) hd h2 hσ hwσ hinert
  let φ : New.LocField w →+ New.LocField w :=
    { toFun := fun x ↦ γ₁ * σ x - γ₂ * x
      map_zero' := by simp
      map_add' := fun x y ↦ by rw [map_add]; ring }
  have hφ_int (x : New.LocInt w) : Valued.v (φ x.1) ≤ 1 := by
    change Valued.v (γ₁ * σ x.1 - γ₂ * x.1) ≤ 1
    refine Valued.v.map_sub_le ?_ ?_
    · rw [map_mul, v_locSigma F hwσ]; exact mul_le_one' hγ₁_le x.2
    · rw [map_mul]; exact mul_le_one' hγ₂_le x.2
  let φ_int : New.LocInt w →+ New.LocInt w :=
    { toFun := fun x ↦ ⟨φ x.1, hφ_int x⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1) }
  have h_coeff (z : New.LocField w) :
      ∃ a b : New.LocField v, z = ι a + ι b * θ.1 := hθ_span z
  let c00 := (h_coeff (φ 1)).choose
  let c10 := (h_coeff (φ 1)).choose_spec.choose
  have hc00_eq : φ 1 = ι c00 + ι c10 * θ.1 := (h_coeff (φ 1)).choose_spec.choose_spec
  let c01 := (h_coeff (φ θ.1)).choose
  let c11 := (h_coeff (φ θ.1)).choose_spec.choose
  have hc01_eq : φ θ.1 = ι c01 + ι c11 * θ.1 := (h_coeff (φ θ.1)).choose_spec.choose_spec
  have hc_int : ∀ a b : New.LocField v, Valued.v (ι a + ι b * θ.1) ≤ 1 →
      Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 := by
    intro a b h
    rw [hθ_val] at h
    exact ⟨le_trans (le_max_left _ _) h, le_trans (le_max_right _ _) h⟩
  have h00_le := (hc_int c00 c10 (hc00_eq ▸ hφ_int 1)).1
  have h10_le := (hc_int c00 c10 (hc00_eq ▸ hφ_int 1)).2
  have h01_le := (hc_int c01 c11 (hc01_eq ▸ hφ_int θ)).1
  have h11_le := (hc_int c01 c11 (hc01_eq ▸ hφ_int θ)).2
  let M : Matrix (Fin 2) (Fin 2) (New.LocInt v) :=
    !![⟨c00, h00_le⟩, ⟨c01, h01_le⟩; ⟨c10, h10_le⟩, ⟨c11, h11_le⟩]
  have hdet_M : (M.det : New.LocInt v).1 = β - α := by
    let P : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![1, θ.1; 1, σ θ.1]
    let A : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![-γ₂, γ₁; σ γ₁, -σ γ₂]
    let B : Matrix (Fin 2) (Fin 2) (New.LocField w) := !![ι c00, ι c01; ι c10, ι c11]
    have hP_det : P.det = σ θ.1 - θ.1 := by simp [P, Matrix.det_fin_two]
    have hP_ne : P.det ≠ 0 := by rw [hP_det]; exact sub_ne_zero.mpr hθ_ne
    have hA_det : A.det = ι (β - α) := by
      rw [Matrix.det_fin_two]
      change (-γ₂) * (-σ γ₂) - γ₁ * σ γ₁ = ι (β - α)
      rw [neg_mul_neg, hγ₁, hγ₂, map_sub]
    have hσ1 : σ (φ 1) = σ γ₁ * 1 - σ γ₂ * 1 := by
      change σ (γ₁ * σ 1 - γ₂ * 1) = _
      rw [map_sub, map_mul, map_mul, map_one, map_one]
    have hστ : σ (φ θ.1) = σ γ₁ * θ.1 - σ γ₂ * σ θ.1 := by
      change σ (γ₁ * σ θ.1 - γ₂ * θ.1) = _
      rw [map_sub, map_mul, map_mul, locSigma_involutive F hσ hwσ]
    have hc00_σ : σ (φ 1) = ι c00 + ι c10 * σ θ.1 := by
      rw [hc00_eq, map_add, map_mul, locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ]
    have hc01_σ : σ (φ θ.1) = ι c01 + ι c11 * σ θ.1 := by
      rw [hc01_eq, map_add, map_mul, locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ]
    have hPBA : P * B = A * P := by
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [P, A, B, Matrix.mul_apply, Fin.sum_univ_two]
      · have he : φ 1 = γ₁ - γ₂ := by change γ₁ * σ 1 - γ₂ * 1 = _; simp
        linear_combination -hc00_eq + he
      · have he : φ θ.1 = γ₁ * σ θ.1 - γ₂ * θ.1 := rfl
        linear_combination -hc01_eq + he
      · have he : σ (φ 1) = σ γ₁ - σ γ₂ := by simpa using hσ1
        linear_combination -hc00_σ + he
      · linear_combination -hc01_σ + hστ
    have hdet_eq : P.det * B.det = A.det * P.det := by
      rw [← Matrix.det_mul, hPBA, Matrix.det_mul]
    have hB_det : B.det = ι (M.det : New.LocInt v).1 := by
      have hB00 : B 0 0 = ι c00 := rfl
      have hB01 : B 0 1 = ι c01 := rfl
      have hB10 : B 1 0 = ι c10 := rfl
      have hB11 : B 1 1 = ι c11 := rfl
      have hMdet : (M.det : New.LocInt v).1 = c00 * c11 - c01 * c10 := by
        rw [Matrix.det_fin_two]; rfl
      rw [Matrix.det_fin_two, hB00, hB01, hB10, hB11, hMdet, map_sub, map_mul, map_mul]
    have h_ι : ι (M.det : New.LocInt v).1 = ι (β - α) := by
      rw [← hB_det]
      exact mul_left_cancel₀ hP_ne (hdet_eq.trans (by rw [hA_det, mul_comm]))
    exact ι.injective h_ι
  have hM_ne : M.det ≠ 0 := fun h0 ↦ hne <| by
    have h := hdet_M
    rw [h0] at h
    exact (sub_eq_zero.mp (by simpa using h.symm)).symm
  have hφ_eq (a b : New.LocField v) :
      φ (ι a + ι b * θ.1) = ι (c00 * a + c01 * b) + ι (c10 * a + c11 * b) * θ.1 := by
    have hlin : φ (ι a + ι b * θ.1) = ι a * φ 1 + ι b * φ θ.1 := by
      change γ₁ * σ (ι a + ι b * θ.1) - γ₂ * (ι a + ι b * θ.1) =
        ι a * (γ₁ * σ 1 - γ₂ * 1) + ι b * (γ₁ * σ θ.1 - γ₂ * θ.1)
      rw [map_add, map_mul, locSigma_comp_locIncl F hwσ, locSigma_comp_locIncl F hwσ, map_one]
      ring
    rw [hlin, hc00_eq, hc01_eq]
    simp only [map_add, map_mul]
    ring
  have h_inv_M : IsUnit M.det.1 := isUnit_iff_ne_zero.mpr (by rw [hdet_M]; exact sub_ne_zero.mpr hne.symm)
  let e_lin : New.LocField w ≃+ New.LocField w :=
    AddEquiv.ofBijective φ
      ⟨fun x y hxy ↦ by
        have h0 : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
        obtain ⟨a, b, hab⟩ := hθ_span (x - y)
        rw [hab, hφ_eq] at h0
        have hv0 := hθ_val (c00 * a + c01 * b) (c10 * a + c11 * b)
        rw [h0, map_zero] at hv0
        have e0 : c00 * a + c01 * b = 0 := by_contra fun hne' ↦
          (Valued.v.ne_zero_iff.mpr hne') (le_antisymm (hv0 ▸ le_max_left _ _) zero_le)
        have e1 : c10 * a + c11 * b = 0 := by_contra fun hne' ↦
          (Valued.v.ne_zero_iff.mpr hne') (le_antisymm (hv0 ▸ le_max_right _ _) zero_le)
        have hdet_ne : c00 * c11 - c01 * c10 ≠ 0 := by
          have hD_eq : c00 * c11 - c01 * c10 = (M.det : New.LocInt v).1 := by
            rw [Matrix.det_fin_two]; rfl
          rw [hD_eq, hdet_M]; exact sub_ne_zero.mpr hne.symm
        have ha0 : a = 0 := by
          have h : (c00 * c11 - c01 * c10) * a = c11 * (c00 * a + c01 * b) - c01 * (c10 * a + c11 * b) := by
            ring
          rw [e0, e1, mul_zero, mul_zero, sub_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hdet_ne
        have hb0 : b = 0 := by
          have h : (c00 * c11 - c01 * c10) * b = c00 * (c10 * a + c11 * b) - c10 * (c00 * a + c01 * b) := by
            ring
          rw [e0, e1, mul_zero, mul_zero, sub_zero] at h
          exact (mul_eq_zero.mp h).resolve_left hdet_ne
        have hsub0 : x - y = 0 := by
          calc x - y = ι a + ι b * θ.1 := hab
            _ = 0 := by rw [ha0, hb0, map_zero, zero_mul, add_zero]
        exact sub_eq_zero.mp hsub0,
      fun y ↦ by
        obtain ⟨u, w', hy⟩ := hθ_span y
        let D := c00 * c11 - c01 * c10
        have hD : D ≠ 0 := by
          have hD_eq : D = (M.det : New.LocInt v).1 := by
            dsimp only [D]; rw [Matrix.det_fin_two]; rfl
          rw [hD_eq, hdet_M]; exact sub_ne_zero.mpr hne.symm
        have hD' : c00 * c11 - c01 * c10 ≠ 0 := hD
        let a := (c11 * u - c01 * w') / D
        let b := (-c10 * u + c00 * w') / D
        refine ⟨ι a + ι b * θ.1, ?_⟩
        rw [hφ_eq, hy]
        congr 1
        · congr 1; dsimp only [a, b]
          calc c00 * ((c11 * u - c01 * w') / D) + c01 * ((-c10 * u + c00 * w') / D)
              = ((c00 * c11 - c01 * c10) * u) / D := by ring
            _ = (D * u) / D := by dsimp only [D]
            _ = u := mul_div_cancel_left₀ u hD
        · congr 2; dsimp only [a, b]
          calc c10 * ((c11 * u - c01 * w') / D) + c11 * ((-c10 * u + c00 * w') / D)
              = ((c00 * c11 - c01 * c10) * w') / D := by ring
            _ = (D * w') / D := by dsimp only [D]
            _ = w' := mul_div_cancel_left₀ w' hD⟩
  have hS_iff (q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup) :
      q ∈ S ↔ φ q.out ∈ New.LocInt w := Iff.rfl
  let e_S : S ≃ (New.LocInt w ⧸ φ_int.range) :=
    Equiv.ofBijective
      (fun q ↦ QuotientAddGroup.mk ⟨φ q.1.out, q.2⟩)
      ⟨fun q₁ q₂ h ↦ by
        apply Subtype.ext
        have hmem := QuotientAddGroup.eq.mp h
        obtain ⟨x, hx⟩ := hmem
        have hx' : φ x.1 = -φ q₁.1.out + φ q₂.1.out := congrArg Subtype.val hx
        have heq : φ (q₂.1.out - q₁.1.out) = φ x.1 := by
          rw [map_sub, hx']; ring
        have hxy : q₂.1.out - q₁.1.out = x.1 := e_lin.injective heq
        rw [← Quotient.out_eq q₁.1, ← Quotient.out_eq q₂.1]
        apply QuotientAddGroup.eq.mpr
        change -q₁.1.out + q₂.1.out ∈ New.LocInt w
        rw [show -q₁.1.out + q₂.1.out = x.1 by linear_combination hxy]
        exact x.2,
      fun r ↦ by
        induction r using QuotientAddGroup.induction_on with | _ y =>
        let z := e_lin.symm y.1
        have hz_φ : φ z = y.1 := e_lin.apply_symm_apply y.1
        let q : New.LocField w ⧸ (New.LocInt w).toAddSubgroup := QuotientAddGroup.mk z
        have hsub : q.out - z ∈ New.LocInt w := by
          have h := QuotientAddGroup.eq.mp (Quotient.out_eq q)
          rw [show q.out - z = -(-q.out + z) by ring]
          exact (New.LocInt w).toAddSubgroup.neg_mem h
        have hq_mem : φ q.out ∈ New.LocInt w := by
          rw [show q.out = z + (q.out - z) by ring, map_add, hz_φ]
          exact add_mem y.2 (hφ_int ⟨q.out - z, hsub⟩)
        refine ⟨⟨q, hq_mem⟩, QuotientAddGroup.eq.mpr ?_⟩
        refine ⟨⟨z - q.out, (show z - q.out = -(q.out - z) by ring) ▸
          (New.LocInt w).toAddSubgroup.neg_mem hsub⟩, Subtype.ext ?_⟩
        change φ (z - q.out) = -φ q.out + y.1
        rw [map_sub, hz_φ]; ring⟩
  let e_int_hom : (Fin 2 → New.LocInt v) →+ New.LocInt w :=
    { toFun := fun f ↦ ⟨ι (f 0).1 + ι (f 1).1 * θ.1, by
        change Valued.v (ι (f 0).1 + ι (f 1).1 * θ.1) ≤ 1
        rw [hθ_val]
        exact max_le (f 0).2 (f 1).2⟩
      map_zero' := Subtype.ext <| by
        change ι (0 : New.LocInt v).1 + ι (0 : New.LocInt v).1 * θ.1 = 0
        simp
      map_add' := fun f g ↦ Subtype.ext <| by
        change ι ((f 0).1 + (g 0).1) + ι ((f 1).1 + (g 1).1) * θ.1 =
          (ι (f 0).1 + ι (f 1).1 * θ.1) + (ι (g 0).1 + ι (g 1).1 * θ.1)
        simp only [map_add]; ring }
  let e_int : (Fin 2 → New.LocInt v) ≃+ New.LocInt w :=
    AddEquiv.ofBijective e_int_hom
      ⟨fun f g h ↦ by
        have h' : ι (f 0).1 + ι (f 1).1 * θ.1 = ι (g 0).1 + ι (g 1).1 * θ.1 := congrArg Subtype.val h
        have h0 : ι ((f 0).1 - (g 0).1) + ι ((f 1).1 - (g 1).1) * θ.1 = 0 := by
          rw [map_sub, map_sub]; linear_combination h'
        have hv := hθ_val ((f 0).1 - (g 0).1) ((f 1).1 - (g 1).1)
        rw [h0, map_zero] at hv
        have e0 : (f 0).1 = (g 0).1 := sub_eq_zero.mp <| by_contra fun hne' ↦
          (Valued.v.ne_zero_iff.mpr hne') (le_antisymm (hv ▸ le_max_left _ _) zero_le)
        have e1 : (f 1).1 = (g 1).1 := sub_eq_zero.mp <| by_contra fun hne' ↦
          (Valued.v.ne_zero_iff.mpr hne') (le_antisymm (hv ▸ le_max_right _ _) zero_le)
        funext i
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
        · exact Subtype.ext e0
        · obtain rfl := Fin.eq_zero j; exact Subtype.ext e1,
      fun y ↦ by
        obtain ⟨a, b, hab⟩ := hθ_span y.1
        have ha : Valued.v a ≤ 1 := (hc_int a b (hab ▸ y.2)).1
        have hb : Valued.v b ≤ 1 := (hc_int a b (hab ▸ y.2)).2
        exact ⟨![⟨a, ha⟩, ⟨b, hb⟩], Subtype.ext <| by
          change ι a + ι b * θ.1 = y.1
          exact hab.symm⟩⟩
  have he_comm (f : Fin 2 → New.LocInt v) :
      φ_int (e_int f) = e_int (M.mulVec f) := by
    apply Subtype.ext
    change φ (ι (f 0).1 + ι (f 1).1 * θ.1) = ι (M.mulVec f 0).1 + ι (M.mulVec f 1).1 * θ.1
    rw [hφ_eq]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  let e_quot : ((Fin 2 → New.LocInt v) ⧸ (Matrix.mulVecLin M).range.toAddSubgroup) ≃
      (New.LocInt w ⧸ φ_int.range) :=
    Equiv.ofBijective
      (QuotientAddGroup.map (Matrix.mulVecLin M).range.toAddSubgroup φ_int.range
        e_int.toAddMonoidHom fun f hf ↦ by
          obtain ⟨x, hx⟩ := hf
          refine ⟨e_int x, ?_⟩
          rw [he_comm]; exact congrArg e_int hx)
      ⟨fun q₁ q₂ h ↦ by
        induction q₁ using QuotientAddGroup.induction_on with | _ a =>
        induction q₂ using QuotientAddGroup.induction_on with | _ b =>
        obtain ⟨y, hy⟩ := QuotientAddGroup.eq.mp h
        change φ_int y = -(e_int a) + e_int b at hy
        apply QuotientAddGroup.eq.mpr
        refine ⟨e_int.symm y, ?_⟩
        apply e_int.injective
        change e_int (M.mulVec (e_int.symm y)) = e_int (-a + b)
        rw [← he_comm, e_int.apply_symm_apply, hy, map_add, map_neg],
      fun r ↦ by
        induction r using QuotientAddGroup.induction_on with | _ y =>
        exact ⟨QuotientAddGroup.mk (e_int.symm y), by simp [e_int.apply_symm_apply]⟩⟩
  have hM_card := card_fin2_quot_matrix v M hM_ne
  have _ := hM_card.1
  have hS_fin : S.Finite := Finite.of_equiv _ (e_S.trans e_quot.symm).symm
  refine ⟨hS_fin, ?_⟩
  rw [Nat.card_congr (e_S.trans e_quot.symm), hM_card.2, hdet_M]
  congr 1
  rw [← Valuation.map_neg Valued.v, neg_sub]

end CoreIdentitySplit

end Lib.HilbertGalois.QBCI
