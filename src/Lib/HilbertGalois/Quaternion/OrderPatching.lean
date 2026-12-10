module

public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
import Lib.HilbertGalois.Quaternion.OrderApprox
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local patching and intersections of global quaternion orders

Proves `exists_patchedOrder_aux`, `QuatAlg.exists_patchedOrder`, and `QuatAlg.exists_quatOrderInf`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

lemma exists_patchedOrder_aux (D : QuatAlg F) (𝒪₁ : D.QuatOrder)
    (S : Finset (New.FinPlace F)) (L : ∀ v : New.FinPlace F, Subring (D.atFinPlace v))
    (hout : ∀ v, v ∉ S → L v = D.localOrder 𝒪₁ v)
    (hint : ∀ v ∈ S, ∀ r : New.LocInt v,
      algebraMap (New.LocField v) (D.atFinPlace v) (r : New.LocField v) ∈ L v)
    (hopen : ∀ v ∈ S, ∃ N : ℕ, ∀ u : D.atFinPlace v,
      (∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (-(N : ℤ))) → u ∈ L v)
    (hbdd : ∀ v ∈ S, ∃ M : ℕ, ∀ u ∈ L v,
      ∀ i : Fin 4, Valued.v (quatCoord u i) ≤ WithZero.exp (M : ℤ)) :
    ∃ 𝒪 : D.QuatOrder,
      𝒪.carrier = {x | ∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) x ∈ L v} ∧
      ∀ v : New.FinPlace F, D.localOrder 𝒪 v = L v := by
  classical
  let C : Subring D.Carrier :=
    { carrier := {x | ∀ v : New.FinPlace F, quatMap (algebraMap F (New.LocField v)) x ∈ L v}
      zero_mem' := fun v ↦ by rw [map_zero]; exact (L v).zero_mem
      one_mem' := fun v ↦ by rw [map_one]; exact (L v).one_mem
      add_mem' := fun ha hb v ↦ by rw [map_add]; exact (L v).add_mem (ha v) (hb v)
      neg_mem' := fun ha v ↦ by rw [map_neg]; exact (L v).neg_mem (ha v)
      mul_mem' := fun ha hb v ↦ by rw [map_mul]; exact (L v).mul_mem (ha v) (hb v) }
  have hC_int (r : 𝓞 F) : algebraMap F D.Carrier (r : F) ∈ C := fun v ↦ by
    by_cases hv : v ∈ S
    · let rv : New.LocInt v :=
        ⟨algebraMap F (New.LocField v) (r : F), by
          rw [New.mem_LocInt, New.v_algebraMap_eq_intValuation]
          exact HeightOneSpectrum.intValuation_le_one v r⟩
      have heq : quatMap (algebraMap F (New.LocField v)) (algebraMap F D.Carrier (r : F)) =
          algebraMap (New.LocField v) (D.atFinPlace v) (rv : New.LocField v) := by
        ext <;> simp [quatMap, rv]
      rw [heq]; exact hint v hv rv
    · rw [hout v hv]; exact Subring.subset_closure (Or.inr ⟨_, 𝒪₁.int_mem r, rfl⟩)
  obtain ⟨d₀, hd₀, hd₀_b⟩ := exists_denom_stdBasis_mem D 𝒪₁
  obtain ⟨s₁, hs₁_mem, hs₁_fg⟩ := 𝒪₁.exists_fg
  choose Nv hNv using fun v : S ↦ hopen v.1 v.2
  choose Mv hMv using fun v : S ↦ hbdd v.1 v.2
  choose Ms hMs using fun (v : S) (y : s₁) (i : Fin 4) ↦
    exists_nat_v_le_exp v.1 (algebraMap F (New.LocField v.1) (quatCoord y.1 i))
  have hd₀F : (d₀ : F) ≠ 0 := by exact_mod_cast hd₀
  choose Md hMd using fun v : S ↦
    exists_nat_exp_neg_le_v v.1 ((map_ne_zero (algebraMap F (New.LocField v.1))).mpr hd₀F)
  let K₁ : ℕ := Finset.univ.sup fun v : S ↦ Nv v + Finset.univ.sup fun y : s₁ ↦ Finset.univ.sup fun i : Fin 4 ↦ Ms v y i
  let K₂ : ℕ := Finset.univ.sup fun v : S ↦ Mv v + Md v
  obtain ⟨d₁, hd₁, hd₁_val⟩ := exists_ideal_pow_mem_ne_zero S K₁
  obtain ⟨d₂, hd₂, hd₂_val⟩ := exists_ideal_pow_mem_ne_zero S K₂
  have hle₁ (x : D.Carrier) (hx : x ∈ 𝒪₁.carrier) : (d₁ : F) • x ∈ C := fun v ↦ by
    by_cases hv : v ∈ S
    · obtain ⟨c, rfl⟩ := hs₁_fg x hx
      refine hNv ⟨v, hv⟩ _ fun i ↦ ?_
      rw [quatMap_smul_eq, map_sum, quatCoord_smul, quatCoord_sum, Finset.mul_sum]
      refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun y _ ↦ ?_
      rw [map_mul, quatMap_smul_eq, quatCoord_smul, quatCoord_quatMap, map_mul]
      have hcy : Valued.v (algebraMap F (New.LocField v) (c y : F)) ≤ 1 := by
        rw [← IsScalarTower.algebraMap_apply (𝓞 F) F]; exact (algebraMap (𝓞 F) (New.LocInt v) (c y)).property
      have hMs_le : Ms ⟨v, hv⟩ y i ≤ Finset.univ.sup fun y : s₁ ↦ Finset.univ.sup fun i : Fin 4 ↦ Ms ⟨v, hv⟩ y i :=
        le_trans (Finset.le_sup (Finset.mem_univ i)) (Finset.le_sup (f := fun y ↦ Finset.univ.sup fun i ↦ Ms ⟨v, hv⟩ y i) (Finset.mem_univ y))
      have hK₁ : Nv ⟨v, hv⟩ + Ms ⟨v, hv⟩ y i ≤ K₁ :=
        le_trans (Nat.add_le_add_left hMs_le _)
          (Finset.le_sup (f := fun v : S ↦ Nv v + Finset.univ.sup fun y : s₁ ↦ Finset.univ.sup fun i : Fin 4 ↦ Ms v y i)
            (Finset.mem_univ (⟨v, hv⟩ : S)))
      calc Valued.v (algebraMap F (New.LocField v) (d₁ : F)) *
            (Valued.v (algebraMap F (New.LocField v) (c y : F)) *
              Valued.v (algebraMap F (New.LocField v) (quatCoord y.1 i)))
          ≤ WithZero.exp (-(K₁ : ℤ)) * (1 * WithZero.exp (Ms ⟨v, hv⟩ y i : ℤ)) :=
            mul_le_mul' (hd₁_val v hv) (mul_le_mul' hcy (hMs ⟨v, hv⟩ y i))
        _ ≤ WithZero.exp (-(Nv ⟨v, hv⟩ : ℤ)) := by rw [one_mul, ← WithZero.exp_add, WithZero.exp_le_exp]; omega
    · rw [hout v hv]; refine Subring.subset_closure (Or.inr ⟨_, ?_, rfl⟩)
      rw [Algebra.smul_def]; exact 𝒪₁.carrier.mul_mem (𝒪₁.int_mem d₁) hx
  have hle₂ (x : D.Carrier) (hx : x ∈ C) : (d₂ : F) • x ∈ 𝒪₁.carrier := by
    rw [D.mem_quatOrder_iff_forall_mem_localOrder]; intro v
    by_cases hv : v ∈ S
    · refine mem_localOrder_of_v_le D 𝒪₁ v hd₀ hd₀_b fun i ↦ ?_
      rw [quatMap_smul_eq, quatCoord_smul, map_mul]
      have hK₂ : Mv ⟨v, hv⟩ + Md ⟨v, hv⟩ ≤ K₂ :=
        Finset.le_sup (f := fun v : S ↦ Mv v + Md v) (Finset.mem_univ (⟨v, hv⟩ : S))
      calc Valued.v (algebraMap F (New.LocField v) (d₂ : F)) * Valued.v (quatCoord (quatMap (algebraMap F (New.LocField v)) x) i)
          ≤ WithZero.exp (-(K₂ : ℤ)) * WithZero.exp (Mv ⟨v, hv⟩ : ℤ) := mul_le_mul' (hd₂_val v hv) (hMv ⟨v, hv⟩ _ (hx v) i)
        _ ≤ WithZero.exp (-(Md ⟨v, hv⟩ : ℤ)) := by rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
        _ ≤ Valued.v (algebraMap F (New.LocField v) (d₀ : F)) := hMd ⟨v, hv⟩
    · rw [quatMap_smul_eq, ← IsScalarTower.algebraMap_apply (𝓞 F) F, Algebra.smul_def]
      exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨algebraMap (𝓞 F) (New.LocInt v) d₂, rfl⟩))
        (hout v hv ▸ hx v)
  let 𝒪 : D.QuatOrder :=
    { carrier := C, int_mem := hC_int
      exists_fg := exists_fg_of_smul_le D C hC_int 𝒪₁ d₂ hd₂ hle₂
      span_eq_top := eq_top_iff.mpr fun q _ ↦ by
        have hq : q ∈ Submodule.span F (𝒪₁.carrier : Set D.Carrier) := 𝒪₁.span_eq_top ▸ Submodule.mem_top
        have hsub : Submodule.span F (𝒪₁.carrier : Set D.Carrier) ≤ Submodule.span F (C : Set D.Carrier) :=
          Submodule.span_le.mpr fun x hx ↦ by
            rw [show x = (d₁ : F)⁻¹ • ((d₁ : F) • x) by rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd₁), one_smul]]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (hle₁ x hx))
        exact hsub hq }
  refine ⟨𝒪, rfl, fun w ↦ le_antisymm (Subring.closure_le.mpr fun z hz ↦ ?_) ?_⟩
  · rcases hz with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
    · by_cases hw : w ∈ S
      · exact hint w hw r
      · rw [hout w hw]; exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
    · exact ha w
  · let d' : 𝓞 F := d₁ * d₀
    have hd' : d' ≠ 0 := mul_ne_zero hd₁ hd₀
    have hd'F : (d' : F) ≠ 0 := by exact_mod_cast hd'
    have hd'_b1 (i : Fin 4) : (d' : F) • quatStdBasis F D.a D.b i ∈ 𝒪₁.carrier := by
      rw [show (d' : F) • quatStdBasis F D.a D.b i = (d₁ : F) • ((d₀ : F) • quatStdBasis F D.a D.b i) by
        change ((d₁ * d₀ : 𝓞 F) : F) • _ = _; push_cast; rw [mul_smul], Algebra.smul_def]
      exact 𝒪₁.carrier.mul_mem (𝒪₁.int_mem d₁) (hd₀_b i)
    have hd'_bC (i : Fin 4) : (d' : F) • quatStdBasis F D.a D.b i ∈ C := by
      rw [show (d' : F) • quatStdBasis F D.a D.b i = (d₁ : F) • ((d₀ : F) • quatStdBasis F D.a D.b i) by
        change ((d₁ * d₀ : 𝓞 F) : F) • _ = _; push_cast; rw [mul_smul]]
      exact hle₁ _ (hd₀_b i)
    let T : Finset (New.FinPlace F) := insert w S
    choose Md' hMd' using fun v : T ↦
      exists_nat_exp_neg_le_v v.1 ((map_ne_zero (algebraMap F (New.LocField v.1))).mpr hd'F)
    choose Md'v hMd'v using fun v : T ↦
      exists_nat_v_le_exp v.1 (algebraMap F (New.LocField v.1) (d' : F))
    let Nw0 := Finset.univ.sup fun v : T ↦
      (if hv : v.1 ∈ S then Nv ⟨v.1, hv⟩ else 0) + Md' v + Md'v v
    by_cases hw : w ∈ S
    · intro z hz
      obtain ⟨x, hxT, hxout⟩ := exists_quat_approx D hd' T
        (fun v ↦ if h : v = w then h ▸ z else 0) Nw0
      have hxC : x ∈ C := fun v ↦ by
        by_cases hv : v ∈ T
        · have hvS : v ∈ S := (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ hw) id
          have hv_bnd (i : Fin 4) : Valued.v (quatCoord (quatMap (algebraMap F (New.LocField v)) x -
              (if h : v = w then h ▸ z else 0)) i) ≤ WithZero.exp (-(Nv ⟨v, hvS⟩ : ℤ)) := by
            have hle : (if h : v ∈ S then Nv ⟨v, h⟩ else 0) + Md' ⟨v, hv⟩ + Md'v ⟨v, hv⟩ ≤ Nw0 :=
              Finset.le_sup (f := fun v : T ↦ (if hv : v.1 ∈ S then Nv ⟨v.1, hv⟩ else 0) + Md' v + Md'v v)
                (Finset.mem_univ (⟨v, hv⟩ : T))
            rw [dite_eq_left hvS] at hle
            refine (hxT v hv i).trans ((mul_le_mul_of_nonneg_right (hMd'v ⟨v, hv⟩) zero_le).trans ?_)
            rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega
          have hsub : quatMap (algebraMap F (New.LocField v)) x - (if h : v = w then h ▸ z else 0) ∈ L v :=
            hNv ⟨v, hvS⟩ _ hv_bnd
          by_cases hvw : v = w
          · subst hvw; simpa using (L v).add_mem hsub hz
          · simpa [hvw] using hsub
        · rw [hout v (fun h ↦ hv (Finset.mem_insert_of_mem h))]
          exact mem_localOrder_of_v_le D 𝒪₁ v hd' hd'_b1 (hxout v hv)
      have hx_sub : quatMap (algebraMap F (New.LocField w)) x - z ∈ D.localOrder 𝒪 w := by
        refine mem_localOrder_of_v_le D 𝒪 w hd' hd'_bC fun i ↦ ?_
        have h1 := hxT w (Finset.mem_insert_self w S) i; simp only [↓reduceDIte] at h1
        exact h1.trans (mul_le_of_le_one_right zero_le (WithZero.exp_le_one_iff.mpr (by omega)))
      have hx_mem : quatMap (algebraMap F (New.LocField w)) x ∈ D.localOrder 𝒪 w :=
        Subring.subset_closure (Or.inr ⟨x, hxC, rfl⟩)
      simpa using (D.localOrder 𝒪 w).sub_mem hx_mem hx_sub
    · rw [hout w hw]; refine Subring.closure_le.mpr fun z hz ↦ ?_
      rcases hz with ⟨r, rfl⟩ | ⟨x₁, hx₁, rfl⟩
      · exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
      · obtain ⟨x', hx'T, hx'out⟩ := exists_quat_approx D hd' T
          (fun v ↦ if v ∈ S then -quatMap (algebraMap F (New.LocField v)) x₁ else 0) Nw0
        let x := x₁ + x'
        have hxC : x ∈ C := fun v ↦ by
          by_cases hv : v ∈ T
          · by_cases hvS : v ∈ S
            · have hv_bnd (i : Fin 4) : Valued.v (quatCoord (quatMap (algebraMap F (New.LocField v)) x) i) ≤
                  WithZero.exp (-(Nv ⟨v, hvS⟩ : ℤ)) := by
                have h1 := hx'T v hv i
                simp only [hvS, ite_true, sub_neg_eq_add, add_comm (quatMap _ x'), ← map_add] at h1
                have hle : (if h : v ∈ S then Nv ⟨v, h⟩ else 0) + Md' ⟨v, hv⟩ + Md'v ⟨v, hv⟩ ≤ Nw0 :=
                  Finset.le_sup (f := fun v : T ↦ (if hv : v.1 ∈ S then Nv ⟨v.1, hv⟩ else 0) + Md' v + Md'v v)
                    (Finset.mem_univ (⟨v, hv⟩ : T))
                rw [dite_eq_left hvS] at hle
                exact h1.trans ((mul_le_mul_of_nonneg_right (hMd'v ⟨v, hv⟩) zero_le).trans
                  (by rw [← WithZero.exp_add, WithZero.exp_le_exp]; omega))
              exact hNv ⟨v, hvS⟩ _ hv_bnd
            · have hvw : v = w := (Finset.mem_insert.mp hv).resolve_right hvS
              subst hvw; rw [hout v hvS, map_add]
              refine (D.localOrder 𝒪₁ v).add_mem (Subring.subset_closure (Or.inr ⟨x₁, hx₁, rfl⟩)) ?_
              refine mem_localOrder_of_v_le D 𝒪₁ v hd' hd'_b1 fun i ↦ ?_
              have h1 := hx'T v hv i; simp only [hvS, ite_false, sub_zero] at h1
              exact h1.trans (mul_le_of_le_one_right zero_le (WithZero.exp_le_one_iff.mpr (by omega)))
          · rw [hout v (fun h ↦ hv (Finset.mem_insert_of_mem h)), map_add]
            exact (D.localOrder 𝒪₁ v).add_mem (Subring.subset_closure (Or.inr ⟨x₁, hx₁, rfl⟩))
              (mem_localOrder_of_v_le D 𝒪₁ v hd' hd'_b1 (hx'out v hv))
        have hx'_w : quatMap (algebraMap F (New.LocField w)) x' ∈ D.localOrder 𝒪 w := by
          refine mem_localOrder_of_v_le D 𝒪 w hd' hd'_bC fun i ↦ ?_
          have h1 := hx'T w (Finset.mem_insert_self w S) i; simp only [hw, ite_false, sub_zero] at h1
          exact h1.trans (mul_le_of_le_one_right zero_le (WithZero.exp_le_one_iff.mpr (by omega)))
        have hx_w : quatMap (algebraMap F (New.LocField w)) x ∈ D.localOrder 𝒪 w :=
          Subring.subset_closure (Or.inr ⟨x, hxC, rfl⟩)
        simpa [x, map_add] using (D.localOrder 𝒪 w).sub_mem hx_w hx'_w

/-- Patching a global order `𝒪₀` at finitely many split places `v ∈ S` with local conjugate orders
`φ_v⁻¹(g_v M₂(𝓞_v) g_v⁻¹)`. -/
theorem QuatAlg.exists_patchedOrder (D : QuatAlg F) (𝒪₀ : D.QuatOrder)
    (S : Finset (New.FinPlace F))
    (φ : ∀ v ∈ S, D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (g : ∀ v ∈ S, GL (Fin 2) (New.LocField v)) :
    ∃ 𝒪 : D.QuatOrder,
      (∀ v (hv : v ∈ S), D.localOrder 𝒪 v = D.localConjOrder v (φ v hv) (g v hv)) ∧
      (∀ v, v ∉ S → D.localOrder 𝒪 v = D.localOrder 𝒪₀ v) := by
  classical
  let L (v : New.FinPlace F) : Subring (D.atFinPlace v) :=
    if hv : v ∈ S then D.localConjOrder v (φ v hv) (g v hv) else D.localOrder 𝒪₀ v
  obtain ⟨𝒪, -, hloc⟩ := exists_patchedOrder_aux D 𝒪₀ S L
    (fun v hv ↦ dite_eq_right hv)
    (fun v hv r ↦ by
      dsimp only [L]; rw [dite_eq_left hv]
      refine ⟨Matrix.scalar (Fin 2) r, ?_⟩
      have hs : (Matrix.scalar (Fin 2) r).map (algebraMap (New.LocInt v) (New.LocField v)) =
          (r : New.LocField v) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v)) := by
        ext i j; by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
      rw [(φ v hv).commutes, hs, Matrix.mul_smul, mul_one, Matrix.smul_mul, (g v hv).val_inv,
        Algebra.algebraMap_eq_smul_one])
    (fun v hv ↦ by simpa [L, dite_eq_left hv] using exists_open_localConjOrder D v (φ v hv) (g v hv))
    (fun v hv ↦ by simpa [L, dite_eq_left hv] using exists_bdd_localConjOrder D v (φ v hv) (g v hv))
  exact ⟨𝒪, fun v hv ↦ (hloc v).trans (dite_eq_left hv), fun v hv ↦ (hloc v).trans (dite_eq_right hv)⟩

/-- The intersection of two global orders is a global order whose localization at every finite
place `v` is the intersection of the local orders. -/
theorem QuatAlg.exists_quatOrderInf (D : QuatAlg F) (𝒪₁ 𝒪₂ : D.QuatOrder) :
    ∃ 𝒪 : D.QuatOrder, 𝒪.carrier = 𝒪₁.carrier ⊓ 𝒪₂.carrier ∧
      ∀ v : New.FinPlace F, D.localOrder 𝒪 v = D.localOrder 𝒪₁ v ⊓ D.localOrder 𝒪₂ v := by
  classical
  obtain ⟨d₁, hd₁, hdb₁⟩ := exists_denom_stdBasis_mem D 𝒪₁
  obtain ⟨d₂, hd₂, hdb₂⟩ := exists_denom_stdBasis_mem D 𝒪₂
  let d : 𝓞 F := d₁ * d₂
  have hd : d ≠ 0 := mul_ne_zero hd₁ hd₂
  have hdb (i : Fin 4) : (d : F) • quatStdBasis F D.a D.b i ∈ 𝒪₁.carrier ⊓ 𝒪₂.carrier := by
    refine ⟨?_, ?_⟩
    · rw [show (d : F) • quatStdBasis F D.a D.b i = (d₂ : F) • ((d₁ : F) • quatStdBasis F D.a D.b i) by
        change ((d₁ * d₂ : 𝓞 F) : F) • _ = _; push_cast; rw [mul_comm, mul_smul], Algebra.smul_def]
      exact 𝒪₁.carrier.mul_mem (𝒪₁.int_mem d₂) (hdb₁ i)
    · rw [show (d : F) • quatStdBasis F D.a D.b i = (d₁ : F) • ((d₂ : F) • quatStdBasis F D.a D.b i) by
        change ((d₁ * d₂ : 𝓞 F) : F) • _ = _; push_cast; rw [mul_smul], Algebra.smul_def]
      exact 𝒪₂.carrier.mul_mem (𝒪₂.int_mem d₁) (hdb₂ i)
  let 𝒪 : D.QuatOrder :=
    { carrier := 𝒪₁.carrier ⊓ 𝒪₂.carrier
      int_mem := fun r ↦ ⟨𝒪₁.int_mem r, 𝒪₂.int_mem r⟩
      exists_fg := exists_fg_of_smul_le D (𝒪₁.carrier ⊓ 𝒪₂.carrier)
        (fun r ↦ ⟨𝒪₁.int_mem r, 𝒪₂.int_mem r⟩) 𝒪₁ 1 one_ne_zero fun _ hx ↦ by simpa using hx.1
      span_eq_top := eq_top_iff.mpr fun q _ ↦ by
        rw [eq_sum_quatStdBasis q]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [show quatCoord q i • quatStdBasis F D.a D.b i =
            (quatCoord q i * (d : F)⁻¹) • ((d : F) • quatStdBasis F D.a D.b i) by
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hd), mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (hdb i)) }
  refine ⟨𝒪, rfl, fun w ↦ le_antisymm (le_inf
      (Subring.closure_le.mpr fun z hz ↦ by
        rcases hz with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
        · exact Subring.subset_closure (Or.inr ⟨a, ha.1, rfl⟩))
      (Subring.closure_le.mpr fun z hz ↦ by
        rcases hz with ⟨r, rfl⟩ | ⟨a, ha, rfl⟩
        · exact Subring.subset_closure (Or.inl ⟨r, rfl⟩)
        · exact Subring.subset_closure (Or.inr ⟨a, ha.2, rfl⟩))) fun z hz ↦ ?_⟩
  obtain ⟨d₀, hd₀, hdb₀⟩ := exists_denom_stdBasis_mem D 𝒪
  have hd₀F : (d₀ : F) ≠ 0 := by exact_mod_cast hd₀
  have hd₁F : (d₁ : F) ≠ 0 := by exact_mod_cast hd₁
  have hd₂F : (d₂ : F) ≠ 0 := by exact_mod_cast hd₂
  obtain ⟨Md, hMd⟩ := exists_nat_exp_neg_le_v w ((map_ne_zero (algebraMap F (New.LocField w))).mpr hd₀F)
  obtain ⟨M₁, hM₁⟩ := exists_nat_exp_neg_le_v w ((map_ne_zero (algebraMap F (New.LocField w))).mpr hd₁F)
  obtain ⟨M₂, hM₂⟩ := exists_nat_exp_neg_le_v w ((map_ne_zero (algebraMap F (New.LocField w))).mpr hd₂F)
  obtain ⟨Mdv, hMdv⟩ := exists_nat_v_le_exp w (algebraMap F (New.LocField w) (d₀ : F))
  let N : ℕ := Md + M₁ + M₂ + Mdv
  obtain ⟨x, hxT, hxout⟩ := exists_quat_approx D hd₀ {w} (fun v ↦ if h : v = w then h ▸ z else 0) N
  have hxw_bnd (i : Fin 4) :
      Valued.v (quatCoord (quatMap (algebraMap F (New.LocField w)) x - z) i) ≤
        Valued.v (algebraMap F (New.LocField w) (d₀ : F)) ∧
      Valued.v (quatCoord (quatMap (algebraMap F (New.LocField w)) x - z) i) ≤
        Valued.v (algebraMap F (New.LocField w) (d₁ : F)) ∧
      Valued.v (quatCoord (quatMap (algebraMap F (New.LocField w)) x - z) i) ≤
        Valued.v (algebraMap F (New.LocField w) (d₂ : F)) := by
    have h0 := hxT w (Finset.mem_singleton_self w) i
    simp only [↓reduceDIte] at h0
    have h1 := h0.trans (mul_le_mul_of_nonneg_right hMdv zero_le)
    rw [← WithZero.exp_add] at h1
    refine ⟨h1.trans ((WithZero.exp_le_exp.mpr (by omega : (Mdv : ℤ) + -(N : ℤ) ≤ -(Md : ℤ))).trans hMd),
      h1.trans ((WithZero.exp_le_exp.mpr (by omega : (Mdv : ℤ) + -(N : ℤ) ≤ -(M₁ : ℤ))).trans hM₁),
      h1.trans ((WithZero.exp_le_exp.mpr (by omega : (Mdv : ℤ) + -(N : ℤ) ≤ -(M₂ : ℤ))).trans hM₂)⟩
  have hx₁ : x ∈ 𝒪₁.carrier := (D.mem_quatOrder_iff_forall_mem_localOrder 𝒪₁ x).mpr fun v ↦ by
    by_cases hv : v = w
    · subst hv
      have hsub : quatMap (algebraMap F (New.LocField v)) x - z ∈ D.localOrder 𝒪₁ v :=
        mem_localOrder_of_v_le D 𝒪₁ v hd₁ hdb₁ fun i ↦ (hxw_bnd i).2.1
      simpa using (D.localOrder 𝒪₁ v).add_mem hsub hz.1
    · exact mem_localOrder_of_v_le D 𝒪₁ v hd₀ (fun i ↦ (hdb₀ i).1) (hxout v (Finset.notMem_singleton.mpr hv))
  have hx₂ : x ∈ 𝒪₂.carrier := (D.mem_quatOrder_iff_forall_mem_localOrder 𝒪₂ x).mpr fun v ↦ by
    by_cases hv : v = w
    · subst hv
      have hsub : quatMap (algebraMap F (New.LocField v)) x - z ∈ D.localOrder 𝒪₂ v :=
        mem_localOrder_of_v_le D 𝒪₂ v hd₂ hdb₂ fun i ↦ (hxw_bnd i).2.2
      simpa using (D.localOrder 𝒪₂ v).add_mem hsub hz.2
    · exact mem_localOrder_of_v_le D 𝒪₂ v hd₀ (fun i ↦ (hdb₀ i).2) (hxout v (Finset.notMem_singleton.mpr hv))
  have hsub₀ : quatMap (algebraMap F (New.LocField w)) x - z ∈ D.localOrder 𝒪 w :=
    mem_localOrder_of_v_le D 𝒪 w hd₀ hdb₀ fun i ↦ (hxw_bnd i).1
  have hx₀ : quatMap (algebraMap F (New.LocField w)) x ∈ D.localOrder 𝒪 w :=
    Subring.subset_closure (Or.inr ⟨x, ⟨hx₁, hx₂⟩, rfl⟩)
  simpa using (D.localOrder 𝒪 w).sub_mem hx₀ hsub₀

end Lib.HilbertGalois
