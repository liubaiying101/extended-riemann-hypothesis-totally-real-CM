module

public import Lib.HilbertGalois.Quaternion.LocalGlobalMembership
import Lib.HilbertGalois.Quaternion.OrderApprox
import Lib.HilbertGalois.Quaternion.OrderPatching
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Local characterization of maximal orders at split finite places

Proves `QuatAlg.localOrder_maximal_eq_matrixInt` and `QuatAlg.isMaximalOrder_of_localConj`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F]

private lemma exists_localConjOrder_ge (D : QuatAlg F) (𝒪 : D.QuatOrder) (v : New.FinPlace F)
    (ψ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v)) :
    ∃ g : GL (Fin 2) (New.LocField v), D.localOrder 𝒪 v ≤ D.localConjOrder v ψ g := by
  classical
  let R := New.LocInt v; let K := New.LocField v; let φ : F →+* K := algebraMap F K
  let _ : IsDiscreteValuationRing R := Valued.v.valuationSubring_isDiscreteValuationRing
  obtain ⟨s, hs_mem, hs_fg⟩ := 𝒪.exists_fg
  let e : Fin 2 → (Fin 2 → K) := ![ ![1, 0], ![0, 1] ]
  let gen : Finset (Fin 2 → K) := (s.product (Finset.univ : Finset (Fin 2))).image
    fun p ↦ (ψ (quatMap φ p.1)) *ᵥ e p.2
  let L : Submodule R (Fin 2 → K) := Submodule.span R (gen : Set (Fin 2 → K))
  have hL_fg : L.FG := ⟨gen, rfl⟩
  have hgen (y : s) (j : Fin 2) : (ψ (quatMap φ y.1)) *ᵥ e j ∈ L :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨(y.1, j), Finset.mem_product.mpr ⟨y.2, Finset.mem_univ j⟩, rfl⟩)
  have he_mem (j : Fin 2) : e j ∈ L := by
    obtain ⟨c, hc⟩ := hs_fg 1 𝒪.carrier.one_mem
    have h1 : (1 : Matrix (Fin 2) (Fin 2) K) = ∑ y : s,
        ((algebraMap (𝓞 F) R (c y) : R) : K) • ψ (quatMap φ y.1) := by
      have hc' := congrArg (fun q ↦ ψ (quatMap φ q)) hc
      rw [map_one, map_one, map_sum, map_sum] at hc'
      exact hc'.trans (Finset.sum_congr rfl fun y _ ↦ by
        rw [quatMap_smul_eq, map_smul, ← IsScalarTower.algebraMap_apply (𝓞 F) F K]; rfl)
    rw [show e j = (1 : Matrix (Fin 2) (Fin 2) K) *ᵥ e j by simp, h1, Matrix.sum_mulVec]
    exact Submodule.sum_mem _ fun y _ ↦ by rw [Matrix.smul_mulVec]; exact L.smul_mem (algebraMap (𝓞 F) R (c y)) (hgen y j)
  have hstab (u : D.atFinPlace v) (hu : u ∈ D.localOrder 𝒪 v) (x : Fin 2 → K) (hx : x ∈ L) :
      (ψ u) *ᵥ x ∈ L := by
    obtain ⟨cu, rfl⟩ := localOrder_mem_span D 𝒪 v s hs_mem hs_fg hu
    rw [map_sum, Matrix.sum_mulVec]; refine Submodule.sum_mem _ fun y₁ _ ↦ ?_
    rw [map_smul, Matrix.smul_mulVec]; refine L.smul_mem (cu y₁) ?_
    induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨⟨y₂, j⟩, hp, rfl⟩ := Finset.mem_image.mp hw
      have hy₂ := (Finset.mem_product.mp hp).1
      obtain ⟨d, hd⟩ := hs_fg (y₁.1 * y₂) (𝒪.carrier.mul_mem (hs_mem y₁.1 y₁.2) (hs_mem y₂ hy₂))
      have hmul : ψ (quatMap φ y₁.1) *ᵥ (ψ (quatMap φ y₂) *ᵥ e j) =
          ∑ z : s, ((algebraMap (𝓞 F) R (d z) : R) : K) • (ψ (quatMap φ z.1) *ᵥ e j) := by
        rw [Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hd, map_sum, map_sum, Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun z _ ↦ by
          rw [quatMap_smul_eq, map_smul, Matrix.smul_mulVec, ← IsScalarTower.algebraMap_apply (𝓞 F) F K]; rfl
      rw [hmul]; exact Submodule.sum_mem _ fun z _ ↦ L.smul_mem (algebraMap (𝓞 F) R (d z)) (hgen z j)
    | zero => simp
    | add _ _ _ _ ha hb => rw [Matrix.mulVec_add]; exact L.add_mem ha hb
    | smul r _ _ ha => rw [Matrix.mulVec_smul]; exact L.smul_mem r ha
  have hcyc (M : Submodule R K) (hM : M.FG) (h1 : (1 : K) ∈ M) :
      ∃ α : K, α ≠ 0 ∧ M = Submodule.span R {α} := by
    obtain ⟨t, ht⟩ := hM
    have ht_ne : t.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ by
      rw [h0, Finset.coe_empty, Submodule.span_empty] at ht; exact one_ne_zero (ht ▸ h1)
    obtain ⟨α, hαt, hαmax⟩ := Finset.exists_max_image t Valued.v ht_ne
    have hα0 : α ≠ 0 := fun h0 ↦ by
      have ht0 : ∀ z ∈ t, z = 0 := fun z hz ↦ Valued.v.zero_iff.mp (le_antisymm (by simpa [h0] using hαmax z hz) zero_le)
      exact one_ne_zero ((ht ▸ Submodule.span_eq_bot.mpr ht0) ▸ h1)
    refine ⟨α, hα0, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (ht ▸ Submodule.subset_span hαt)))⟩
    rw [← ht, Submodule.span_le]; intro z hz
    let c : R := ⟨z / α, by rw [New.mem_LocInt, map_div₀]; exact div_le_one_of_le₀ (hαmax z hz) zero_le⟩
    rw [show z = c • α from (div_mul_cancel₀ _ hα0).symm]
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  let p₀ : (Fin 2 → K) →ₗ[R] K := LinearMap.proj 0
  let p₁ : (Fin 2 → K) →ₗ[R] K := LinearMap.proj 1
  obtain ⟨α, hα0, hM₀⟩ := hcyc (L.map p₀) (hL_fg.map p₀) ⟨e 0, he_mem 0, rfl⟩
  obtain ⟨v₀, hv₀, hv₀_0⟩ : ∃ v₀ ∈ L, v₀ 0 = α := Submodule.mem_map.mp (hM₀ ▸ Submodule.subset_span rfl)
  have hnoeth : IsNoetherian R L := isNoetherian_of_fg_of_noetherian L hL_fg
  let L₁ : Submodule R (Fin 2 → K) := L ⊓ LinearMap.ker p₀
  have hL₁_fg : L₁.FG := by
    have hK_fg : (L₁.comap L.subtype).FG := IsNoetherian.noetherian _
    have heq : (L₁.comap L.subtype).map L.subtype = L₁ :=
      Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_left)
    exact heq ▸ hK_fg.map L.subtype
  obtain ⟨β, hβ0, hM₁⟩ := hcyc (L₁.map p₁) (hL₁_fg.map p₁) ⟨e 1, ⟨he_mem 1, rfl⟩, rfl⟩
  obtain ⟨v₁, hv₁, hv₁_1⟩ : ∃ v₁ ∈ L₁, v₁ 1 = β := Submodule.mem_map.mp (hM₁ ▸ Submodule.subset_span rfl)
  have hv₁_0 : v₁ 0 = 0 := hv₁.2
  let G : Matrix (Fin 2) (Fin 2) K := !![v₀ 0, v₁ 0; v₀ 1, v₁ 1]
  have hGdet : G.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [G, hv₀_0, hv₁_0, hv₁_1, mul_ne_zero hα0 hβ0]
  let g : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero G hGdet
  have hge (j : Fin 2) : g.val *ᵥ e j = if j = 0 then v₀ else v₁ := by
    fin_cases j <;> ext i <;> fin_cases i <;> simp [g, G, e, Matrix.mulVec, dotProduct]
  have hL_span (w : Fin 2 → K) (hw : w ∈ L) : ∃ c : Fin 2 → R, w = g.val *ᵥ (fun j ↦ (c j : K)) := by
    have hw0 : w 0 ∈ Submodule.span R {α} := hM₀ ▸ Submodule.mem_map_of_mem hw
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp hw0
    have hw' : w - c₀ • v₀ ∈ L₁ := ⟨L.sub_mem hw (L.smul_mem c₀ hv₀), by change (w - c₀ • v₀) 0 = 0; simp [hv₀_0, hc₀]⟩
    have hw1 : (w - c₀ • v₀) 1 ∈ Submodule.span R {β} := hM₁ ▸ Submodule.mem_map_of_mem hw'
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hw1
    refine ⟨![c₀, c₁], funext fun i ↦ ?_⟩
    fin_cases i
    · have hc₀' : (c₀ : K) * α = w 0 := hc₀
      simp [g, G, Matrix.mulVec, dotProduct, hv₀_0, hv₁_0]; rw [mul_comm, hc₀']
    · have hc₁' : (c₁ : K) * β = w 1 - (c₀ : K) * v₀ 1 := hc₁
      simp [g, G, Matrix.mulVec, dotProduct, hv₁_1]
      linear_combination -hc₁'
  refine ⟨g, fun u hu ↦ ?_⟩
  have hcol (j : Fin 2) : ∃ c : Fin 2 → R, (g.inv * ψ u * g.val) *ᵥ e j = fun i ↦ (c i : K) := by
    have hmul : (g.inv * ψ u * g.val) *ᵥ e j = g.inv *ᵥ (ψ u *ᵥ (g.val *ᵥ e j)) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hvj : g.val *ᵥ e j ∈ L := by rw [hge j]; split_ifs <;> [exact hv₀; exact hv₁.1]
    obtain ⟨c, hc⟩ := hL_span _ (hstab u hu _ hvj)
    refine ⟨c, ?_⟩
    rw [hmul, hc, Matrix.mulVec_mulVec, show g.inv * g.val = 1 from g.inv_val, Matrix.one_mulVec]
  choose C hC using hcol
  refine ⟨Matrix.of (fun i j ↦ C j i), ?_⟩
  have heq : g.inv * ψ u * g.val = (Matrix.of (fun i j ↦ C j i)).map (algebraMap R K) := by
    refine Matrix.ext fun i j ↦ ?_
    have hj := congrFun (hC j) i
    fin_cases j <;>
      · dsimp only [R, K, Matrix.map_apply, Matrix.of_apply]
        simpa [e, Matrix.mulVec, dotProduct] using hj
  rw [← heq, ← mul_assoc g.val, ← mul_assoc g.val, g.val_inv, one_mul, mul_assoc, g.val_inv, mul_one]

/-- At any split finite place `v`, the localization of a maximal order is `M₂(𝓞_v)` under a
suitable local splitting `φ : D_v ≃ₐ M₂(F_v)`. -/
theorem QuatAlg.localOrder_maximal_eq_matrixInt (D : QuatAlg F) {𝒪 : D.QuatOrder}
    (hmax : D.IsMaximalOrder 𝒪) (v : New.FinPlace F) (hsplit : D.IsSplitAtFinPlace v) :
    ∃ φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v),
      D.localOrder 𝒪 v = D.localConjOrder v φ 1 := by
  classical
  obtain ⟨φ₀⟩ := hsplit
  obtain ⟨g, hg⟩ := exists_localConjOrder_ge D 𝒪 v φ₀
  let L (w : New.FinPlace F) : Subring (D.atFinPlace w) :=
    if h : w = v then h ▸ D.localConjOrder v φ₀ g else D.localOrder 𝒪 w
  obtain ⟨𝒪', h𝒪'C, h𝒪'loc⟩ := exists_patchedOrder_aux D 𝒪 {v} L
    (fun w hw ↦ dite_eq_right (Finset.notMem_singleton.mp hw))
    (fun w hw r ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      dsimp only [L]; rw [dite_eq_left rfl]
      refine ⟨Matrix.scalar (Fin 2) r, ?_⟩
      have hs : (Matrix.scalar (Fin 2) r).map (algebraMap (New.LocInt w) (New.LocField w)) =
          (r : New.LocField w) • (1 : Matrix (Fin 2) (Fin 2) (New.LocField w)) := by
        ext i j; by_cases h : i = j <;> simp [h, Matrix.scalar_apply]
      rw [φ₀.commutes, hs, Matrix.mul_smul, mul_one, Matrix.smul_mul, g.val_inv,
        Algebra.algebraMap_eq_smul_one])
    (fun w hw ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      simpa [L] using exists_open_localConjOrder D w φ₀ g)
    (fun w hw ↦ by
      rcases Finset.mem_singleton.mp hw with rfl
      simpa [L] using exists_bdd_localConjOrder D w φ₀ g)
  have hle : 𝒪.carrier ≤ 𝒪'.carrier := fun x hx ↦ by
    change x ∈ (𝒪'.carrier : Set D.Carrier); rw [h𝒪'C]; intro w
    by_cases hw : w = v
    · subst hw; dsimp only [L]; rw [dite_eq_left rfl]
      exact hg (Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩))
    · dsimp only [L]; rw [dite_eq_right hw]
      exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  have heq : 𝒪'.carrier = 𝒪.carrier := le_antisymm (hmax 𝒪' hle) hle
  have hloc_eq : D.localOrder 𝒪 v = D.localConjOrder v φ₀ g := by
    have h1 := h𝒪'loc v
    rw [show D.localOrder 𝒪' v = D.localOrder 𝒪 v from by simp [QuatAlg.localOrder, heq],
      show L v = D.localConjOrder v φ₀ g from dite_eq_left rfl] at h1
    exact h1
  let φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v) :=
    { toFun := fun x ↦ g.inv * φ₀ x * g.val
      invFun := fun M ↦ φ₀.symm (g.val * M * g.inv)
      left_inv := fun x ↦ by
        dsimp only
        have h : g.val * (g.inv * φ₀ x * g.val) * g.inv = φ₀ x := by
          rw [← mul_assoc g.val, ← mul_assoc g.val, g.val_inv, one_mul, mul_assoc, g.val_inv, mul_one]
        rw [h, φ₀.symm_apply_apply]
      right_inv := fun M ↦ by
        dsimp only
        rw [φ₀.apply_symm_apply, ← mul_assoc g.inv, ← mul_assoc g.inv, g.inv_val, one_mul,
          mul_assoc, g.inv_val, mul_one]
      map_mul' := fun x y ↦ by
        rw [map_mul]
        calc g.inv * (φ₀ x * φ₀ y) * g.val
            = g.inv * φ₀ x * (g.val * g.inv) * φ₀ y * g.val := by
              rw [g.val_inv, mul_one]; simp only [mul_assoc]
          _ = g.inv * φ₀ x * g.val * (g.inv * φ₀ y * g.val) := by simp only [mul_assoc]
      map_add' := fun x y ↦ by rw [map_add, mul_add, add_mul]
      commutes' := fun r ↦ by
        rw [φ₀.commutes, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one,
          Matrix.smul_mul, g.inv_val] }
  refine ⟨φ, hloc_eq.trans ?_⟩
  ext x
  change (∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
      φ₀ x = g.val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv) ↔
    ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt v),
      g.inv * φ₀ x * g.val = (1 : GL (Fin 2) (New.LocField v)).val *
        M.map (algebraMap (New.LocInt v) (New.LocField v)) * (1 : GL (Fin 2) (New.LocField v)).inv
  simp only [Units.val_one, Units.inv_eq_val_inv, inv_one, one_mul, mul_one]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    simp only [hM, mul_assoc, g.inv_mul, mul_one]
    rw [← mul_assoc, g.inv_mul, one_mul]
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    calc φ₀ x = g.val * (↑g⁻¹ * φ₀ x * g.val) * ↑g⁻¹ := by
          rw [← mul_assoc g.val, ← mul_assoc g.val, g.mul_inv, one_mul, mul_assoc, g.mul_inv, mul_one]
      _ = g.val * M.map (algebraMap (New.LocInt v) (New.LocField v)) * ↑g⁻¹ := by rw [hM]

/-- Replacing a maximal order locally at finitely many split places by `localConjOrder` preserves
global maximality. -/
theorem QuatAlg.isMaximalOrder_of_localConj (D : QuatAlg F) {𝒪₀ 𝒪 : D.QuatOrder}
    (hmax₀ : D.IsMaximalOrder 𝒪₀) (S : Finset (New.FinPlace F))
    (hS : ∀ v ∈ S, ∃ (φ : D.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
      (g : GL (Fin 2) (New.LocField v)), D.localOrder 𝒪 v = D.localConjOrder v φ g)
    (hout : ∀ v, v ∉ S → D.localOrder 𝒪 v = D.localOrder 𝒪₀ v) :
    D.IsMaximalOrder 𝒪 := by
  classical
  intro 𝒪' hle
  have hloc_mono (v : New.FinPlace F) : D.localOrder 𝒪 v ≤ D.localOrder 𝒪' v :=
    Subring.closure_mono (Set.union_subset_union_right _ (Set.image_mono hle))
  have hloc_S (v : New.FinPlace F) (hv : v ∈ S) : D.localOrder 𝒪' v ≤ D.localOrder 𝒪 v := by
    obtain ⟨ψ, g, h𝒪v⟩ := hS v hv
    rw [h𝒪v]; intro z hz
    obtain ⟨s', hs'_mem, hs'_fg⟩ := 𝒪'.exists_fg
    let A : Matrix (Fin 2) (Fin 2) (New.LocField v) := g.inv * ψ z * g.val
    let By (y : s') := g.inv * ψ (quatMap (algebraMap F (New.LocField v)) y.1) * g.val
    choose Ny hNy using fun (y : s') (i j : Fin 2) ↦ exists_nat_v_le_exp v (By y i j)
    let N : ℕ := Finset.univ.sup fun y : s' ↦ Finset.univ.sup fun i : Fin 2 ↦ Finset.univ.sup fun j : Fin 2 ↦ Ny y i j
    have hB_bound (w : D.atFinPlace v) (hw : w ∈ D.localOrder 𝒪' v) (i j : Fin 2) :
        Valued.v ((g.inv * ψ w * g.val) i j) ≤ WithZero.exp (N : ℤ) := by
      obtain ⟨cw, rfl⟩ := localOrder_mem_span D 𝒪' v s' hs'_mem hs'_fg hw
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      simp only [map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun y _ ↦ ?_
      rw [map_mul]
      have hNy_le : Ny y i j ≤ N := le_trans (Finset.le_sup (Finset.mem_univ j))
        (le_trans (Finset.le_sup (f := fun i ↦ Finset.univ.sup fun j ↦ Ny y i j) (Finset.mem_univ i))
          (Finset.le_sup (f := fun y ↦ Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ Ny y i j) (Finset.mem_univ y)))
      exact (mul_le_mul' (cw y).property (hNy y i j)).trans (by rw [one_mul, WithZero.exp_le_exp]; exact Int.ofNat_le.mpr hNy_le)
    have hA_int (i₀ j₀ : Fin 2) : A i₀ j₀ ∈ New.LocInt v := by
      rw [New.mem_LocInt]; by_contra! hgt
      let E₁ : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of fun i j ↦ if i = 0 ∧ j = i₀ then 1 else 0
      let E₂ : Matrix (Fin 2) (Fin 2) (New.LocInt v) := Matrix.of fun i j ↦ if i = j₀ ∧ j = 0 then 1 else 0
      have hw1 : ψ.symm (g.val * E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv) ∈ D.localOrder 𝒪' v :=
        hloc_mono v (h𝒪v.symm ▸ ⟨E₁, by simp⟩)
      have hw2 : ψ.symm (g.val * E₂.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv) ∈ D.localOrder 𝒪' v :=
        hloc_mono v (h𝒪v.symm ▸ ⟨E₂, by simp⟩)
      let b := ψ.symm (g.val * E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv) * z *
        ψ.symm (g.val * E₂.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv)
      have hb_mem : b ∈ D.localOrder 𝒪' v := (D.localOrder 𝒪' v).mul_mem ((D.localOrder 𝒪' v).mul_mem hw1 hz) hw2
      have hB_eq : g.inv * ψ b * g.val = Matrix.of ![![A i₀ j₀, 0], ![0, 0]] := by
        have h1 : g.inv * ψ b * g.val = E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * A *
            E₂.map (algebraMap (New.LocInt v) (New.LocField v)) := by
          dsimp [b, A]
          rw [map_mul, map_mul, ψ.apply_symm_apply, ψ.apply_symm_apply]
          calc g.inv * (g.val * E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv * ψ z *
                (g.val * E₂.map (algebraMap (New.LocInt v) (New.LocField v)) * g.inv)) * g.val
              = (g.inv * g.val) * E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * (g.inv * ψ z * g.val) *
                E₂.map (algebraMap (New.LocInt v) (New.LocField v)) * (g.inv * g.val) := by
                simp only [mul_assoc]
            _ = E₁.map (algebraMap (New.LocInt v) (New.LocField v)) * (g.inv * ψ z * g.val) *
                E₂.map (algebraMap (New.LocInt v) (New.LocField v)) := by rw [g.inv_val, one_mul, mul_one]
        rw [h1]; ext r c; fin_cases r <;> fin_cases c <;> simp [E₁, E₂, Matrix.mul_apply]
      have hpow (k : ℕ) : (g.inv * ψ (b ^ (k + 1)) * g.val) 0 0 = (A i₀ j₀) ^ (k + 1) := by
        have hp : g.inv * ψ (b ^ (k + 1)) * g.val = (g.inv * ψ b * g.val) ^ (k + 1) := by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ _ (k + 1), map_mul, pow_succ _ (k + 1), ← ih]
            calc g.inv * (ψ (b ^ (k + 1)) * ψ b) * g.val
                = g.inv * ψ (b ^ (k + 1)) * (g.val * g.inv) * ψ b * g.val := by
                  rw [g.val_inv, mul_one]; simp only [mul_assoc]
              _ = g.inv * ψ (b ^ (k + 1)) * g.val * (g.inv * ψ b * g.val) := by simp only [mul_assoc]
        have hmat (m : ℕ) : (Matrix.of ![![A i₀ j₀, 0], ![0, 0]]) ^ (m + 1) =
            Matrix.of ![![(A i₀ j₀) ^ (m + 1), 0], ![0, 0]] := by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, ihm]; ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        rw [hp, hB_eq, hmat k]; simp
      have hA_ne0 : Valued.v (A i₀ j₀) ≠ 0 := (lt_trans (by simp) hgt).ne'
      obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hA_ne0
      have hm_pos : 1 ≤ Multiplicative.toAdd m := by
        have hlt : (0 : ℤ) < Multiplicative.toAdd m := by
          rw [← hm, ← WithZero.exp_zero, WithZero.exp, WithZero.coe_lt_coe] at hgt
          exact Multiplicative.toAdd_lt.mpr hgt
        omega
      have hle_N := hB_bound (b ^ (N + 1)) ((D.localOrder 𝒪' v).pow_mem hb_mem _) 0 0
      rw [hpow N, map_pow, ← hm, ← WithZero.coe_pow, WithZero.exp, WithZero.coe_le_coe] at hle_N
      have hlog : ((N + 1 : ℕ) : ℤ) * Multiplicative.toAdd m ≤ (N : ℤ) := by
        simpa [← ofAdd_nsmul, nsmul_eq_mul] using Multiplicative.toAdd_le.mpr hle_N
      push_cast at hlog; nlinarith
    refine ⟨Matrix.of fun i j ↦ ⟨A i j, hA_int i j⟩, ?_⟩
    have hAmap : (Matrix.of fun i j ↦ (⟨A i j, hA_int i j⟩ : New.LocInt v)).map
        (algebraMap (New.LocInt v) (New.LocField v)) = A := by
      ext i j; rfl
    rw [hAmap]; dsimp [A]
    rw [← mul_assoc g.val, ← mul_assoc g.val, g.mul_inv, one_mul, mul_assoc, g.mul_inv, mul_one]
  let L (v : New.FinPlace F) : Subring (D.atFinPlace v) :=
    if v ∈ S then D.localOrder 𝒪₀ v else D.localOrder 𝒪' v
  obtain ⟨𝒪'', h𝒪''C, h𝒪''loc⟩ := exists_patchedOrder_aux D 𝒪' S L
    (fun v hv ↦ ite_eq_right hv)
    (fun v hv r ↦ by dsimp only [L]; rw [ite_eq_left hv]; exact Subring.subset_closure (Or.inl ⟨r, rfl⟩))
    (fun v hv ↦ by
      dsimp only [L]; rw [ite_eq_left hv]
      obtain ⟨d₀, hd₀, hd₀_b⟩ := exists_denom_stdBasis_mem D 𝒪₀
      have hd₀F : (d₀ : F) ≠ 0 := by exact_mod_cast hd₀
      obtain ⟨Md, hMd⟩ := exists_nat_exp_neg_le_v v ((map_ne_zero (algebraMap F (New.LocField v))).mpr hd₀F)
      exact ⟨Md, fun u hu ↦ mem_localOrder_of_v_le D 𝒪₀ v hd₀ hd₀_b fun i ↦ (hu i).trans hMd⟩)
    (fun v hv ↦ by
      dsimp only [L]; rw [ite_eq_left hv]
      obtain ⟨s₀, hs₀_mem, hs₀_fg⟩ := 𝒪₀.exists_fg
      choose Ms hMs using fun (y : s₀) (i : Fin 4) ↦
        exists_nat_v_le_exp v (algebraMap F (New.LocField v) (quatCoord y.1 i))
      let M := Finset.univ.sup fun y : s₀ ↦ Finset.univ.sup fun i : Fin 4 ↦ Ms y i
      refine ⟨M, fun u hu i ↦ ?_⟩
      obtain ⟨c, rfl⟩ := localOrder_mem_span D 𝒪₀ v s₀ hs₀_mem hs₀_fg hu
      rw [quatCoord_sum]
      refine Valuation.map_sum_le (Valued.v : Valuation (New.LocField v) _) fun y _ ↦ ?_
      rw [quatCoord_smul, quatCoord_quatMap, map_mul]
      have hleM : Ms y i ≤ M := le_trans (Finset.le_sup (Finset.mem_univ i))
        (Finset.le_sup (f := fun y : s₀ ↦ Finset.univ.sup fun i : Fin 4 ↦ Ms y i) (Finset.mem_univ y))
      exact (mul_le_mul' (c y).property (hMs y i)).trans (by rw [one_mul, WithZero.exp_le_exp]; exact Int.ofNat_le.mpr hleM))
  have hle0 : 𝒪₀.carrier ≤ 𝒪''.carrier := fun x hx ↦ by
    change x ∈ (𝒪''.carrier : Set D.Carrier); rw [h𝒪''C]; intro v
    by_cases hv : v ∈ S
    · dsimp only [L]; rw [ite_eq_left hv]; exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
    · dsimp only [L]; rw [ite_eq_right hv]
      have h1 : quatMap (algebraMap F (New.LocField v)) x ∈ D.localOrder 𝒪 v := by
        rw [hout v hv]; exact Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
      exact hloc_mono v h1
  have heq0 : 𝒪''.carrier = 𝒪₀.carrier := le_antisymm (hmax₀ 𝒪'' hle0) hle0
  intro x hx
  rw [D.mem_quatOrder_iff_forall_mem_localOrder]; intro v
  have hxv : quatMap (algebraMap F (New.LocField v)) x ∈ D.localOrder 𝒪' v :=
    Subring.subset_closure (Or.inr ⟨x, hx, rfl⟩)
  by_cases hv : v ∈ S
  · exact hloc_S v hv hxv
  · have hloc_eq : D.localOrder 𝒪' v = D.localOrder 𝒪 v := by
      rw [hout v hv, ← show L v = D.localOrder 𝒪' v from ite_eq_right hv, ← h𝒪''loc v]
      simp [QuatAlg.localOrder, heq0]
    exact hloc_eq ▸ hxv

end Lib.HilbertGalois
