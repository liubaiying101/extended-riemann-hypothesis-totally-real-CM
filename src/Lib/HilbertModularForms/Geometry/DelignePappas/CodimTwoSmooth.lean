module

public import Lib.HilbertModularForms.Geometry.DelignePappas.JacobianMinors
public import TauCeti.RingTheory.SerreCondition.Basic
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFiberDim
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFlatSyntomic
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.Smooth.Regular

/-!
# Codimension-2 Singular Locus and Serre `(R₁)` on Special-Fiber Charts

Proves that in the special-fiber chart `DPChartRing (T^e) r s` over any field `K`:
* every prime containing both `jacDetLeft` and `jacDetRight` contains `singIdeal K r s`;
* quotienting by `singIdeal` gives `DPChartRing (T^{e-2}) (r - 1) (s - 1)` of dimension `e - 2`;
* every prime containing `singIdeal` has height `≥ 2`;
* `DPChartRing (T^e) r s` satisfies Serre's condition `(R₁)`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial
open TauCeti

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- In the special-fiber chart `DPChartRing (T^e) r s`, any prime containing both `jacDetLeft` and
`jacDetRight` contains `singIdeal K r s` (since `T` must divide all four of `P₁, Q₁, P₂, Q₂`). -/
theorem singIdeal_le_of_jacDet_mem {K : Type u} [Field K] {r s : ℕ}
    (q : Ideal (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s)) [q.IsPrime]
    (hL : Ideal.Quotient.mk _ (jacDetLeft K r s) ∈ q)
    (hR : Ideal.Quotient.mk _ (jacDetRight K r s) ∈ q) :
    singIdeal K r s ≤ q := by
  classical
  let E : Polynomial K := Polynomial.X ^ (r + s)
  let A := DPChartRing E r s
  let L := FractionRing (A ⧸ q)
  let ψ : A ⧸ q →ₐ[K] L := IsScalarTower.toAlgHom K (A ⧸ q) L
  let π : MvPolynomial (ChartVar r s) K →ₐ[K] L :=
    (ψ.comp (Ideal.Quotient.mkₐ K q)).comp (Ideal.Quotient.mkₐ K (chartIdeal E r s))
  let v : ChartVar r s → L := fun x ↦ π (MvPolynomial.X x)
  have hπ : MvPolynomial.aeval v = π := MvPolynomial.algHom_ext fun x ↦ by simp [v]
  let φ : MvPolynomial (ChartVar r s) K →+* L := (MvPolynomial.aeval v).toRingHom
  have hL0 : MvPolynomial.aeval v (jacDetLeft K r s) = 0 := by
    rw [hπ]
    change ψ (Ideal.Quotient.mk q (Ideal.Quotient.mk (chartIdeal E r s) (jacDetLeft K r s))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hL, map_zero]
  have hR0 : MvPolynomial.aeval v (jacDetRight K r s) = 0 := by
    rw [hπ]
    change ψ (Ideal.Quotient.mk q (Ideal.Quotient.mk (chartIdeal E r s) (jacDetRight K r s))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hR, map_zero]
  have hcop₁ : ¬ IsCoprime ((polyP₁ K r s).map φ) ((polyQ₁ K r s).map φ) :=
    fun h ↦ jacDetRight_ne_zero_of_isCoprime v h hR0
  have hcop₂ : ¬ IsCoprime ((polyP₂ K r s).map φ) ((polyQ₂ K r s).map φ) :=
    fun h ↦ jacDetLeft_ne_zero_of_isCoprime v h hL0
  have hrel : ∀ k : Fin (r + s), MvPolynomial.aeval v (chartRelation E r s k) = 0 := fun k ↦ by
    rw [hπ]
    have hk : Ideal.Quotient.mk (chartIdeal E r s) (chartRelation E r s k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    simp [π, hk]
  have hpoly := (chartHom_iff_polyEq (Polynomial.monic_X_pow (r + s))
    (Polynomial.natDegree_X_pow (r + s)) v).mp hrel
  have hE : E.map (algebraMap K L) = Polynomial.X ^ (r + s) := by simp [E]
  rw [hE] at hpoly
  have hX_dvd {P Q A' B' : Polynomial L} (hcop : ¬ IsCoprime P Q)
      (heq : P * A' - Q * B' = Polynomial.X ^ (r + s)) :
      Polynomial.X ∣ P ∧ Polynomial.X ∣ Q := by
    let g := EuclideanDomain.gcd P Q
    have hgu : ¬ IsUnit g := by
      rintro ⟨u, hu⟩
      refine hcop ⟨EuclideanDomain.gcdA P Q * ↑u⁻¹, EuclideanDomain.gcdB P Q * ↑u⁻¹, ?_⟩
      calc (EuclideanDomain.gcdA P Q * ↑u⁻¹) * P + (EuclideanDomain.gcdB P Q * ↑u⁻¹) * Q
          = (P * EuclideanDomain.gcdA P Q + Q * EuclideanDomain.gcdB P Q) * ↑u⁻¹ := by ring
        _ = g * ↑u⁻¹ := by rw [← EuclideanDomain.gcd_eq_gcd_ab P Q]
        _ = 1 := by rw [← hu]; exact Units.mul_inv u
    have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P Q
    have hgQ : g ∣ Q := EuclideanDomain.gcd_dvd_right P Q
    have hgX : g ∣ Polynomial.X ^ (r + s) :=
      heq ▸ dvd_sub (dvd_mul_of_dvd_left hgP A') (dvd_mul_of_dvd_left hgQ B')
    have hg0 : g ≠ 0 := fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hgX
      exact pow_ne_zero (r + s) Polynomial.X_ne_zero hgX
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hgu hg0
    have hXp : Polynomial.X ∣ p :=
      hp.dvd_symm Polynomial.irreducible_X (hp.prime.dvd_of_dvd_pow (hpg.trans hgX))
    exact ⟨(hXp.trans hpg).trans hgP, (hXp.trans hpg).trans hgQ⟩
  obtain ⟨hXP₁, hXQ₁⟩ := hX_dvd hcop₁ hpoly
  obtain ⟨hXP₂, hXQ₂⟩ := hX_dvd (A' := (polyP₁ K r s).map φ) (B' := (polyQ₁ K r s).map φ) hcop₂
    (by rw [mul_comm ((polyP₂ K r s).map φ), mul_comm ((polyQ₂ K r s).map φ)]; exact hpoly)
  rcases r with _ | r'
  · have hP1 : (polyP₁ K 0 s).map φ = 1 := by simp [polyP₁]
    rw [hP1, Polynomial.X_dvd_iff] at hXP₁
    simp at hXP₁
  rcases s with _ | s'
  · have hP2 : (polyP₂ K (r' + 1) 0).map φ = 1 := by simp [polyP₂]
    rw [hP2, Polynomial.X_dvd_iff] at hXP₂
    simp at hXP₂
  have mem_q {x : ChartVar (r' + 1) (s' + 1)} (hx : v x = 0) :
      Ideal.Quotient.mk (chartIdeal E (r' + 1) (s' + 1)) (MvPolynomial.X x) ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsFractionRing.injective (A ⧸ q) L
    simpa [v, π, ψ] using hx
  rw [singIdeal, Ideal.span_le]
  rintro y (rfl | rfl | rfl | rfl) <;> refine mem_q ?_
  · rw [Polynomial.X_dvd_iff] at hXP₁; simpa [polyP₁, φ, Polynomial.coeff_X_pow, Fin.sum_univ_succ] using hXP₁
  · rw [Polynomial.X_dvd_iff] at hXQ₁; simpa [polyQ₁, φ, Fin.sum_univ_succ] using hXQ₁
  · rw [Polynomial.X_dvd_iff] at hXP₂; simpa [polyP₂, φ, Polynomial.coeff_X_pow, Fin.sum_univ_succ] using hXP₂
  · rw [Polynomial.X_dvd_iff] at hXQ₂; simpa [polyQ₂, φ, Polynomial.coeff_X_pow, Fin.sum_univ_succ] using hXQ₂

private lemma sum_C_X_pow_shift {B : Type*} [CommRing B] {n : ℕ}
    (a : Fin (n + 1) → B) (b : Fin n → B) (ha0 : a 0 = 0) (has : ∀ i, a i.succ = b i) :
    (∑ i : Fin (n + 1), Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) =
      (∑ i : Fin n, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)) * Polynomial.X := by
  rw [Fin.sum_univ_succ, ha0, Polynomial.C_0, zero_mul, zero_add, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [has i, Fin.val_succ, pow_succ, mul_assoc]

private lemma chartRelPoly_map_shift {K B : Type u} [Field K] [CommRing B] (r' s' : ℕ)
    (g : MvPolynomial (ChartVar (r' + 1) (s' + 1)) K →+* B)
    (g' : MvPolynomial (ChartVar r' s') K →+* B)
    (hgA0 : g (MvPolynomial.X (varA 0)) = 0)
    (hgAs : ∀ i : Fin r', g (MvPolynomial.X (varA i.succ)) = g' (MvPolynomial.X (varA i)))
    (hgB0 : g (MvPolynomial.X (varB 0)) = 0)
    (hgBs : ∀ j : Fin s', g (MvPolynomial.X (varB j.succ)) = g' (MvPolynomial.X (varB j)))
    (hgC0 : g (MvPolynomial.X (varC 0)) = 0)
    (hgCs : ∀ j : Fin s', g (MvPolynomial.X (varC j.succ)) = g' (MvPolynomial.X (varC j)))
    (hgD0 : g (MvPolynomial.X (varD 0)) = 0)
    (hgDs : ∀ i : Fin r', g (MvPolynomial.X (varD i.succ)) = g' (MvPolynomial.X (varD i))) :
    (chartRelPoly (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1)).map g =
      (chartRelPoly (Polynomial.X ^ (r' + s') : Polynomial K) r' s').map g' * Polynomial.X ^ 2 := by
  have hP₁ : (polyP₁ K (r' + 1) (s' + 1)).map g = (polyP₁ K r' s').map g' * Polynomial.X := by
    simp only [polyP₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rw [sum_C_X_pow_shift _ _ hgA0 hgAs, pow_succ, sub_mul]
  have hP₂ : (polyP₂ K (r' + 1) (s' + 1)).map g = (polyP₂ K r' s').map g' * Polynomial.X := by
    simp only [polyP₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    rw [sum_C_X_pow_shift _ _ hgC0 hgCs, pow_succ, sub_mul]
  have hQ₁ : (polyQ₁ K (r' + 1) (s' + 1)).map g = (polyQ₁ K r' s').map g' * Polynomial.X := by
    simp only [polyQ₁, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    exact sum_C_X_pow_shift _ _ hgB0 hgBs
  have hQ₂ : (polyQ₂ K (r' + 1) (s' + 1)).map g = (polyQ₂ K r' s').map g' * Polynomial.X := by
    simp only [polyQ₂, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    exact sum_C_X_pow_shift _ _ hgD0 hgDs
  have hE : ((Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K).map MvPolynomial.C).map g =
      ((Polynomial.X ^ (r' + s') : Polynomial K).map MvPolynomial.C).map g' *
        Polynomial.X ^ 2 := by
    simp only [Polynomial.map_pow, Polynomial.map_X]
    rw [show r' + 1 + (s' + 1) = (r' + s') + 2 by omega, pow_add]
  simp only [chartRelPoly, Polynomial.map_sub, Polynomial.map_mul, hP₁, hP₂, hQ₁, hQ₂, hE]; ring

/-- Factoring out `T` from `P₁, Q₁, P₂, Q₂` identifies the quotient by `singIdeal` with the
smaller chart `DPChartRing (T^{e-2}) r' s'` of dimension `e - 2`. -/
theorem exists_algEquiv_quotient_singIdeal {K : Type u} [Field K] (r' s' : ℕ) :
    Nonempty ((DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) ⧸
        singIdeal K (r' + 1) (s' + 1)) ≃ₐ[K]
      DPChartRing (Polynomial.X ^ (r' + s') : Polynomial K) r' s') := by
  let v₁ : ChartVar (r' + 1) (s' + 1) → MvPolynomial (ChartVar r' s') K
    | Sum.inl (Sum.inl i) => Fin.cases 0 (fun j ↦ MvPolynomial.X (varA j)) i
    | Sum.inl (Sum.inr j) => Fin.cases 0 (fun k ↦ MvPolynomial.X (varC k)) j
    | Sum.inr (Sum.inl j) => Fin.cases 0 (fun k ↦ MvPolynomial.X (varB k)) j
    | Sum.inr (Sum.inr i) => Fin.cases 0 (fun j ↦ MvPolynomial.X (varD j)) i
  let f : MvPolynomial (ChartVar (r' + 1) (s' + 1)) K →ₐ[K] MvPolynomial (ChartVar r' s') K :=
    MvPolynomial.aeval v₁
  have hf_rel : (chartRelPoly (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K)
      (r' + 1) (s' + 1)).map f.toRingHom =
      chartRelPoly (Polynomial.X ^ (r' + s') : Polynomial K) r' s' * Polynomial.X ^ 2 := by
    have := chartRelPoly_map_shift r' s' f.toRingHom (RingHom.id _)
      (by simp [f, v₁]) (fun i ↦ by simp [f, v₁])
      (by simp [f, v₁]) (fun j ↦ by simp [f, v₁])
      (by simp [f, v₁]) (fun j ↦ by simp [f, v₁])
      (by simp [f, v₁]) (fun i ↦ by simp [f, v₁])
    simpa using this
  let I₁ := chartIdeal (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1)
  let I₂ := chartIdeal (Polynomial.X ^ (r' + s') : Polynomial K) r' s'
  let f₁ : DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) →ₐ[K]
      DPChartRing (Polynomial.X ^ (r' + s') : Polynomial K) r' s' :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ K I₂).comp f) fun a ha ↦ by
      change a ∈ RingHom.ker _
      refine Ideal.span_le.mpr ?_ ha
      rintro _ ⟨k, rfl⟩
      show Ideal.Quotient.mk I₂ (f.toRingHom (chartRelation _ (r' + 1) (s' + 1) k)) = 0
      rw [chartRelation, ← Polynomial.coeff_map, hf_rel, Polynomial.coeff_mul_X_pow']
      split_ifs with hk
      · rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨⟨(k : ℕ) - 2, by omega⟩, rfl⟩
      · simp
  have hf₁_mk (p) : f₁ (Ideal.Quotient.mk I₁ p) = Ideal.Quotient.mk I₂ (f p) :=
    Ideal.Quotient.liftₐ_apply I₁ ((Ideal.Quotient.mkₐ K I₂).comp f) _ p
  let toFun : (DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) ⧸
      singIdeal K (r' + 1) (s' + 1)) →ₐ[K]
      DPChartRing (Polynomial.X ^ (r' + s') : Polynomial K) r' s' :=
    Ideal.Quotient.liftₐ (singIdeal K (r' + 1) (s' + 1)) f₁ fun a ha ↦ by
      change a ∈ RingHom.ker f₁.toRingHom
      refine Ideal.span_le.mpr ?_ ha
      rintro y (rfl | rfl | rfl | rfl) <;>
        change f₁ (Ideal.Quotient.mk I₁ _) = 0 <;>
        rw [hf₁_mk] <;>
        simp [f, v₁]
  let v₂ : ChartVar r' s' → MvPolynomial (ChartVar (r' + 1) (s' + 1)) K
    | Sum.inl (Sum.inl i) => MvPolynomial.X (varA i.succ)
    | Sum.inl (Sum.inr j) => MvPolynomial.X (varC j.succ)
    | Sum.inr (Sum.inl j) => MvPolynomial.X (varB j.succ)
    | Sum.inr (Sum.inr i) => MvPolynomial.X (varD i.succ)
  let g : MvPolynomial (ChartVar r' s') K →ₐ[K] MvPolynomial (ChartVar (r' + 1) (s' + 1)) K :=
    MvPolynomial.aeval v₂
  let q₁ : MvPolynomial (ChartVar (r' + 1) (s' + 1)) K →ₐ[K]
      (DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) ⧸
        singIdeal K (r' + 1) (s' + 1)) :=
    (Ideal.Quotient.mkₐ K (singIdeal K (r' + 1) (s' + 1))).comp (Ideal.Quotient.mkₐ K I₁)
  have hq₁_zero {x : ChartVar (r' + 1) (s' + 1)}
      (hx : Ideal.Quotient.mk I₁ (MvPolynomial.X x) ∈ singIdeal K (r' + 1) (s' + 1)) :
      q₁ (MvPolynomial.X x) = 0 := by
    simp [q₁, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  have hsA : Ideal.Quotient.mk I₁ (MvPolynomial.X (varA (0 : Fin (r' + 1)))) ∈
      singIdeal K (r' + 1) (s' + 1) := Ideal.subset_span (by dsimp [I₁, singIdeal]; simp)
  have hsB : Ideal.Quotient.mk I₁ (MvPolynomial.X (varB (0 : Fin (s' + 1)))) ∈
      singIdeal K (r' + 1) (s' + 1) := Ideal.subset_span (by dsimp [I₁, singIdeal]; simp)
  have hsC : Ideal.Quotient.mk I₁ (MvPolynomial.X (varC (0 : Fin (s' + 1)))) ∈
      singIdeal K (r' + 1) (s' + 1) := Ideal.subset_span (by dsimp [I₁, singIdeal]; simp)
  have hsD : Ideal.Quotient.mk I₁ (MvPolynomial.X (varD (0 : Fin (r' + 1)))) ∈
      singIdeal K (r' + 1) (s' + 1) := Ideal.subset_span (by dsimp [I₁, singIdeal]; simp)
  have hq₁_map := chartRelPoly_map_shift r' s' q₁.toRingHom (q₁.comp g).toRingHom
    (hq₁_zero hsA) (fun i ↦ by simp [g, v₂]) (hq₁_zero hsB) (fun j ↦ by simp [g, v₂])
    (hq₁_zero hsC) (fun j ↦ by simp [g, v₂]) (hq₁_zero hsD) (fun i ↦ by simp [g, v₂])
  have hq₁_rel : (chartRelPoly (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K)
      (r' + 1) (s' + 1)).map q₁.toRingHom = 0 := by
    have hmk : MvPolynomial.aeval (fun x ↦ q₁ (MvPolynomial.X x)) = q₁ :=
      MvPolynomial.algHom_ext fun x ↦ by simp
    have hcoeff : ∀ k : Fin (r' + 1 + (s' + 1)), MvPolynomial.aeval (fun x ↦ q₁ (MvPolynomial.X x))
        (chartRelation (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K)
          (r' + 1) (s' + 1) k) = 0 := fun k ↦ by
      rw [hmk]
      have hk : Ideal.Quotient.mk I₁ (chartRelation
          (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
      simp [q₁, hk]
    have hpoly := (chartHom_iff_polyEq (Polynomial.monic_X_pow (r' + 1 + (s' + 1)))
      (Polynomial.natDegree_X_pow (r' + 1 + (s' + 1)))
      (fun x ↦ q₁ (MvPolynomial.X x))).mp hcoeff
    rw [hmk] at hpoly
    simp only [chartRelPoly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_map,
      show q₁.toRingHom.comp MvPolynomial.C = algebraMap K _ by ext x; simp]
    exact sub_eq_zero.mpr hpoly
  have hg_rel : (chartRelPoly (Polynomial.X ^ (r' + s') : Polynomial K) r' s').map
      (q₁.comp g).toRingHom = 0 := by
    rw [hq₁_map] at hq₁_rel; ext m
    simpa [Polynomial.coeff_mul_X_pow'] using
      congrArg (fun p : Polynomial _ ↦ p.coeff (m + 2)) hq₁_rel
  let invFun : DPChartRing (Polynomial.X ^ (r' + s') : Polynomial K) r' s' →ₐ[K]
      (DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1) ⧸
        singIdeal K (r' + 1) (s' + 1)) :=
    Ideal.Quotient.liftₐ I₂ (q₁.comp g) fun a ha ↦ by
      change a ∈ RingHom.ker (q₁.comp g).toRingHom
      refine Ideal.span_le.mpr ?_ ha
      rintro _ ⟨k, rfl⟩
      show (q₁.comp g).toRingHom (chartRelation _ r' s' k) = 0
      rw [chartRelation, ← Polynomial.coeff_map, hg_rel, Polynomial.coeff_zero]
  have hto_mk (a) : toFun (Ideal.Quotient.mk (singIdeal K (r' + 1) (s' + 1)) a) = f₁ a :=
    Ideal.Quotient.liftₐ_apply (singIdeal K (r' + 1) (s' + 1)) f₁ _ a
  have hinv_mk (a) : invFun (Ideal.Quotient.mk I₂ a) = q₁ (g a) :=
    Ideal.Quotient.liftₐ_apply I₂ (q₁.comp g) _ a
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_⟩
  · refine Ideal.Quotient.algHom_ext K (MvPolynomial.algHom_ext fun x ↦ ?_)
    change toFun (invFun (Ideal.Quotient.mk I₂ (MvPolynomial.X x))) =
      Ideal.Quotient.mk I₂ (MvPolynomial.X x)
    rw [hinv_mk]
    change toFun (Ideal.Quotient.mk (singIdeal K (r' + 1) (s' + 1))
      (Ideal.Quotient.mk I₁ (g (MvPolynomial.X x)))) = Ideal.Quotient.mk I₂ (MvPolynomial.X x)
    rw [hto_mk, hf₁_mk]
    rcases x with (i | j) | (j | i) <;> simp [g, v₂, f, v₁]
  · refine Ideal.Quotient.algHom_ext K (Ideal.Quotient.algHom_ext K
      (MvPolynomial.algHom_ext fun x ↦ ?_))
    have hsucc (y : ChartVar (r' + 1) (s' + 1)) (z : ChartVar r' s')
        (hy : f (MvPolynomial.X y) = MvPolynomial.X z)
        (hz' : g (MvPolynomial.X z) = MvPolynomial.X y) :
        invFun (toFun (q₁ (MvPolynomial.X y))) = q₁ (MvPolynomial.X y) := by
      change invFun (toFun (Ideal.Quotient.mk (singIdeal K (r' + 1) (s' + 1))
        (Ideal.Quotient.mk I₁ (MvPolynomial.X y)))) = q₁ (MvPolynomial.X y)
      rw [hto_mk, hf₁_mk, hy, hinv_mk, hz']
    change invFun (toFun (q₁ (MvPolynomial.X x))) = q₁ (MvPolynomial.X x)
    rcases x with (i | j) | (j | i)
    · exact Fin.cases (by rw [hq₁_zero hsA, map_zero, map_zero])
        (fun i' ↦ hsucc _ (varA i') (by simp [f, v₁]) (by simp [g, v₂])) i
    · exact Fin.cases (by rw [hq₁_zero hsC, map_zero, map_zero])
        (fun j' ↦ hsucc _ (varC j') (by simp [f, v₁]) (by simp [g, v₂])) j
    · exact Fin.cases (by rw [hq₁_zero hsB, map_zero, map_zero])
        (fun j' ↦ hsucc _ (varB j') (by simp [f, v₁]) (by simp [g, v₂])) j
    · exact Fin.cases (by rw [hq₁_zero hsD, map_zero, map_zero])
        (fun i' ↦ hsucc _ (varD i') (by simp [f, v₁]) (by simp [g, v₂])) i

/-- Every prime of `DPChartRing (T^e) r s` containing `singIdeal K r s` has height `≥ 2`. -/
theorem two_le_height_of_singIdeal_le {K : Type u} [Field K] {r s : ℕ}
    (q : Ideal (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s)) [q.IsPrime]
    (hq : singIdeal K r s ≤ q) :
    2 ≤ q.height := by
  rcases r with _ | r'
  · exact absurd (top_le_iff.mp hq) (Ideal.IsPrime.ne_top ‹_›)
  rcases s with _ | s'
  · exact absurd (top_le_iff.mp hq) (Ideal.IsPrime.ne_top ‹_›)
  let A := DPChartRing (Polynomial.X ^ (r' + 1 + (s' + 1)) : Polynomial K) (r' + 1) (s' + 1)
  have : Algebra.FinitePresentation K A := (dpChartPresentation _ _ _).finitePresentation_of_isFinite
  have : Algebra.FiniteType K A := inferInstance
  have : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension (r' + 1 + (s' + 1)) K A :=
    isStandardSyntomic_dpChartRing (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _)
  have hpure : TauCeti.IsPureDimensional (r' + 1 + (s' + 1)) (PrimeSpectrum A) :=
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.isPureDimensional_primeSpectrum _ K A
  obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ q)
  have := hp.1.1
  have hp_dim : ringKrullDim (A ⧸ p) = ((r' + 1 + (s' + 1) : ℕ) : WithBot ℕ∞) :=
    TauCeti.isPureDimensional_primeSpectrum_iff.mp hpure p hp
  have : Algebra.FiniteType K (A ⧸ p) :=
    Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K p)
  let q' : Ideal (A ⧸ p) := q.map (Ideal.Quotient.mk p)
  have : q'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hpq
  have hformula := Ideal.height_add_ringKrullDim_quotient_of_finiteType K q'
  rw [hp_dim] at hformula
  obtain ⟨e⟩ := exists_algEquiv_quotient_singIdeal (K := K) r' s'
  have hq_dim : ringKrullDim ((A ⧸ p) ⧸ q') ≤ ((r' + s' : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hpq)]
    calc ringKrullDim (A ⧸ q)
        ≤ ringKrullDim (A ⧸ singIdeal K (r' + 1) (s' + 1)) :=
          ringKrullDim_le_of_surjective (Ideal.Quotient.factor hq)
            (Ideal.Quotient.factor_surjective hq)
      _ = ringKrullDim (DPChartRing (Polynomial.X ^ (r' + s') : Polynomial K) r' s') :=
          ringKrullDim_eq_of_ringEquiv e.toRingEquiv
      _ = ((r' + s' : ℕ) : WithBot ℕ∞) :=
          ringKrullDim_dpChartRing_field (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _)
  have hq_nonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim ((A ⧸ p) ⧸ q') := ringKrullDim_nonneg_of_nontrivial
  have h2 : 2 ≤ q'.height := by
    cases hd : ringKrullDim ((A ⧸ p) ⧸ q') using WithBot.recBotCoe with
    | bot => rw [hd] at hq_nonneg; exact absurd hq_nonneg (by decide)
    | coe d =>
      cases d using ENat.recTopCoe with
      | top =>
        rw [hd] at hq_dim
        exact absurd (WithBot.coe_le_coe.mp hq_dim) (not_le.mpr (WithTop.coe_lt_top _))
      | coe d =>
        rw [hd] at hq_dim hformula
        have hd_le : d ≤ r' + s' := by exact_mod_cast hq_dim
        cases hqht : q'.height using ENat.recTopCoe with
        | top => exact le_top
        | coe h =>
          rw [hqht] at hformula
          have hsum : h + d = r' + 1 + (s' + 1) := by exact_mod_cast hformula
          norm_cast; omega
  exact h2.trans (Ideal.height_map_quotientMk_le hpq)

/-- The special-fiber chart `DPChartRing (T^e) r s` satisfies Serre's condition `(R₁)`. -/
theorem satisfiesSerreR_one_dpChartRing_pow {K : Type u} [Field K] (r s : ℕ) :
    Ring.SatisfiesSerreR 1 (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s) := by
  rw [Ring.satisfiesSerreR_iff]
  intro q _ hq
  let E : Polynomial K := Polynomial.X ^ (r + s)
  let A := DPChartRing E r s
  have hnot : ¬ (Ideal.Quotient.mk (chartIdeal E r s) (jacDetLeft K r s) ∈ q ∧
      Ideal.Quotient.mk (chartIdeal E r s) (jacDetRight K r s) ∈ q) := fun ⟨hL, hR⟩ ↦ by
    have hcontra := (two_le_height_of_singIdeal_le q (singIdeal_le_of_jacDet_mem q hL hR)).trans hq
    norm_cast at hcontra
  have reg_of_notMem {g : MvPolynomial (ChartVar r s) K}
      (hg : Ideal.Quotient.mk (chartIdeal E r s) g ∉ q)
      (hsmooth : Algebra.IsStandardSmoothOfRelativeDimension (r + s) K
        (Localization.Away (Ideal.Quotient.mk (chartIdeal E r s) g))) :
      IsRegularLocalRing (Localization.AtPrime q) := by
    let f := Ideal.Quotient.mk (chartIdeal E r s) g
    let S := Localization.Away f
    have : Algebra.IsStandardSmoothOfRelativeDimension (r + s) K S := hsmooth
    have : Algebra.IsStandardSmooth K S := this.isStandardSmooth
    have : IsRegularRing S := TauCeti.IsRegularRing.of_smooth (R := K) (S := S)
    have hd : Disjoint (Submonoid.powers f : Set A) q :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hg
    let q' : Ideal S := q.map (algebraMap A S)
    have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) S q ‹_› hd
    have hmem : PrimeSpectrum.comap (algebraMap A S) ⟨q', ‹_›⟩ ∈
        TauCeti.Excellence.regularLocus A := by
      change (⟨q', ‹_›⟩ : PrimeSpectrum S) ∈ PrimeSpectrum.comap (algebraMap A S) ⁻¹' _
      rw [Submonoid.preimage_comap_regularLocus (Submonoid.powers f),
        TauCeti.Excellence.regularLocus_eq_univ]
      trivial
    have hcomap : PrimeSpectrum.comap (algebraMap A S) ⟨q', ‹_›⟩ = ⟨q, ‹_›⟩ :=
      PrimeSpectrum.ext (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) S ‹_› hd)
    rwa [hcomap, TauCeti.Excellence.mem_regularLocus] at hmem
  rcases not_and_or.mp hnot with hL | hR
  · exact reg_of_notMem hL (isStandardSmooth_localizationAway_jacDetLeft
      (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _))
  · exact reg_of_notMem hR (isStandardSmooth_localizationAway_jacDetRight
      (Polynomial.monic_X_pow _) (Polynomial.natDegree_X_pow _))

end Lib.HilbertModularForms.Geometry.DelignePappas