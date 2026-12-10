module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartShift
import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChartConverse

/-!
# Coordinate Ring Equivalence on the `(r, s)`-Chart of `dpLocalModel R (AdjoinRoot E) e`

Combines `RamifiedChartShift` (`exists_chartPointOfPoly`) and `RamifiedChartConverse`
(`polyEq_of_dpPointIdeal_eq_bot`, `chartPoint_eq_of_dpPointIdeal_eq_bot`) via Yoneda to produce a
surjective `R`-algebra homomorphism `ChartAlgebra R (dpChartVec ...) →ₐ[R] DPChartRing E r s`
whose kernel equals `dpPointIdeal` of the universal chart point.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- On the `(r, s)`-chart `ChartAlgebra R (dpChartVec ...)`, there is a surjective `R`-algebra
homomorphism onto `DPChartRing E r s` whose kernel equals `dpPointIdeal` of the universal point. -/
theorem exists_surj_algHom_chartAlgebra_dpChartRing {R : Type u} [CommRing R]
    {E : Polynomial R} {e : ℕ} (hE : E.Monic) (hdeg : E.natDegree = e)
    (r s : ℕ) (hrs : r + s = e) :
    ∃ f : Module.Grassmannian.ChartAlgebra R (dpChartVec hE hdeg r s hrs) →ₐ[R]
        DPChartRing E r s,
      Function.Surjective f ∧
      RingHom.ker f.toRingHom =
        dpPointIdeal (Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s hrs) _
          (AlgHom.id R _)).val := by
  subst hrs
  let C := Module.Grassmannian.ChartAlgebra R (dpChartVec hE hdeg r s rfl)
  let N_id := Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl) C (AlgHom.id R C)
  let I : Ideal C := dpPointIdeal N_id.val
  let v₀ : ChartVar r s → DPChartRing E r s :=
    fun v ↦ Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)
  have hmk₀ : MvPolynomial.aeval v₀ = Ideal.Quotient.mkₐ R (chartIdeal E r s) := by
    ext v; simp [v₀]
  have hv₀ : ∀ k : Fin (r + s), MvPolynomial.aeval v₀ (chartRelation E r s k) = 0 := by
    intro k
    rw [hmk₀]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
  have hpoly₀ := (chartHom_iff_polyEq hE hdeg v₀).mp hv₀
  obtain ⟨N_univ, hdp_univ, ha_univ, hb_univ, hd_univ, hc_univ⟩ :=
    exists_chartPointOfPoly hE hdeg (fun i ↦ v₀ (varA i)) (fun j ↦ v₀ (varC j))
      (fun j ↦ v₀ (varB j)) (fun i ↦ v₀ (varD i)) (by
        simpa [polyP₁, polyP₂, polyQ₁, polyQ₂, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C] using hpoly₀)
  let f : C →ₐ[R] DPChartRing E r s :=
    (Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl)
      (DPChartRing E r s)).symm N_univ
  have hN_univ : N_univ.val = Module.Grassmannian.map f N_id.val := by
    have hf : f = f.comp (AlgHom.id R C) := (AlgHom.comp_id f).symm
    have hcomp := Module.Grassmannian.chartHomEquiv_comp (dpChartVec hE hdeg r s rfl) f
      (AlgHom.id R C)
    rw [← hf] at hcomp
    have hfn : Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl)
        (DPChartRing E r s) f = N_univ := Equiv.apply_symm_apply _ N_univ
    rw [hfn] at hcomp
    exact hcomp
  have hmap_f : Ideal.map f.toRingHom I = ⊥ := by
    change Ideal.map f (dpPointIdeal N_id.val) = ⊥
    rw [← dpPointIdeal_map, ← hN_univ, hdp_univ]
  have hI_le_ker : I ≤ RingHom.ker f.toRingHom := by
    intro x hx
    rw [RingHom.mem_ker, ← Ideal.mem_bot, ← hmap_f]
    exact Ideal.mem_map_of_mem f.toRingHom hx
  let q : C →ₐ[R] C ⧸ I := Ideal.Quotient.mkₐ R I
  let N_quot := Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl) (C ⧸ I) q
  have hN_quot : N_quot.val = Module.Grassmannian.map q N_id.val := by
    have hq : q = q.comp (AlgHom.id R C) := (AlgHom.comp_id q).symm
    have hcomp := Module.Grassmannian.chartHomEquiv_comp (dpChartVec hE hdeg r s rfl) q
      (AlgHom.id R C)
    rw [← hq] at hcomp
    exact hcomp
  have hdp_quot : dpPointIdeal N_quot.val = ⊥ := by
    rw [hN_quot, dpPointIdeal_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    change q x ∈ (⊥ : Ideal (C ⧸ I))
    rw [Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hpoly_q := polyEq_of_dpPointIdeal_eq_bot hE hdeg N_quot hdp_quot
  let φq := (Module.Grassmannian.chartEquiv (C ⧸ I) _ N_quot).val
  let w : ChartVar r s → C ⧸ I
    | Sum.inl (Sum.inl i) => φq ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨i.val, by omega⟩
    | Sum.inl (Sum.inr j) =>
        φq ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨r + j.val, by omega⟩
    | Sum.inr (Sum.inl j) => φq ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, by omega⟩
    | Sum.inr (Sum.inr i) =>
        φq ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨i.val, by omega⟩
  have hw_rel : ∀ k : Fin (r + s), MvPolynomial.aeval w (chartRelation E r s k) = 0 := by
    rw [chartHom_iff_polyEq hE hdeg w]
    simpa [polyP₁, polyP₂, polyQ₁, polyQ₂, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_C,
      w, varA, varC, varB, varD, φq] using hpoly_q
  let g : DPChartRing E r s →ₐ[R] C ⧸ I :=
    Ideal.Quotient.liftₐ (chartIdeal E r s) (MvPolynomial.aeval w) fun p hp ↦ by
      change p ∈ RingHom.ker (MvPolynomial.aeval w).toRingHom
      refine Ideal.span_le.mpr ?_ hp
      rintro _ ⟨k, rfl⟩
      exact hw_rel k
  let fbar : C ⧸ I →ₐ[R] DPChartRing E r s := Ideal.Quotient.liftₐ I f hI_le_ker
  have hq_tmul (m : AdjoinRoot E × Module.Dual R (AdjoinRoot E)) (k : Fin (r + s)) :
      φq ((1 : C ⧸ I) ⊗ₜ[R] m) k = q (Module.Grassmannian.ChartAlgebra.universalLinearMap R
        (dpChartVec hE hdeg r s rfl) m k) :=
    Module.Grassmannian.chartEquiv_chartHomEquiv_apply_tmul _ q m k
  have hf_univ (m : AdjoinRoot E × Module.Dual R (AdjoinRoot E)) (k : Fin (r + s)) :
      f (Module.Grassmannian.ChartAlgebra.universalLinearMap R
        (dpChartVec hE hdeg r s rfl) m k) =
        (Module.Grassmannian.chartEquiv (DPChartRing E r s) _ N_univ).val
          ((1 : DPChartRing E r s) ⊗ₜ[R] m) k :=
    Module.Grassmannian.chartHomEquiv_symm_apply_universalLinearMap _ N_univ m k
  have hfbar_comp_g : fbar.comp g = AlgHom.id R (DPChartRing E r s) := by
    refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun v ↦ ?_)
    have hg_mk (p : MvPolynomial (ChartVar r s) R) :
        g (Ideal.Quotient.mk (chartIdeal E r s) p) = MvPolynomial.aeval w p := rfl
    have hfbar_q (x : C) : fbar (q x) = f x := rfl
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    erw [hg_mk (MvPolynomial.X v)]
    rw [MvPolynomial.aeval_X]
    rcases v with (i | j) | (j | i)
    · change fbar (φq ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨i.val, _⟩) = v₀ (varA i)
      rw [hq_tmul, hfbar_q, hf_univ, ha_univ i]
    · change fbar (φq ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨r + j.val, _⟩) = v₀ (varC j)
      rw [hq_tmul, hfbar_q, hf_univ, hc_univ j]
    · change fbar (φq ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) ⟨r + j.val, _⟩) = v₀ (varB j)
      rw [hq_tmul, hfbar_q, hf_univ, hb_univ j]
    · change fbar (φq ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)))
          ⟨i.val, _⟩) = v₀ (varD i)
      rw [hq_tmul, hfbar_q, hf_univ, hd_univ i]
  have hf_surj : Function.Surjective f := by
    intro y
    refine ⟨Quotient.out (g y), ?_⟩
    have hq_out : q (Quotient.out (g y)) = g y := Quotient.out_eq (g y)
    have hfbar_q : f (Quotient.out (g y)) = fbar (q (Quotient.out (g y))) := rfl
    rw [hfbar_q, hq_out]
    exact DFunLike.congr_fun hfbar_comp_g y
  let N₁ := Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl) (C ⧸ I) (g.comp f)
  have hN₁ : N₁.val = Module.Grassmannian.map g N_univ.val := by
    have h : N_univ = Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl)
        (DPChartRing E r s) f := (Equiv.apply_symm_apply _ N_univ).symm
    rw [Module.Grassmannian.chartHomEquiv_comp, ← h]
  have hdp₁ : dpPointIdeal N₁.val = ⊥ := by
    rw [hN₁, dpPointIdeal_map, hdp_univ, Ideal.map_bot]
  have h₁ : (Module.Grassmannian.chartEquiv (C ⧸ I) _ N₁).val
      ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) =
      (Module.Grassmannian.chartEquiv (C ⧸ I) _ N_quot).val
        ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) := by
    ext k
    rw [Module.Grassmannian.chartEquiv_chartHomEquiv_apply_tmul, AlgHom.comp_apply,
      hf_univ (AdjoinRoot.root E ^ r, 0) k]
    change g _ = φq ((1 : C ⧸ I) ⊗ₜ[R] (AdjoinRoot.root E ^ r, 0)) k
    by_cases hk : k.val < r
    · have hk' : k = ⟨(⟨k.val, hk⟩ : Fin r).val, by omega⟩ := Fin.ext rfl
      rw [hk', ha_univ ⟨k.val, hk⟩]
      exact MvPolynomial.aeval_X (R := R) w (varA ⟨k.val, hk⟩)
    · let j : Fin s := ⟨k.val - r, by omega⟩
      have hk' : k = ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hk', hb_univ j]
      exact MvPolynomial.aeval_X (R := R) w (varB j)
  have h₂ : (Module.Grassmannian.chartEquiv (C ⧸ I) _ N₁).val
      ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) =
      (Module.Grassmannian.chartEquiv (C ⧸ I) _ N_quot).val
        ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) := by
    ext k
    rw [Module.Grassmannian.chartEquiv_chartHomEquiv_apply_tmul, AlgHom.comp_apply,
      hf_univ (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s)) k]
    change g _ = φq ((1 : C ⧸ I) ⊗ₜ[R] (0, dualizingFormB hE hdeg (AdjoinRoot.root E ^ s))) k
    by_cases hk : k.val < r
    · have hk' : k = ⟨(⟨k.val, hk⟩ : Fin r).val, by omega⟩ := Fin.ext rfl
      rw [hk', hd_univ ⟨k.val, hk⟩]
      exact MvPolynomial.aeval_X (R := R) w (varD ⟨k.val, hk⟩)
    · let j : Fin s := ⟨k.val - r, by omega⟩
      have hk' : k = ⟨r + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hk', hc_univ j]
      exact MvPolynomial.aeval_X (R := R) w (varC j)
  have hN_eq : N₁ = N_quot :=
    chartPoint_eq_of_dpPointIdeal_eq_bot hE hdeg N₁ N_quot hdp₁ hdp_quot h₁ h₂
  have hgf : g.comp f = q :=
    (Module.Grassmannian.chartHomEquiv R (dpChartVec hE hdeg r s rfl) (C ⧸ I)).injective hN_eq
  have hker_le : RingHom.ker f.toRingHom ≤ I := by
    intro x hx
    change f x = 0 at hx
    have hqx : q x = 0 := by
      calc q x = g (f x) := (DFunLike.congr_fun hgf x).symm
        _ = g 0 := by rw [hx]
        _ = 0 := map_zero g
    exact Ideal.Quotient.eq_zero_iff_mem.mp hqx
  exact ⟨f, hf_surj, le_antisymm hker_le hI_le_ker⟩

end Lib.HilbertModularForms.Geometry.DelignePappas
