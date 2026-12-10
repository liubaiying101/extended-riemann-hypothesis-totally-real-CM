module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Order
import Lib.HilbertModularForms.Newforms.GaloisDescentFixed
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Lemma

/-!
# Galois descent for `Aut(ℂ / K₀)`-stable subspaces of `ℂⁿ`

Proves `galois_descent_span`: for any countable subfield `K₀ ⊆ ℂ`, every `Aut(ℂ / K₀)`-stable
subspace `U ≤ (Fin n → ℂ)` is spanned over `ℂ` by its `K₀`-rational points `U ∩ (Fin n → K₀)`.
-/

@[expose] public section

noncomputable section

open scoped Cardinal

namespace Lib.HilbertModularForms

private def dotEquiv (K : Type) [Field K] (n : ℕ) :
    (Fin n → K) ≃ₗ[K] Module.Dual K (Fin n → K) :=
  let dot : (Fin n → K) →ₗ[K] Module.Dual K (Fin n → K) :=
    { toFun := fun w ↦
        { toFun := fun u ↦ ∑ i, w i * u i
          map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul, Finset.sum_add_distrib,
          LinearMap.add_apply]
      map_smul' := fun c w ↦ LinearMap.ext fun u ↦ by
        change ∑ i, (c * w i) * u i = c * ∑ i, w i * u i
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  LinearEquiv.ofBijective dot
    ⟨fun w₁ w₂ h ↦ funext fun i ↦ by
      simpa [dot, Pi.single_apply] using LinearMap.congr_fun h (Pi.single i (1 : K)),
     fun f ↦ ⟨fun i ↦ f (Pi.single i 1), LinearMap.ext fun u ↦ by
      have hu : u = ∑ i, u i • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hu, map_sum]
      change ∑ i, f (Pi.single i 1) * u i = ∑ i, f (u i • Pi.single i (1 : K))
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]⟩⟩

lemma galois_descent_span {K₀ : Type} [Field K₀] (hK₀ : #K₀ ≤ ℵ₀) [Algebra K₀ ℂ]
    {n : ℕ} (U : Submodule ℂ (Fin n → ℂ))
    (hU : ∀ σ : ℂ ≃ₐ[K₀] ℂ, ∀ u ∈ U, (fun i ↦ σ (u i)) ∈ U) :
    let liftK : (Fin n → K₀) →ₛₗ[algebraMap K₀ ℂ] (Fin n → ℂ) :=
      { toFun := fun u i ↦ algebraMap K₀ ℂ (u i)
        map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
        map_smul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
    let U₀ : Submodule K₀ (Fin n → K₀) := U.comap liftK
    U = Submodule.span ℂ ((liftK : (Fin n → K₀) → (Fin n → ℂ)) '' U₀) := by
  intro liftK U₀
  let e_dotC := dotEquiv ℂ n
  let W : Submodule ℂ (Fin n → ℂ) := U.dualAnnihilator.comap e_dotC.toLinearMap
  have hW_aut : ∀ σ : ℂ ≃ₐ[K₀] ℂ, ∀ w ∈ W, (fun i ↦ σ (w i)) ∈ W := by
    intro σ w hw
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
    intro u hu
    have hu_inv : (fun i ↦ σ.symm (u i)) ∈ U := hU σ.symm u hu
    have hw' := hw
    rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hw'
    have h0 : (e_dotC w) (fun i ↦ σ.symm (u i)) = 0 := hw' _ hu_inv
    have h1 := congrArg σ h0
    rw [map_zero] at h1
    change ∑ i, σ (w i) * u i = 0
    convert h1 using 1
    change ∑ i, σ (w i) * u i = σ (∑ i, w i * σ.symm (u i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, σ.apply_symm_apply]
  let W₀ : Submodule K₀ (Fin n → K₀) := W.comap liftK
  let W' : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ ((liftK : _ → _) '' W₀)
  have hW'_le : W' ≤ W := Submodule.span_le.mpr (by rintro _ ⟨w, hw, rfl⟩; exact hw)
  have hW_eq : W' = W := by
    classical
    refine le_antisymm hW'_le ?_
    by_contra hnot
    let supp : (Fin n → ℂ) → Finset (Fin n) := fun w ↦ Finset.univ.filter (fun i ↦ w i ≠ 0)
    let P_s : Set ℕ := {k | ∃ w ∈ W, w ∉ W' ∧ (supp w).card = k}
    have hP_ne : P_s.Nonempty := by
      obtain ⟨w, hwW, hwW'⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
      exact ⟨(supp w).card, w, hwW, hwW', rfl⟩
    obtain ⟨w, hwW, hwW', hcard_min⟩ := Nat.find_spec hP_ne
    have hsupp_ne : (supp w).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hw0 : w = 0 := funext fun i ↦ by
        by_contra hne
        have : i ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
      exact hwW' (hw0 ▸ W'.zero_mem)
    obtain ⟨i₀, hi₀⟩ := hsupp_ne
    have hwi₀ : w i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    let w' : Fin n → ℂ := (w i₀)⁻¹ • w
    have hw'W : w' ∈ W := W.smul_mem _ hwW
    have hw'W' : w' ∉ W' := fun h ↦ hwW' (by
      have := W'.smul_mem (w i₀) h
      rwa [smul_smul, mul_inv_cancel₀ hwi₀, one_smul] at this)
    have hw'i₀ : w' i₀ = 1 := by simp [w', inv_mul_cancel₀ hwi₀]
    have hsupp_w' : supp w' = supp w := by
      ext i; simp [supp, w', inv_ne_zero hwi₀]
    have hw'_fix : ∀ σ : ℂ ≃ₐ[K₀] ℂ, (fun i ↦ σ (w' i)) = w' := fun σ ↦ by
      let d : Fin n → ℂ := (fun i ↦ σ (w' i)) - w'
      have hdW : d ∈ W := W.sub_mem (hW_aut σ w' hw'W) hw'W
      have hdsupp_sub : supp d ⊂ supp w := by
        rw [← hsupp_w', Finset.ssubset_iff_of_subset]
        · refine ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hw'i₀]⟩, ?_⟩
          simp [supp, d, hw'i₀]
        · intro i hi
          have hdi := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hw0 ↦ hdi ?_⟩
          simp [d, hw0]
      have hdW' : d ∈ W' := by
        by_contra hd_not
        have hlt := Finset.card_lt_card hdsupp_sub
        rw [hcard_min] at hlt
        exact Nat.find_min hP_ne hlt ⟨d, hdW, hd_not, rfl⟩
      by_contra hd0
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hd0
      have hdj : d j ≠ 0 := sub_ne_zero.mpr hj
      have hj_supp : j ∈ supp w' := by
        have : j ∈ supp d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩
        exact hsupp_w' ▸ hdsupp_sub.subset this
      let e : Fin n → ℂ := w' - (w' j / d j) • d
      have heW : e ∈ W := W.sub_mem hw'W (W.smul_mem _ hdW)
      have heW' : e ∉ W' := fun h ↦ hw'W' (by
        have := W'.add_mem h (W'.smul_mem (w' j / d j) hdW')
        simpa [e] using this)
      have hesupp : supp e ⊂ supp w := by
        rw [← hsupp_w', Finset.ssubset_iff_of_subset]
        · refine ⟨j, hj_supp, ?_⟩
          simp [supp, e, div_mul_cancel₀ _ hdj]
        · intro i hi
          have hei := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hw0 ↦ hei ?_⟩
          have hdi0 : d i = 0 := by simp [d, hw0]
          simp [e, hw0, hdi0]
      have hlt := Finset.card_lt_card hesupp
      rw [hcard_min] at hlt
      exact Nat.find_min hP_ne hlt ⟨e, heW, heW', rfl⟩
    have hw'_K₀ : ∀ i, w' i ∈ Set.range (algebraMap K₀ ℂ) := fun i ↦
      fixed_by_aut_eq hK₀ (w' i) fun σ ↦ congr_fun (hw'_fix σ) i
    choose w₀ hw₀ using hw'_K₀
    have hw₀_mem : w₀ ∈ W₀ := by
      change liftK w₀ ∈ W
      have heq : liftK w₀ = w' := funext hw₀
      rwa [heq]
    exact hw'W' (Submodule.subset_span ⟨w₀, hw₀_mem, funext hw₀⟩)
  let e_dotK := dotEquiv K₀ n
  let U₁ : Submodule K₀ (Fin n → K₀) := (W₀.map e_dotK.toLinearMap).dualCoannihilator
  have hU₁_le : U₁ ≤ U₀ := fun u hu ↦ by
    have hmem : liftK u ∈ U.dualAnnihilator.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro f hf
      have hfW : ∃ w ∈ W', e_dotC w = f :=
        ⟨e_dotC.symm f, hW_eq ▸ (by simpa [W] using hf), e_dotC.apply_symm_apply f⟩
      rcases hfW with ⟨w, hwW', rfl⟩
      clear hf
      induction hwW' using Submodule.span_induction with
      | mem _ hy =>
        rcases hy with ⟨w₀, hw₀, rfl⟩
        have hu' := hu
        rw [Submodule.mem_dualCoannihilator] at hu'
        have h0 : (e_dotK w₀) u = 0 :=
          hu' (e_dotK w₀) (Submodule.mem_map_of_mem hw₀)
        have h_eq : (e_dotC (liftK w₀)) (liftK u) = algebraMap K₀ ℂ ((e_dotK w₀) u) := by
          change ∑ i, algebraMap K₀ ℂ (w₀ i) * algebraMap K₀ ℂ (u i) =
            algebraMap K₀ ℂ (∑ i, w₀ i * u i)
          simp [map_sum, map_mul]
        rw [h_eq, h0, map_zero]
      | zero => simp
      | add x y _ _ hx hy =>
        have ha : (e_dotC (x + y)) (liftK u) = (e_dotC x) (liftK u) + (e_dotC y) (liftK u) := by
          rw [map_add, LinearMap.add_apply]
        rw [ha, hx, hy, add_zero]
      | smul a x _ hx =>
        have hs : (e_dotC (a • x)) (liftK u) = a * (e_dotC x) (liftK u) := by
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hs, hx, mul_zero]
    rwa [Subspace.dualAnnihilator_dualCoannihilator_eq] at hmem
  have h_lin_lift : ∀ {d : ℕ} (v : Fin d → (Fin n → K₀)),
      LinearIndependent K₀ v → LinearIndependent ℂ (fun i ↦ liftK (v i)) := by
    intro d v hv
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    let S_not := Submodule.span K₀ (v '' {j | j ≠ i₀})
    have hnot : v i₀ ∉ S_not := hv.notMem_span_image (fun h ↦ h rfl)
    obtain ⟨ℓ, hℓ_ne, hℓ_ker⟩ := Submodule.exists_le_ker_of_notMem hnot
    let a := e_dotK.symm ℓ
    have ha_eq : ∀ u : Fin n → K₀, ℓ u = ∑ k, a k * u k := fun u ↦
      (LinearMap.congr_fun (e_dotK.apply_symm_apply ℓ) u).symm
    have hsum0 := congrArg (fun u : Fin n → ℂ ↦ ∑ k, algebraMap K₀ ℂ (a k) * u k) hc
    have hlhs : ∑ k, algebraMap K₀ ℂ (a k) * (∑ i, c i • liftK (v i)) k =
        c i₀ * algebraMap K₀ ℂ (ℓ (v i₀)) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_eq_single i₀]
      · simp only [liftK, LinearMap.coe_mk, AddHom.coe_mk, ha_eq (v i₀), map_sum, map_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      · intro j _ hji₀
        have hj_mem : v j ∈ S_not := Submodule.subset_span ⟨j, hji₀, rfl⟩
        have hlj : ℓ (v j) = 0 := LinearMap.mem_ker.mp (hℓ_ker hj_mem)
        have h0 : ∑ k, algebraMap K₀ ℂ (a k) * (c j * algebraMap K₀ ℂ (v j k)) =
            c j * algebraMap K₀ ℂ (ℓ (v j)) := by
          rw [ha_eq (v j), map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
        change ∑ k, algebraMap K₀ ℂ (a k) * (c j * algebraMap K₀ ℂ (v j k)) = 0
        rw [h0, hlj, map_zero, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hrhs : ∑ k, algebraMap K₀ ℂ (a k) * (0 : Fin n → ℂ) k = 0 := by simp
    have hmul0 := hlhs.symm.trans (hsum0.trans hrhs)
    exact (mul_eq_zero.mp hmul0).resolve_right
      ((map_ne_zero_iff _ (algebraMap K₀ ℂ).injective).mpr hℓ_ne)
  have hrankW : Module.finrank K₀ W₀ ≤ Module.finrank ℂ W := by
    let b := Module.finBasis K₀ W₀
    have hlin := h_lin_lift (fun i ↦ (b i).1)
      (b.linearIndependent.map' W₀.subtype (Submodule.ker_subtype W₀))
    have hmem : ∀ i, liftK (b i).1 ∈ W := fun i ↦ (b i).2
    have hlinW : LinearIndependent ℂ (fun i ↦ (⟨liftK (b i).1, hmem i⟩ : W)) :=
      hlin.of_comp W.subtype
    calc Module.finrank K₀ W₀ = Fintype.card (Fin (Module.finrank K₀ W₀)) := by simp
      _ ≤ Module.finrank ℂ W := hlinW.fintype_card_le_finrank
  let U' := Submodule.span ℂ ((liftK : (Fin n → K₀) → (Fin n → ℂ)) '' U₀)
  have hU'_le : U' ≤ U := Submodule.span_le.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hu)
  have hrankU : Module.finrank K₀ U₁ ≤ Module.finrank ℂ U' := by
    let b := Module.finBasis K₀ U₁
    have hlin := h_lin_lift (fun i ↦ (b i).1)
      (b.linearIndependent.map' U₁.subtype (Submodule.ker_subtype U₁))
    have hmem : ∀ i, liftK (b i).1 ∈ U' := fun i ↦
      Submodule.subset_span ⟨(b i).1, hU₁_le (b i).2, rfl⟩
    have hlinU : LinearIndependent ℂ (fun i ↦ (⟨liftK (b i).1, hmem i⟩ : U')) :=
      hlin.of_comp U'.subtype
    calc Module.finrank K₀ U₁ = Fintype.card (Fin (Module.finrank K₀ U₁)) := by simp
      _ ≤ Module.finrank ℂ U' := hlinU.fintype_card_le_finrank
  have hsumK : Module.finrank K₀ U₁ + Module.finrank K₀ W₀ = n := by
    have hda : U₁.dualAnnihilator = W₀.map e_dotK.toLinearMap :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    have hrank_da := Subspace.finrank_add_finrank_dualAnnihilator_eq U₁
    rw [hda, ← (Submodule.equivMapOfInjective _ e_dotK.injective W₀).finrank_eq,
      Module.finrank_fin_fun] at hrank_da
    exact hrank_da
  have hsumC : Module.finrank ℂ U + Module.finrank ℂ W = n := by
    have hrank_da := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have hW_eq_da : Module.finrank ℂ W = Module.finrank ℂ U.dualAnnihilator :=
      (Submodule.equivMapOfInjective _ e_dotC.injective W).finrank_eq.trans <| by
        refine congrArg (fun S : Submodule ℂ (Module.Dual ℂ (Fin n → ℂ)) ↦ Module.finrank ℂ S) ?_
        refine Submodule.map_comap_eq_self ?_
        rw [LinearMap.range_eq_top.mpr e_dotC.surjective]; exact le_top
    rw [← hW_eq_da, Module.finrank_fin_fun] at hrank_da
    exact hrank_da
  have hfinU : Module.finrank ℂ U' = Module.finrank ℂ U := by
    have hle : Module.finrank ℂ U' ≤ Module.finrank ℂ U := Submodule.finrank_mono hU'_le
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hU'_le hfinU).symm

end Lib.HilbertModularForms
