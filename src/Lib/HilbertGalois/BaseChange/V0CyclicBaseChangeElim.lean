module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeLinAlg
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Lib.HilbertGalois.BaseChange.TwistedTraceAlgebra
import Lib.HilbertGalois.BaseChange.V0CyclicBaseChangeElimRhs
import Mathlib.Tactic.TypeStar

/-!
# `U_{v₀}`-regularized twisted-trace elimination

Extracts a nonzero simultaneous eigenvector on `V_L` matching `α_v`, `α_v0` (at `w₁₀`), and
`a_T` at all split places without auxiliary Chebotarev primes or Galois representations.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section V0TwistedElim

/-- Lifts a monomial `U_{v₀}`-regularized twisted-trace identity over
`(M_v0 ≥ 1, M ≥ r₀, M_aux ≥ 1, e)` to polynomial factors
`(X * P_v0, X ^ r₀ * P_v, X * P_aux u, P_T u)`. -/
theorem v0_twisted_trace_poly_lift {α : Type*} [DecidableEq α] {p : ℕ}
    {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L] [FiniteDimensional ℂ V_L]
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (C : ℂ) (r₀ : ℕ) (Ram T : List α) (hRam : Ram.Nodup) (hT : T.Nodup)
    (I U_v0_L U_v_L : Module.End ℂ V_L) (U_aux_L T_pick_L : α → Module.End ℂ V_L)
    (U_v0_F U_v_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (U_aux_F T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (htrace : ∀ (M_v0 : ℕ), 1 ≤ M_v0 → ∀ (M : ℕ), r₀ ≤ M →
      ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) → ∀ (e : α → ℕ),
        LinearMap.trace ℂ V_L
          (I ∘ₗ (U_v0_L ^ M_v0) ∘ₗ (U_v_L ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_pick_L u ^ e u).prod) =
        C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
          ((U_v0_F i ^ M_v0) ∘ₗ (U_v_F i ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_F i u ^ e u).prod))
    (P_v0 P_v : ℂ[X]) (P_aux P_T : α → ℂ[X]) :
    LinearMap.trace ℂ V_L
      (I ∘ₗ aeval U_v0_L (X * P_v0) ∘ₗ aeval U_v_L (X ^ r₀ * P_v) ∘ₗ
        (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ
        (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod) =
    C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
      (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
        (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
        (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod) := by
  let L : List (Unit ⊕ (Unit ⊕ (α ⊕ α))) :=
    ([()] : List Unit).map Sum.inl ++
      (([()] : List Unit).map Sum.inl ++ (Ram.map Sum.inl ++ T.map Sum.inr).map Sum.inr).map Sum.inr
  have hL : L.Nodup :=
    nodup_append_sum (List.nodup_singleton ())
      (nodup_append_sum (List.nodup_singleton ()) (nodup_append_sum hRam hT))
  let m : Unit ⊕ (Unit ⊕ (α ⊕ α)) → ℕ :=
    Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ r₀) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)))
  let op_L : Unit ⊕ (Unit ⊕ (α ⊕ α)) → Module.End ℂ V_L :=
    Sum.elim (fun _ ↦ U_v0_L) (Sum.elim (fun _ ↦ U_v_L) (Sum.elim U_aux_L T_pick_L))
  let op_F (i : Fin p) : Unit ⊕ (Unit ⊕ (α ⊕ α)) → Module.End ℂ (V_F i) :=
    Sum.elim (fun _ ↦ U_v0_F i) (Sum.elim (fun _ ↦ U_v_F i) (Sum.elim (U_aux_F i) (T_F i)))
  let P : Unit ⊕ (Unit ⊕ (α ⊕ α)) → ℂ[X] :=
    Sum.elim (fun _ ↦ P_v0) (Sum.elim (fun _ ↦ P_v) (Sum.elim P_aux P_T))
  have h := trace_identity_poly_lift_id C L hL m I op_L op_F
    (fun e he ↦ by
      simp only [L, List.map_append, List.prod_append, List.map_map, Function.comp_def,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, op_L, op_F,
        Sum.elim_inl, Sum.elim_inr, Module.End.mul_eq_comp]
      exact htrace (e (Sum.inl ())) (he (Sum.inl ()) (by simp [L]))
        (e (Sum.inr (Sum.inl ()))) (he (Sum.inr (Sum.inl ())) (by simp [L]))
        (fun u ↦ e (Sum.inr (Sum.inr (Sum.inl u))))
        (fun u hu ↦ he (Sum.inr (Sum.inr (Sum.inl u))) (by simp [L, hu]))
        (fun u ↦ e (Sum.inr (Sum.inr (Sum.inr u))))) P
  simp only [L, List.map_append, List.prod_append, List.map_map, Function.comp_def,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, m, op_L, op_F, P,
    Sum.elim_inl, Sum.elim_inr, pow_one, pow_zero, one_mul, Module.End.mul_eq_comp] at h
  exact h

/-- **Singularity-free `U_{v₀}`-regularized twisted-trace elimination**: produces `v_L ≠ 0` on
`V_L` with `U_v_L v_L = α_v • v_L`, `U_v0_L w₁₀ v_L = α_v0 • v_L`, and `T_L w v_L = a_L w • v_L`
matching `a_T` at all split places, with zero Chebotarev prime `q₀`. -/
theorem v0_exists_twisted_trace_joint_eigenvector {α β : Type*} [DecidableEq α] {p : ℕ}
    {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L] [FiniteDimensional ℂ V_L]
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (Ram : List α) (hRam : Ram.Nodup) (Split : Set α) (Off V0_L : Set β)
    (below : β → α) (π : β ≃ β) (hπ_Off : ∀ w, w ∈ Off ↔ π w ∈ Off)
    (hπ_V0 : ∀ w, w ∈ V0_L ↔ π w ∈ V0_L)
    (hπ_trans : ∀ w₁ w₂, below w₁ = below w₂ → below w₁ ∈ Split → ∃ m : ℕ, π^[m] w₁ = w₂)
    (hSplit_lift : ∀ u ∈ Split, ∃ w ∈ Off, below w = u)
    (w₁₀ : β) (hw₁₀_mem : w₁₀ ∈ V0_L)
    (U_v0_F U_v_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (U_aux_F T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (hF_v0_v : ∀ i, Commute (U_v0_F i) (U_v_F i))
    (hF_v0_aux : ∀ i, ∀ u ∈ Ram, Commute (U_v0_F i) (U_aux_F i u))
    (hF_v0_T : ∀ i, ∀ u ∈ Split, Commute (U_v0_F i) (T_F i u))
    (hF_v_aux : ∀ i, ∀ u ∈ Ram, Commute (U_v_F i) (U_aux_F i u))
    (hF_v_T : ∀ i, ∀ u ∈ Split, Commute (U_v_F i) (T_F i u))
    (hF_aux_aux : ∀ i, ∀ u₁ ∈ Ram, ∀ u₂ ∈ Ram, Commute (U_aux_F i u₁) (U_aux_F i u₂))
    (hF_aux_T : ∀ i, ∀ u₁ ∈ Ram, ∀ u₂ ∈ Split, Commute (U_aux_F i u₁) (T_F i u₂))
    (hF_T_T : ∀ i, ∀ u₁ ∈ Split, ∀ u₂ ∈ Split, Commute (T_F i u₁) (T_F i u₂))
    (U_v_L : Module.End ℂ V_L) (U_v0_L : β → Module.End ℂ V_L)
    (U_aux_L : α → Module.End ℂ V_L) (T_L : β → Module.End ℂ V_L)
    (hL_V0_v : ∀ w ∈ V0_L, Commute (U_v0_L w) U_v_L)
    (hL_V0_V0 : ∀ w₁ ∈ V0_L, ∀ w₂ ∈ V0_L, Commute (U_v0_L w₁) (U_v0_L w₂))
    (hL_V0_aux : ∀ w ∈ V0_L, ∀ u ∈ Ram, Commute (U_v0_L w) (U_aux_L u))
    (hL_V0_T : ∀ w₁ ∈ V0_L, ∀ w₂ ∈ Off, Commute (U_v0_L w₁) (T_L w₂))
    (hL_v_aux : ∀ u ∈ Ram, Commute U_v_L (U_aux_L u))
    (hL_v_T : ∀ w ∈ Off, Commute U_v_L (T_L w))
    (hL_aux_aux : ∀ u₁ ∈ Ram, ∀ u₂ ∈ Ram, Commute (U_aux_L u₁) (U_aux_L u₂))
    (hL_aux_T : ∀ u ∈ Ram, ∀ w ∈ Off, Commute (U_aux_L u) (T_L w))
    (hL_T_T : ∀ w₁ ∈ Off, ∀ w₂ ∈ Off, Commute (T_L w₁) (T_L w₂))
    (I : Module.End ℂ V_L)
    (hI_V0 : ∀ w ∈ V0_L, I ∘ₗ U_v0_L w = U_v0_L (π w) ∘ₗ I)
    (hI_v : I ∘ₗ U_v_L = U_v_L ∘ₗ I)
    (hI_aux : ∀ u ∈ Ram, I ∘ₗ U_aux_L u = U_aux_L u ∘ₗ I)
    (hI_T : ∀ w ∈ Off, I ∘ₗ T_L w = T_L (π w) ∘ₗ I)
    (α_v0 : ℂ) (hα_v0 : α_v0 ≠ 0) (α_v : ℂ) (hα_v : α_v ≠ 0)
    (lam_aux : α → ℂ) (hlam_aux : ∀ u ∈ Ram, lam_aux u ≠ 0)
    (a_T : α → ℂ) (i₀ : Fin p) (f₀ : V_F i₀) (hf₀_ne : f₀ ≠ 0)
    (hf₀_v0 : U_v0_F i₀ f₀ = α_v0 • f₀) (hf₀_v : U_v_F i₀ f₀ = α_v • f₀)
    (hf₀_aux : ∀ u ∈ Ram, U_aux_F i₀ u f₀ = lam_aux u • f₀)
    (hf₀_T : ∀ u ∈ Split, T_F i₀ u f₀ = a_T u • f₀)
    (C : ℂ) (hC : C ≠ 0) (r₀ : ℕ)
    (htrace : ∀ (M_v0 : ℕ), 1 ≤ M_v0 → ∀ (M : ℕ), r₀ ≤ M →
      ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) →
      ∀ (T : List α) (w_pick : α → β), (∀ u ∈ T, u ∈ Split ∧ w_pick u ∈ Off ∧
        below (w_pick u) = u) → ∀ (e : α → ℕ),
        LinearMap.trace ℂ V_L
          (I ∘ₗ (U_v0_L w₁₀ ^ M_v0) ∘ₗ (U_v_L ^ M) ∘ₗ
            (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_L (w_pick u) ^ e u).prod) =
        C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
          ((U_v0_F i ^ M_v0) ∘ₗ (U_v_F i ^ M) ∘ₗ
            (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_F i u ^ e u).prod)) :
    ∃ (v_L : V_L) (a_L : β → ℂ), v_L ≠ 0 ∧ U_v_L v_L = α_v • v_L ∧
      U_v0_L w₁₀ v_L = α_v0 • v_L ∧
      (∀ w ∈ Off, T_L w v_L = a_L w • v_L) ∧ (∀ w ∈ Off, below w ∈ Split → a_L w = a_T (below w)) := by
  have _ : True := (fun (_ : DecidableEq α) _ _ ↦ trivial) inferInstance hL_aux_aux hI_aux
  let _inst := Classical.propDecidable
  let w_pick (u : α) : β := if hu : u ∈ Split then (hSplit_lift u hu).choose else w₁₀
  have hw_pick : ∀ {u}, u ∈ Split → w_pick u ∈ Off ∧ below (w_pick u) = u := fun hu ↦ by
    simp only [w_pick, hu, ↓reduceDIte]; exact (hSplit_lift _ hu).choose_spec
  let κ_L := Unit ⊕ ({w : β // w ∈ V0_L} ⊕ {w : β // w ∈ Off})
  let X_L : κ_L → Module.End ℂ V_L :=
    Sum.elim (fun _ ↦ U_v_L) (Sum.elim (fun w ↦ U_v0_L w.1) (fun w ↦ T_L w.1))
  have hX_L : ∀ i j, Commute (X_L i) (X_L j) := by
    rintro (_ | w₁ | w₁) (_ | w₂ | w₂)
    · exact Commute.refl _
    · exact (hL_V0_v w₂.1 w₂.2).symm
    · exact hL_v_T w₂.1 w₂.2
    · exact hL_V0_v w₁.1 w₁.2
    · exact hL_V0_V0 w₁.1 w₁.2 w₂.1 w₂.2
    · exact hL_V0_T w₁.1 w₁.2 w₂.1 w₂.2
    · exact (hL_v_T w₁.1 w₁.2).symm
    · exact (hL_V0_T w₂.1 w₂.2 w₁.1 w₁.2).symm
    · exact hL_T_T w₁.1 w₁.2 w₂.1 w₂.2
  obtain ⟨S_L, hS_mem, hS_indep, hS_top⟩ := exists_finset_maxGenEigenspace_decomp X_L hX_L
  let π_V0 : {w : β // w ∈ V0_L} ≃ {w : β // w ∈ V0_L} :=
    ⟨fun w ↦ ⟨π w.1, (hπ_V0 w.1).mp w.2⟩, fun w ↦ ⟨π.symm w.1, (hπ_V0 (π.symm w.1)).mpr (by simp [w.2])⟩,
     fun w ↦ Subtype.ext (π.left_inv w.1), fun w ↦ Subtype.ext (π.right_inv w.1)⟩
  let π_Off : {w : β // w ∈ Off} ≃ {w : β // w ∈ Off} :=
    ⟨fun w ↦ ⟨π w.1, (hπ_Off w.1).mp w.2⟩, fun w ↦ ⟨π.symm w.1, (hπ_Off (π.symm w.1)).mpr (by simp [w.2])⟩,
     fun w ↦ Subtype.ext (π.left_inv w.1), fun w ↦ Subtype.ext (π.right_inv w.1)⟩
  let π_κ : κ_L ≃ κ_L := Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr π_V0 π_Off)
  have hπ_Off_iter : ∀ (m : ℕ) (w : {w : β // w ∈ Off}), (π_Off^[m] w).1 = π^[m] w.1 := fun m w ↦ by
    induction m generalizing w with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply, ih]; rfl
  have hI_L : ∀ i, I ∘ₗ X_L i = X_L (π_κ i) ∘ₗ I := by
    rintro (_ | w | w); exacts [hI_v, hI_V0 w.1 w.2, hI_T w.1 w.2]
  let k_v : κ_L := Sum.inl ()
  let k_v0 : κ_L := Sum.inr (Sum.inl ⟨w₁₀, hw₁₀_mem⟩)
  let k_T {u : α} (hu : u ∈ Split) : κ_L := Sum.inr (Sum.inr ⟨w_pick u, (hw_pick hu).1⟩)
  by_contra hno; let S_fix := S_L.filter fun χ ↦ ∀ i, χ (π_κ i) = χ i
  have hχ_elim : ∀ χ ∈ S_fix, χ k_v ≠ α_v ∨ χ k_v0 ≠ α_v0 ∨
      ∃ u : α, ∃ hu : u ∈ Split, χ (k_T hu) ≠ a_T u := by
    intro χ hχ
    obtain ⟨v, hvE, hv_ne, hv_eig⟩ := exists_common_eigenvector X_L hX_L _ ((hS_mem χ).mp (Finset.mem_filter.mp hχ).1)
      fun i v hv ↦ (Submodule.mem_iInf _).mpr fun j ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hX_L j i) (χ j) ((Submodule.mem_iInf _).mp hv j)
    have hv_eq : ∀ i, X_L i v = χ i • v := fun i ↦ by
      obtain ⟨c, hc⟩ := hv_eig i
      have hci : c = χ i := by
        by_contra hne
        exact hv_ne (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace (X_L i) hne ⊤ ⊤) v
          (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hc)) ((Submodule.mem_iInf _).mp hvE i))
      rw [hc, hci]
    by_contra hcontra; push Not at hcontra; obtain ⟨hα, hα0, haT⟩ := hcontra
    have hχ_iter : ∀ (m : ℕ) (w : {w : β // w ∈ Off}),
        χ (Sum.inr (Sum.inr (π_Off^[m] w))) = χ (Sum.inr (Sum.inr w)) := fun m w ↦ by
      induction m generalizing w with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, ih]; exact (Finset.mem_filter.mp hχ).2 (Sum.inr (Sum.inr w))
    refine hno ⟨v, fun w ↦ if hw : w ∈ Off then χ (Sum.inr (Sum.inr ⟨w, hw⟩)) else 0, hv_ne,
      by simpa only [X_L, k_v, Sum.elim_inl, hα] using hv_eq k_v,
      by simpa only [X_L, k_v0, Sum.elim_inr, Sum.elim_inl, hα0] using hv_eq k_v0,
      fun w hw ↦ by simpa only [X_L, Sum.elim_inr, hw, ↓reduceDIte] using hv_eq (Sum.inr (Sum.inr ⟨w, hw⟩)),
      fun w hw hwS ↦ ?_⟩
    obtain ⟨m, hm⟩ := hπ_trans w (w_pick (below w)) (hw_pick hwS).2.symm hwS; simp only [hw, ↓reduceDIte]
    rw [← hχ_iter m ⟨w, hw⟩, show π_Off^[m] ⟨w, hw⟩ = ⟨w_pick (below w), (hw_pick hwS).1⟩ from Subtype.ext (by rw [hπ_Off_iter, hm]),
      haT (below w) hwS]
  let N_L := Module.finrank ℂ V_L
  let S_fix_v := S_fix.filter fun χ ↦ χ k_v ≠ α_v
  let S_fix_v0 := (S_fix \ S_fix_v).filter fun χ ↦ χ k_v0 ≠ α_v0
  let S_fix_T := (S_fix \ S_fix_v) \ S_fix_v0
  let P_v_L : ℂ[X] := ∏ χ ∈ S_fix_v, (X - Polynomial.C (χ k_v)) ^ N_L
  let P_v0_L : ℂ[X] := ∏ χ ∈ S_fix_v0, (X - Polynomial.C (χ k_v0)) ^ N_L
  have hprod_eval : ∀ {S : Finset (κ_L → ℂ)} {f : (κ_L → ℂ) → ℂ} {c : ℂ}, (∀ χ ∈ S, f χ ≠ c) →
      (∏ χ ∈ S, (X - Polynomial.C (f χ)) ^ N_L).eval c ≠ 0 := fun h ↦ by
    simp only [eval_prod, Finset.prod_ne_zero_iff, eval_pow, eval_sub, eval_X, eval_C]
    exact fun χ hχ ↦ pow_ne_zero _ (sub_ne_zero.mpr (h χ hχ).symm)
  have hP_v_L_eval : P_v_L.eval α_v ≠ 0 := hprod_eval fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
  have hP_v0_L_eval : P_v0_L.eval α_v0 ≠ 0 := hprod_eval fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
  have hu_ex : ∀ χ ∈ S_fix_T, ∃ u : α, ∃ hu : u ∈ Split, χ (k_T hu) ≠ a_T u := fun χ hχ ↦ by
    have h1 := (Finset.mem_sdiff.mp hχ).1
    have h2 := (Finset.mem_sdiff.mp hχ).2
    have h11 := Finset.mem_sdiff.mp h1
    rcases hχ_elim χ h11.1 with hv | hv0 | hT_ex
    · exact absurd hv (fun hne ↦ h11.2 (Finset.mem_filter.mpr ⟨h11.1, hne⟩))
    · exact absurd hv0 (fun hne ↦ h2 (Finset.mem_filter.mpr ⟨h1, hne⟩))
    · exact hT_ex
  let s_L : Finset α := S_fix_T.attach.image fun χ ↦ (hu_ex χ.1 χ.2).choose
  have hs_L_Split : ∀ u ∈ s_L, u ∈ Split := fun u hu ↦ by
    obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu; exact (hu_ex χ.1 χ.2).choose_spec.1
  let P_T_L (u : α) : ℂ[X] := if hu : u ∈ Split then
    ∏ χ ∈ S_fix.filter (fun χ ↦ χ (k_T hu) ≠ a_T u), (X - Polynomial.C (χ (k_T hu))) ^ N_L else 1
  have hP_T_L_eval : ∀ u, (P_T_L u).eval (a_T u) ≠ 0 := fun u ↦ by
    by_cases hu : u ∈ Split
    · simp only [P_T_L, hu, ↓reduceDIte]; exact hprod_eval fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
    · simp [P_T_L, hu]
  have hprod_annih : ∀ {S : Finset (κ_L → ℂ)} {χ₀ : κ_L → ℂ} (_ : χ₀ ∈ S) {k : κ_L} {v : V_L},
      v ∈ (X_L k).maxGenEigenspace (χ₀ k) →
      aeval (X_L k) (∏ χ ∈ S, (X - Polynomial.C (χ k)) ^ N_L) v = 0 := by
    intro S χ₀ hχ₀ k v hv
    obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun χ ↦ (X - Polynomial.C (χ k)) ^ N_L) hχ₀
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hv
    rw [show (∏ χ ∈ S, (X - Polynomial.C (χ k)) ^ N_L) = Q * (X - Polynomial.C (χ₀ k)) ^ N_L by rw [mul_comm]; exact hQ,
      map_mul, mul_apply_eq_comp]
    have hpow : aeval (X_L k) ((X - Polynomial.C (χ₀ k)) ^ N_L) v = 0 := by
      simpa only [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using
        LinearMap.mem_ker.mp hv
    rw [hpow, map_zero]
  obtain ⟨P_v0_F, hP_v0_F_eval, hP_v0_F_range⟩ := exists_poly_common_maxGenEigenspace U_v0_F α_v0
  obtain ⟨P_v_F, hP_v_F_eval, hP_v_F_range⟩ := exists_poly_common_maxGenEigenspace U_v_F α_v
  have haux_ex : ∀ u : α, ∃ P : ℂ[X], P.eval (lam_aux u) ≠ 0 ∧
      ∀ i v, aeval (U_aux_F i u) P v ∈ (U_aux_F i u).maxGenEigenspace (lam_aux u) :=
    fun u ↦ exists_poly_common_maxGenEigenspace (fun i ↦ U_aux_F i u) (lam_aux u)
  let P_aux (u : α) := (haux_ex u).choose
  let κ_F := {u : α // u ∈ Split}
  let T_F_pi (u : κ_F) := endPiAlgHom (fun i ↦ T_F i u.1)
  obtain ⟨s_F_sub, g_F, hg_eval, hg_one, hg_range⟩ := exists_finset_polys_range_le_iInf_maxGenEigenspace T_F_pi (fun u : κ_F ↦ a_T u.1)
  let s_F : Finset α := s_F_sub.image Subtype.val
  have hs_F_Split : ∀ u ∈ s_F, u ∈ Split := fun u hu ↦ by
    obtain ⟨⟨u, huS⟩, -, rfl⟩ := Finset.mem_image.mp hu; exact huS
  let P_T_F (u : α) : ℂ[X] := if hu : u ∈ Split then g_F ⟨u, hu⟩ else 1
  have hP_T_F_eval : ∀ u, (P_T_F u).eval (a_T u) ≠ 0 := fun u ↦ by
    by_cases hu : u ∈ Split
    · by_cases hmem : (⟨u, hu⟩ : κ_F) ∈ s_F_sub <;> [simpa [P_T_F, hu] using hg_eval ⟨u, hu⟩ hmem; simp [P_T_F, hu, hg_one ⟨u, hu⟩ hmem]]
    · simp [P_T_F, hu]
  let T : List α := (s_L ∪ s_F).toList
  have hT_mem : ∀ u ∈ T, u ∈ Split ∧ w_pick u ∈ Off ∧ below (w_pick u) = u := fun u hu ↦ by
    have hus := Finset.mem_toList.mp hu
    have huS := (Finset.mem_union.mp hus).elim (hs_L_Split u) (hs_F_Split u)
    exact ⟨huS, (hw_pick huS).1, (hw_pick huS).2⟩
  let P_v0 := P_v0_L * P_v0_F
  let P_v := P_v_L * P_v_F
  let P_T (u : α) := P_T_L u * P_T_F u
  have hpoly := v0_twisted_trace_poly_lift C r₀ Ram T hRam (s_L ∪ s_F).nodup_toList I
    (U_v0_L w₁₀) U_v_L U_aux_L (fun u ↦ T_L (w_pick u)) U_v0_F U_v_F U_aux_F T_F
    (fun M_v0 hMv0 M hM M_aux hM_aux e ↦ htrace M_v0 hMv0 M hM M_aux hM_aux T w_pick hT_mem e)
    P_v0 P_v P_aux P_T
  let A_L : Module.End ℂ V_L :=
    aeval (U_v0_L w₁₀) (X * P_v0) ∘ₗ aeval U_v_L (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod
  have hA_L_comm : ∀ x : κ_L, Commute A_L (X_L x) := fun x ↦ by
    have hx_v0 : Commute (U_v0_L w₁₀) (X_L x) := by
      rcases x with _ | w | w
      · exact hL_V0_v w₁₀ hw₁₀_mem
      · exact hL_V0_V0 w₁₀ hw₁₀_mem w.1 w.2
      · exact hL_V0_T w₁₀ hw₁₀_mem w.1 w.2
    have hx_v : Commute U_v_L (X_L x) := by
      rcases x with _ | w | w
      · exact Commute.refl _
      · exact (hL_V0_v w.1 w.2).symm
      · exact hL_v_T w.1 w.2
    have hx_aux : ∀ u ∈ Ram, Commute (U_aux_L u) (X_L x) := fun u hu ↦ by
      rcases x with _ | w | w
      · exact (hL_v_aux u hu).symm
      · exact (hL_V0_aux w.1 w.2 u hu).symm
      · exact hL_aux_T u hu w.1 w.2
    have hx_T : ∀ u ∈ T, Commute (T_L (w_pick u)) (X_L x) := fun u hu ↦ by
      rcases x with _ | w | w
      · exact (hL_v_T _ (hT_mem u hu).2.1).symm
      · exact (hL_V0_T w.1 w.2 _ (hT_mem u hu).2.1).symm
      · exact hL_T_T _ (hT_mem u hu).2.1 w.1 w.2
    have hc : Commute (aeval (U_v0_L w₁₀) (X * P_v0) * aeval U_v_L (X ^ r₀ * P_v) *
        (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod *
        (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod) (X_L x) :=
      (((commute_aeval_left hx_v0 _).mul_left (commute_aeval_left hx_v _)).mul_left
        (commute_aeval_list_left hx_aux)).mul_left (commute_aeval_list_left hx_T)
    simpa only [Module.End.mul_eq_comp, LinearMap.comp_assoc] using hc
  have hLHS : LinearMap.trace ℂ V_L (I ∘ₗ A_L) = 0 := by
    refine trace_comp_eq_zero_of_perm X_L S_L hS_mem hS_indep hS_top π_κ I A_L hI_L hA_L_comm ?_
    intro χ hχS hχπ v hv; have hχ : χ ∈ S_fix := Finset.mem_filter.mpr ⟨hχS, hχπ⟩
    by_cases hv_case : χ k_v ≠ α_v
    · have hv0 : aeval U_v_L P_v_L v = 0 :=
        hprod_annih (Finset.mem_filter.mpr ⟨hχ, hv_case⟩ : χ ∈ S_fix_v) ((Submodule.mem_iInf _).mp hv k_v)
      have hcomm_RT : Commute (aeval U_v_L P_v_L) ((Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod) :=
        Commute.mul_right (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_v_aux u hu) _)
          (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_v_T _ (hT_mem u hu).2.1) _)
      have hPv_fac : aeval U_v_L (X ^ r₀ * P_v) = aeval U_v_L (X ^ r₀ * P_v_F) ∘ₗ aeval U_v_L P_v_L := by
        rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v]; ring
      dsimp only [A_L]; rw [hPv_fac, LinearMap.comp_assoc (g := aeval U_v_L P_v_L),
        ← Module.End.mul_eq_comp (aeval U_v_L P_v_L), hcomm_RT.eq, Module.End.mul_eq_comp]
      simp only [LinearMap.comp_apply, hv0, map_zero]
    · by_cases hv0_case : χ k_v0 ≠ α_v0
      · have hv0 : aeval (U_v0_L w₁₀) P_v0_L v = 0 :=
          hprod_annih (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hχ, fun h ↦ hv_case (Finset.mem_filter.mp h).2⟩, hv0_case⟩ : χ ∈ S_fix_v0)
            ((Submodule.mem_iInf _).mp hv k_v0)
        have hcomm_VRT : Commute (aeval (U_v0_L w₁₀) P_v0_L)
            (aeval U_v_L (X ^ r₀ * P_v) ∘ₗ (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ
              (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod) :=
          Commute.mul_right (commute_aeval_of_commute (hL_V0_v w₁₀ hw₁₀_mem) _ _)
            (Commute.mul_right (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_V0_aux w₁₀ hw₁₀_mem u hu) _)
              (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_V0_T w₁₀ hw₁₀_mem _ (hT_mem u hu).2.1) _))
        have hPv0_fac : aeval (U_v0_L w₁₀) (X * P_v0) = aeval (U_v0_L w₁₀) (X * P_v0_F) ∘ₗ aeval (U_v0_L w₁₀) P_v0_L := by
          rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v0]; ring
        dsimp only [A_L]; rw [hPv0_fac, LinearMap.comp_assoc, ← Module.End.mul_eq_comp (aeval (U_v0_L w₁₀) P_v0_L),
          hcomm_VRT.eq, Module.End.mul_eq_comp]
        simp only [LinearMap.comp_apply, hv0, map_zero]
      · have hχT : χ ∈ S_fix_T := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hχ, fun h ↦ hv_case (Finset.mem_filter.mp h).2⟩, fun h ↦ hv0_case (Finset.mem_filter.mp h).2⟩
        let u := (hu_ex χ hχT).choose; have huS : u ∈ Split := (hu_ex χ hχT).choose_spec.1
        have hu_T : u ∈ T := Finset.mem_toList.mpr (Finset.mem_union_left s_F (Finset.mem_image_of_mem (fun χ : S_fix_T ↦ (hu_ex χ.1 χ.2).choose) (Finset.mem_attach _ ⟨χ, hχT⟩)))
        have hv0 : aeval (T_L (w_pick u)) (P_T_L u) v = 0 := by
          have hPT_eq : P_T_L u = ∏ χ ∈ S_fix.filter (fun χ ↦ χ (k_T huS) ≠ a_T u),
              (X - Polynomial.C (χ (k_T huS))) ^ N_L := by
            dsimp only [P_T_L]; rw [dite_eq_left_of_eq_true (eq_true huS)]
          rw [hPT_eq]
          exact hprod_annih (Finset.mem_filter.mpr ⟨hχ, (hu_ex χ hχT).choose_spec.2⟩ :
            χ ∈ S_fix.filter (fun χ ↦ χ (k_T huS) ≠ a_T u)) ((Submodule.mem_iInf _).mp hv (k_T huS))
        obtain ⟨g, hg⟩ := list_prod_eq_right_mul_of_mem T (fun x ↦ aeval (T_L (w_pick x)) (P_T x))
          (fun x hx y hy ↦ commute_aeval_of_commute (hL_T_T _ (hT_mem x hx).2.1 _ (hT_mem y hy).2.1) _ _) hu_T
        have hPT_fac : aeval (T_L (w_pick u)) (P_T u) = aeval (T_L (w_pick u)) (P_T_F u) ∘ₗ aeval (T_L (w_pick u)) (P_T_L u) := by
          rw [← Module.End.mul_eq_comp, ← map_mul, mul_comm (P_T_F u)]
        dsimp only [A_L]; rw [hg, Module.End.mul_eq_comp, hPT_fac]
        simp only [LinearMap.comp_apply, hv0, map_zero]
  let A_F (i : Fin p) := aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
    (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod
  let E (i : Fin p) : Submodule ℂ (V_F i) :=
    (U_v0_F i).maxGenEigenspace α_v0 ⊓ (U_v_F i).maxGenEigenspace α_v ⊓
      (⨅ u ∈ Ram, (U_aux_F i u).maxGenEigenspace (lam_aux u)) ⊓
      (⨅ u ∈ Split, (T_F i u).maxGenEigenspace (a_T u))
  let s : ℂ := (α_v0 * P_v0.eval α_v0) * (α_v ^ r₀ * P_v.eval α_v) *
    (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod * (T.map fun u ↦ (P_T u).eval (a_T u)).prod
  have hRHS_i : ∀ i : Fin p, LinearMap.trace ℂ (V_F i) (A_F i) = s * (Module.finrank ℂ (E i) : ℂ) :=
    v0_elim_rhs_trace Ram T Split U_v0_F U_v_F U_aux_F T_F
      hF_v0_v hF_v0_aux hF_v0_T hF_v_aux hF_v_T hF_aux_aux hF_aux_T hF_T_T
      (fun u hu ↦ (hT_mem u hu).1) α_v0 α_v lam_aux a_T r₀
      P_v0_L P_v0_F P_v_L P_v_F P_aux P_T_L P_T_F
      hP_v0_F_range hP_v_F_range (fun u i v ↦ (haux_ex u).choose_spec.2 i v)
      s_F_sub (fun u hu ↦ Finset.mem_toList.mpr (Finset.mem_union_right s_L (Finset.mem_image_of_mem Subtype.val hu)))
      (fun v hv ↦ hg_range v fun u hu ↦ by
        obtain ⟨v', hv'⟩ := hv u hu
        dsimp only [P_T_F] at hv'; split_ifs at hv' with hsp
        · exact ⟨v', hv'⟩
        · exact absurd u.2 hsp)
  have hs_ne : s ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hα_v0 (by rw [eval_mul]; exact mul_ne_zero hP_v0_L_eval hP_v0_F_eval))
      (mul_ne_zero (pow_ne_zero _ hα_v) (by rw [eval_mul]; exact mul_ne_zero hP_v_L_eval hP_v_F_eval))) ?_) ?_
    · intro h; obtain ⟨u, hu, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
      exact mul_ne_zero (hlam_aux u hu) ((haux_ex u).choose_spec.1) hu0
    · intro h; obtain ⟨u, _, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h)
      rw [eval_mul] at hu0
      exact mul_ne_zero (hP_T_L_eval u) (hP_T_F_eval u) hu0
  have hf₀_mem : f₀ ∈ E i₀ :=
    ⟨⟨⟨Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hf₀_v0),
       Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hf₀_v)⟩,
      mem_biInf_sub.mpr fun u hu ↦ Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hf₀_aux u hu))⟩,
     mem_biInf_sub.mpr fun u hu ↦ Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hf₀_T u hu))⟩
  have hdim_ne : (∑ i : Fin p, (Module.finrank ℂ (E i) : ℂ)) ≠ 0 := by
    have hnt : Nontrivial (E i₀) := ⟨⟨⟨f₀, hf₀_mem⟩, 0, fun h ↦ hf₀_ne (congrArg Subtype.val h)⟩⟩
    exact_mod_cast (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ _, Module.finrank_pos_iff.mpr hnt⟩).ne'
  have hRHS_sum : C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i) (A_F i) =
      C * s * ∑ i : Fin p, (Module.finrank ℂ (E i) : ℂ) := by
    simp_rw [hRHS_i, ← Finset.mul_sum]; ring
  have h0 : C * s * ∑ i : Fin p, (Module.finrank ℂ (E i) : ℂ) = 0 :=
    hRHS_sum.symm.trans (hpoly.symm.trans hLHS)
  exact mul_ne_zero (mul_ne_zero hC hs_ne) hdim_ne h0

end V0TwistedElim
end Lib.HilbertGalois.BaseChange
