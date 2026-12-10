module

public import Lib.HilbertGalois.BaseChange.V0CyclicBaseChangeElimAux
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Tactic.TypeStar

/-!
# RHS trace formula on `V_F i` for `V0CyclicBaseChangeElim`
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

/-- Trace formula on the `F`-side summands `V_F i` for `V0CyclicBaseChangeElim`. -/
theorem v0_elim_rhs_trace {α : Type*} {p : ℕ}
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (Ram T : List α) (Split : Set α)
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
    (hT_Split : ∀ u ∈ T, u ∈ Split)
    (α_v0 α_v : ℂ) (lam_aux a_T : α → ℂ) (r₀ : ℕ)
    (P_v0_L P_v0_F P_v_L P_v_F : ℂ[X]) (P_aux P_T_L P_T_F : α → ℂ[X])
    (hP_v0_F_range : ∀ i v, aeval (U_v0_F i) P_v0_F v ∈ (U_v0_F i).maxGenEigenspace α_v0)
    (hP_v_F_range : ∀ i v, aeval (U_v_F i) P_v_F v ∈ (U_v_F i).maxGenEigenspace α_v)
    (haux_range : ∀ u i v, aeval (U_aux_F i u) (P_aux u) v ∈ (U_aux_F i u).maxGenEigenspace (lam_aux u))
    (s_F_sub : Finset {u : α // u ∈ Split}) (hs_F_T : ∀ u ∈ s_F_sub, u.1 ∈ T)
    (hg_range : ∀ v : ∀ j, V_F j,
      (∀ u ∈ s_F_sub, v ∈ Set.range (aeval (v0_endPiAlgHom fun j ↦ T_F j u.1) (P_T_F u.1))) →
      v ∈ ⨅ u : {u : α // u ∈ Split}, (v0_endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1))
    (i : Fin p) :
    let P_v0 := P_v0_L * P_v0_F
    let P_v := P_v_L * P_v_F
    let P_T (u : α) := P_T_L u * P_T_F u
    let A_F := aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod
    let E : Submodule ℂ (V_F i) :=
      (U_v0_F i).maxGenEigenspace α_v0 ⊓ (U_v_F i).maxGenEigenspace α_v ⊓
        (⨅ u ∈ Ram, (U_aux_F i u).maxGenEigenspace (lam_aux u)) ⊓
        (⨅ u ∈ Split, (T_F i u).maxGenEigenspace (a_T u))
    let s : ℂ := (α_v0 * P_v0.eval α_v0) * (α_v ^ r₀ * P_v.eval α_v) *
      (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod * (T.map fun u ↦ (P_T u).eval (a_T u)).prod
    LinearMap.trace ℂ (V_F i) A_F = s * (Module.finrank ℂ E : ℂ) := by
  intro P_v0 P_v P_T A_F E s
  refine trace_eq_mul_finrank_of_forall_mem E A_F s (fun v ↦ ?_) fun v hv ↦
    v0_elim_rhs_gen Ram T Split (U_v0_F i) (U_v_F i) (U_aux_F i) (T_F i)
      (hF_v0_v i) (hF_v0_aux i) (hF_v0_T i) (hF_v_aux i) (hF_v_T i) (hF_aux_aux i) (hF_aux_T i)
      (hF_T_T i) hT_Split α_v0 α_v lam_aux a_T r₀ P_v0 P_v P_aux P_T v hv.1.1.1 hv.1.1.2
      (fun u hu ↦ v0_mem_biInf_sub.mp hv.1.2 u hu) (fun u hu ↦ v0_mem_biInf_sub.mp hv.2 u hu)
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩,
    v0_mem_biInf_sub.mpr fun u hu ↦ ?_⟩,
    v0_mem_biInf_sub.mpr fun u₀ hu₀ ↦ v0_elim_rhs_T_mem Ram T Split U_v0_F U_v_F U_aux_F T_F
      hF_v0_T hF_v_T hF_aux_T hF_T_T hT_Split a_T r₀ P_v0 P_v P_aux P_T_L P_T_F s_F_sub hs_F_T
      hg_range i v hu₀⟩
  · have hPv0_fac : aeval (U_v0_F i) (X * P_v0) = aeval (U_v0_F i) P_v0_F ∘ₗ aeval (U_v0_F i) (X * P_v0_L) := by
      rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v0]; ring
    dsimp only [A_F]; rw [hPv0_fac, LinearMap.comp_apply, LinearMap.comp_apply]; exact hP_v0_F_range i _
  · have hPv_fac : aeval (U_v_F i) (X ^ r₀ * P_v) = aeval (U_v_F i) P_v_F ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v_L) := by
      rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v]; ring
    dsimp only [A_F]; rw [hPv_fac, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (v0_commute_aeval_left (hF_v0_v i) (X * P_v0)).symm α_v
      (hP_v_F_range i _)
  · obtain ⟨g, hg⟩ := v0_list_prod_eq_mul_of_mem Ram (fun x ↦ aeval (U_aux_F i x) (X * P_aux x))
      (fun x hx y hy ↦ commute_aeval_of_commute (hF_aux_aux i x hx y hy) _ _) hu
    have hPaux_fac : aeval (U_aux_F i u) (X * P_aux u) = aeval (U_aux_F i u) (P_aux u) ∘ₗ U_aux_F i u := by
      rw [mul_comm Polynomial.X, map_mul, aeval_X]; rfl
    have hcomm : Commute (U_aux_F i u) (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v)) :=
      Commute.mul_right (v0_commute_aeval_left (hF_v0_aux i u hu) (X * P_v0)).symm
        (v0_commute_aeval_left (hF_v_aux i u hu) (X ^ r₀ * P_v)).symm
    have h1 : A_F v = (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v))
        (aeval (U_aux_F i u) (P_aux u) ((U_aux_F i u ∘ₗ g) ((T.map fun u ↦ aeval (T_F i u) (P_T u)).prod v))) := by
      simp only [A_F, hg, hPaux_fac, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [h1]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (lam_aux u) (haux_range u i _)

end Lib.HilbertGalois.BaseChange
