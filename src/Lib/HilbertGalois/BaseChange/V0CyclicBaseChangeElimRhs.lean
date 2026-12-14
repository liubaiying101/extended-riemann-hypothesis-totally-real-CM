module

public import Lib.HilbertGalois.BaseChange.TwistedTraceAlgebra
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeLinAlg
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Tactic.TypeStar

/-!
# RHS trace formula on `V_F i` for `V0CyclicBaseChangeElim`

Computes `Tr(A_F i) = s * dim (E i)` on each summand `V_F i` in the `U_{v₀}`-regularized
twisted-trace elimination:
* `v0_elim_rhs_T_mem`: range containment in `(T_F i u₀).maxGenEigenspace (a_T u₀)` for all
  `u₀ ∈ Split` (via `mem_maxGenEigenspace_of_endPiAlgHom_range`);
* `v0_elim_rhs_gen`: local nilpotency of `A_F i - s • 1` on the joint generalized eigenspace `E i`;
* `v0_elim_rhs_trace`: combines both via `trace_eq_mul_finrank_of_forall_mem`.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

/-- Range membership of the `U_{v₀}`-regularized operator `A_F i` in `(T_F i u₀).maxGenEigenspace
(a_T u₀)` for every split place `u₀`. -/
theorem v0_elim_rhs_T_mem {α : Type*} {p : ℕ}
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (Ram T : List α) (Split : Set α)
    (U_v0_F U_v_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (U_aux_F T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (hF_v0_T : ∀ i, ∀ u ∈ Split, Commute (U_v0_F i) (T_F i u))
    (hF_v_T : ∀ i, ∀ u ∈ Split, Commute (U_v_F i) (T_F i u))
    (hF_aux_T : ∀ i, ∀ u₁ ∈ Ram, ∀ u₂ ∈ Split, Commute (U_aux_F i u₁) (T_F i u₂))
    (hF_T_T : ∀ i, ∀ u₁ ∈ Split, ∀ u₂ ∈ Split, Commute (T_F i u₁) (T_F i u₂))
    (hT_Split : ∀ u ∈ T, u ∈ Split) (a_T : α → ℂ) (r₀ : ℕ)
    (P_v0 P_v : ℂ[X]) (P_aux P_T_L P_T_F : α → ℂ[X])
    (s_F_sub : Finset {u : α // u ∈ Split}) (hs_F_T : ∀ u ∈ s_F_sub, u.1 ∈ T)
    (hg_range : ∀ v : ∀ j, V_F j,
      (∀ u ∈ s_F_sub, v ∈ Set.range (aeval (endPiAlgHom fun j ↦ T_F j u.1) (P_T_F u.1))) →
      v ∈ ⨅ u : {u : α // u ∈ Split}, (endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1))
    (i : Fin p) (v : V_F i) {u₀ : α} (hu₀ : u₀ ∈ Split) :
    let P_T (u : α) := P_T_L u * P_T_F u
    (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod) v ∈ (T_F i u₀).maxGenEigenspace (a_T u₀) := by
  intro P_T
  have hY := mem_maxGenEigenspace_of_endPiAlgHom_range T Split T_F hF_T_T hT_Split a_T P_T_L P_T_F
    s_F_sub hs_F_T hg_range i v hu₀
  have hcomm : Commute (T_F i u₀)
      (aeval (U_v0_F i) (X * P_v0) * (aeval (U_v_F i) (X ^ r₀ * P_v) *
        (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod)) :=
    Commute.mul_right (commute_aeval_left (hF_v0_T i u₀ hu₀) _).symm
      (Commute.mul_right (commute_aeval_left (hF_v_T i u₀ hu₀) _).symm
        (commute_aeval_list_right fun x hx ↦ (hF_aux_T i x hx u₀ hu₀).symm))
  have hcomp : (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod) v =
      (aeval (U_v0_F i) (X * P_v0) * (aeval (U_v_F i) (X ^ r₀ * P_v) *
        (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod))
        ((T.map fun u ↦ aeval (T_F i u) (P_T_L u * P_T_F u)).prod v) := by
    simp only [P_T, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [hcomp]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (a_T u₀) hY

/-- Local nilpotency of `A - s • 1` on any vector in the joint generalized eigenspace. -/
theorem v0_elim_rhs_gen {α : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (Ram T : List α) (Split : Set α)
    (U_v0 U_v : Module.End ℂ V) (U_aux T_op : α → Module.End ℂ V)
    (h_v0_v : Commute U_v0 U_v)
    (h_v0_aux : ∀ u ∈ Ram, Commute U_v0 (U_aux u))
    (h_v0_T : ∀ u ∈ Split, Commute U_v0 (T_op u))
    (h_v_aux : ∀ u ∈ Ram, Commute U_v (U_aux u))
    (h_v_T : ∀ u ∈ Split, Commute U_v (T_op u))
    (h_aux_aux : ∀ u₁ ∈ Ram, ∀ u₂ ∈ Ram, Commute (U_aux u₁) (U_aux u₂))
    (h_aux_T : ∀ u₁ ∈ Ram, ∀ u₂ ∈ Split, Commute (U_aux u₁) (T_op u₂))
    (h_T_T : ∀ u₁ ∈ Split, ∀ u₂ ∈ Split, Commute (T_op u₁) (T_op u₂))
    (hT_Split : ∀ u ∈ T, u ∈ Split)
    (α_v0 α_v : ℂ) (lam_aux a_T : α → ℂ) (r₀ : ℕ)
    (P_v0 P_v : ℂ[X]) (P_aux P_T : α → ℂ[X]) (v : V)
    (hv_v0 : v ∈ U_v0.maxGenEigenspace α_v0) (hv_v : v ∈ U_v.maxGenEigenspace α_v)
    (hv_aux : ∀ u ∈ Ram, v ∈ (U_aux u).maxGenEigenspace (lam_aux u))
    (hv_T : ∀ u ∈ Split, v ∈ (T_op u).maxGenEigenspace (a_T u)) :
    let A := aeval U_v0 (X * P_v0) ∘ₗ aeval U_v (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_op u) (P_T u)).prod
    let s : ℂ := (α_v0 * P_v0.eval α_v0) * (α_v ^ r₀ * P_v.eval α_v) *
      (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod *
      (T.map fun u ↦ (P_T u).eval (a_T u)).prod
    ∃ k : ℕ, ((A - s • (1 : Module.End ℂ V)) ^ k) v = 0 := by
  intro A s
  have h1 : v ∈ (aeval U_v0 (X * P_v0)).maxGenEigenspace (α_v0 * P_v0.eval α_v0) := by
    have h := mem_maxGenEigenspace_aeval hv_v0 (X * P_v0)
    rwa [eval_mul, eval_X] at h
  have h2 : v ∈ (aeval U_v (X ^ r₀ * P_v)).maxGenEigenspace (α_v ^ r₀ * P_v.eval α_v) := by
    have h := mem_maxGenEigenspace_aeval hv_v (X ^ r₀ * P_v)
    rwa [eval_mul, eval_pow, eval_X] at h
  have h3 := mem_maxGenEigenspace_list_aeval Ram U_aux lam_aux (fun u ↦ X * P_aux u)
    h_aux_aux hv_aux
  simp only [eval_mul, eval_X] at h3
  have h4 := mem_maxGenEigenspace_list_aeval T T_op a_T P_T
    (fun x hx y hy ↦ h_T_T x (hT_Split x hx) y (hT_Split y hy))
    (fun u hu ↦ hv_T u (hT_Split u hu))
  have h12 := mem_maxGenEigenspace_mul (commute_aeval_of_commute h_v0_v _ _) h1 h2
  have h123 := mem_maxGenEigenspace_mul (Commute.mul_left
    (commute_aeval_list_right fun u hu ↦ commute_aeval_left (h_v0_aux u hu) _)
    (commute_aeval_list_right fun u hu ↦ commute_aeval_left (h_v_aux u hu) _)) h12 h3
  have h1234 := mem_maxGenEigenspace_mul (Commute.mul_left (Commute.mul_left
    (commute_aeval_list_right fun u hu ↦ commute_aeval_left (h_v0_T u (hT_Split u hu)) _)
    (commute_aeval_list_right fun u hu ↦ commute_aeval_left (h_v_T u (hT_Split u hu)) _))
    (commute_aeval_list_list fun u₁ hu₁ u₂ hu₂ ↦ h_aux_T u₁ hu₁ u₂ (hT_Split u₂ hu₂))) h123 h4
  have hA_eq : aeval U_v0 (X * P_v0) * aeval U_v (X ^ r₀ * P_v) *
      (Ram.map fun u ↦ aeval (U_aux u) (X * P_aux u)).prod *
      (T.map fun u ↦ aeval (T_op u) (P_T u)).prod = A := by
    simp only [A, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [hA_eq] at h1234
  exact (Module.End.mem_maxGenEigenspace A s v).mp h1234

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
    (haux_range : ∀ u i v,
      aeval (U_aux_F i u) (P_aux u) v ∈ (U_aux_F i u).maxGenEigenspace (lam_aux u))
    (s_F_sub : Finset {u : α // u ∈ Split}) (hs_F_T : ∀ u ∈ s_F_sub, u.1 ∈ T)
    (hg_range : ∀ v : ∀ j, V_F j,
      (∀ u ∈ s_F_sub, v ∈ Set.range (aeval (endPiAlgHom fun j ↦ T_F j u.1) (P_T_F u.1))) →
      v ∈ ⨅ u : {u : α // u ∈ Split}, (endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1))
    (i : Fin p) :
    let P_v0 := P_v0_L * P_v0_F
    let P_v := P_v_L * P_v_F
    let P_T (u : α) := P_T_L u * P_T_F u
    let A_F := aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod
    let E : Submodule ℂ (V_F i) :=
      (U_v0_F i).maxGenEigenspace α_v0 ⊓ (U_v_F i).maxGenEigenspace α_v ⊓
        (⨅ u ∈ Ram, (U_aux_F i u).maxGenEigenspace (lam_aux u)) ⊓
        (⨅ u ∈ Split, (T_F i u).maxGenEigenspace (a_T u))
    let s : ℂ := (α_v0 * P_v0.eval α_v0) * (α_v ^ r₀ * P_v.eval α_v) *
      (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod *
      (T.map fun u ↦ (P_T u).eval (a_T u)).prod
    LinearMap.trace ℂ (V_F i) A_F = s * (Module.finrank ℂ E : ℂ) := by
  intro P_v0 P_v P_T A_F E s
  refine trace_eq_mul_finrank_of_forall_mem E A_F s (fun v ↦ ?_) fun v hv ↦
    v0_elim_rhs_gen Ram T Split (U_v0_F i) (U_v_F i) (U_aux_F i) (T_F i)
      (hF_v0_v i) (hF_v0_aux i) (hF_v0_T i) (hF_v_aux i) (hF_v_T i) (hF_aux_aux i) (hF_aux_T i)
      (hF_T_T i) hT_Split α_v0 α_v lam_aux a_T r₀ P_v0 P_v P_aux P_T v hv.1.1.1 hv.1.1.2
      (fun u hu ↦ mem_biInf_sub.mp hv.1.2 u hu) (fun u hu ↦ mem_biInf_sub.mp hv.2 u hu)
  refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, ?_⟩,
    mem_biInf_sub.mpr fun u hu ↦ ?_⟩,
    mem_biInf_sub.mpr fun u₀ hu₀ ↦ v0_elim_rhs_T_mem Ram T Split U_v0_F U_v_F U_aux_F T_F
      hF_v0_T hF_v_T hF_aux_T hF_T_T hT_Split a_T r₀ P_v0 P_v P_aux P_T_L P_T_F s_F_sub hs_F_T
      hg_range i v hu₀⟩
  · have hPv0_fac : aeval (U_v0_F i) (X * P_v0) =
        aeval (U_v0_F i) P_v0_F ∘ₗ aeval (U_v0_F i) (X * P_v0_L) := by
      rw [← Module.End.mul_eq_comp, ← map_mul]
      congr 1
      dsimp only [P_v0]
      ring
    dsimp only [A_F]
    rw [hPv0_fac, LinearMap.comp_apply, LinearMap.comp_apply]
    exact hP_v0_F_range i _
  · have hPv_fac : aeval (U_v_F i) (X ^ r₀ * P_v) =
        aeval (U_v_F i) P_v_F ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v_L) := by
      rw [← Module.End.mul_eq_comp, ← map_mul]
      congr 1
      dsimp only [P_v]
      ring
    dsimp only [A_F]
    rw [hPv_fac, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm (commute_aeval_left (hF_v0_v i) (X * P_v0)).symm
      α_v (hP_v_F_range i _)
  · obtain ⟨g, hg⟩ := list_prod_eq_mul_of_mem Ram (fun x ↦ aeval (U_aux_F i x) (X * P_aux x))
      (fun x hx y hy ↦ commute_aeval_of_commute (hF_aux_aux i x hx y hy) _ _) hu
    have hPaux_fac : aeval (U_aux_F i u) (X * P_aux u) =
        aeval (U_aux_F i u) (P_aux u) ∘ₗ U_aux_F i u := by
      rw [mul_comm Polynomial.X, map_mul, aeval_X]
      rfl
    have hcomm : Commute (U_aux_F i u)
        (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v)) :=
      Commute.mul_right (commute_aeval_left (hF_v0_aux i u hu) (X * P_v0)).symm
        (commute_aeval_left (hF_v_aux i u hu) (X ^ r₀ * P_v)).symm
    have h1 : A_F v = (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v))
        (aeval (U_aux_F i u) (P_aux u)
          ((U_aux_F i u ∘ₗ g) ((T.map fun u ↦ aeval (T_F i u) (P_T u)).prod v))) := by
      simp only [A_F, hg, hPaux_fac, Module.End.mul_eq_comp, LinearMap.comp_apply]
    rw [h1]
    exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (lam_aux u) (haux_range u i _)

end Lib.HilbertGalois.BaseChange
