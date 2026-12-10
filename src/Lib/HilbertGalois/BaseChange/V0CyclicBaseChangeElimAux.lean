module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeLinAlg
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Linear-algebra and polynomial-lift helpers for `V0CyclicBaseChangeElim`
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section V0TwistedElimAux

lemma v0_mem_iInf_sub {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    {M : κ → Submodule ℂ V} {x : V} : x ∈ ⨅ i, M i ↔ ∀ i, x ∈ M i := by
  simp [← SetLike.mem_coe, Submodule.coe_iInf]

lemma v0_mem_biInf_sub {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    {P : κ → Prop} {M : κ → Submodule ℂ V} {x : V} :
    x ∈ ⨅ (i) (_ : P i), M i ↔ ∀ i, P i → x ∈ M i := by
  simp [← SetLike.mem_coe, Submodule.coe_iInf]

lemma v0_commute_aeval_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y : Module.End ℂ V} (h : Commute X Y) (P : ℂ[X]) : Commute (aeval X P) Y := by
  simpa using commute_aeval_of_commute h P Polynomial.X

lemma v0_commute_aeval_list_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V}
    (h : ∀ u ∈ L, Commute (f u) Y) :
    Commute (L.map fun u ↦ aeval (f u) (P u)).prod Y :=
  Commute.list_prod_left _ _ fun _ hy ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact v0_commute_aeval_left (h u hu) _

lemma v0_commute_aeval_list_right {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V}
    (h : ∀ u ∈ L, Commute Y (f u)) :
    Commute Y (L.map fun u ↦ aeval (f u) (P u)).prod :=
  (v0_commute_aeval_list_left fun u hu ↦ (h u hu).symm).symm

lemma v0_commute_aeval_list_list {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L₁ L₂ : List γ} {f₁ f₂ : γ → Module.End ℂ V} {P₁ P₂ : γ → ℂ[X]}
    (h : ∀ u₁ ∈ L₁, ∀ u₂ ∈ L₂, Commute (f₁ u₁) (f₂ u₂)) :
    Commute (L₁.map fun u ↦ aeval (f₁ u) (P₁ u)).prod (L₂.map fun u ↦ aeval (f₂ u) (P₂ u)).prod :=
  Commute.list_prod_left _ _ fun _ hy ↦ Commute.list_prod_right _ _ fun _ hz ↦ by
    obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hy; obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hz
    exact commute_aeval_of_commute (h u₁ hu₁ u₂ hu₂) _ _

lemma v0_mem_maxGenEigenspace_list_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {γ : Type*} (L : List γ) (f : γ → Module.End ℂ V) (c : γ → ℂ)
    (P : γ → ℂ[X]) (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y))
    {v : V} (hv : ∀ x ∈ L, v ∈ (f x).maxGenEigenspace (c x)) :
    v ∈ (L.map fun x ↦ aeval (f x) (P x)).prod.maxGenEigenspace (L.map fun x ↦ (P x).eval (c x)).prod := by
  have h := mem_maxGenEigenspace_list_prod (L.map fun x ↦ (aeval (f x) (P x), (P x).eval (c x)))
    (fun _ ha _ hb ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact commute_aeval_of_commute (hcomm x hx y hy) _ _)
    (fun _ ha ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact mem_maxGenEigenspace_aeval (hv x hx) (P x))
  rwa [List.map_map, Function.comp_def, List.map_map, Function.comp_def] at h

lemma v0_list_prod_eq_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) :
    ∃ g : R, (L.map f).prod = f u * g := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h; exact ⟨(t.map f).prod, rfl⟩
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      exact ⟨f a * g, by simp only [List.map_cons, List.prod_cons, hg, ← mul_assoc]; rw [(hcomm a (by simp) u (by simp [hu])).eq]⟩

lemma v0_list_prod_eq_right_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) :
    ∃ g : R, (L.map f).prod = g * f u := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h; exact ⟨(t.map f).prod, by simpa using (Commute.list_prod_right _ _ fun _ hy ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hcomm u (by simp) z (by simp [hz])).eq⟩
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      exact ⟨f a * g, by simp [hg, mul_assoc]⟩

def v0_endPiAlgHom {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)] :
    (∀ i : Fin p, Module.End ℂ (V_F i)) →ₐ[ℂ] Module.End ℂ (∀ i : Fin p, V_F i) where
  toFun f := LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)
  map_one' := by ext v i; rfl
  map_mul' f g := by ext v i; rfl
  map_zero' := by ext v i; rfl
  map_add' f g := by ext v i; rfl
  commutes' c := by ext v i; rfl

private lemma v0_fst_prod {A B : Type*} [Monoid A] [Monoid B] {γ : Type*} (L : List γ) (f : γ → A × B) :
    (L.map f).prod.1 = (L.map fun u ↦ (f u).1).prod := by induction L <;> simp [*]
private lemma v0_snd_prod {A : Type*} {p : ℕ} {B : Fin p → Type*} [Monoid A] [∀ i, Monoid (B i)]
    {γ : Type*} (L : List γ) (f : γ → A × (∀ i : Fin p, B i)) (i : Fin p) :
    (L.map f).prod.2 i = (L.map fun u ↦ (f u).2 i).prod := by induction L <;> simp [*]
private lemma v0_fst_pow {A B : Type*} [Monoid A] [Monoid B] (a : A) (b : B) (n : ℕ) :
    ((a, b) ^ n).1 = a ^ n := by induction n <;> simp [pow_succ, *]
private lemma v0_snd_pow {A : Type*} {p : ℕ} {B : Fin p → Type*} [Monoid A] [∀ i, Monoid (B i)]
    (a : A) (b : ∀ i : Fin p, B i) (n : ℕ) (i : Fin p) :
    ((a, b) ^ n).2 i = b i ^ n := by induction n <;> simp [pow_succ, *]
private lemma v0_fst_aeval {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (a : A) (b : B) (P : ℂ[X]) : (aeval (a, b) P).1 = aeval a P := by
  change AlgHom.fst ℂ A B _ = _; rw [← aeval_algHom_apply]; rfl
private lemma v0_snd_aeval {A : Type*} {p : ℕ} {B : Fin p → Type*} [Ring A] [Algebra ℂ A]
    [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)] (a : A) (b : ∀ i : Fin p, B i) (P : ℂ[X]) (i : Fin p) :
    (aeval (a, b) P).2 i = aeval (b i) P := by
  change ((Pi.evalAlgHom ℂ B i).comp (AlgHom.snd ℂ A _)) _ = _; rw [← aeval_algHom_apply]; rfl

/-- Lifts a monomial twisted-trace identity over `(M_v0 ≥ 1, M ≥ r₀, M_aux ≥ 1, e)` to
polynomial factors `(X * P_v0, X ^ r₀ * P_v, X * P_aux u, P_T u)`. -/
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
  have _ : True := (fun (_ : FiniteDimensional ℂ V_L) (_ : ∀ i : Fin p, FiniteDimensional ℂ (V_F i)) ↦ trivial) inferInstance inferInstance
  let φ : (Module.End ℂ V_L × (∀ i : Fin p, Module.End ℂ (V_F i))) →ₗ[ℂ] ℂ :=
    { toFun := fun z ↦ LinearMap.trace ℂ V_L z.1 - C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i) (z.2 i)
      map_add' := fun x y ↦ by simp [map_add, Finset.sum_add_distrib, mul_add]; ring
      map_smul' := fun c x ↦ by
        change LinearMap.trace ℂ V_L (c • x.1) - C * ∑ i, LinearMap.trace ℂ (V_F i) (c • x.2 i) = _
        simp only [LinearMap.map_smul, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have h1 : ∀ M_v0, 1 ≤ M_v0 → ∀ M ≥ r₀, ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) →
      φ ((I ∘ₗ (U_v0_L ^ M_v0) ∘ₗ (U_v_L ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod,
          fun i ↦ (U_v0_F i ^ M_v0) ∘ₗ (U_v_F i ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod) *
        (T.map fun u ↦ aeval (T_pick_L u, fun i ↦ T_F i u) (X ^ 0 * P_T u)).prod * 1) = 0 :=
    fun M_v0 hMv0 M hM M_aux hM_aux ↦
      map_mul_list_prod_aeval_eq_zero φ T hT (fun _ ↦ 0) (fun u ↦ (T_pick_L u, fun i ↦ T_F i u)) _ 1
        (fun e _ ↦ by
          simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_one, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
            v0_fst_prod, v0_snd_prod, v0_fst_pow, v0_snd_pow, Module.End.mul_eq_comp, LinearMap.comp_assoc]
          exact sub_eq_zero.mpr (htrace M_v0 hMv0 M hM M_aux hM_aux e)) P_T
  have h2 : ∀ M_v0, 1 ≤ M_v0 → ∀ M ≥ r₀,
      φ ((I ∘ₗ (U_v0_L ^ M_v0) ∘ₗ (U_v_L ^ M), fun i ↦ (U_v0_F i ^ M_v0) ∘ₗ (U_v_F i ^ M)) *
        (Ram.map fun u ↦ aeval (U_aux_L u, fun i ↦ U_aux_F i u) (X ^ 1 * P_aux u)).prod *
        ((T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod, fun i ↦ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)) = 0 :=
    fun M_v0 hMv0 M hM ↦ map_mul_list_prod_aeval_eq_zero φ Ram hRam (fun _ ↦ 1) (fun u ↦ (U_aux_L u, fun i ↦ U_aux_F i u)) _ _
      (fun M_aux hM_aux ↦ by
        simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_one, Prod.fst_mul, Prod.snd_mul, v0_fst_prod, v0_snd_prod,
          v0_fst_aeval, v0_snd_aeval, pow_zero, one_mul, v0_fst_pow, v0_snd_pow, Pi.mul_apply, Module.End.mul_eq_comp,
          LinearMap.comp_assoc] using h1 M_v0 hMv0 M hM M_aux hM_aux) P_aux
  have h3 : ∀ M_v0, 1 ≤ M_v0 →
      φ ((I ∘ₗ (U_v0_L ^ M_v0), U_v0_F ^ M_v0) *
        ([()].map fun _ ↦ aeval (U_v_L, U_v_F) (X ^ r₀ * P_v)).prod *
        ((Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod,
          fun i ↦ (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)) = 0 :=
    fun M_v0 hMv0 ↦ map_mul_list_prod_aeval_eq_zero φ [()] (List.nodup_singleton ()) (fun _ ↦ r₀) (fun _ ↦ (U_v_L, U_v_F))
      (I ∘ₗ (U_v0_L ^ M_v0), fun i ↦ U_v0_F i ^ M_v0)
      ((Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod,
        fun i ↦ (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)
      (fun e he ↦ by
        simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
          mul_one, Prod.fst_mul, Prod.snd_mul, v0_fst_prod, v0_snd_prod, v0_fst_aeval, v0_snd_aeval, pow_one,
          v0_fst_pow, v0_snd_pow, Pi.mul_apply, Module.End.mul_eq_comp, LinearMap.comp_assoc]
          using h2 M_v0 hMv0 (e ()) (he () (by simp))) (fun _ ↦ P_v)
  have h4 := map_mul_list_prod_aeval_eq_zero φ [()] (List.nodup_singleton ()) (fun _ ↦ 1) (fun _ ↦ (U_v0_L, U_v0_F))
    (I, 1)
    (aeval U_v_L (X ^ r₀ * P_v) ∘ₗ (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod,
      fun i ↦ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)
    (fun e he ↦ by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, one_mul, Prod.fst_mul, Prod.snd_mul, v0_fst_prod, v0_snd_prod, v0_fst_aeval, v0_snd_aeval,
        v0_fst_pow, v0_snd_pow, Pi.pow_apply, Pi.mul_apply, Module.End.mul_eq_comp, LinearMap.comp_assoc]
        using h3 (e ()) (he () (by simp))) (fun _ ↦ P_v0)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, one_mul, Prod.fst_mul, Prod.snd_mul, v0_fst_aeval, v0_snd_aeval, pow_one, Pi.mul_apply,
    Module.End.mul_eq_comp, LinearMap.comp_assoc] at h4
  exact sub_eq_zero.mp h4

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
      (∀ u ∈ s_F_sub, v ∈ Set.range (aeval (v0_endPiAlgHom fun j ↦ T_F j u.1) (P_T_F u.1))) →
      v ∈ ⨅ u : {u : α // u ∈ Split}, (v0_endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1))
    (i : Fin p) (v : V_F i) {u₀ : α} (hu₀ : u₀ ∈ Split) :
    let P_T (u : α) := P_T_L u * P_T_F u
    (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod) v ∈ (T_F i u₀).maxGenEigenspace (a_T u₀) := by
  intro P_T
  let T_F_pi (u : {u : α // u ∈ Split}) := v0_endPiAlgHom (fun j ↦ T_F j u.1)
  let Y := (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod v
  let v_pi : ∀ j, V_F j := Pi.single i Y
  have hv_pi : v_pi ∈ ⨅ u : {u : α // u ∈ Split}, (T_F_pi u).maxGenEigenspace (a_T u.1) :=
    hg_range v_pi fun u hu_sub ↦ by
      have hu_T : u.1 ∈ T := hs_F_T u hu_sub
      obtain ⟨g, hg⟩ := v0_list_prod_eq_mul_of_mem T (fun x ↦ aeval (T_F i x) (P_T x))
        (fun x hx y hy ↦ commute_aeval_of_commute (hF_T_T i x (hT_Split x hx) y (hT_Split y hy)) _ _) hu_T
      have hPT_fac : aeval (T_F i u.1) (P_T u.1) = aeval (T_F i u.1) (P_T_F u.1) ∘ₗ aeval (T_F i u.1) (P_T_L u.1) := by
        rw [← Module.End.mul_eq_comp, ← map_mul]; dsimp only [P_T]; rw [mul_comm]
      have h1 : aeval (T_F_pi u) (P_T_F u.1) = v0_endPiAlgHom (fun j ↦ aeval (T_F j u.1) (P_T_F u.1)) := by
        dsimp only [T_F_pi]; rw [aeval_algHom_apply]; congr 1; funext j
        exact (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun i ↦ Module.End ℂ (V_F i)) j) (fun i ↦ T_F i u.1) (P_T_F u.1)).symm
      refine ⟨Pi.single i ((aeval (T_F i u.1) (P_T_L u.1) ∘ₗ g) v), ?_⟩
      rw [h1]; ext j; by_cases hj : j = i
      · subst hj
        have hlhs : (v0_endPiAlgHom fun k ↦ aeval (T_F k u.1) (P_T_F u.1))
            (Pi.single j ((aeval (T_F j u.1) (P_T_L u.1) ∘ₗ g) v)) j =
            aeval (T_F j u.1) (P_T_F u.1) ((aeval (T_F j u.1) (P_T_L u.1) ∘ₗ g) v) := by
          change aeval (T_F j u.1) (P_T_F u.1) (Pi.single j _ j) = _; rw [Pi.single_eq_same]
        have hrhs : v_pi j = Y := Pi.single_eq_same j Y
        rw [hlhs, hrhs, ← LinearMap.comp_apply, ← LinearMap.comp_assoc, ← hPT_fac, LinearMap.comp_apply]
        have hgv := LinearMap.congr_fun hg v; rw [Module.End.mul_eq_comp, LinearMap.comp_apply] at hgv; exact hgv.symm
      · have hlhs : (v0_endPiAlgHom fun k ↦ aeval (T_F k u.1) (P_T_F u.1))
            (Pi.single i ((aeval (T_F i u.1) (P_T_L u.1) ∘ₗ g) v)) j = 0 := by
          change aeval (T_F j u.1) (P_T_F u.1) (Pi.single i _ j) = 0; rw [Pi.single_eq_of_ne hj, map_zero]
        rw [hlhs]; exact (Pi.single_eq_of_ne hj Y).symm
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (v0_mem_iInf_sub.mp hv_pi ⟨u₀, hu₀⟩)
  have hY : Y ∈ (T_F i u₀).maxGenEigenspace (a_T u₀) := (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, by
    have hsub : T_F_pi ⟨u₀, hu₀⟩ - a_T u₀ • (1 : Module.End ℂ (∀ j, V_F j)) =
        v0_endPiAlgHom (fun j ↦ T_F j u₀ - a_T u₀ • 1) := by
      ext w j; rfl
    have hk_i := congr_fun hk i; rw [hsub, ← map_pow] at hk_i
    change ((T_F i u₀ - a_T u₀ • 1) ^ k) (v_pi i) = 0 at hk_i
    rwa [show v_pi i = Y from Pi.single_eq_same i Y] at hk_i⟩
  have hcomm : Commute (T_F i u₀) (aeval (U_v0_F i) (X * P_v0) * (aeval (U_v_F i) (X ^ r₀ * P_v) *
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod)) :=
    Commute.mul_right (v0_commute_aeval_left (hF_v0_T i u₀ hu₀) _).symm
      (Commute.mul_right (v0_commute_aeval_left (hF_v_T i u₀ hu₀) _).symm
        (v0_commute_aeval_list_right fun x hx ↦ (hF_aux_T i x hx u₀ hu₀).symm))
  have hcomp : (aeval (U_v0_F i) (X * P_v0) ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
      (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ
      (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod) v =
      (aeval (U_v0_F i) (X * P_v0) * (aeval (U_v_F i) (X ^ r₀ * P_v) *
        (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod)) Y := by
    simp only [Y, Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [hcomp]
  exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (a_T u₀) hY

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
    have h := mem_maxGenEigenspace_aeval hv_v0 (X * P_v0); rwa [eval_mul, eval_X] at h
  have h2 : v ∈ (aeval U_v (X ^ r₀ * P_v)).maxGenEigenspace (α_v ^ r₀ * P_v.eval α_v) := by
    have h := mem_maxGenEigenspace_aeval hv_v (X ^ r₀ * P_v); rwa [eval_mul, eval_pow, eval_X] at h
  have h3 := v0_mem_maxGenEigenspace_list_aeval Ram U_aux lam_aux (fun u ↦ X * P_aux u) h_aux_aux hv_aux
  simp only [eval_mul, eval_X] at h3
  have h4 := v0_mem_maxGenEigenspace_list_aeval T T_op a_T P_T
    (fun x hx y hy ↦ h_T_T x (hT_Split x hx) y (hT_Split y hy)) (fun u hu ↦ hv_T u (hT_Split u hu))
  have h12 := mem_maxGenEigenspace_mul (commute_aeval_of_commute h_v0_v _ _) h1 h2
  have h123 := mem_maxGenEigenspace_mul (Commute.mul_left
    (v0_commute_aeval_list_right fun u hu ↦ v0_commute_aeval_left (h_v0_aux u hu) _)
    (v0_commute_aeval_list_right fun u hu ↦ v0_commute_aeval_left (h_v_aux u hu) _)) h12 h3
  have h1234 := mem_maxGenEigenspace_mul (Commute.mul_left (Commute.mul_left
    (v0_commute_aeval_list_right fun u hu ↦ v0_commute_aeval_left (h_v0_T u (hT_Split u hu)) _)
    (v0_commute_aeval_list_right fun u hu ↦ v0_commute_aeval_left (h_v_T u (hT_Split u hu)) _))
    (v0_commute_aeval_list_list fun u₁ hu₁ u₂ hu₂ ↦ h_aux_T u₁ hu₁ u₂ (hT_Split u₂ hu₂))) h123 h4
  have hA_eq : aeval U_v0 (X * P_v0) * aeval U_v (X ^ r₀ * P_v) *
      (Ram.map fun u ↦ aeval (U_aux u) (X * P_aux u)).prod *
      (T.map fun u ↦ aeval (T_op u) (P_T u)).prod = A := by
    simp only [A, Module.End.mul_eq_comp, LinearMap.comp_assoc]
  rw [hA_eq] at h1234
  exact (Module.End.mem_maxGenEigenspace A s v).mp h1234

end V0TwistedElimAux
end Lib.HilbertGalois.BaseChange
