module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeLinAlg
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Abstract twisted-trace elimination for simultaneous eigenvectors

Pure linear-algebraic core of `CyclicBaseChangeStep`:
* `twisted_trace_poly_lift`: lifts a monomial twisted-trace identity over `(M, M_aux, e)` to an
  identity with polynomial factors `X ^ r₀ * P_v`, `X * P_aux u`, and `P_T u`;
* `exists_twisted_trace_joint_eigenvector`: extracts a nonzero simultaneous eigenvector on `V_L`
  matching `α_v` and `a_T` at all split places from the twisted trace identity and a witness
  eigenvector on one summand `V_F i₀`.
-/

@[expose] public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section TwistedElim

variable {α β : Type*} [DecidableEq α] {p : ℕ}
  {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L] [FiniteDimensional ℂ V_L]
  {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
  [∀ i, FiniteDimensional ℂ (V_F i)]

private lemma mem_iInf_sub {κ V : Type*} [AddCommGroup V] [Module ℂ V] {M : κ → Submodule ℂ V} {x : V} :
    x ∈ ⨅ i, M i ↔ ∀ i, x ∈ M i := by simp [← SetLike.mem_coe, Submodule.coe_iInf]
private lemma mem_biInf_sub {κ V : Type*} [AddCommGroup V] [Module ℂ V] {P : κ → Prop} {M : κ → Submodule ℂ V} {x : V} :
    x ∈ ⨅ (i) (_ : P i), M i ↔ ∀ i, P i → x ∈ M i := by simp [← SetLike.mem_coe, Submodule.coe_iInf]
private lemma commute_aeval_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y : Module.End ℂ V} (h : Commute X Y) (P : ℂ[X]) : Commute (aeval X P) Y := by
  simpa using commute_aeval_of_commute h P Polynomial.X
private lemma commute_aeval_list_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {γ : Type*}
    {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V} (h : ∀ u ∈ L, Commute (f u) Y) :
    Commute (L.map fun u ↦ aeval (f u) (P u)).prod Y :=
  Commute.list_prod_left _ _ fun _ hy ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy; exact commute_aeval_left (h u hu) _
private lemma commute_aeval_list_right {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {γ : Type*}
    {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V} (h : ∀ u ∈ L, Commute Y (f u)) :
    Commute Y (L.map fun u ↦ aeval (f u) (P u)).prod := (commute_aeval_list_left fun u hu ↦ (h u hu).symm).symm
private lemma commute_aeval_list_list {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {γ : Type*}
    {L₁ L₂ : List γ} {f₁ f₂ : γ → Module.End ℂ V} {P₁ P₂ : γ → ℂ[X]} (h : ∀ u₁ ∈ L₁, ∀ u₂ ∈ L₂, Commute (f₁ u₁) (f₂ u₂)) :
    Commute (L₁.map fun u ↦ aeval (f₁ u) (P₁ u)).prod (L₂.map fun u ↦ aeval (f₂ u) (P₂ u)).prod :=
  Commute.list_prod_left _ _ fun _ hy ↦ Commute.list_prod_right _ _ fun _ hz ↦ by
    obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hy; obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hz; exact commute_aeval_of_commute (h u₁ hu₁ u₂ hu₂) _ _
private lemma mem_maxGenEigenspace_list_aeval {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {γ : Type*}
    (L : List γ) (f : γ → Module.End ℂ V) (c : γ → ℂ) (P : γ → ℂ[X]) (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y))
    {v : V} (hv : ∀ x ∈ L, v ∈ (f x).maxGenEigenspace (c x)) :
    v ∈ (L.map fun x ↦ aeval (f x) (P x)).prod.maxGenEigenspace (L.map fun x ↦ (P x).eval (c x)).prod := by
  have h := mem_maxGenEigenspace_list_prod (L.map fun x ↦ (aeval (f x) (P x), (P x).eval (c x)))
    (fun _ ha _ hb ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact commute_aeval_of_commute (hcomm x hx y hy) _ _)
    (fun _ ha ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact mem_maxGenEigenspace_aeval (hv x hx) (P x))
  rwa [List.map_map, Function.comp_def, List.map_map, Function.comp_def] at h
private lemma list_prod_eq_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) : ∃ g : R, (L.map f).prod = f u * g := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h; exact ⟨(t.map f).prod, rfl⟩
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      exact ⟨f a * g, by simp only [List.map_cons, List.prod_cons, hg, ← mul_assoc]; rw [(hcomm a (by simp) u (by simp [hu])).eq]⟩
private lemma list_prod_eq_right_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) : ∃ g : R, (L.map f).prod = g * f u := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h; exact ⟨(t.map f).prod, by simpa using (Commute.list_prod_right _ _ fun _ hy ↦ by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact hcomm u (by simp) z (by simp [hz])).eq⟩
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      exact ⟨f a * g, by simp [hg, mul_assoc]⟩
private def endPiAlgHom {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)] :
    (∀ i : Fin p, Module.End ℂ (V_F i)) →ₐ[ℂ] Module.End ℂ (∀ i : Fin p, V_F i) where
  toFun f := LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)
  map_one' := by ext v i; rfl
  map_mul' f g := by ext v i; rfl
  map_zero' := by ext v i; rfl
  map_add' f g := by ext v i; rfl
  commutes' c := by ext v i; rfl
private lemma fst_prod {A B : Type*} [Monoid A] [Monoid B] {γ : Type*} (L : List γ) (f : γ → A × B) :
    (L.map f).prod.1 = (L.map fun u ↦ (f u).1).prod := by induction L <;> simp [*]
private lemma snd_prod {A : Type*} {B : Fin p → Type*} [Monoid A] [∀ i, Monoid (B i)] {γ : Type*} (L : List γ)
    (f : γ → A × (∀ i : Fin p, B i)) (i : Fin p) : (L.map f).prod.2 i = (L.map fun u ↦ (f u).2 i).prod := by induction L <;> simp [*]
private lemma fst_pow {A B : Type*} [Monoid A] [Monoid B] (a : A) (b : B) (n : ℕ) : ((a, b) ^ n).1 = a ^ n := by
  induction n <;> simp [pow_succ, *]
private lemma snd_pow {A : Type*} {B : Fin p → Type*} [Monoid A] [∀ i, Monoid (B i)] (a : A) (b : ∀ i : Fin p, B i)
    (n : ℕ) (i : Fin p) : ((a, b) ^ n).2 i = b i ^ n := by induction n <;> simp [pow_succ, *]
private lemma fst_aeval {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (a : A) (b : B) (P : ℂ[X]) :
    (aeval (a, b) P).1 = aeval a P := by change AlgHom.fst ℂ A B _ = _; rw [← aeval_algHom_apply]; rfl
private lemma snd_aeval {A : Type*} {B : Fin p → Type*} [Ring A] [Algebra ℂ A] [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)]
    (a : A) (b : ∀ i : Fin p, B i) (P : ℂ[X]) (i : Fin p) : (aeval (a, b) P).2 i = aeval (b i) P := by
  change ((Pi.evalAlgHom ℂ B i).comp (AlgHom.snd ℂ A _)) _ = _; rw [← aeval_algHom_apply]; rfl

/-- Lifts a monomial twisted-trace identity for all `M ≥ r₀`, `M_aux u ≥ 1` (`u ∈ Ram`), and
`e : α → ℕ` on a `Nodup` list `T` to arbitrary polynomial factors `X ^ r₀ * P_v`, `X * P_aux u`,
and `P_T u`. -/
theorem twisted_trace_poly_lift (C : ℂ) (r₀ : ℕ) (Ram T : List α) (hRam : Ram.Nodup)
    (hT : T.Nodup) (I T_q₀_L U_v_L : Module.End ℂ V_L) (U_aux_L T_pick_L : α → Module.End ℂ V_L)
    (T_q₀_F U_v_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (U_aux_F T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (htrace : ∀ (M : ℕ), r₀ ≤ M → ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) →
      ∀ (e : α → ℕ),
        LinearMap.trace ℂ V_L
          (I ∘ₗ T_q₀_L ∘ₗ (U_v_L ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_pick_L u ^ e u).prod) =
        C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
          (T_q₀_F i ∘ₗ (U_v_F i ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_F i u ^ e u).prod))
    (P_v : ℂ[X]) (P_aux P_T : α → ℂ[X]) :
    LinearMap.trace ℂ V_L
      (I ∘ₗ T_q₀_L ∘ₗ aeval U_v_L (X ^ r₀ * P_v) ∘ₗ
        (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ
        (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod) =
    C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
      (T_q₀_F i ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ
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
  have h1 : ∀ M ≥ r₀, ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) →
      φ ((I ∘ₗ T_q₀_L ∘ₗ (U_v_L ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod,
          fun i ↦ T_q₀_F i ∘ₗ (U_v_F i ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod) *
        (T.map fun u ↦ aeval (T_pick_L u, fun i ↦ T_F i u) (X ^ 0 * P_T u)).prod * 1) = 0 := fun M hM M_aux hM_aux ↦
    map_mul_list_prod_aeval_eq_zero φ T hT (fun _ ↦ 0) (fun u ↦ (T_pick_L u, fun i ↦ T_F i u)) _ 1 (fun e _ ↦ by
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_one, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
        fst_prod, snd_prod, fst_pow, snd_pow, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      exact sub_eq_zero.mpr (htrace M hM M_aux hM_aux e)) P_T
  have h2 : ∀ M ≥ r₀, φ ((I ∘ₗ T_q₀_L ∘ₗ (U_v_L ^ M), fun i ↦ T_q₀_F i ∘ₗ (U_v_F i ^ M)) *
        (Ram.map fun u ↦ aeval (U_aux_L u, fun i ↦ U_aux_F i u) (X ^ 1 * P_aux u)).prod *
        ((T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod, fun i ↦ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)) = 0 :=
    fun M hM ↦ map_mul_list_prod_aeval_eq_zero φ Ram hRam (fun _ ↦ 1) (fun u ↦ (U_aux_L u, fun i ↦ U_aux_F i u)) _ _
      (fun M_aux hM_aux ↦ by
        simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, mul_one, Prod.fst_mul, Prod.snd_mul, fst_prod, snd_prod,
          fst_aeval, snd_aeval, pow_zero, one_mul, fst_pow, snd_pow, Pi.mul_apply, Module.End.mul_eq_comp,
          LinearMap.comp_assoc] using h1 M hM M_aux hM_aux) P_aux
  have h3 := map_mul_list_prod_aeval_eq_zero φ [()] (List.nodup_singleton ()) (fun _ ↦ r₀) (fun _ ↦ (U_v_L, U_v_F))
    (I ∘ₗ T_q₀_L, T_q₀_F) ((Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_pick_L u) (P_T u)).prod,
      fun i ↦ (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod)
    (fun e he ↦ by
      simpa only [φ, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, Prod.fst_mul, Prod.snd_mul, fst_prod, snd_prod, fst_aeval, snd_aeval, pow_one, fst_pow, snd_pow,
        Pi.mul_apply, Module.End.mul_eq_comp, LinearMap.comp_assoc] using h2 (e ()) (he () (by simp))) (fun _ ↦ P_v)
  simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Prod.fst_mul, Prod.snd_mul, fst_aeval, snd_aeval, Pi.mul_apply, Module.End.mul_eq_comp,
    LinearMap.comp_assoc] at h3
  exact sub_eq_zero.mp h3

/-- **Abstract twisted-trace elimination**: given commuting families on `V_L` and `V_F i`, a
permuting intertwiner `I` transitive on split fibers, a nonzero witness eigenform on `V_F i₀`,
plentiful good split primes `q₀` with `a_T q₀ ≠ 0`, and the twisted trace identity, produces a
nonzero simultaneous eigenvector on `V_L` matching `α_v` and `a_T` at all split places. -/
theorem exists_twisted_trace_joint_eigenvector (Ram : List α) (hRam : Ram.Nodup)
    (Split : Set α) (Off : Set β) (below : β → α) (π : β ≃ β)
    (hπ_Off : ∀ w, w ∈ Off ↔ π w ∈ Off)
    (hπ_trans : ∀ w₁ w₂, below w₁ = below w₂ → below w₁ ∈ Split → ∃ m : ℕ, π^[m] w₁ = w₂)
    (hSplit_lift : ∀ u ∈ Split, ∃ w ∈ Off, below w = u)
    (U_v_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (U_aux_F T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (hF_v_aux : ∀ i, ∀ u ∈ Ram, Commute (U_v_F i) (U_aux_F i u))
    (hF_v_T : ∀ i, ∀ u ∈ Split, Commute (U_v_F i) (T_F i u))
    (hF_aux_aux : ∀ i, ∀ u₁ ∈ Ram, ∀ u₂ ∈ Ram, Commute (U_aux_F i u₁) (U_aux_F i u₂))
    (hF_aux_T : ∀ i, ∀ u₁ ∈ Ram, ∀ u₂ ∈ Split, Commute (U_aux_F i u₁) (T_F i u₂))
    (hF_T_T : ∀ i, ∀ u₁ ∈ Split, ∀ u₂ ∈ Split, Commute (T_F i u₁) (T_F i u₂))
    (U_v_L : Module.End ℂ V_L) (U_aux_L : α → Module.End ℂ V_L) (T_L : β → Module.End ℂ V_L)
    (hL_v_aux : ∀ u ∈ Ram, Commute U_v_L (U_aux_L u))
    (hL_v_T : ∀ w ∈ Off, Commute U_v_L (T_L w))
    (hL_aux_aux : ∀ u₁ ∈ Ram, ∀ u₂ ∈ Ram, Commute (U_aux_L u₁) (U_aux_L u₂))
    (hL_aux_T : ∀ u ∈ Ram, ∀ w ∈ Off, Commute (U_aux_L u) (T_L w))
    (hL_T_T : ∀ w₁ ∈ Off, ∀ w₂ ∈ Off, Commute (T_L w₁) (T_L w₂))
    (I : Module.End ℂ V_L)
    (hI_v : I ∘ₗ U_v_L = U_v_L ∘ₗ I)
    (hI_aux : ∀ u ∈ Ram, I ∘ₗ U_aux_L u = U_aux_L u ∘ₗ I)
    (hI_T : ∀ w ∈ Off, I ∘ₗ T_L w = T_L (π w) ∘ₗ I)
    (α_v : ℂ) (hα_v : α_v ≠ 0) (lam_aux : α → ℂ) (hlam_aux : ∀ u ∈ Ram, lam_aux u ≠ 0)
    (a_T : α → ℂ) (i₀ : Fin p) (f₀ : V_F i₀) (hf₀_ne : f₀ ≠ 0)
    (hf₀_v : U_v_F i₀ f₀ = α_v • f₀)
    (hf₀_aux : ∀ u ∈ Ram, U_aux_F i₀ u f₀ = lam_aux u • f₀)
    (hf₀_T : ∀ u ∈ Split, T_F i₀ u f₀ = a_T u • f₀)
    (hgood : ∀ s : Finset α, ∃ q₀ ∈ Split, q₀ ∉ s ∧ a_T q₀ ≠ 0 ∧ ∃ w₀ ∈ Off, below w₀ = q₀)
    (C : ℂ) (hC : C ≠ 0) (r₀ : ℕ)
    (htrace : ∀ q₀ ∈ Split, ∀ w₀ ∈ Off, below w₀ = q₀ →
      ∀ (M : ℕ), r₀ ≤ M → ∀ (M_aux : α → ℕ), (∀ u ∈ Ram, 1 ≤ M_aux u) →
      ∀ (T : List α) (w_pick : α → β), (∀ u ∈ T, u ∈ Split ∧ u ≠ q₀ ∧ w_pick u ∈ Off ∧
        below (w_pick u) = u) → ∀ (e : α → ℕ),
        LinearMap.trace ℂ V_L
          (I ∘ₗ T_L w₀ ∘ₗ (U_v_L ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_L u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_L (w_pick u) ^ e u).prod) =
        C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
          (T_F i q₀ ∘ₗ (U_v_F i ^ M) ∘ₗ (Ram.map fun u ↦ U_aux_F i u ^ M_aux u).prod ∘ₗ
            (T.map fun u ↦ T_F i u ^ e u).prod)) :
    ∃ (v_L : V_L) (a_L : β → ℂ), v_L ≠ 0 ∧ U_v_L v_L = α_v • v_L ∧
      (∀ w ∈ Off, T_L w v_L = a_L w • v_L) ∧ (∀ w ∈ Off, below w ∈ Split → a_L w = a_T (below w)) := by
  have _ : True := (fun (_ : DecidableEq α) _ _ ↦ trivial) inferInstance hL_aux_aux hI_aux
  let _inst := Classical.propDecidable; obtain ⟨_, _, _, _, w_init, _, _⟩ := hgood ∅
  let w_pick (u : α) : β := if hu : u ∈ Split then (hSplit_lift u hu).choose else w_init
  have hw_pick : ∀ {u}, u ∈ Split → w_pick u ∈ Off ∧ below (w_pick u) = u := fun hu ↦ by
    simp only [w_pick, hu, ↓reduceDIte]; exact (hSplit_lift _ hu).choose_spec
  let κ_L := Unit ⊕ {w : β // w ∈ Off}; let X_L : κ_L → Module.End ℂ V_L := Sum.elim (fun _ ↦ U_v_L) (fun w ↦ T_L w.1)
  have hX_L : ∀ i j, Commute (X_L i) (X_L j) := by
    rintro (_ | w₁) (_ | w₂); exacts [Commute.refl _, hL_v_T w₂.1 w₂.2, (hL_v_T w₁.1 w₁.2).symm, hL_T_T w₁.1 w₁.2 w₂.1 w₂.2]
  obtain ⟨S_L, hS_mem, hS_indep, hS_top⟩ := exists_finset_maxGenEigenspace_decomp X_L hX_L
  let π_Off : {w : β // w ∈ Off} ≃ {w : β // w ∈ Off} :=
    ⟨fun w ↦ ⟨π w.1, (hπ_Off w.1).mp w.2⟩, fun w ↦ ⟨π.symm w.1, (hπ_Off (π.symm w.1)).mpr (by simp [w.2])⟩,
     fun w ↦ Subtype.ext (π.left_inv w.1), fun w ↦ Subtype.ext (π.right_inv w.1)⟩
  let π_κ : κ_L ≃ κ_L := Equiv.sumCongr (Equiv.refl Unit) π_Off
  have hπ_Off_iter : ∀ (m : ℕ) (w : {w : β // w ∈ Off}), (π_Off^[m] w).1 = π^[m] w.1 := fun m w ↦ by
    induction m generalizing w with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply, ih]; rfl
  have hI_L : ∀ i, I ∘ₗ X_L i = X_L (π_κ i) ∘ₗ I := by rintro (_ | w); exacts [hI_v, hI_T w.1 w.2]
  by_contra hno; let S_fix := S_L.filter fun χ ↦ ∀ i, χ (π_κ i) = χ i
  have hχ_elim : ∀ χ ∈ S_fix, χ (Sum.inl ()) ≠ α_v ∨ ∃ u : α, ∃ hu : u ∈ Split, χ (Sum.inr ⟨w_pick u, (hw_pick hu).1⟩) ≠ a_T u := by
    intro χ hχ; obtain ⟨v, hvE, hv_ne, hv_eig⟩ := exists_common_eigenvector X_L hX_L _ ((hS_mem χ).mp (Finset.mem_filter.mp hχ).1)
      fun i v hv ↦ mem_iInf_sub.mpr fun j ↦ Module.End.mapsTo_maxGenEigenspace_of_comm (hX_L j i) (χ j) (mem_iInf_sub.mp hv j)
    have hv_eq : ∀ i, X_L i v = χ i • v := fun i ↦ by
      obtain ⟨c, hc⟩ := hv_eig i
      have hci : c = χ i := by by_contra hne; exact hv_ne (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace (X_L i) hne ⊤ ⊤) v
        (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hc)) (mem_iInf_sub.mp hvE i))
      rw [hc, hci]
    by_contra hcontra; push Not at hcontra; obtain ⟨hα, haT⟩ := hcontra
    have hχ_iter : ∀ (m : ℕ) (w : {w : β // w ∈ Off}), χ (Sum.inr (π_Off^[m] w)) = χ (Sum.inr w) := fun m w ↦ by
      induction m generalizing w with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply, ih]; exact (Finset.mem_filter.mp hχ).2 (Sum.inr w)
    refine hno ⟨v, fun w ↦ if hw : w ∈ Off then χ (Sum.inr ⟨w, hw⟩) else 0, hv_ne, by simpa [X_L, hα] using hv_eq (Sum.inl ()),
      fun w hw ↦ by simpa [X_L, hw] using hv_eq (Sum.inr ⟨w, hw⟩), fun w hw hwS ↦ ?_⟩
    obtain ⟨m, hm⟩ := hπ_trans w (w_pick (below w)) (hw_pick hwS).2.symm hwS; simp only [hw, ↓reduceDIte]
    rw [← hχ_iter m ⟨w, hw⟩, show π_Off^[m] ⟨w, hw⟩ = ⟨w_pick (below w), (hw_pick hwS).1⟩ from Subtype.ext (by rw [hπ_Off_iter, hm]), haT (below w) hwS]
  let N_L := Module.finrank ℂ V_L; let S_fix_v := S_fix.filter fun χ ↦ χ (Sum.inl ()) ≠ α_v; let S_fix_T := S_fix \ S_fix_v
  let P_v_L : ℂ[X] := ∏ χ ∈ S_fix_v, (X - Polynomial.C (χ (Sum.inl ()))) ^ N_L
  have hprod_eval : ∀ {S : Finset (κ_L → ℂ)} {f : (κ_L → ℂ) → ℂ} {c : ℂ}, (∀ χ ∈ S, f χ ≠ c) →
      (∏ χ ∈ S, (X - Polynomial.C (f χ)) ^ N_L).eval c ≠ 0 := fun h ↦ by
    simp only [eval_prod, Finset.prod_ne_zero_iff, eval_pow, eval_sub, eval_X, eval_C]; exact fun χ hχ ↦ pow_ne_zero _ (sub_ne_zero.mpr (h χ hχ).symm)
  have hP_v_L_eval : P_v_L.eval α_v ≠ 0 := hprod_eval fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
  have hu_ex : ∀ χ ∈ S_fix_T, ∃ u : α, ∃ hu : u ∈ Split, χ (Sum.inr ⟨w_pick u, (hw_pick hu).1⟩) ≠ a_T u := fun χ hχ ↦
    (hχ_elim χ (Finset.sdiff_subset hχ)).resolve_left (by have h1 := (Finset.mem_sdiff.mp hχ).1; have h2 := (Finset.mem_sdiff.mp hχ).2; simpa [S_fix_v, h1] using h2)
  let s_L : Finset α := S_fix_T.attach.image fun χ ↦ (hu_ex χ.1 χ.2).choose
  have hs_L_Split : ∀ u ∈ s_L, u ∈ Split := fun u hu ↦ by obtain ⟨χ, -, rfl⟩ := Finset.mem_image.mp hu; exact (hu_ex χ.1 χ.2).choose_spec.1
  let P_T_L (u : α) : ℂ[X] := if hu : u ∈ Split then
    ∏ χ ∈ S_fix.filter (fun χ ↦ χ (Sum.inr ⟨w_pick u, (hw_pick hu).1⟩) ≠ a_T u), (X - Polynomial.C (χ (Sum.inr ⟨w_pick u, (hw_pick hu).1⟩))) ^ N_L else 1
  have hP_T_L_eval : ∀ u, (P_T_L u).eval (a_T u) ≠ 0 := fun u ↦ by
    by_cases hu : u ∈ Split; · simp only [P_T_L, hu, ↓reduceDIte]; exact hprod_eval fun χ hχ ↦ (Finset.mem_filter.mp hχ).2
    · simp [P_T_L, hu]
  have hprod_annih : ∀ {S : Finset (κ_L → ℂ)} {χ₀ : κ_L → ℂ} (_ : χ₀ ∈ S) {k : κ_L} {v : V_L},
      v ∈ (X_L k).maxGenEigenspace (χ₀ k) → aeval (X_L k) (∏ χ ∈ S, (X - Polynomial.C (χ k)) ^ N_L) v = 0 := by
    intro S χ₀ hχ₀ k v hv; obtain ⟨Q, hQ⟩ := Finset.dvd_prod_of_mem (fun χ ↦ (X - Polynomial.C (χ k)) ^ N_L) hχ₀
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat] at hv
    rw [show (∏ χ ∈ S, (X - Polynomial.C (χ k)) ^ N_L) = Q * (X - Polynomial.C (χ₀ k)) ^ N_L by simpa [mul_comm] using hQ,
      map_mul, mul_apply_eq_comp]; simpa [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using congr_arg (aeval (X_L k) Q) hv
  obtain ⟨P_v_F, hP_v_F_eval, hP_v_F_range⟩ := exists_poly_common_maxGenEigenspace U_v_F α_v
  have haux_ex : ∀ u : α, ∃ P : ℂ[X], P.eval (lam_aux u) ≠ 0 ∧ ∀ i v, aeval (U_aux_F i u) P v ∈ (U_aux_F i u).maxGenEigenspace (lam_aux u) :=
    fun u ↦ exists_poly_common_maxGenEigenspace (fun i ↦ U_aux_F i u) (lam_aux u)
  let P_aux (u : α) := (haux_ex u).choose; let κ_F := {u : α // u ∈ Split}; let T_F_pi (u : κ_F) := endPiAlgHom (fun i ↦ T_F i u.1)
  obtain ⟨s_F_sub, g_F, hg_eval, hg_one, hg_range⟩ := exists_finset_polys_range_le_iInf_maxGenEigenspace T_F_pi (fun u : κ_F ↦ a_T u.1)
  let s_F : Finset α := s_F_sub.image Subtype.val
  have hs_F_Split : ∀ u ∈ s_F, u ∈ Split := fun u hu ↦ by obtain ⟨⟨u, huS⟩, -, rfl⟩ := Finset.mem_image.mp hu; exact huS
  let P_T_F (u : α) : ℂ[X] := if hu : u ∈ Split then g_F ⟨u, hu⟩ else 1
  have hP_T_F_eval : ∀ u, (P_T_F u).eval (a_T u) ≠ 0 := fun u ↦ by
    by_cases hu : u ∈ Split; · by_cases hmem : (⟨u, hu⟩ : κ_F) ∈ s_F_sub <;> [simpa [P_T_F, hu] using hg_eval ⟨u, hu⟩ hmem; simp [P_T_F, hu, hg_one ⟨u, hu⟩ hmem]]
    · simp [P_T_F, hu]
  obtain ⟨q₀, hq₀_Split, hq₀_not, ha_q₀, w₀, hw₀_Off, hw₀_below⟩ := hgood (s_L ∪ s_F); let T : List α := (s_L ∪ s_F).toList
  have hT_mem : ∀ u ∈ T, u ∈ Split ∧ u ≠ q₀ ∧ w_pick u ∈ Off ∧ below (w_pick u) = u := fun u hu ↦ by
    have hus := Finset.mem_toList.mp hu; have huS := (Finset.mem_union.mp hus).elim (hs_L_Split u) (hs_F_Split u)
    exact ⟨huS, fun h ↦ hq₀_not (h ▸ hus), (hw_pick huS).1, (hw_pick huS).2⟩
  let P_v := P_v_L * P_v_F; let P_T (u : α) := P_T_L u * P_T_F u
  have hpoly := twisted_trace_poly_lift C r₀ Ram T hRam (s_L ∪ s_F).nodup_toList I (T_L w₀) U_v_L U_aux_L (fun u ↦ T_L (w_pick u))
    (fun i ↦ T_F i q₀) U_v_F U_aux_F T_F (fun M hM M_aux hM_aux e ↦ htrace q₀ hq₀_Split w₀ hw₀_Off hw₀_below M hM M_aux hM_aux T w_pick hT_mem e) P_v P_aux P_T
  let A_L : Module.End ℂ V_L := T_L w₀ ∘ₗ aeval U_v_L (X ^ r₀ * P_v) ∘ₗ
    (Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod
  have hA_L_comm : ∀ x : κ_L, Commute A_L (X_L x) := fun x ↦
    (((by cases x with | inl _ => exact (hL_v_T w₀ hw₀_Off).symm | inr w => exact hL_T_T w₀ hw₀_Off w.1 w.2 : Commute (T_L w₀) _).mul_left
      (commute_aeval_left (by cases x with | inl _ => exact Commute.refl _ | inr w => exact hL_v_T w.1 w.2) _)).mul_left
      (commute_aeval_list_left fun u hu ↦ by cases x with | inl _ => exact (hL_v_aux u hu).symm | inr w => exact hL_aux_T u hu w.1 w.2)).mul_left
      (commute_aeval_list_left fun u hu ↦ by cases x with | inl _ => exact (hL_v_T _ (hT_mem u hu).2.2.1).symm | inr w => exact hL_T_T _ (hT_mem u hu).2.2.1 w.1 w.2)
  have hLHS : LinearMap.trace ℂ V_L (I ∘ₗ A_L) = 0 := by
    refine trace_comp_eq_zero_of_perm X_L S_L hS_mem hS_indep hS_top π_κ I A_L hI_L hA_L_comm ?_
    intro χ hχS hχπ v hv; have hχ : χ ∈ S_fix := Finset.mem_filter.mpr ⟨hχS, hχπ⟩
    by_cases hv_case : χ (Sum.inl ()) ≠ α_v
    · have hv0 : aeval U_v_L P_v_L v = 0 := hprod_annih (Finset.mem_filter.mpr ⟨hχ, hv_case⟩ : χ ∈ S_fix_v) (mem_iInf_sub.mp hv (Sum.inl ()))
      have hcomm_RT : Commute (aeval U_v_L P_v_L) ((Ram.map fun u ↦ aeval (U_aux_L u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_L (w_pick u)) (P_T u)).prod) :=
        Commute.mul_right (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_v_aux u hu) _) (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hL_v_T _ (hT_mem u hu).2.2.1) _)
      have hPv_fac : aeval U_v_L (X ^ r₀ * P_v) = aeval U_v_L (X ^ r₀ * P_v_F) ∘ₗ aeval U_v_L P_v_L := by rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v]; ring
      dsimp only [A_L]; rw [hPv_fac, LinearMap.comp_assoc, ← Module.End.mul_eq_comp (aeval U_v_L P_v_L), hcomm_RT.eq]; simp [Module.End.mul_eq_comp, hv0]
    · have hχT : χ ∈ S_fix_T := Finset.mem_sdiff.mpr ⟨hχ, by simp [S_fix_v, hv_case]⟩
      let u := (hu_ex χ hχT).choose; have huS : u ∈ Split := (hu_ex χ hχT).choose_spec.1
      have hu_T : u ∈ T := Finset.mem_toList.mpr (Finset.mem_union_left s_F (Finset.mem_image_of_mem (fun χ : S_fix_T ↦ (hu_ex χ.1 χ.2).choose) (Finset.mem_attach _ ⟨χ, hχT⟩)))
      have hv0 : aeval (T_L (w_pick u)) (P_T_L u) v = 0 := by
        simpa [P_T_L, huS, X_L] using hprod_annih (Finset.mem_filter.mpr ⟨hχ, (hu_ex χ hχT).choose_spec.2⟩ :
          χ ∈ S_fix.filter (fun χ ↦ χ (Sum.inr ⟨w_pick u, (hw_pick huS).1⟩) ≠ a_T u)) (mem_iInf_sub.mp hv (Sum.inr ⟨w_pick u, (hw_pick huS).1⟩))
      obtain ⟨g, hg⟩ := list_prod_eq_right_mul_of_mem T (fun x ↦ aeval (T_L (w_pick x)) (P_T x))
        (fun x hx y hy ↦ commute_aeval_of_commute (hL_T_T _ (hT_mem x hx).2.2.1 _ (hT_mem y hy).2.2.1) _ _) hu_T
      have hPT_fac : aeval (T_L (w_pick u)) (P_T u) = aeval (T_L (w_pick u)) (P_T_F u) ∘ₗ aeval (T_L (w_pick u)) (P_T_L u) := by rw [← Module.End.mul_eq_comp, ← map_mul, mul_comm (P_T_F u)]
      dsimp only [A_L]; rw [hg, Module.End.mul_eq_comp, hPT_fac]; simp [hv0]
  let A_F (i : Fin p) := T_F i q₀ ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v) ∘ₗ (Ram.map fun u ↦ aeval (U_aux_F i u) (X * P_aux u)).prod ∘ₗ (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod
  let E (i : Fin p) : Submodule ℂ (V_F i) := (U_v_F i).maxGenEigenspace α_v ⊓ (⨅ u ∈ Ram, (U_aux_F i u).maxGenEigenspace (lam_aux u)) ⊓ (⨅ u ∈ Split, (T_F i u).maxGenEigenspace (a_T u))
  let s : ℂ := a_T q₀ * (α_v ^ r₀ * P_v.eval α_v) * (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod * (T.map fun u ↦ (P_T u).eval (a_T u)).prod
  have hRHS_i : ∀ i : Fin p, LinearMap.trace ℂ (V_F i) (A_F i) = s * (Module.finrank ℂ (E i) : ℂ) := fun i ↦ by
    refine trace_eq_mul_finrank_of_forall_mem (E i) (A_F i) s (fun v ↦ ?_) (fun v hv ↦ ?_)
    · refine Submodule.mem_inf.mpr ⟨Submodule.mem_inf.mpr ⟨?_, mem_biInf_sub.mpr fun u hu ↦ ?_⟩, mem_biInf_sub.mpr fun u₀ hu₀ ↦ ?_⟩
      · have hPv_fac : aeval (U_v_F i) (X ^ r₀ * P_v) = aeval (U_v_F i) P_v_F ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v_L) := by rw [← Module.End.mul_eq_comp, ← map_mul]; congr 1; dsimp only [P_v]; ring
        dsimp only [A_F]; rw [hPv_fac]; exact Module.End.mapsTo_maxGenEigenspace_of_comm (hF_v_T i q₀ hq₀_Split) α_v (hP_v_F_range i _)
      · obtain ⟨g, hg⟩ := list_prod_eq_mul_of_mem Ram (fun x ↦ aeval (U_aux_F i x) (X * P_aux x)) (fun x hx y hy ↦ commute_aeval_of_commute (hF_aux_aux i x hx y hy) _ _) hu
        have hPaux_fac : aeval (U_aux_F i u) (X * P_aux u) = aeval (U_aux_F i u) (P_aux u) ∘ₗ U_aux_F i u := by rw [mul_comm Polynomial.X, map_mul, aeval_X]; rfl
        have hcomm : Commute (U_aux_F i u) (T_F i q₀ ∘ₗ aeval (U_v_F i) (X ^ r₀ * P_v)) := Commute.mul_right (hF_aux_T i u hu q₀ hq₀_Split) (commute_aeval_left (hF_v_aux i u hu) _).symm
        dsimp only [A_F]; rw [hg, hPaux_fac]; exact Module.End.mapsTo_maxGenEigenspace_of_comm hcomm (lam_aux u) ((haux_ex u).choose_spec.2 i _)
      · let Y := (T.map fun u ↦ aeval (T_F i u) (P_T u)).prod v; let v_pi : ∀ j, V_F j := Pi.single i Y
        have hv_pi : v_pi ∈ ⨅ u : κ_F, (T_F_pi u).maxGenEigenspace (a_T u.1) := hg_range v_pi fun u hu_sub ↦ by
          have hu_T : u.1 ∈ T := Finset.mem_toList.mpr (Finset.mem_union_right s_L (Finset.mem_image_of_mem Subtype.val hu_sub))
          obtain ⟨g, hg⟩ := list_prod_eq_mul_of_mem T (fun x ↦ aeval (T_F i x) (P_T x)) (fun x hx y hy ↦ commute_aeval_of_commute (hF_T_T i x (hT_mem x hx).1 y (hT_mem y hy).1) _ _) hu_T
          have hPT_fac : aeval (T_F i u.1) (P_T u.1) = aeval (T_F i u.1) (g_F u) ∘ₗ aeval (T_F i u.1) (P_T_L u.1) := by rw [← Module.End.mul_eq_comp, ← map_mul]; simp [P_T, P_T_F, u.2, mul_comm]
          have h1 : aeval (T_F_pi u) (g_F u) = endPiAlgHom (fun j ↦ aeval (T_F j u.1) (g_F u)) := by
            dsimp only [T_F_pi]; rw [aeval_algHom_apply]; congr 1; funext j; exact (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun i ↦ Module.End ℂ (V_F i)) j) (fun i ↦ T_F i u.1) (g_F u)).symm
          refine ⟨Pi.single i ((aeval (T_F i u.1) (P_T_L u.1) ∘ₗ g) v), by
            rw [h1]; ext j; by_cases hj : j = i <;> [(subst hj; simp [endPiAlgHom, v_pi, Y, hg, hPT_fac]); simp [endPiAlgHom, v_pi, hj]]⟩
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (mem_iInf_sub.mp hv_pi ⟨u₀, hu₀⟩)
        have hY : Y ∈ (T_F i u₀).maxGenEigenspace (a_T u₀) := (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, by
          have hsub : T_F_pi ⟨u₀, hu₀⟩ - a_T u₀ • (1 : Module.End ℂ (∀ j, V_F j)) = endPiAlgHom (fun j ↦ T_F j u₀ - a_T u₀ • 1) := by ext w j; simp [T_F_pi, endPiAlgHom]
          have hk_i := congr_fun hk i; rw [hsub, ← map_pow] at hk_i; simpa [endPiAlgHom, v_pi] using hk_i⟩
        exact Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.mul_right (hF_T_T i u₀ hu₀ q₀ hq₀_Split)
          (Commute.mul_right (commute_aeval_left (hF_v_T i u₀ hu₀) _).symm (commute_aeval_list_right fun x hx ↦ (hF_aux_T i x hx u₀ hu₀).symm))) (a_T u₀) hY
    · have hv_v : v ∈ (aeval (U_v_F i) (X ^ r₀ * P_v)).maxGenEigenspace (α_v ^ r₀ * P_v.eval α_v) := by
        have h := mem_maxGenEigenspace_aeval hv.1.1 (X ^ r₀ * P_v); rwa [eval_mul, eval_pow, eval_X] at h
      have hv_aux := mem_maxGenEigenspace_list_aeval Ram (U_aux_F i) lam_aux (fun u ↦ X * P_aux u) (hF_aux_aux i) (fun u hu ↦ mem_biInf_sub.mp hv.1.2 u hu)
      simp only [eval_mul, eval_X] at hv_aux
      have hv_T := mem_maxGenEigenspace_list_aeval T (T_F i) a_T P_T (fun x hx y hy ↦ hF_T_T i x (hT_mem x hx).1 y (hT_mem y hy).1) (fun u hu ↦ mem_biInf_sub.mp hv.2 u (hT_mem u hu).1)
      have hv_all := mem_maxGenEigenspace_mul (Commute.mul_right (commute_aeval_left (hF_v_T i q₀ hq₀_Split) _).symm
          (Commute.mul_right (commute_aeval_list_right fun u hu ↦ (hF_aux_T i u hu q₀ hq₀_Split).symm) (commute_aeval_list_right fun u hu ↦ (hF_T_T i u (hT_mem u hu).1 q₀ hq₀_Split).symm)))
        (mem_biInf_sub.mp hv.2 q₀ hq₀_Split) (mem_maxGenEigenspace_mul (Commute.mul_left (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hF_v_T i u (hT_mem u hu).1) _)
          (commute_aeval_list_list fun u₁ hu₁ u₂ hu₂ ↦ hF_aux_T i u₁ hu₁ u₂ (hT_mem u₂ hu₂).1))
          (mem_maxGenEigenspace_mul (commute_aeval_list_right fun u hu ↦ commute_aeval_left (hF_v_aux i u hu) _) hv_v hv_aux) hv_T)
      have hs_eq : a_T q₀ * (α_v ^ r₀ * P_v.eval α_v * (Ram.map fun u ↦ lam_aux u * (P_aux u).eval (lam_aux u)).prod * (T.map fun u ↦ (P_T u).eval (a_T u)).prod) = s := by dsimp only [s]; ring
      simp only [Module.End.mul_eq_comp, hs_eq] at hv_all; exact (Module.End.mem_maxGenEigenspace _ _ _).mp hv_all
  have hs_ne : s ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ha_q₀ (mul_ne_zero (pow_ne_zero _ hα_v) (by simp [P_v, hP_v_L_eval, hP_v_F_eval]))) ?_) ?_
    · intro h; obtain ⟨u, hu, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h); exact mul_ne_zero (hlam_aux u hu) ((haux_ex u).choose_spec.1) hu0
    · intro h; obtain ⟨u, _, hu0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h); exact mul_ne_zero (hP_T_L_eval u) (hP_T_F_eval u) (by simpa [P_T] using hu0)
  have hf₀_mem : f₀ ∈ E i₀ := ⟨⟨Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr hf₀_v),
    mem_biInf_sub.mpr fun u hu ↦ Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hf₀_aux u hu))⟩,
    mem_biInf_sub.mpr fun u hu ↦ Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (hf₀_T u hu))⟩
  have hdim_ne : (∑ i : Fin p, (Module.finrank ℂ (E i) : ℂ)) ≠ 0 := by
    have hnt : Nontrivial (E i₀) := ⟨⟨⟨f₀, hf₀_mem⟩, 0, by simp [hf₀_ne]⟩⟩
    exact_mod_cast (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨i₀, Finset.mem_univ _, Module.finrank_pos_iff.mpr hnt⟩).ne'
  have hRHS_sum : C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i) (A_F i) = C * s * ∑ i : Fin p, (Module.finrank ℂ (E i) : ℂ) := by simp_rw [hRHS_i, ← Finset.mul_sum]; ring
  exact (hRHS_sum ▸ mul_ne_zero (mul_ne_zero hC hs_ne) hdim_ne) (hpoly.symm.trans hLHS)

end TwistedElim

end Lib.HilbertGalois.BaseChange
