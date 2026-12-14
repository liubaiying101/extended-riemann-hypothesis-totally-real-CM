module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeLinAlg
import Lib.HilbertGalois.BaseChange.GenEigenspaceTrace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Shared linear algebra for twisted-trace elimination

Pure `ℂ`-linear algebra shared by the `q₀`-regularized (`CyclicBaseChangeElim`) and
`U_{v₀}`-regularized (`V0CyclicBaseChangeElim`, `V0CyclicBaseChangeElimRhs`) twisted-trace
elimination arguments:
* Commutation, list-product factorization, and generalized-eigenspace membership helpers;
* `endPiAlgHom`: the diagonal algebra homomorphism `(∀ i, End ℂ (V_F i)) →ₐ[ℂ] End ℂ (∀ i, V_F i)`
  with `@[simp] endPiAlgHom_apply`, `aeval_endPiAlgHom`, `endPiAlgHom_sub_smul`, and the
  single-summand generalized-eigenspace criterion `mem_maxGenEigenspace_of_endPiAlgHom_range`;
* `twistedTraceDefect`: the named `ℂ`-linear defect `Tr(z.1) - C * ∑ i, Tr(z.2 i)`;
* `trace_identity_poly_lift`: generic polynomial lift of a monomial twisted-trace identity over any
  `Nodup` list of operator indices with arbitrary lower bounds `m u`.
-/

public section

noncomputable section

open Module Polynomial

namespace Lib.HilbertGalois.BaseChange

section TwistedTraceAlgebra

/-- Membership in a bounded infimum of submodules. -/
lemma mem_biInf_sub {κ V : Type*} [AddCommGroup V] [Module ℂ V]
    {P : κ → Prop} {M : κ → Submodule ℂ V} {x : V} :
    x ∈ ⨅ (i) (_ : P i), M i ↔ ∀ i, P i → x ∈ M i := by
  simp only [Submodule.mem_iInf]

/-- A polynomial in `X` commutes with any endomorphism `Y` that commutes with `X`. -/
lemma commute_aeval_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y : Module.End ℂ V} (h : Commute X Y) (P : ℂ[X]) : Commute (aeval X P) Y := by
  simpa only [aeval_X] using commute_aeval_of_commute h P Polynomial.X

/-- A list product of polynomials in operators commuting with `Y` commutes with `Y` on the left. -/
lemma commute_aeval_list_left {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V}
    (h : ∀ u ∈ L, Commute (f u) Y) :
    Commute (L.map fun u ↦ aeval (f u) (P u)).prod Y :=
  Commute.list_prod_left _ _ fun _ hy ↦ by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    exact commute_aeval_left (h u hu) _

/-- A list product of polynomials in operators commuting with `Y` commutes with `Y` on the right. -/
lemma commute_aeval_list_right {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L : List γ} {f : γ → Module.End ℂ V} {P : γ → ℂ[X]} {Y : Module.End ℂ V}
    (h : ∀ u ∈ L, Commute Y (f u)) :
    Commute Y (L.map fun u ↦ aeval (f u) (P u)).prod :=
  (commute_aeval_list_left fun u hu ↦ (h u hu).symm).symm

/-- Two list products of polynomials in pairwise commuting families commute. -/
lemma commute_aeval_list_list {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {γ : Type*} {L₁ L₂ : List γ} {f₁ f₂ : γ → Module.End ℂ V} {P₁ P₂ : γ → ℂ[X]}
    (h : ∀ u₁ ∈ L₁, ∀ u₂ ∈ L₂, Commute (f₁ u₁) (f₂ u₂)) :
    Commute (L₁.map fun u ↦ aeval (f₁ u) (P₁ u)).prod
      (L₂.map fun u ↦ aeval (f₂ u) (P₂ u)).prod :=
  Commute.list_prod_left _ _ fun _ hy ↦ Commute.list_prod_right _ _ fun _ hz ↦ by
    obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hy
    obtain ⟨u₂, hu₂, rfl⟩ := List.mem_map.mp hz
    exact commute_aeval_of_commute (h u₁ hu₁ u₂ hu₂) _ _

/-- A common generalized eigenvector for a pairwise commuting family `f` along `L` is a generalized
eigenvector for the product `∏_{x ∈ L} (P x)(f x)` with eigenvalue `∏_{x ∈ L} (P x).eval (c x)`. -/
lemma mem_maxGenEigenspace_list_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {γ : Type*} (L : List γ) (f : γ → Module.End ℂ V) (c : γ → ℂ)
    (P : γ → ℂ[X]) (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y))
    {v : V} (hv : ∀ x ∈ L, v ∈ (f x).maxGenEigenspace (c x)) :
    v ∈ (L.map fun x ↦ aeval (f x) (P x)).prod.maxGenEigenspace
      (L.map fun x ↦ (P x).eval (c x)).prod := by
  have h := mem_maxGenEigenspace_list_prod
    (L.map fun x ↦ (aeval (f x) (P x), (P x).eval (c x)))
    (fun _ ha _ hb ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      exact commute_aeval_of_commute (hcomm x hx y hy) _ _)
    (fun _ ha ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact mem_maxGenEigenspace_aeval (hv x hx) (P x))
  rwa [List.map_map, Function.comp_def, List.map_map, Function.comp_def] at h

/-- Factor out `f u` on the left of a pairwise commuting list product. -/
lemma list_prod_eq_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) :
    ∃ g : R, (L.map f).prod = f u * g := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h
      exact ⟨(t.map f).prod, rfl⟩
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      refine ⟨f a * g, ?_⟩
      simp only [List.map_cons, List.prod_cons, hg, ← mul_assoc]
      rw [(hcomm a (by simp) u (by simp [hu])).eq]

/-- Factor out `f u` on the right of a pairwise commuting list product. -/
lemma list_prod_eq_right_mul_of_mem {R : Type*} [Monoid R] {γ : Type*} (L : List γ) (f : γ → R)
    (hcomm : ∀ x ∈ L, ∀ y ∈ L, Commute (f x) (f y)) {u : γ} (hu : u ∈ L) :
    ∃ g : R, (L.map f).prod = g * f u := by
  induction L with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.mp hu with h | hu
    · subst h
      refine ⟨(t.map f).prod, ?_⟩
      simpa only [List.map_cons, List.prod_cons] using
        (Commute.list_prod_right _ _ fun _ hy ↦ by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          exact hcomm u (by simp) z (by simp [hz])).eq
    · obtain ⟨g, hg⟩ := ih (fun x hx y hy ↦ hcomm x (by simp [hx]) y (by simp [hy])) hu
      exact ⟨f a * g, by simp only [List.map_cons, List.prod_cons, hg, mul_assoc]⟩

/-- Concatenating two `Nodup` lists injected into the two summands of `γ₁ ⊕ γ₂` is `Nodup`. -/
lemma nodup_append_sum {γ₁ γ₂ : Type*} {L₁ : List γ₁} {L₂ : List γ₂}
    (h₁ : L₁.Nodup) (h₂ : L₂.Nodup) :
    (L₁.map Sum.inl ++ L₂.map Sum.inr).Nodup :=
  List.nodup_append.mpr
    ⟨h₁.map Sum.inl_injective, h₂.map Sum.inr_injective, by
      intro x hx y hy hxy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact Sum.inl_ne_inr hxy⟩

/-- Diagonal `ℂ`-algebra homomorphism assembling componentwise endomorphisms on `V_F i` into an
endomorphism of `∀ i : Fin p, V_F i`. -/
def endPiAlgHom {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] :
    (∀ i : Fin p, Module.End ℂ (V_F i)) →ₐ[ℂ] Module.End ℂ (∀ i : Fin p, V_F i) where
  toFun f := LinearMap.pi fun i ↦ (f i).comp (LinearMap.proj i)
  map_one' := by ext v i; rfl
  map_mul' f g := by ext v i; rfl
  map_zero' := by ext v i; rfl
  map_add' f g := by ext v i; rfl
  commutes' c := by ext v i; rfl

@[simp]
theorem endPiAlgHom_apply {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] (f : ∀ i : Fin p, Module.End ℂ (V_F i))
    (v : ∀ i : Fin p, V_F i) (i : Fin p) :
    endPiAlgHom f v i = f i (v i) := by
  rfl

/-- Polynomial evaluation commutes with `endPiAlgHom` componentwise. -/
theorem aeval_endPiAlgHom {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] (f : ∀ i : Fin p, Module.End ℂ (V_F i)) (P : ℂ[X]) :
    aeval (endPiAlgHom f) P = endPiAlgHom (fun i ↦ aeval (f i) P) := by
  rw [aeval_algHom_apply]
  congr 1
  funext i
  exact (aeval_algHom_apply (Pi.evalAlgHom ℂ (fun j ↦ Module.End ℂ (V_F j)) i) f P).symm

/-- Shifting by a scalar commutes with `endPiAlgHom`. -/
theorem endPiAlgHom_sub_smul {p : ℕ} {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] (f : ∀ i : Fin p, Module.End ℂ (V_F i)) (c : ℂ) :
    endPiAlgHom f - c • (1 : Module.End ℂ (∀ i : Fin p, V_F i)) =
      endPiAlgHom (fun i ↦ f i - c • 1) := by
  rw [← map_one endPiAlgHom, ← map_smul, ← map_sub]
  rfl

/-- Single-summand generalized-eigenspace criterion: if every vector in the joint range of
`P_T_F u (endPiAlgHom (T_F · u))` (`u ∈ s_F_sub`) lies in the joint generalized eigenspace on
`∀ j, V_F j`, then the product `∏_{u ∈ T} (P_T_L u * P_T_F u)(T_F i u)` maps `V_F i` into
`(T_F i u₀).maxGenEigenspace (a_T u₀)` for every `u₀ ∈ Split`. -/
theorem mem_maxGenEigenspace_of_endPiAlgHom_range {α : Type*} {p : ℕ}
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (T : List α) (Split : Set α) (T_F : ∀ i : Fin p, α → Module.End ℂ (V_F i))
    (hF_T_T : ∀ i, ∀ u₁ ∈ Split, ∀ u₂ ∈ Split, Commute (T_F i u₁) (T_F i u₂))
    (hT_Split : ∀ u ∈ T, u ∈ Split) (a_T : α → ℂ) (P_T_L P_T_F : α → ℂ[X])
    (s_F_sub : Finset {u : α // u ∈ Split}) (hs_F_T : ∀ u ∈ s_F_sub, u.1 ∈ T)
    (hg_range : ∀ v : ∀ j, V_F j,
      (∀ u ∈ s_F_sub, v ∈ Set.range (aeval (endPiAlgHom fun j ↦ T_F j u.1) (P_T_F u.1))) →
      v ∈ ⨅ u : {u : α // u ∈ Split}, (endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1))
    (i : Fin p) (v : V_F i) {u₀ : α} (hu₀ : u₀ ∈ Split) :
    (T.map fun u ↦ aeval (T_F i u) (P_T_L u * P_T_F u)).prod v ∈
      (T_F i u₀).maxGenEigenspace (a_T u₀) := by
  let Y : V_F i := (T.map fun u ↦ aeval (T_F i u) (P_T_L u * P_T_F u)).prod v
  let v_pi : ∀ j, V_F j := Pi.single i Y
  have hv_pi : v_pi ∈ ⨅ u : {u : α // u ∈ Split},
      (endPiAlgHom fun j ↦ T_F j u.1).maxGenEigenspace (a_T u.1) :=
    hg_range v_pi fun u hu_sub ↦ by
      have hu_T : u.1 ∈ T := hs_F_T u hu_sub
      obtain ⟨g, hg⟩ := list_prod_eq_mul_of_mem T
        (fun x ↦ aeval (T_F i x) (P_T_L x * P_T_F x))
        (fun x hx y hy ↦ commute_aeval_of_commute (hF_T_T i x (hT_Split x hx) y (hT_Split y hy)) _ _)
        hu_T
      have hPT_fac : aeval (T_F i u.1) (P_T_L u.1 * P_T_F u.1) =
          aeval (T_F i u.1) (P_T_F u.1) ∘ₗ aeval (T_F i u.1) (P_T_L u.1) := by
        rw [← Module.End.mul_eq_comp, ← map_mul, mul_comm]
      refine ⟨Pi.single i ((aeval (T_F i u.1) (P_T_L u.1) ∘ₗ g) v), ?_⟩
      rw [aeval_endPiAlgHom]
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [endPiAlgHom_apply, v_pi, Pi.single_eq_same]
        have hgv := LinearMap.congr_fun hg v
        rw [Module.End.mul_eq_comp, LinearMap.comp_apply, hPT_fac, LinearMap.comp_apply] at hgv
        exact hgv.symm
      · simp only [endPiAlgHom_apply, v_pi, Pi.single_eq_of_ne hj, map_zero]
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp
    ((Submodule.mem_iInf _).mp hv_pi ⟨u₀, hu₀⟩)
  refine (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
  have hk_i := congr_fun hk i
  rw [endPiAlgHom_sub_smul, ← map_pow, endPiAlgHom_apply] at hk_i
  simpa only [Pi.pow_apply, v_pi, Pi.single_eq_same, Pi.zero_apply] using hk_i

private lemma fst_list_prod {A B : Type*} [Monoid A] [Monoid B] {γ : Type*}
    (L : List γ) (f : γ → A × B) :
    (L.map f).prod.1 = (L.map fun u ↦ (f u).1).prod := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, Prod.fst_one]
  | cons a t ih => simp only [List.map_cons, List.prod_cons, Prod.fst_mul, ih]

private lemma snd_list_prod {A : Type*} {p : ℕ} {B : Fin p → Type*} [Monoid A]
    [∀ i, Monoid (B i)] {γ : Type*} (L : List γ) (f : γ → A × (∀ i : Fin p, B i)) (i : Fin p) :
    (L.map f).prod.2 i = (L.map fun u ↦ (f u).2 i).prod := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil, Prod.snd_one, Pi.one_apply]
  | cons a t ih => simp only [List.map_cons, List.prod_cons, Prod.snd_mul, Pi.mul_apply, ih]

private lemma fst_aeval {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (a : A) (b : B) (P : ℂ[X]) : (aeval (a, b) P).1 = aeval a P := by
  simpa only [AlgHom.fst_apply] using (aeval_algHom_apply (AlgHom.fst ℂ A B) (a, b) P).symm

private lemma snd_aeval {A : Type*} {p : ℕ} {B : Fin p → Type*} [Ring A] [Algebra ℂ A]
    [∀ i, Ring (B i)] [∀ i, Algebra ℂ (B i)]
    (a : A) (b : ∀ i : Fin p, B i) (P : ℂ[X]) (i : Fin p) :
    (aeval (a, b) P).2 i = aeval (b i) P := by
  simpa only [AlgHom.comp_apply, AlgHom.snd_apply, Pi.evalAlgHom_apply] using
    (aeval_algHom_apply ((Pi.evalAlgHom ℂ B i).comp (AlgHom.snd ℂ A _)) (a, b) P).symm

/-- Named `ℂ`-linear trace defect `z ↦ Tr(z.1) - C * ∑ i, Tr(z.2 i)` on
`End ℂ V_L × (∀ i : Fin p, End ℂ (V_F i))`. -/
def twistedTraceDefect {p : ℕ} {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L]
    [FiniteDimensional ℂ V_L] {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] [∀ i, FiniteDimensional ℂ (V_F i)] (C : ℂ) :
    (Module.End ℂ V_L × (∀ i : Fin p, Module.End ℂ (V_F i))) →ₗ[ℂ] ℂ where
  toFun z := LinearMap.trace ℂ V_L z.1 - C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i) (z.2 i)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, LinearMap.map_smul, smul_eq_mul,
      RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp]
theorem twistedTraceDefect_apply {p : ℕ} {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L]
    [FiniteDimensional ℂ V_L] {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)]
    [∀ i, Module ℂ (V_F i)] [∀ i, FiniteDimensional ℂ (V_F i)] (C : ℂ)
    (z : Module.End ℂ V_L × (∀ i : Fin p, Module.End ℂ (V_F i))) :
    twistedTraceDefect C z =
      LinearMap.trace ℂ V_L z.1 - C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i) (z.2 i) := by
  rfl

/-- **Generic polynomial lift of a monomial twisted-trace identity**: if
`Tr(left_L ∘ ∏_{u ∈ L} op_L u ^ e u) = C * ∑ i, Tr(left_F i ∘ ∏_{u ∈ L} op_F i u ^ e u)`
holds on a `Nodup` list `L` for all exponents `e u ≥ m u`, then the same identity holds with each
monomial factor `op u ^ e u` replaced by `aeval (op u) (X ^ m u * P u)`. -/
theorem trace_identity_poly_lift {γ : Type*} [DecidableEq γ] {p : ℕ}
    {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L] [FiniteDimensional ℂ V_L]
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (C : ℂ) (L : List γ) (hL : L.Nodup) (m : γ → ℕ)
    (left_L : Module.End ℂ V_L) (left_F : ∀ i : Fin p, Module.End ℂ (V_F i))
    (op_L : γ → Module.End ℂ V_L) (op_F : ∀ i : Fin p, γ → Module.End ℂ (V_F i))
    (htrace : ∀ e : γ → ℕ, (∀ u ∈ L, m u ≤ e u) →
      LinearMap.trace ℂ V_L (left_L ∘ₗ (L.map fun u ↦ op_L u ^ e u).prod) =
      C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
        (left_F i ∘ₗ (L.map fun u ↦ op_F i u ^ e u).prod))
    (P : γ → ℂ[X]) :
    LinearMap.trace ℂ V_L
      (left_L ∘ₗ (L.map fun u ↦ aeval (op_L u) (X ^ m u * P u)).prod) =
    C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
      (left_F i ∘ₗ (L.map fun u ↦ aeval (op_F i u) (X ^ m u * P u)).prod) := by
  have h := map_mul_list_prod_aeval_eq_zero (twistedTraceDefect (V_L := V_L) (V_F := V_F) C)
    L hL m (fun u ↦ (op_L u, fun i ↦ op_F i u)) (left_L, left_F) 1
    (fun e he ↦ by
      simp only [mul_one, twistedTraceDefect_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
        fst_list_prod, snd_list_prod, Prod.pow_fst, Prod.pow_snd, Pi.pow_apply,
        Module.End.mul_eq_comp]
      exact sub_eq_zero.mpr (htrace e he)) P
  simp only [mul_one, twistedTraceDefect_apply, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    fst_list_prod, snd_list_prod, fst_aeval, snd_aeval, Module.End.mul_eq_comp] at h
  exact sub_eq_zero.mp h

/-- Variant of `trace_identity_poly_lift` with no fixed left factor on the `V_F i` side.

Proved directly via `one_mul` (a non-`rfl` monoid rewrite) rather than instantiating
`trace_identity_poly_lift` with `left_F := 1` and `LinearMap.id_comp`, because `rfl`-based
rewrites under `LinearMap.trace` erase to defeq checks that blow up under `leanchecker` replay. -/
theorem trace_identity_poly_lift_id {γ : Type*} [DecidableEq γ] {p : ℕ}
    {V_L : Type*} [AddCommGroup V_L] [Module ℂ V_L] [FiniteDimensional ℂ V_L]
    {V_F : Fin p → Type*} [∀ i, AddCommGroup (V_F i)] [∀ i, Module ℂ (V_F i)]
    [∀ i, FiniteDimensional ℂ (V_F i)]
    (C : ℂ) (L : List γ) (hL : L.Nodup) (m : γ → ℕ)
    (left_L : Module.End ℂ V_L)
    (op_L : γ → Module.End ℂ V_L) (op_F : ∀ i : Fin p, γ → Module.End ℂ (V_F i))
    (htrace : ∀ e : γ → ℕ, (∀ u ∈ L, m u ≤ e u) →
      LinearMap.trace ℂ V_L (left_L ∘ₗ (L.map fun u ↦ op_L u ^ e u).prod) =
      C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
        ((L.map fun u ↦ op_F i u ^ e u).prod))
    (P : γ → ℂ[X]) :
    LinearMap.trace ℂ V_L
      (left_L ∘ₗ (L.map fun u ↦ aeval (op_L u) (X ^ m u * P u)).prod) =
    C * ∑ i : Fin p, LinearMap.trace ℂ (V_F i)
      ((L.map fun u ↦ aeval (op_F i u) (X ^ m u * P u)).prod) := by
  have h := map_mul_list_prod_aeval_eq_zero (twistedTraceDefect (V_L := V_L) (V_F := V_F) C)
    L hL m (fun u ↦ (op_L u, fun i ↦ op_F i u)) (left_L, 1) 1
    (fun e he ↦ by
      simp only [mul_one, twistedTraceDefect_apply, Prod.fst_mul, Prod.snd_mul, one_mul,
        fst_list_prod, snd_list_prod, Prod.pow_fst, Prod.pow_snd, Pi.pow_apply,
        Module.End.mul_eq_comp]
      exact sub_eq_zero.mpr (htrace e he)) P
  simp only [mul_one, twistedTraceDefect_apply, Prod.fst_mul, Prod.snd_mul, one_mul,
    fst_list_prod, snd_list_prod, fst_aeval, snd_aeval, Module.End.mul_eq_comp] at h
  exact sub_eq_zero.mp h

end TwistedTraceAlgebra

end Lib.HilbertGalois.BaseChange
