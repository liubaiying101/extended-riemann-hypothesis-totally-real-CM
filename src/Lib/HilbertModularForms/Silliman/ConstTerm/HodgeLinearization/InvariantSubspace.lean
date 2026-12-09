module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ComplexFixedField
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `Aut(L/K)`-Invariant Subspaces, Ideals, and Ring Homomorphisms

For any field `K` of characteristic `0` and algebraically closed extension `L / K` (in particular
`L = ℂ`):
1. `tensor_left_fixed_by_aut` / `tensor_fixed_by_aut`: an element of `L ⊗[K] V` (resp. `V ⊗[K] L`)
   fixed by all `σ : L ≃ₐ[K] L` lies in the image of `v ↦ 1 ⊗ₜ v` (resp. `v ↦ v ⊗ₜ 1`).
2. `invariant_subspace_eq_span_fixed`: every `Aut(L/K)`-invariant `L`-submodule `W ≤ L ⊗[K] V` is
   spanned over `L` by `{1 ⊗ₜ v | 1 ⊗ₜ v ∈ W}` (by decomposing `V = W_K ⊕ V₁` and running minimal
   support induction in a `K`-basis of `V₁`).
3. `invariant_ideal_eq_map`: every `Aut(L/K)`-invariant ideal `I : Ideal (R ⊗[K] L)` equals
   `(I.comap includeLeftRingHom).map includeLeftRingHom`.
4. `invariant_ringHom_descend`: every `Aut(L/K)`-equivariant ring hom `φ : S ⊗[K] L →+* R ⊗[K] L`
   over `L` descends uniquely to a `K`-algebra hom `ψ : S →ₐ[K] R` with
   `Algebra.TensorProduct.map ψ (AlgHom.id K L) = φ`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

open scoped TensorProduct Classical
open Algebra.TensorProduct (includeLeftRingHom includeLeftRingHom_apply tmul_mul_tmul)

section Actions

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The `K`-linear action of `σ : L ≃ₐ[K] L` on `L ⊗[K] V`, sending `l ⊗ₜ v ↦ σ l ⊗ₜ v`. -/
def autLeftAction (V : Type*) [AddCommGroup V] [Module K V] (σ : L ≃ₐ[K] L) :
    (L ⊗[K] V) ≃ₗ[K] (L ⊗[K] V) :=
  LinearEquiv.rTensor V σ.toLinearEquiv

/-- The `K`-linear action of `σ : L ≃ₐ[K] L` on `V ⊗[K] L`, sending `v ⊗ₜ l ↦ v ⊗ₜ σ l`. -/
def autTensorAction (V : Type*) [AddCommGroup V] [Module K V] (σ : L ≃ₐ[K] L) :
    (V ⊗[K] L) ≃ₗ[K] (V ⊗[K] L) :=
  LinearEquiv.lTensor V σ.toLinearEquiv

/-- The `K`-algebra automorphism of `R ⊗[K] L` induced by `σ : L ≃ₐ[K] L`, sending
`r ⊗ₜ l ↦ r ⊗ₜ σ l`. -/
def autTensorAlgEquiv (R : Type*) [CommRing R] [Algebra K R] (σ : L ≃ₐ[K] L) :
    (R ⊗[K] L) ≃ₐ[K] (R ⊗[K] L) :=
  Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[K] R) σ

@[simp]
lemma autLeftAction_tmul {V : Type*} [AddCommGroup V] [Module K V] (σ : L ≃ₐ[K] L)
    (l : L) (v : V) : autLeftAction (K := K) V σ (l ⊗ₜ[K] v) = σ l ⊗ₜ[K] v := rfl

@[simp]
lemma autTensorAction_tmul {V : Type*} [AddCommGroup V] [Module K V] (σ : L ≃ₐ[K] L)
    (v : V) (l : L) : autTensorAction (K := K) V σ (v ⊗ₜ[K] l) = v ⊗ₜ[K] σ l := rfl

@[simp]
lemma autTensorAlgEquiv_tmul {R : Type*} [CommRing R] [Algebra K R] (σ : L ≃ₐ[K] L)
    (r : R) (l : L) :
    autTensorAlgEquiv (K := K) R σ (r ⊗ₜ[K] l) = r ⊗ₜ[K] σ l := rfl

lemma autTensorAlgEquiv_eq_autTensorAction {R : Type*} [CommRing R] [Algebra K R]
    (σ : L ≃ₐ[K] L) (x : R ⊗[K] L) :
    autTensorAlgEquiv (K := K) R σ x = autTensorAction (K := K) R σ x := by
  induction x using TensorProduct.inductionOn with
  | tmul r l => rfl
  | add x y hx hy => simp [hx, hy]

lemma baseChange_autLeftAction_comm {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (σ : L ≃ₐ[K] L) (w : L ⊗[K] V) :
    f.baseChange L (autLeftAction (K := K) V σ w) =
      autLeftAction (K := K) W σ (f.baseChange L w) := by
  induction w using TensorProduct.inductionOn with
  | tmul l v => simp
  | add x y hx hy => simp [hx, hy]

lemma repr_one_tmul {V ι : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (v : V) (i : ι) :
    (b.baseChange L).repr ((1 : L) ⊗ₜ[K] v) i = algebraMap K L (b.repr v i) := by
  have hv : ∑ j ∈ (b.repr v).support, b.repr v j • b j = v := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
  conv_lhs => rw [← hv]
  rw [TensorProduct.tmul_sum, map_sum]
  change Finsupp.applyAddHom i _ = _
  rw [map_sum]
  have hterm (j : ι) :
      Finsupp.applyAddHom i ((b.baseChange L).repr ((1 : L) ⊗ₜ[K] (b.repr v j • b j))) =
        if j = i then algebraMap K L (b.repr v j) else 0 := by
    change (b.baseChange L).repr ((1 : L) ⊗ₜ[K] (b.repr v j • b j)) i = _
    rw [TensorProduct.tmul_smul, ← algebraMap_smul L,
      ← b.baseChange_apply L j,
      map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hji : j = i <;> simp [hji]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  by_cases hi : i ∈ (b.repr v).support
  · simp [hi]
  · simp [hi, Finsupp.notMem_support_iff.mp hi]

lemma repr_autLeftAction {V ι : Type*} [AddCommGroup V] [Module K V]
    (b : Module.Basis ι K V) (σ : L ≃ₐ[K] L) (w : L ⊗[K] V) (i : ι) :
    (b.baseChange L).repr (autLeftAction (K := K) V σ w) i = σ ((b.baseChange L).repr w i) := by
  induction w using TensorProduct.inductionOn with
  | tmul l v =>
    have hv : l ⊗ₜ[K] v = l • ((1 : L) ⊗ₜ[K] v) := by simp [TensorProduct.smul_tmul']
    have hσv : σ l ⊗ₜ[K] v = σ l • ((1 : L) ⊗ₜ[K] v) := by simp [TensorProduct.smul_tmul']
    rw [autLeftAction_tmul, hv, hσv, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      repr_one_tmul, smul_eq_mul, smul_eq_mul, map_mul, AlgEquiv.commutes]
  | add x y hx hy => simp [hx, hy]

lemma tmul_one_injective (V : Type*) [AddCommGroup V] [Module K V] :
    Function.Injective (fun v : V ↦ (1 : L) ⊗ₜ[K] v) := by
  intro v₁ v₂ h
  let b := Module.Basis.ofVectorSpace K V
  apply b.repr.injective
  ext i
  have hrep := congrArg (fun w ↦ (b.baseChange L).repr w i) h
  rw [repr_one_tmul, repr_one_tmul] at hrep
  exact (algebraMap K L).injective hrep

lemma includeLeftRingHom_injective (R : Type*) [CommRing R] [Algebra K R] :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[K] L) := by
  intro r₁ r₂ h
  apply tmul_one_injective (K := K) (L := L) R
  have := congrArg (TensorProduct.comm K R L) h
  simpa [Algebra.TensorProduct.includeLeftRingHom_apply] using this

end Actions

section LinearAlgebra

variable {K L : Type*} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

/-- An element of `L ⊗[K] V` fixed by all `σ : L ≃ₐ[K] L` has the form `1 ⊗ₜ v`. -/
theorem tensor_left_fixed_by_aut {V : Type*} [AddCommGroup V] [Module K V]
    (w : L ⊗[K] V) (hw : ∀ σ : L ≃ₐ[K] L, autLeftAction (K := K) V σ w = w) :
    w ∈ Set.range (fun v : V ↦ (1 : L) ⊗ₜ[K] v) := by
  let b := Module.Basis.ofVectorSpace K V
  let bL := b.baseChange L
  have hcoeff (i : _) : (bL.repr w i) ∈ Set.range (algebraMap K L) := by
    apply mem_range_of_forall_algEquiv_eq
    intro σ
    rw [← repr_autLeftAction b σ w i, hw σ]
  choose c hc using hcoeff
  refine ⟨∑ i ∈ (bL.repr w).support, c i • b i, ?_⟩
  dsimp only
  rw [TensorProduct.tmul_sum]
  have hw_sum : ∑ i ∈ (bL.repr w).support, bL.repr w i • bL i = w := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using bL.linearCombination_repr w
  conv_rhs => rw [← hw_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul L, hc i, ← b.baseChange_apply L i]

/-- An element of `V ⊗[K] L` fixed by all `σ : L ≃ₐ[K] L` has the form `v ⊗ₜ 1`. -/
theorem tensor_fixed_by_aut {V : Type*} [AddCommGroup V] [Module K V]
    (w : V ⊗[K] L) (hw : ∀ σ : L ≃ₐ[K] L, autTensorAction (K := K) V σ w = w) :
    w ∈ Set.range (fun v : V ↦ v ⊗ₜ[K] (1 : L)) := by
  let e := TensorProduct.comm K V L
  have hcomm (σ : L ≃ₐ[K] L) (x : V ⊗[K] L) :
      autLeftAction (K := K) V σ (e x) = e (autTensorAction (K := K) V σ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul v l => simp [e]
    | add x y hx hy => simp [hx, hy]
  obtain ⟨v, hv⟩ := tensor_left_fixed_by_aut (K := K) (L := L) (e w) fun σ ↦ by
    rw [hcomm, hw σ]
  refine ⟨v, e.injective ?_⟩
  simpa [e] using hv

/-- Minimal-support lemma: an `Aut(L/K)`-invariant `L`-submodule of `L ⊗[K] M` with no nonzero
fixed points is `⊥`. -/
private lemma eq_bot_of_invariant_of_no_fixed {M : Type*} [AddCommGroup M] [Module K M]
    (U : Submodule L (L ⊗[K] M))
    (hU : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ U, autLeftAction (K := K) M σ w ∈ U)
    (hfix : ∀ v : M, (1 : L) ⊗ₜ[K] v ∈ U → v = 0) :
    U = ⊥ := by
  let b := Module.Basis.ofVectorSpace K M
  let bL := b.baseChange L
  by_contra hne
  have hex : ∃ n : ℕ, ∃ w ∈ U, w ≠ 0 ∧ (bL.repr w).support.card = n := by
    obtain ⟨w, hwU, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, w, hwU, hw0, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨w, hwU, hw0, hcard⟩ := Nat.find_spec hex
  have hsupp_ne : (bL.repr w).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ hw0 (bL.repr.injective (h.trans (map_zero _).symm))
  obtain ⟨i₀, hi₀⟩ := hsupp_ne
  set c := bL.repr w i₀
  have hc0 : c ≠ 0 := Finsupp.mem_support_iff.mp hi₀
  let w' := c⁻¹ • w
  have hw'U : w' ∈ U := U.smul_mem c⁻¹ hwU
  have hw'0 : w' ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hw0
  have hrepr_w' (i : _) : bL.repr w' i = c⁻¹ * bL.repr w i := by simp [w', smul_eq_mul]
  have hsupp_w' : (bL.repr w').support = (bL.repr w).support := by
    ext i; simp [Finsupp.mem_support_iff, hrepr_w', inv_ne_zero hc0]
  have hfix_w' : ∀ σ : L ≃ₐ[K] L, autLeftAction (K := K) M σ w' = w' := fun σ ↦ by
    set d := autLeftAction (K := K) M σ w' - w'
    have hd_sub : (bL.repr d).support ⊆ (bL.repr w').support.erase i₀ := fun i hi ↦ by
      rw [Finsupp.mem_support_iff] at hi
      have hdi : bL.repr d i = σ (bL.repr w' i) - bL.repr w' i := by
        simp only [d, map_sub, Finsupp.coe_sub, Pi.sub_apply, bL, repr_autLeftAction]
      refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr fun hz ↦ hi (by simp [hdi, hz])⟩
      rintro rfl
      exact hi (by rw [hdi, hrepr_w', inv_mul_cancel₀ hc0, map_one, sub_self])
    have hd_lt : (bL.repr d).support.card < n₀ :=
      (Finset.card_le_card hd_sub).trans_lt
        (by dsimp only [n₀]; rw [← hcard, ← hsupp_w']; exact Finset.card_erase_lt_of_mem (hsupp_w'.symm ▸ hi₀))
    exact sub_eq_zero.mp (by_contra fun hdne ↦
      Nat.find_min hex hd_lt ⟨d, U.sub_mem (hU σ w' hw'U) hw'U, hdne, rfl⟩)
  obtain ⟨v, hv⟩ := tensor_left_fixed_by_aut (K := K) (L := L) w' hfix_w'
  have hv0 : v = 0 := hfix v (by rw [← hv] at hw'U; exact hw'U)
  exact hw'0 (hv.symm.trans (by simp [hv0]))

/-- **Invariant subspace theorem:** every `Aut(L/K)`-invariant `L`-submodule `W ≤ L ⊗[K] V` is
spanned over `L` by `{1 ⊗ₜ v | 1 ⊗ₜ v ∈ W}`. -/
theorem invariant_subspace_eq_span_fixed {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule L (L ⊗[K] V))
    (hW : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ W, autLeftAction (K := K) V σ w ∈ W) :
    W = Submodule.span L {w : L ⊗[K] V | w ∈ W ∧ w ∈ Set.range (fun v : V ↦ (1 : L) ⊗ₜ[K] v)} := by
  let W₀ : Submodule L (L ⊗[K] V) :=
    Submodule.span L {w : L ⊗[K] V | w ∈ W ∧ w ∈ Set.range (fun v : V ↦ (1 : L) ⊗ₜ[K] v)}
  have hW₀_le : W₀ ≤ W := Submodule.span_le.mpr fun _ h ↦ h.1
  refine le_antisymm ?_ hW₀_le
  let WK : Submodule K V :=
    { carrier := {v : V | (1 : L) ⊗ₜ[K] v ∈ W}
      add_mem' := fun {a b} ha hb ↦ by
        simpa [TensorProduct.tmul_add] using W.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c {v} hv ↦ by
        have : (1 : L) ⊗ₜ[K] (c • v) = algebraMap K L c • ((1 : L) ⊗ₜ[K] v) := by
          rw [TensorProduct.tmul_smul, algebraMap_smul]
        simpa [this] using W.smul_mem (algebraMap K L c) hv }
  obtain ⟨V₁, hcompl⟩ := Submodule.exists_isCompl WK
  let U : Submodule L (L ⊗[K] V₁) := W.comap (V₁.subtype.baseChange L)
  have hU_inv : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ U, autLeftAction (K := K) V₁ σ w ∈ U := by
    intro σ w hw
    change V₁.subtype.baseChange L (autLeftAction (K := K) V₁ σ w) ∈ W
    rw [baseChange_autLeftAction_comm]
    exact hW σ _ hw
  have hU_fix : ∀ v : V₁, (1 : L) ⊗ₜ[K] v ∈ U → v = 0 := by
    intro v hv
    have hvW : (1 : L) ⊗ₜ[K] (v : V) ∈ W := by simpa [U] using hv
    have hv_inf : (v : V) ∈ WK ⊓ V₁ := ⟨hvW, v.2⟩
    rw [hcompl.inf_eq_bot] at hv_inf
    exact Subtype.ext hv_inf
  have hU_bot : U = ⊥ := eq_bot_of_invariant_of_no_fixed U hU_inv hU_fix
  let e : (WK × V₁) ≃ₗ[K] V := Submodule.prodEquivOfIsCompl WK V₁ hcompl
  let p₀ : V →ₗ[K] WK := LinearMap.fst K WK V₁ ∘ₗ e.symm.toLinearMap
  let p₁ : V →ₗ[K] V₁ := LinearMap.snd K WK V₁ ∘ₗ e.symm.toLinearMap
  have hdecomp (v : V) : WK.subtype (p₀ v) + V₁.subtype (p₁ v) = v := by
    change e (e.symm v) = v
    exact e.apply_symm_apply v
  have hdecompL (w : L ⊗[K] V) :
      WK.subtype.baseChange L (p₀.baseChange L w) +
        V₁.subtype.baseChange L (p₁.baseChange L w) = w := by
    induction w using TensorProduct.inductionOn with
    | tmul l v =>
      simp only [LinearMap.baseChange_tmul, ← TensorProduct.tmul_add, hdecomp]
    | add x y hx hy =>
      simp only [map_add]
      rw [add_add_add_comm, hx, hy]
  have hmem_W₀ (u : L ⊗[K] WK) : WK.subtype.baseChange L u ∈ W₀ := by
    induction u using TensorProduct.inductionOn with
    | tmul l v =>
      have : l ⊗ₜ[K] (v : V) = l • ((1 : L) ⊗ₜ[K] (v : V)) := by
        simp [TensorProduct.smul_tmul']
      rw [LinearMap.baseChange_tmul, Submodule.coe_subtype, this]
      exact W₀.smul_mem l (Submodule.subset_span ⟨v.2, v, rfl⟩)
    | add x y hx hy => rw [map_add]; exact W₀.add_mem hx hy
  intro w hw
  have h0 : WK.subtype.baseChange L (p₀.baseChange L w) ∈ W₀ := hmem_W₀ _
  have h0W : WK.subtype.baseChange L (p₀.baseChange L w) ∈ W := hW₀_le h0
  have h1U : p₁.baseChange L w ∈ U := by
    change V₁.subtype.baseChange L (p₁.baseChange L w) ∈ W
    have heq : V₁.subtype.baseChange L (p₁.baseChange L w) =
        w - WK.subtype.baseChange L (p₀.baseChange L w) := eq_sub_of_add_eq' (hdecompL w)
    rw [heq]
    exact W.sub_mem hw h0W
  rw [hU_bot, Submodule.mem_bot] at h1U
  have hw_eq : w = WK.subtype.baseChange L (p₀.baseChange L w) := by
    conv_lhs => rw [← hdecompL w]
    rw [h1U, map_zero, add_zero]
  exact hw_eq ▸ h0

end LinearAlgebra

section AlgebraDescent

variable {K L : Type*} [Field K] [CharZero K] [Field L] [IsAlgClosed L] [Algebra K L]

/-- **Invariant ideal theorem:** every `Aut(L/K)`-invariant ideal of `R ⊗[K] L` is extended from
`R`. -/
theorem invariant_ideal_eq_map {R : Type*} [CommRing R] [Algebra K R]
    (I : Ideal (R ⊗[K] L))
    (hI : ∀ σ : L ≃ₐ[K] L, ∀ x ∈ I, autTensorAlgEquiv (K := K) R σ x ∈ I) :
    I = (I.comap includeLeftRingHom).map includeLeftRingHom := by
  refine le_antisymm ?_ Ideal.map_comap_le
  let e : (R ⊗[K] L) ≃ₐ[K] (L ⊗[K] R) := Algebra.TensorProduct.comm K R L
  let W : Submodule L (L ⊗[K] R) := (I.map e.toRingHom).restrictScalars L
  have hcomm (σ : L ≃ₐ[K] L) (x : R ⊗[K] L) :
      autLeftAction (K := K) R σ (e x) = e (autTensorAlgEquiv (K := K) R σ x) := by
    induction x using TensorProduct.inductionOn with
    | tmul r l => simp [e]
    | add x y hx hy => simp [hx, hy]
  have hmem_map {w : L ⊗[K] R} (hw : w ∈ W) : e.symm w ∈ I := by
    have hwJ : w ∈ I.map e.toRingHom := hw
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective] at hwJ
    obtain ⟨x, hx, rfl⟩ := hwJ
    simpa using hx
  have hW_inv : ∀ σ : L ≃ₐ[K] L, ∀ w ∈ W, autLeftAction (K := K) R σ w ∈ W := by
    intro σ w hw
    have h2 : autLeftAction (K := K) R σ w = e (autTensorAlgEquiv (K := K) R σ (e.symm w)) := by
      simpa using hcomm σ (e.symm w)
    exact h2 ▸ Ideal.mem_map_of_mem e.toRingHom (hI σ _ (hmem_map hw))
  intro x hx
  have hex : e x ∈ Submodule.span L
      {w : L ⊗[K] R | w ∈ W ∧ w ∈ Set.range (fun r : R ↦ (1 : L) ⊗ₜ[K] r)} := by
    rw [← invariant_subspace_eq_span_fixed (K := K) (L := L) W hW_inv]
    exact Ideal.mem_map_of_mem e.toRingHom hx
  suffices ∀ w ∈ Submodule.span L
      {w : L ⊗[K] R | w ∈ W ∧ w ∈ Set.range (fun r : R ↦ (1 : L) ⊗ₜ[K] r)},
      e.symm w ∈ (I.comap includeLeftRingHom).map includeLeftRingHom by
    simpa using this (e x) hex
  intro w hw
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨hyW, r, rfl⟩ := hy
    have hrc : r ∈ I.comap includeLeftRingHom := by simpa [e] using hmem_map hyW
    simpa [e] using Ideal.mem_map_of_mem includeLeftRingHom hrc
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [map_add]; exact Ideal.add_mem _ h₁ h₂
  | smul c y _ hy =>
    have hsmul : e.symm (c • y) = ((1 : R) ⊗ₜ[K] c) * e.symm y :=
      e.injective (by simp only [AlgEquiv.apply_symm_apply, map_mul]; exact Algebra.smul_def c y)
    exact hsmul ▸ Ideal.mul_mem_left _ _ hy

/-- **Invariant ring-hom descent:** every `Aut(L/K)`-equivariant ring hom
`φ : S ⊗[K] L →+* R ⊗[K] L` over `L` descends uniquely to a `K`-algebra hom `ψ : S →ₐ[K] R` with
`Algebra.TensorProduct.map ψ (AlgHom.id K L) = φ`. -/
theorem invariant_ringHom_descend {R S : Type*} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (φ : S ⊗[K] L →+* R ⊗[K] L)
    (hL : ∀ l : L, φ ((1 : S) ⊗ₜ[K] l) = (1 : R) ⊗ₜ[K] l)
    (hAut : ∀ σ : L ≃ₐ[K] L, ∀ x : S ⊗[K] L,
      φ (autTensorAlgEquiv (K := K) S σ x) = autTensorAlgEquiv (K := K) R σ (φ x)) :
    ∃! ψ : S →ₐ[K] R,
      (Algebra.TensorProduct.map ψ (AlgHom.id K L)).toRingHom = φ := by
  have hfix (s : S) : φ (s ⊗ₜ[K] (1 : L)) ∈ Set.range (fun r : R ↦ r ⊗ₜ[K] (1 : L)) :=
    tensor_fixed_by_aut (K := K) (L := L) _ fun σ ↦ by
      rw [← autTensorAlgEquiv_eq_autTensorAction]
      simpa [autTensorAlgEquiv_tmul] using (hAut σ (s ⊗ₜ[K] (1 : L))).symm
  choose f hf₀ using hfix
  have hf (s : S) : f s ⊗ₜ[K] (1 : L) = φ (s ⊗ₜ[K] (1 : L)) := hf₀ s
  have hinj := includeLeftRingHom_injective (K := K) (L := L) R
  let ψ : S →ₐ[K] R :=
    { toFun := f
      map_one' := hinj (by rw [includeLeftRingHom_apply, includeLeftRingHom_apply, hf 1]; exact map_one φ)
      map_mul' := fun s₁ s₂ ↦ hinj <| by
        simp only [includeLeftRingHom_apply, hf]
        rw [← mul_one (1 : L), ← tmul_mul_tmul, map_mul, ← hf, ← hf, tmul_mul_tmul, mul_one]
      map_zero' := hinj (by simpa [includeLeftRingHom_apply] using hf 0)
      map_add' := fun s₁ s₂ ↦ hinj <| by
        simp only [includeLeftRingHom_apply, hf, TensorProduct.add_tmul, map_add]
      commutes' := fun c ↦ hinj <| by
        simp only [includeLeftRingHom_apply, hf]
        have hc : algebraMap K S c ⊗ₜ[K] (1 : L) = (1 : S) ⊗ₜ[K] algebraMap K L c := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
        rw [hc, hL, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one] }
  refine ⟨ψ, RingHom.ext fun x ↦ ?_, fun ψ' hψ' ↦ AlgHom.ext fun s ↦ hinj ?_⟩
  · induction x using TensorProduct.inductionOn with
    | tmul s l =>
      have hdecomp : s ⊗ₜ[K] l = (s ⊗ₜ[K] (1 : L)) * ((1 : S) ⊗ₜ[K] l) := by
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [hdecomp, map_mul, map_mul]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, map_one, hL l]
      exact congrArg (· * ((1 : R) ⊗ₜ[K] l)) (hf s)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · have := congrArg (fun g : S ⊗[K] L →+* R ⊗[K] L ↦ g (s ⊗ₜ[K] (1 : L))) hψ'
    simpa [includeLeftRingHom_apply, ψ, hf s] using this

end AlgebraDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
