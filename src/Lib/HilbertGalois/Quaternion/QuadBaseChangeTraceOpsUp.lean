module

public import Lib.HilbertGalois.Quaternion.OddDetVanishing
public import Lib.HilbertGalois.Quaternion.QuadTwistedAction
import Lib.HilbertGalois.Quaternion.GL2CharProj
import Lib.HilbertGalois.Quaternion.HeckeTestFnBridge
import Lib.HilbertModularForms.Hecke.Commutative
import Mathlib.Tactic.Lemma

/-!
# Base-change Hecke generators and `F₀`-side operators `qbcOpUp`

Mirrors `QuadBCGen`, `QuadBCGen.IsValid`, `quadBCGenOpUp`, `quadBCGenOpDown` (without importing
`QuadBaseChangeTrace` to avoid cycles), defines `qbcOpUp` and matching `K₁(𝔫₀)` test functions
`qbcGenTestFnUp` / `qbcWordTestFnUp`, and proves pairwise commutativity and `σ`-commutation.
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- Index type for `σ`-invariant base-change Hecke generators on `F₀ = quadExtField F d`. -/
inductive QBCGen (d ℓ : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : Type
  | splitTAdd (v : New.FinPlace F) (hv : ¬ v.asIdeal ∣ 𝔫.1) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitTMul (v : New.FinPlace F) (hv : ¬ v.asIdeal ∣ 𝔫.1) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitUAdd (v : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | splitUMul (v : New.FinPlace F) (hv : (ℓ : 𝓞 F) ∈ v.asIdeal) (w₁ w₂ : New.FinPlace (quadExtField F d))
  | nonSplitT (w : New.FinPlace (quadExtField F d)) (hw : ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1)

/-- Action of a `QBCGen` generator on `AdelicFn (quadExtField F d)`. -/
def qbcGenOpUp (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    QBCGen F d ℓ 𝔫 → (AdelicFn (quadExtField F d) →ₗ[ℂ] AdelicFn (quadExtField F d))
  | .splitTAdd _ _ w₁ w₂ => heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁) +
      heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂)
  | .splitTMul _ _ w₁ w₂ => (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁)).comp
      (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂))
  | .splitUAdd _ _ w₁ w₂ => heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁) +
      heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂)
  | .splitUMul _ _ w₁ w₂ => (heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁)).comp
      (heckeU (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂))
  | .nonSplitT w _ => heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w)

/-- Matching base-field operator on `AdelicFn F` for each valid `QBCGen` generator. -/
def qbcGenOpDown (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    QBCGen F d ℓ 𝔫 → (AdelicFn F →ₗ[ℂ] AdelicFn F)
  | .splitTAdd v _ _ _ => (2 : ℂ) • heckeT (k : ℤ) 𝔫 (primeIdeal0 v)
  | .splitTMul v _ _ _ => (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v))
  | .splitUAdd v _ _ _ => (2 : ℂ) • heckeU (k : ℤ) 𝔫 (primeIdeal0 v)
  | .splitUMul v _ _ _ => (heckeU (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeU (k : ℤ) 𝔫 (primeIdeal0 v))
  | .nonSplitT w _ =>
      let v := w.below F
      if w.q = v.q then heckeT (k : ℤ) 𝔫 (primeIdeal0 v)
      else (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)).comp (heckeT (k : ℤ) 𝔫 (primeIdeal0 v)) -
        ((2 : ℂ) * charOnIdeal χ v.asIdeal * (v.q : ℂ) ^ (k - 1)) • LinearMap.id

/-- Validity predicate for a `QBCGen` generator. -/
def QBCGen.IsValid {d ℓ : ℕ} {𝔫 : (Ideal (𝓞 F))⁰} : QBCGen F d ℓ 𝔫 → Prop
  | .splitTAdd v _ w₁ w₂ | .splitTMul v _ w₁ w₂
  | .splitUAdd v _ w₁ w₂ | .splitUMul v _ w₁ w₂ =>
      w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ ∧ w₁.q = v.q ∧ w₂.q = v.q
  | .nonSplitT w _ =>
      New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w

/-- Convolution of a nonempty list `φ₀ :: L` of global test functions. -/
def gl2ConvNonempty {K : Type} [Field K] [NumberField K]
    (L_sub : Subgroup (GL (Fin 2) (New.𝔸f K)))
    (φ₀ : GL (Fin 2) (New.𝔸f K) → ℂ) : List (GL (Fin 2) (New.𝔸f K) → ℂ) →
    (GL (Fin 2) (New.𝔸f K) → ℂ)
  | [] => φ₀
  | φ :: rest => gl2Conv L_sub φ₀ (gl2ConvNonempty L_sub φ rest)

lemma isGL2TestFn_gl2ConvNonempty {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (L_sub : Subgroup (GL (Fin 2) (New.𝔸f K)))
    {φ₀ : GL (Fin 2) (New.𝔸f K) → ℂ} (hφ₀ : IsGL2TestFn L_sub φ₀)
    {L : List (GL (Fin 2) (New.𝔸f K) → ℂ)} (hL : ∀ φ ∈ L, IsGL2TestFn L_sub φ) :
    IsGL2TestFn L_sub (gl2ConvNonempty L_sub φ₀ L) := by
  induction L generalizing φ₀ with
  | nil => exact hφ₀
  | cons φ rest ih =>
    exact isGL2TestFn_gl2Conv hφ₀
      (ih (hL φ (List.mem_cons_self ..)) fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ))

lemma gl2ConvOp_gl2ConvNonempty {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (L_sub : Subgroup (GL (Fin 2) (New.𝔸f K)))
    {φ₀ : GL (Fin 2) (New.𝔸f K) → ℂ} (hφ₀ : IsGL2TestFn L_sub φ₀)
    {L : List (GL (Fin 2) (New.𝔸f K) → ℂ)} (hL : ∀ φ ∈ L, IsGL2TestFn L_sub φ)
    {f : AdelicFn K} (hf : f ∈ invariantSubmodule L_sub) :
    gl2ConvOp L_sub (gl2ConvNonempty L_sub φ₀ L) f =
      gl2ConvOp L_sub φ₀
        (L.foldr (fun φ acc ↦ gl2ConvOp L_sub φ acc) f) := by
  induction L generalizing φ₀ with
  | nil => rfl
  | cons φ rest ih =>
    rw [gl2ConvNonempty, gl2ConvOp_gl2Conv_eq hφ₀
      (isGL2TestFn_gl2ConvNonempty L_sub (hL φ (List.mem_cons_self ..))
        fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ)) hf,
      ih (hL φ (List.mem_cons_self ..)) fun ψ hψ ↦ hL ψ (List.mem_cons_of_mem _ hψ)]
    rfl

/-- `K₁(𝔫₀)` test function on `GL₂(𝔸_{F₀}^f)` representing `qbcGenOpUp`. -/
def qbcGenTestFnUp (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    QBCGen F d ℓ 𝔫 → (GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ)
  | .splitTAdd _ _ w₁ w₂ | .splitUAdd _ _ w₁ w₂ =>
      heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁) +
        heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂)
  | .splitTMul _ _ w₁ w₂ | .splitUMul _ _ w₁ w₂ =>
      gl2Conv (K1 (quadExtLevel F d 𝔫))
        (heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₁))
        (heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂))
  | .nonSplitT w _ => heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w)

lemma isGL2TestFn_add_pair {K : Type} [Field K] [NumberField K]
    (L_sub : Subgroup (GL (Fin 2) (New.𝔸f K)))
    {φ₁ φ₂ : GL (Fin 2) (New.𝔸f K) → ℂ} (h₁ : IsGL2TestFn L_sub φ₁) (h₂ : IsGL2TestFn L_sub φ₂) :
    IsGL2TestFn L_sub (φ₁ + φ₂) :=
  ⟨fun u hu g ↦ by simp only [Pi.add_apply, h₁.1 u hu g, h₂.1 u hu g],
   fun u hu g ↦ by simp only [Pi.add_apply, h₁.2.1 u hu g, h₂.2.1 u hu g],
   (h₁.2.2.union h₂.2.2).subset fun q hq ↦ by
     by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
     exact hq (by simp [hnot.1, hnot.2])⟩

lemma gl2ConvOp_add_pair {K : Type} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    (L_sub : Subgroup (GL (Fin 2) (New.𝔸f K)))
    {φ₁ φ₂ : GL (Fin 2) (New.𝔸f K) → ℂ} (h₁ : IsGL2TestFn L_sub φ₁) (h₂ : IsGL2TestFn L_sub φ₂)
    (f : AdelicFn K) :
    gl2ConvOp L_sub (φ₁ + φ₂) f = gl2ConvOp L_sub φ₁ f + gl2ConvOp L_sub φ₂ f := by
  ext z g
  let S := h₁.2.2.toFinset ∪ h₂.2.2.toFinset
  have h01 {q} (hq : q ∉ S) : φ₁ q.out = 0 := Classical.byContradiction fun hne ↦
    hq (Finset.mem_union_left _ (h₁.2.2.mem_toFinset.mpr hne))
  have h02 {q} (hq : q ∉ S) : φ₂ q.out = 0 := Classical.byContradiction fun hne ↦
    hq (Finset.mem_union_right _ (h₂.2.2.mem_toFinset.mpr hne))
  simp only [gl2ConvOp, Pi.add_apply]
  rw [tsum_eq_sum (s := S) fun q hq ↦ by simp [h01 hq, h02 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h01 hq],
    tsum_eq_sum (s := S) fun q hq ↦ by simp [h02 hq], ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

lemma isGL2TestFn_qbcGenTestFnUp {d ℓ k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (g : QBCGen F d ℓ 𝔫) :
    IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) (qbcGenTestFnUp F d ℓ k 𝔫 g) := by
  cases g with
  | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
    exact isGL2TestFn_add_pair _ (isGL2TestFn_heckeTestFn _ _ w₁) (isGL2TestFn_heckeTestFn _ _ w₂)
  | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
    exact isGL2TestFn_gl2Conv (isGL2TestFn_heckeTestFn _ _ w₁) (isGL2TestFn_heckeTestFn _ _ w₂)
  | nonSplitT w _ => exact isGL2TestFn_heckeTestFn _ _ w

lemma gl2ConvOp_qbcGenTestFnUp {d ℓ k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (g : QBCGen F d ℓ 𝔫)
    {f : AdelicFn (quadExtField F d)} (hf : f ∈ invariantSubmodule (K1 (quadExtLevel F d 𝔫))) :
    gl2ConvOp (K1 (quadExtLevel F d 𝔫)) (qbcGenTestFnUp F d ℓ k 𝔫 g) f =
      qbcGenOpUp F d ℓ k 𝔫 g f := by
  cases g with
  | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
    rw [qbcGenTestFnUp, gl2ConvOp_add_pair _ (isGL2TestFn_heckeTestFn _ _ w₁)
      (isGL2TestFn_heckeTestFn _ _ w₂), gl2ConvOp_heckeTestFn_eq_heckeT _ _ w₁ hf,
      gl2ConvOp_heckeTestFn_eq_heckeT _ _ w₂ hf]; rfl
  | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
    have hf₂ : heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w₂) f ∈
        invariantSubmodule (K1 (quadExtLevel F d 𝔫)) := by
      rw [← gl2ConvOp_heckeTestFn_eq_heckeT (k : ℤ) (quadExtLevel F d 𝔫) w₂ hf]
      exact mem_invariantSubmodule_iff.mpr fun u hu z x ↦ by
        simp only [gl2ConvOp]
        let e : (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) ≃
            (GL (Fin 2) (New.𝔸f (quadExtField F d)) ⧸ K1 (quadExtLevel F d 𝔫)) :=
          { toFun := Quotient.lift (fun y ↦ QuotientGroup.mk (u⁻¹ * y)) fun a b h ↦
              QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
            invFun := Quotient.lift (fun y ↦ QuotientGroup.mk (u * y)) fun a b h ↦
              QuotientGroup.eq.mpr (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp h)
            left_inv := Quotient.ind fun y ↦ by change QuotientGroup.mk (u * (u⁻¹ * y)) = _; simp
            right_inv := Quotient.ind fun y ↦ by change QuotientGroup.mk (u⁻¹ * (u * y)) = _; simp }
        rw [← e.tsum_eq]
        refine tsum_congr fun q ↦ ?_
        obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 (quadExtLevel F d 𝔫)) (u⁻¹ * q.out)
        have hmk : e q = QuotientGroup.mk (s := K1 (quadExtLevel F d 𝔫)) (u⁻¹ * q.out) := by
          conv_lhs => rw [← QuotientGroup.out_eq' q]
          rfl
        have hout : (e q).out = u⁻¹ * q.out * k₀.1 := by simpa [hmk] using hk₀
        rw [hout, (isGL2TestFn_heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) w₂).2.1 k₀.1 k₀.2,
          (isGL2TestFn_heckeTestFn (k : ℤ) (quadExtLevel F d 𝔫) w₂).1 u⁻¹ ((K1 _).inv_mem hu),
          show x * u * (u⁻¹ * q.out * k₀.1) = x * q.out * k₀.1 by group,
          mem_invariantSubmodule_iff.mp hf k₀.1 k₀.2]
    rw [qbcGenTestFnUp, gl2ConvOp_gl2Conv_eq (isGL2TestFn_heckeTestFn _ _ w₁)
      (isGL2TestFn_heckeTestFn _ _ w₂) hf, gl2ConvOp_heckeTestFn_eq_heckeT _ _ w₂ hf,
      gl2ConvOp_heckeTestFn_eq_heckeT _ _ w₁ hf₂]; rfl
  | nonSplitT w _ => exact gl2ConvOp_heckeTestFn_eq_heckeT _ _ w hf

lemma qbcGenOpUp_mem_cuspFormsChar {d ℓ k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) (g : QBCGen F d ℓ 𝔫)
    {f : AdelicFn (quadExtField F d)}
    (hf : f ∈ CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :
    qbcGenOpUp F d ℓ k 𝔫 g f ∈
      CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ) := by
  cases g with
  | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
    exact Submodule.add_mem _ (heckeT_mem_CuspFormsChar hf) (heckeT_mem_CuspFormsChar hf)
  | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
    exact heckeT_mem_CuspFormsChar (heckeT_mem_CuspFormsChar hf)
  | nonSplitT w _ => exact heckeT_mem_CuspFormsChar hf

/-- Restricted `F₀`-side Hecke operator `qbcOpUp` on `CuspFormsChar k 𝔫₀ χ₀`. -/
def qbcOpUp {d ℓ : ℕ} (k : ℕ) [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :=
  (qbcGenOpUp F d ℓ k 𝔫 g.1).restrict fun _ hf ↦ qbcGenOpUp_mem_cuspFormsChar F 𝔫 χ g.1 hf

lemma qbcOpUp_apply {d ℓ : ℕ} (k : ℕ) [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (y : CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :
    (qbcOpUp F k 𝔫 χ g y).1 = qbcGenOpUp F d ℓ k 𝔫 g.1 y.1 := rfl

lemma qbcOpUp_comm {d ℓ : ℕ} (k : ℕ) [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g₁ g₂ : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Commute (qbcOpUp F k 𝔫 χ g₁) (qbcOpUp F k 𝔫 χ g₂) := by
  let T (w : New.FinPlace (quadExtField F d)) :
      Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :=
    (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w)).restrict fun _ hf ↦
      heckeT_mem_CuspFormsChar hf
  have hT_comm (w₁ w₂ : New.FinPlace (quadExtField F d)) : Commute (T w₁) (T w₂) := by
    ext y; exact congrFun (congrFun (heckeT_comm_on_ModularFormsChar w₁.isPrime w₂.isPrime y.2.1) _) _
  have hop (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
      (u : Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)))
      (hu : ∀ w, Commute u (T w)) : Commute u (qbcOpUp F k 𝔫 χ g) := by
    rcases g with ⟨g, _⟩
    cases g with
    | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
      have heq : qbcOpUp F k 𝔫 χ ⟨_, ‹_›⟩ = T w₁ + T w₂ := by ext y; rfl
      rw [heq]; exact (hu w₁).add_right (hu w₂)
    | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
      have heq : qbcOpUp F k 𝔫 χ ⟨_, ‹_›⟩ = T w₁ * T w₂ := by ext y; rfl
      rw [heq]; exact (hu w₁).mul_right (hu w₂)
    | nonSplitT w _ =>
      have heq : qbcOpUp F k 𝔫 χ ⟨_, ‹_›⟩ = T w := by ext y; rfl
      rw [heq]; exact hu w
  exact hop g₂ _ fun w ↦ (hop g₁ (T w) fun w' ↦ hT_comm w w').symm

lemma qbcOpUp_comm_sigma [NumberField.IsTotallyReal F] {d ℓ : ℕ} (k : ℕ)
    [NumberField.IsTotallyReal (quadExtField F d)]
    (hd : d.Prime) (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g : {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    Commute ((quadSigmaAction F d).restrict
        (p := CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ))
        (fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F (k := k) hd h2 hσ 𝔫 χ hf))
      (qbcOpUp F k 𝔫 χ g) := by
  let S_op : Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :=
    (quadSigmaAction F d).restrict fun _ hf ↦ quadSigmaAction_mem_cuspFormsChar F (k := k) hd h2 hσ 𝔫 χ hf
  let T (w : New.FinPlace (quadExtField F d)) :
      Module.End ℂ (CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :=
    (heckeT (k : ℤ) (quadExtLevel F d 𝔫) (primeIdeal0 w)).restrict fun _ hf ↦
      heckeT_mem_CuspFormsChar hf
  have hST (w : New.FinPlace (quadExtField F d)) :
      S_op * T w = T (New.FinPlace.comap (quadExtGalAut F d).toRingHom w) * S_op := by
    ext y
    exact congrFun (congrFun (quadSigmaAction_heckeT F (k : ℤ) hd hσ 𝔫 w
      (CuspFormsChar_le_CuspForms _ _ _ y.2).1.1.1.2) _) _
  have hT_comm (w₁ w₂ : New.FinPlace (quadExtField F d)) : Commute (T w₁) (T w₂) := by
    ext y; exact congrFun (congrFun (heckeT_comm_on_ModularFormsChar w₁.isPrime w₂.isPrime y.2.1) _) _
  rcases g with ⟨g, hg⟩
  cases g with
  | splitTAdd _ _ w₁ w₂ | splitUAdd _ _ w₁ w₂ =>
    have hw₂σ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ := by
      rw [← hg.2.2.2.1]; exact comap_quadExtGalAut_sq F hσ w₁
    have heq : qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = T w₁ + T w₂ := by ext y; rfl
    change S_op * qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = qbcOpUp F k 𝔫 χ ⟨_, hg⟩ * S_op
    rw [heq, mul_add, add_mul, hST w₁, hST w₂, hg.2.2.2.1, hw₂σ, add_comm]
  | splitTMul _ _ w₁ w₂ | splitUMul _ _ w₁ w₂ =>
    have hw₂σ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₂ = w₁ := by
      rw [← hg.2.2.2.1]; exact comap_quadExtGalAut_sq F hσ w₁
    have heq : qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = T w₁ * T w₂ := by ext y; rfl
    change S_op * qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = qbcOpUp F k 𝔫 χ ⟨_, hg⟩ * S_op
    rw [heq, ← mul_assoc, hST w₁, hg.2.2.2.1, mul_assoc, hST w₂, hw₂σ, ← mul_assoc,
      (hT_comm w₂ w₁).eq]
  | nonSplitT w _ =>
    have heq : qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = T w := by ext y; rfl
    change S_op * qbcOpUp F k 𝔫 χ ⟨_, hg⟩ = qbcOpUp F k 𝔫 χ ⟨_, hg⟩ * S_op
    rw [heq, hST w, hg]

/-- Word test function on `GL₂(𝔸_{F₀}^f)` representing `qbcOpUp g₀ * (L.map qbcOpUp).prod`. -/
def qbcWordTestFnUp (d ℓ k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    GL (Fin 2) (New.𝔸f (quadExtField F d)) → ℂ :=
  gl2ConvNonempty (K1 (quadExtLevel F d 𝔫)) (qbcGenTestFnUp F d ℓ k 𝔫 g₀.1)
    (L.map fun g ↦ qbcGenTestFnUp F d ℓ k 𝔫 g.1)

lemma isGL2TestFn_qbcWordTestFnUp {d ℓ k : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid}) :
    IsGL2TestFn (K1 (quadExtLevel F d 𝔫)) (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L) :=
  isGL2TestFn_gl2ConvNonempty _ (isGL2TestFn_qbcGenTestFnUp F 𝔫 g₀.1) fun φ hφ ↦ by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ; exact isGL2TestFn_qbcGenTestFnUp F 𝔫 g.1

lemma gl2ConvOp_qbcWordTestFnUp {d ℓ : ℕ} (k : ℕ) [NumberField.IsTotallyReal (quadExtField F d)]
    (𝔫 : (Ideal (𝓞 F))⁰) (χ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (g₀ : {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (L : List {g : QBCGen F d ℓ 𝔫 // g.IsValid})
    (y : CuspFormsChar (k : ℤ) (quadExtLevel F d 𝔫) (quadExtChar F d 𝔫 χ)) :
    gl2ConvOp (K1 (quadExtLevel F d 𝔫)) (qbcWordTestFnUp F d ℓ k 𝔫 g₀ L) y.1 =
      ((qbcOpUp F k 𝔫 χ g₀ * (L.map (qbcOpUp F k 𝔫 χ)).prod) y).1 := by
  have hfold : ∀ M : List {g : QBCGen F d ℓ 𝔫 // g.IsValid},
      ((M.map fun g ↦ qbcGenTestFnUp F d ℓ k 𝔫 g.1).foldr
        (fun φ acc ↦ gl2ConvOp (K1 (quadExtLevel F d 𝔫)) φ acc) y.1) =
      (((M.map (qbcOpUp F k 𝔫 χ)).prod) y).1 := fun M ↦ by
    induction M with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, List.foldr_cons, List.prod_cons, ih]
      exact gl2ConvOp_qbcGenTestFnUp F 𝔫 g.1
        (CuspFormsChar_le_CuspForms _ _ _ (((rest.map (qbcOpUp F k 𝔫 χ)).prod) y).2).1.1.1.2
  rw [qbcWordTestFnUp, gl2ConvOp_gl2ConvNonempty _ (isGL2TestFn_qbcGenTestFnUp F 𝔫 g₀.1)
    (fun φ hφ ↦ by obtain ⟨g, _, rfl⟩ := List.mem_map.mp hφ; exact isGL2TestFn_qbcGenTestFnUp F 𝔫 g.1)
    (CuspFormsChar_le_CuspForms _ _ _ y.2).1.1.1.2, hfold]
  exact gl2ConvOp_qbcGenTestFnUp F 𝔫 g₀.1
    (CuspFormsChar_le_CuspForms _ _ _ (((L.map (qbcOpUp F k 𝔫 χ)).prod) y).2).1.1.1.2

end Lib.HilbertGalois
