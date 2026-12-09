module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.FiniteDim.IntegralLatticeFG
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Commutativity of `heckeAlgebraOn` and `q`-expansion linear-independence helpers

Proves `heckeAlg_mul_comm` / `heckeAlgCommRing`, `qExpansion_map_linearIndependent`,
`qExpansion_eq_zero_of_restrict_eq_zero`, `qExpToFun_sum`, `qExpToFun_map_smul`, and defines the
wrapper `HeckeWrap` for avoiding diamond conflicts when endowing `heckeAlgebraOn` with `CommRing`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

theorem heckeAlg_mul_comm {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (x y : Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM) : x * y = y * x := by
  have hgen : ∀ v₁ v₂ : S,
      Commute ((heckeQ k 𝔫 ψ (primeIdeal0 v₁.1)).restrict (hM v₁.1 v₁.2))
        ((heckeQ k 𝔫 ψ (primeIdeal0 v₂.1)).restrict (hM v₂.1 v₂.2)) := fun v₁ v₂ ↦
    LinearMap.ext fun ⟨c, hc⟩ ↦ Subtype.ext <|
      heckeQ_comm k 𝔫 ψ (primeIdeal0_isPrime v₁.1) (primeIdeal0_isPrime v₂.1) c
  have hsub : ∀ a ∈ Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM,
      ∀ b ∈ Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM, a * b = b * a := fun a ha b hb ↦ by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨v₁, rfl⟩
      induction hb using Algebra.adjoin_induction with
      | mem y hy => rcases hy with ⟨v₂, rfl⟩; exact (hgen v₁ v₂).eq
      | algebraMap r => exact (Algebra.commutes r _).symm
      | add y₁ y₂ _ _ ih₁ ih₂ => rw [mul_add, add_mul, ih₁, ih₂]
      | mul y₁ y₂ _ _ ih₁ ih₂ => rw [← mul_assoc, ih₁, mul_assoc, ih₂, ← mul_assoc]
    | algebraMap r => exact Algebra.commutes r b
    | add x₁ x₂ _ _ ih₁ ih₂ => rw [add_mul, mul_add, ih₁, ih₂]
    | mul x₁ x₂ _ _ ih₁ ih₂ => rw [mul_assoc, ih₂, ← mul_assoc, ih₁, mul_assoc]
  exact Subtype.ext (hsub x.1 x.2 y.1 y.2)

@[instance_reducible]
def heckeAlgCommRing {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) (ψ : NarrowRayClassGroup 𝔫 →* Rˣ)
    (S : Set (HeightOneSpectrum (𝓞 F))) (M : Submodule R (QExpansion F R))
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M) :
    CommRing (Lib.BrumerStark.heckeAlgebraOn k 𝔫 ψ S M hM) :=
  { (inferInstance : Ring _) with mul_comm := heckeAlg_mul_comm k 𝔫 ψ S M hM }

lemma exists_fin_eval_injective {I E : Type} [Field E] :
    ∀ {n : ℕ} (u : Fin n → (I → E)), LinearIndependent E u →
      ∃ p : Fin n → I, ∀ {K' : Type} [Field K'] (ι : E →+* K') (c : Fin n → K'),
        (∀ k, ∑ i, c i * ι (u i (p k)) = 0) → c = 0
  | 0, _, _ => ⟨Fin.elim0, fun _ c _ ↦ funext fun i ↦ i.elim0⟩
  | n + 1, u, hu => by
    obtain ⟨p', hp'⟩ := exists_fin_eval_injective (u ∘ Fin.castSucc)
      (hu.comp Fin.castSucc (Fin.castSucc_injective n))
    let L : (Fin n → E) →ₗ[E] (Fin n → E) :=
      { toFun := fun b k ↦ ∑ j, b j * u j.castSucc (p' k)
        map_add' := fun _ _ ↦ funext fun k ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r _ ↦ funext fun k ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have hLinj : Function.Injective L := (injective_iff_map_eq_zero L).mpr fun b hb ↦
      hp' (RingHom.id E) b fun k ↦ congr_fun hb k
    obtain ⟨a, ha⟩ := LinearMap.injective_iff_surjective.mp hLinj (fun k ↦ u (Fin.last n) (p' k))
    let w : I → E := u (Fin.last n) - ∑ j, a j • u j.castSucc
    have hw0 : w ≠ 0 := fun h ↦ by
      have hlin := Fintype.linearIndependent_iff.mp hu (Fin.snoc (-a) 1) (by
        ext x
        have hx := congr_fun h x
        simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          sub_eq_zero] at hx
        simp [Fin.sum_univ_castSucc, hx]) (Fin.last n)
      simp at hlin
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hw0
    refine ⟨Fin.snoc p' x₀, fun {K'} _ ι c hc ↦ ?_⟩
    have hc' : ∀ j : Fin n, c j.castSucc + c (Fin.last n) * ι (a j) = 0 := funext_iff.mp <|
      hp' ι (fun j ↦ c j.castSucc + c (Fin.last n) * ι (a j)) fun k ↦ by
        have hk := hc k.castSucc
        have hak := congr_fun ha k
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hak
        simp only [Fin.snoc_castSucc, Fin.sum_univ_castSucc] at hk
        rw [← hak, map_sum, Finset.mul_sum] at hk
        calc ∑ j : Fin n, (c j.castSucc + c (Fin.last n) * ι (a j)) * ι (u j.castSucc (p' k))
            = ∑ j : Fin n, c j.castSucc * ι (u j.castSucc (p' k)) +
                ∑ j : Fin n, c (Fin.last n) * ι (a j * u j.castSucc (p' k)) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by simp only [map_mul]; ring
          _ = 0 := hk
    have hlast : c (Fin.last n) = 0 := by
      have hn := hc (Fin.last n)
      simp only [Fin.snoc_last, Fin.sum_univ_castSucc] at hn
      have hmul : c (Fin.last n) * ι (w x₀) = 0 := by
        simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub,
          map_sum, map_mul]
        calc c (Fin.last n) * (ι (u (Fin.last n) x₀) - ∑ j, ι (a j) * ι (u j.castSucc x₀))
            = (∑ j : Fin n, (-c (Fin.last n) * ι (a j)) * ι (u j.castSucc x₀)) +
                c (Fin.last n) * ι (u (Fin.last n) x₀) := by
              rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ j : Fin n, c j.castSucc * ι (u j.castSucc x₀) +
                c (Fin.last n) * ι (u (Fin.last n) x₀) := by
              congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
                rw [eq_neg_of_add_eq_zero_left (hc' j)]; ring
          _ = 0 := hn
      exact (mul_eq_zero.mp hmul).resolve_right (mt (map_eq_zero ι).mp hx₀)
    ext i
    refine Fin.lastCases hlast (fun j ↦ ?_) i
    simpa [hlast] using hc' j

lemma qExpansion_map_linearIndependent {F : Type} [Field F] [NumberField F]
    {E K' : Type} [Field E] [Field K'] (ι : E →+* K') {κ : Type*} [Fintype κ]
    {v : κ → QExpansion F E} (hv : LinearIndependent E v) :
    LinearIndependent K' (fun i ↦ QExpansion.map ι (v i)) := by
  let e : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let u : Fin (Fintype.card κ) → (QExpIndex F → E) := fun i ↦ qExpToFun (v (e.symm i))
  have hu : LinearIndependent E u :=
    (hv.comp e.symm e.symm.injective).map' (qExpToFun (F := F) (A := E)).toLinearMap
      (LinearEquiv.ker _)
  obtain ⟨p, hp⟩ := exists_fin_eval_injective u hu
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc' : c ∘ e.symm = 0 := hp ι (c ∘ e.symm) fun k ↦ by
    have h0 := congrArg (fun d ↦ qExpToFun d (p k)) hc
    rw [map_sum, Finset.sum_apply, map_zero, Pi.zero_apply] at h0
    have h1 : ∀ i : κ, qExpToFun (c i • QExpansion.map ι (v i)) (p k) =
        c i * ι (qExpToFun (v i) (p k)) := fun i ↦ by cases p k <;> rfl
    simp_rw [h1] at h0
    have h2 : ∑ i : Fin (Fintype.card κ), c (e.symm i) * ι (u i (p k)) =
        ∑ i : κ, c i * ι (qExpToFun (v i) (p k)) :=
      (Fintype.sum_equiv e.symm _ _ fun i ↦ by simp [u]).trans rfl
    exact h2.trans h0
  intro i
  have hi := congrArg (fun f : Fin (Fintype.card κ) → K' ↦ f (e i)) hc'
  rw [Function.comp_apply, Equiv.symm_apply_apply] at hi
  exact hi

lemma qExpansion_eq_zero_of_restrict_eq_zero
    (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    ∃ J : Finset (QExpIndex F), ∀ {A : Type} [CommRing A],
      ∀ c ∈ formsOver P k (K1 𝔫) A, (∀ j ∈ J, qExpToFun c j = 0) → c = 0 := by
  classical
  obtain ⟨J, p, hp⟩ := exists_finset_qExp_retraction P k 𝔫
  let vQ : J → QExpansion F ℤ := fun j ↦ (p (Pi.single j (1 : ℤ))).1
  have hrep : ∀ {A : Type} [CommRing A], ∀ c ∈ formsOver P k (K1 𝔫) A,
      c = ∑ j : J, qExpToFun c j.1 • QExpansion.map (Int.castRingHom A) (vQ j) := by
    intro A _ c hc
    induction hc using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨x, hx, rfl⟩
      have hres : qExpRestrict (F := F) (A := ℤ) J x =
          ∑ j : J, qExpToFun x j.1 • Pi.single j (1 : ℤ) := by
        ext t; simp [qExpRestrict, Finset.sum_apply, Pi.single_apply]
      have hx_eq : x = ∑ j : J, qExpToFun x j.1 • vQ j := by
        have hp_eq := congrArg Subtype.val (hp ⟨x, hx⟩)
        dsimp only at hp_eq
        rw [hres, map_sum, Submodule.coe_sum] at hp_eq
        simp_rw [map_smul, Submodule.coe_smul_of_tower] at hp_eq
        exact hp_eq.symm
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul A]
      congr 1; cases j.1 <;> rfl
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      conv_lhs => rw [h₁, h₂]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_add, Pi.add_apply, add_smul]
    | smul a x _ hx =>
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_smul]
  refine ⟨J, fun c hc hzero ↦ ?_⟩
  rw [hrep c hc]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [hzero j.1 j.2]

lemma qExpToFun_sum {F A ι : Type*} [Field F] [NumberField F] [CommRing A]
    (s : Finset ι) (f : ι → QExpansion F A) (j : QExpIndex F) :
    qExpToFun (∑ i ∈ s, f i) j = ∑ i ∈ s, qExpToFun (f i) j := by
  classical
  induction s using Finset.induction_on with
  | empty => cases j <;> simp [qExpToFun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : qExpToFun (f a + ∑ x ∈ s, f x) j =
        qExpToFun (f a) j + qExpToFun (∑ x ∈ s, f x) j := by cases j <;> rfl
    rw [hadd, ih]

lemma qExpToFun_map_smul {F A B : Type*} [Field F] [NumberField F]
    [CommRing A] [CommRing B] (φ : A →+* B) (r : A) (c : QExpansion F A) :
    QExpansion.map φ (r • c) = φ r • QExpansion.map φ c := by
  apply (qExpToFun (F := F) (A := B)).injective
  ext j; cases j <;> simp [qExpToFun, QExpansion.map, smul_eq_mul, map_mul]

/-- Wrapper type avoiding diamond conflicts when endowing `heckeAlgebraOn` with `CommRing`. -/
structure HeckeWrap (T : Type) : Type where
  val : T

end Lib.HilbertModularForms
