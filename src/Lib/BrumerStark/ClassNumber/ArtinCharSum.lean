module

public import Lib.BrumerStark.ClassNumber.SmoothedClassGroup
public import Lib.LFunctions.Factorization
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Character sums and Galois inclusion for the Artin formalism (DK Lemma 5.3)

Canonical inclusion `galIncl : Gal(H/K) →* Gal(H/F)`, base ascent of `smoothingModulusT`, and
finite character-sum identities used in the Artin formalism for smoothed `L`-values.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory
open scoped NumberField MonoidAlgebra AlgebraMonoidAlgebra TensorProduct IsMulCommutative

namespace Lib.BrumerStark.ClassNumber

/-! ### Galois inclusion and base-field ascent of `smoothingModulusT` -/

/-- Canonical embedding `Gal(H/K) →* Gal(H/F)` given by `AlgEquiv.restrictScalars F`. -/
def galIncl (F K H : Type) [Field F] [Field K] [Field H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H] :
    (H ≃ₐ[K] H) →* (H ≃ₐ[F] H) where
  toFun σ := σ.restrictScalars F
  map_one' := AlgEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl

theorem galIncl_injective (F K H : Type) [Field F] [Field K] [Field H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H] :
    Function.Injective (galIncl F K H) :=
  fun _ _ h ↦ AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x

/-- When every `v ∈ T` is unramified in `H / F`, the base-ascended smoothing modulus
`smoothingModulusT K H (primesAboveFinset F K T)` equals `smoothingModulusT F H T`. -/
theorem smoothingModulusT_baseAscent
    (F K H : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field H] [NumberField H]
    [Algebra F K] [Algebra K H] [Algebra F H] [IsScalarTower F K H]
    (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) :
    smoothingModulusT K H (primesAboveFinset F K T) = smoothingModulusT F H T := by
  have hU : ∀ u ∈ primesAboveFinset F K T, Algebra.IsUnramifiedIn (𝓞 H) u.asIdeal := by
    intro u hu Q hQp hQl
    obtain ⟨v, hvT, _⟩ := (mem_primesAboveFinset_iff F K T u).mp hu
    have _ : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q u.asIdeal v.asIdeal
    have heF : Q.ramificationIdx (𝓞 F) = 1 :=
      Ideal.ramificationIdx_eq_one_iff.mpr (hT_unram v hvT Q hQp inferInstance)
    have ht := Ideal.ramificationIdx_tower (R := 𝓞 F) u.asIdeal Q
    rw [heF] at ht
    exact Ideal.ramificationIdx_eq_one_iff.mp (Nat.eq_one_of_mul_eq_one_left ht.symm)
  have hset : primesAboveFinset K H (primesAboveFinset F K T) = primesAboveFinset F H T := by
    ext w
    rw [mem_primesAboveFinset_iff, mem_primesAboveFinset_iff]
    refine ⟨fun ⟨u, hu, _⟩ ↦ ?_, fun ⟨v, hv, hwv⟩ ↦ ?_⟩
    · obtain ⟨v, hv, _⟩ := (mem_primesAboveFinset_iff F K T u).mp hu
      exact ⟨v, hv, Ideal.LiesOver.trans w.asIdeal u.asIdeal v.asIdeal⟩
    · refine ⟨⟨w.asIdeal.under (𝓞 K), Ideal.IsPrime.under _ _, Ideal.under_ne_bot _ w.ne_bot⟩,
        (mem_primesAboveFinset_iff F K T _).mpr ⟨v, hv, ⟨by
          rw [Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) (C := 𝓞 H)]; exact hwv.over⟩⟩, ⟨rfl⟩⟩
  ext <;> simp only [smoothingModulusT]
  rw [rayIdealT_eq_prod_primesAboveFinset K H _ hU,
    rayIdealT_eq_prod_primesAboveFinset F H _ hT_unram, hset]

/-! ### Artin formalism for `(∅, T)`-smoothed Hecke `L`-values at `0` -/

lemma qmk_eq_one_iff {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (g : G) :
    (QuotientGroup.mk g : G ⧸ H) = 1 ↔ g ∈ H := by
  rw [← QuotientGroup.mk_one, QuotientGroup.eq, mul_one, inv_mem_iff]

lemma card_charGroup_eq (A : Type) [CommGroup A] [Fintype A] :
    Nat.card (A →* ℂˣ) = Nat.card A := by
  let e : AddChar (Additive A) ℂ ≃ (A →* ℂˣ) :=
    { toFun := fun f ↦
        { toFun := fun g ↦ Units.mk (f (Additive.ofMul g)) (f (Additive.ofMul g⁻¹))
            (by rw [← f.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one, f.map_zero_eq_one])
            (by rw [← f.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one, f.map_zero_eq_one])
          map_one' := Units.ext (by simp)
          map_mul' := fun _ _ ↦ Units.ext (by simp [f.map_add_eq_mul]) }
      invFun := fun ψ ↦ ⟨fun x ↦ (ψ (Additive.toMul x) : ℂ), by simp, fun _ _ ↦ by simp⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, AddChar.card_eq,
    ← Nat.card_eq_fintype_card, Nat.card_congr Additive.ofMul.symm]

lemma res_fiber_eq {A : Type} [CommGroup A] [Fintype A] (H₀ : Subgroup A) (φ : H₀ →* ℂˣ) :
    open Classical in
    (Finset.univ.filter (fun ψ : A →* ℂˣ ↦ ψ.comp H₀.subtype = φ)).card = Nat.card (A ⧸ H₀) := by
  classical
  let res : (A →* ℂˣ) →* (H₀ →* ℂˣ) := ⟨⟨fun ψ ↦ ψ.comp H₀.subtype, by ext; rfl⟩, fun _ _ ↦ by ext; rfl⟩
  let kerEquiv : res.ker ≃ ((A ⧸ H₀) →* ℂˣ) :=
    { toFun := fun ψ ↦ QuotientGroup.lift H₀ ψ.1 fun h hh ↦ by simpa [res] using DFunLike.congr_fun ψ.2 ⟨h, hh⟩
      invFun := fun χ ↦ ⟨χ.comp (QuotientGroup.mk' H₀), by ext ⟨h, hh⟩; simp [res, (qmk_eq_one_iff H₀ h).mpr hh]⟩
      left_inv := fun _ ↦ Subtype.ext (by ext; rfl)
      right_inv := fun _ ↦ by ext; rfl }
  have hker : Nat.card res.ker = Nat.card (A ⧸ H₀) := by rw [Nat.card_congr kerEquiv, card_charGroup_eq]
  have hrange : Nat.card res.range = Nat.card (H₀ →* ℂˣ) :=
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := A ⧸ H₀)) <| by
      have hmul := Subgroup.card_mul_index res.ker
      rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv,
        hker, card_charGroup_eq, ← Subgroup.card_mul_index H₀, Subgroup.index_eq_card,
        mul_comm (Nat.card (A ⧸ H₀)), ← card_charGroup_eq H₀] at hmul
      exact hmul
  have huniv : Finset.univ.filter (fun χ : H₀ →* ℂˣ ↦ χ ∈ res.range) = Finset.univ :=
    Finset.eq_univ_of_card _ <| by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hrange, Nat.card_eq_fintype_card]
  obtain ⟨ψ₀, hψ₀⟩ := (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ φ)).2
  let fibEquiv : ((A ⧸ H₀) →* ℂˣ) ≃ {ψ : A →* ℂˣ // ψ.comp H₀.subtype = φ} :=
    { toFun := fun χ ↦ ⟨ψ₀ * χ.comp (QuotientGroup.mk' H₀), by ext ⟨h, hh⟩; simp [← hψ₀, res, (qmk_eq_one_iff H₀ h).mpr hh]⟩
      invFun := fun ψ ↦ QuotientGroup.lift H₀ (ψ.1 * ψ₀⁻¹) fun h hh ↦ by
        change ψ.1 h * (ψ₀ h)⁻¹ = 1
        rw [mul_inv_eq_one]
        exact (DFunLike.congr_fun ψ.2 ⟨h, hh⟩).trans (DFunLike.congr_fun hψ₀ ⟨h, hh⟩).symm
      left_inv := fun _ ↦ by ext; simp [mul_comm]
      right_inv := fun _ ↦ Subtype.ext (by ext; simp) }
  rw [← Fintype.card_coe _, ← Nat.card_eq_fintype_card,
    Nat.card_congr ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans fibEquiv.symm), card_charGroup_eq]

lemma prod_one_sub_charEval_mul_tower {A : Type} [CommGroup A] [Fintype A]
    (H₀ : Subgroup A) (φ : H₀ →* ℂˣ) (x : A) (X : ℂ) :
    open Classical in
    let d := orderOf (QuotientGroup.mk x : A ⧸ H₀)
    have hxd : x ^ d ∈ H₀ := (qmk_eq_one_iff H₀ (x ^ d)).mp (by rw [QuotientGroup.mk_pow, pow_orderOf_eq_one])
    ∏ ψ ∈ Finset.univ.filter (fun ψ : A →* ℂˣ ↦ ψ.comp H₀.subtype = φ),
        ((1 : ℂ) - (ψ x : ℂ) * X) =
      ((1 : ℂ) - (φ ⟨x ^ d, hxd⟩ : ℂ) * X ^ d) ^ Nat.card (A ⧸ (H₀ ⊔ Subgroup.zpowers x)) := by
  classical
  intro d hxd
  let K₁ : Subgroup A := H₀ ⊔ Subgroup.zpowers x
  let H₁ : Subgroup K₁ := H₀.subgroupOf K₁
  let x₁ : K₁ := ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
  let φ₁ : H₁ →* ℂˣ := φ.comp ⟨⟨fun k ↦ ⟨k.1.1, k.2⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hcomp : ∀ ψ : A →* ℂˣ, ψ.comp H₀.subtype = φ ↔ (ψ.comp K₁.subtype).comp H₁.subtype = φ₁ := fun ψ ↦
    ⟨fun h ↦ by ext ⟨k, hk⟩; exact congrArg Units.val (DFunLike.congr_fun h ⟨k.1, hk⟩),
     fun h ↦ by ext ⟨a, ha⟩; exact congrArg Units.val (DFunLike.congr_fun h ⟨⟨a, Subgroup.mem_sup_left ha⟩, ha⟩)⟩
  let t := Finset.univ.filter (fun η : K₁ →* ℂˣ ↦ η.comp H₁.subtype = φ₁)
  rw [show Finset.univ.filter (fun ψ : A →* ℂˣ ↦ ψ.comp H₀.subtype = φ) =
      Finset.univ.filter (fun ψ : A →* ℂˣ ↦ (ψ.comp K₁.subtype).comp H₁.subtype = φ₁) from by ext ψ; simp [hcomp],
    ← Finset.prod_fiberwise_of_maps_to (g := fun ψ : A →* ℂˣ ↦ ψ.comp K₁.subtype) (t := t)
      (fun ψ hψ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2⟩)]
  have hfib : ∀ η ∈ t, (∏ ψ ∈ (Finset.univ.filter (fun ψ : A →* ℂˣ ↦ (ψ.comp K₁.subtype).comp H₁.subtype = φ₁)).filter
      (fun ψ ↦ ψ.comp K₁.subtype = η), ((1 : ℂ) - (ψ x : ℂ) * X)) = ((1 : ℂ) - (η x₁ : ℂ) * X) ^ Nat.card (A ⧸ K₁) := fun η hη ↦ by
    have hflt : (Finset.univ.filter (fun ψ : A →* ℂˣ ↦ (ψ.comp K₁.subtype).comp H₁.subtype = φ₁)).filter
        (fun ψ ↦ ψ.comp K₁.subtype = η) = Finset.univ.filter (fun ψ : A →* ℂˣ ↦ ψ.comp K₁.subtype = η) := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact (Finset.mem_filter.mp hη).2, h⟩⟩
    rw [hflt, Finset.prod_congr rfl fun ψ hψ ↦ by rw [show ψ x = (ψ.comp K₁.subtype) x₁ from rfl, (Finset.mem_filter.mp hψ).2],
      Finset.prod_const, res_fiber_eq K₁ η]
  rw [Finset.prod_congr rfl hfib, Finset.prod_pow]; congr 1
  have hq : Nat.card (K₁ ⧸ H₁) = d := by
    let q : K₁ →* Subgroup.zpowers (QuotientGroup.mk x : A ⧸ H₀) :=
      ((QuotientGroup.mk' H₀).comp K₁.subtype).codRestrict _ fun ⟨k, hk⟩ ↦ by
        rcases Subgroup.mem_sup.mp hk with ⟨a, ha, b, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by simp [(qmk_eq_one_iff H₀ a).mpr ha]⟩
    have hq_surj : Function.Surjective q := fun ⟨_, n, rfl⟩ ↦ ⟨x₁ ^ n, Subtype.ext (by simp [q, x₁])⟩
    have hq_ker : q.ker = H₁ := by
      ext ⟨k, hk⟩
      simp only [MonoidHom.mem_ker, q, MonoidHom.codRestrict_apply, Subtype.ext_iff, OneMemClass.coe_one,
        MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply, H₁, Subgroup.mem_subgroupOf]
      exact qmk_eq_one_iff H₀ k
    have hcz : Nat.card (Subgroup.zpowers (QuotientGroup.mk x : A ⧸ H₀)) = d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
    rw [← hcz, ← hq_ker]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hq_surj).toEquiv
  have hinj : Set.InjOn (fun η : K₁ →* ℂˣ ↦ (η x₁ : ℂ)) (t : Set (K₁ →* ℂˣ)) := by
    intro η₁ h₁ η₂ h₂ heq
    have hsub : K₁ ≤ (MonoidHom.eqLocus η₁ η₂).map K₁.subtype := sup_le
      (fun a ha ↦ ⟨⟨a, Subgroup.mem_sup_left ha⟩,
        show η₁ ⟨a, Subgroup.mem_sup_left ha⟩ = η₂ ⟨a, Subgroup.mem_sup_left ha⟩ from
          (DFunLike.congr_fun (Finset.mem_filter.mp h₁).2 ⟨⟨a, Subgroup.mem_sup_left ha⟩, ha⟩).trans
          (DFunLike.congr_fun (Finset.mem_filter.mp h₂).2 ⟨⟨a, Subgroup.mem_sup_left ha⟩, ha⟩).symm, rfl⟩)
      (Subgroup.zpowers_le.mpr ⟨x₁, Units.ext heq, rfl⟩)
    ext ⟨k, hk⟩; obtain ⟨k', hk', heqk⟩ := hsub hk
    exact congrArg Units.val ((Subtype.ext heqk : k' = ⟨k, hk⟩) ▸ hk')
  let S := t.image (fun η : K₁ →* ℂˣ ↦ (η x₁ : ℂ))
  have hS_card : S.card = d := by rw [Finset.card_image_of_injOn hinj, res_fiber_eq H₁ φ₁, hq]
  have himg : (∏ z ∈ S, ((1 : ℂ) - z * X)) = ∏ η ∈ t, ((1 : ℂ) - (η x₁ : ℂ) * X) :=
    Finset.prod_image fun _ h₁ _ h₂ heq ↦ hinj h₁ h₂ heq
  rw [← himg]
  let a₀ : ℂ := (φ ⟨x ^ d, hxd⟩ : ℂ)
  have hroot : ∀ z ∈ S, z ^ d = a₀ := fun z hz ↦ by
    obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hz
    rw [show (η x₁ : ℂ) ^ d = ((η (x₁ ^ d) : ℂˣ) : ℂ) by simp [map_pow],
      show x₁ ^ d = (⟨⟨x ^ d, Subgroup.mem_sup_left hxd⟩, hxd⟩ : H₁).1 from Subtype.ext (by simp [x₁])]
    exact congrArg Units.val (DFunLike.congr_fun (Finset.mem_filter.mp hη).2 ⟨⟨x ^ d, Subgroup.mem_sup_left hxd⟩, hxd⟩)
  have hd_pos : 0 < d := orderOf_pos _
  have hpoly : (∏ z ∈ S, (Polynomial.X - Polynomial.C z)) = Polynomial.X ^ d - Polynomial.C a₀ :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (p := ∏ z ∈ S, (Polynomial.X - Polynomial.C z)) (q := Polynomial.X ^ d - Polynomial.C a₀)
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_X_pow_sub_C _ hd_pos.ne')
      (Finset.prod_dvd_of_coprime ((Polynomial.pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
        fun z hz ↦ Polynomial.dvd_iff_isRoot.mpr (by simp [hroot z hz]))
      (by rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]; simp [hS_card])).symm
  by_cases hX : X = 0
  · subst hX; simp [hd_pos.ne']
  · have hmul := congrArg (X ^ d * ·) (congrArg (Polynomial.eval X⁻¹) hpoly)
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow] at hmul
    conv_lhs at hmul =>
      rw [show X ^ d = X ^ S.card from congrArg (X ^ ·) hS_card.symm, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    simp_rw [mul_sub, mul_inv_cancel₀ hX, mul_comm X] at hmul
    rwa [← mul_pow, mul_inv_cancel₀ hX, one_pow, mul_comm (X ^ d) a₀] at hmul

lemma pow_smul_frob (F H : Type) [Field F] [NumberField F] [Field H] [NumberField H]
    [Algebra F H] (σ : H ≃ₐ[F] H) (w : Ideal (𝓞 H)) (hσ : IsArithFrobAt (𝓞 F) σ w)
    (k : ℕ) (x : 𝓞 H) :
    (Ideal.Quotient.mk w) ((σ ^ k) • x) =
      (Ideal.Quotient.mk w x) ^ (Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) w) ^ k) := by
  induction k with
  | zero => simp
  | succ k hk =>
    rw [pow_succ', mul_smul]
    have hstep := hσ ((σ ^ k) • x)
    change σ • ((σ ^ k) • x) - ((σ ^ k) • x) ^ Nat.card (𝓞 F ⧸ Ideal.under (𝓞 F) w) ∈ w at hstep
    change Ideal.Quotient.mk w (σ • ((σ ^ k) • x)) = _
    rw [Ideal.Quotient.eq.mpr hstep, map_pow, hk, ← pow_mul, ← pow_succ]

end Lib.BrumerStark.ClassNumber
