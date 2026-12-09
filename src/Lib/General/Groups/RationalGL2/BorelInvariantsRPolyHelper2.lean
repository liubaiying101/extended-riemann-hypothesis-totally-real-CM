module

public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper1
public import Lib.General.Groups.RationalGL2.RPolyDef
import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Helper part 2 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

/-- When all `b_τ` are killed (`B₀ = Finset.univ`), `H⁰(B, R'_1 / 𝔟') = R₀[a_τ, d_τ]` (`BS2` L711). -/
theorem borelInvariants_rPoly_univ_eq (m₀ : ℕ) (f : rPolyRing R₀ m₀ Finset.univ) :
    (f : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈ borelFixed ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) ↔
      f ∈ Algebra.adjoin R₀
        (Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matA R₀ τ)) ∪
          Set.range (fun τ : Fin m₀ ↦ rPolyMk R₀ Finset.univ (matD R₀ τ))) := by
  let _ := ‹Module.Free ℤ R₀›
  constructor
  · intro hf
    let π : matrixCoordRing R₀ m₀ →ₐ[R₀] matrixCoordRing R₀ m₀ :=
      MvPolynomial.aeval fun ⟨τ, a, b⟩ ↦
        if a = 0 ∧ b = 1 then 0 else MvPolynomial.X (τ, a, b)
    have hπ_mk : ∀ q, rPolyMk R₀ Finset.univ (π q) = rPolyMk R₀ Finset.univ q := fun q ↦ by
      change (rPolyMk R₀ Finset.univ).comp π q = rPolyMk R₀ Finset.univ q
      congr 1
      refine MvPolynomial.algHom_ext fun ⟨τ, a, b⟩ ↦ ?_
      simp only [AlgHom.comp_apply, π, MvPolynomial.aeval_X]
      split_ifs with h
      · rw [map_zero]; symm
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (Ideal.subset_span ⟨τ, Finset.mem_univ τ, by rcases h with ⟨rfl, rfl⟩; rfl⟩)
      · rfl
    obtain ⟨p₀, hp₀⟩ := Ideal.Quotient.mk_surjective f
    let p := π p₀
    have hp_eq : rPolyMk R₀ Finset.univ p = f := (hπ_mk p₀).trans hp₀
    have hnoB : ∀ q : matrixCoordRing R₀ m₀, ∀ s ∈ (π q).support, ∀ τ : Fin m₀, s (τ, 0, 1) = 0 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        intro s hs τ
        simp only [π, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hs
        split_ifs at hs with hs0
        · subst hs0; rfl
        · exact absurd rfl hs
      | add q₁ q₂ h₁ h₂ =>
        intro s hs τ
        rw [map_add] at hs
        rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hs₁ | hs₂
        · exact h₁ s hs₁ τ
        · exact h₂ s hs₂ τ
      | mul_X q v ih =>
        intro s hs τ
        rw [map_mul] at hs
        rcases v with ⟨τ₀, a₀, b₀⟩
        simp only [π, MvPolynomial.aeval_X] at hs
        split_ifs at hs with h01
        · simp at hs
        · rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs) with ⟨s₁, hs₁, s₂, hs₂, rfl⟩
          simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hs₂
          split_ifs at hs₂ with hs₂'
          · subst hs₂'
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
            rw [ih s₁ hs₁ τ, zero_add]
            split_ifs with heq
            · exfalso; apply h01
              have h2 := congrArg (fun x : Fin m₀ × Fin 2 × Fin 2 ↦ x.2) heq
              cases h2; exact ⟨rfl, rfl⟩
            · rfl
          · exact absurd rfl hs₂
    let degC : ((Fin m₀ × Fin 2 × Fin 2) →₀ ℕ) → ℕ := fun s ↦ ∑ τ : Fin m₀, s (τ, 1, 0)
    let pComp (k : ℕ) : matrixCoordRing R₀ m₀ :=
      ∑ s ∈ p.support.filter (fun s ↦ degC s = k), MvPolynomial.monomial s (p.coeff s)
    have hp_sum : p = ∑ k ∈ p.support.image degC, pComp k :=
      ((Finset.sum_fiberwise_of_maps_to
        (fun _ hx ↦ Finset.mem_image_of_mem degC hx)
        (fun s ↦ MvPolynomial.monomial s (p.coeff s))).trans p.as_sum.symm).symm
    have hpow_fixed : ∀ {x : rPolyRing R₀ m₀ Finset.univ} (n : ℕ),
        (x : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈ borelFixed ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) →
        ((x ^ n : rPolyRing R₀ m₀ Finset.univ) : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
          borelFixed ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) := fun {x} n hx ↦ by
      induction n with
      | zero =>
        simpa using rPolyBMod_coact_algebraMap ℤ R₀ Finset.univ (1 : R₀)
      | succ k ih =>
        rw [pow_succ]
        exact rPolyMk_mul_mem_borelFixed ℤ R₀ Finset.univ ih hx
    have hmon_wt : ∀ (s : (Fin m₀ × Fin 2 × Fin 2) →₀ ℕ) (c : R₀),
        (∀ τ, s (τ, 0, 1) = 0) →
        (rPolyMk R₀ Finset.univ (MvPolynomial.monomial s c) : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
          borelWeightSpace ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) (-(degC s : ℤ)) (degC s : ℤ) := by
      intro s c hsB
      rw [MvPolynomial.monomial_eq]
      have hC : (rPolyMk R₀ Finset.univ (MvPolynomial.C c) : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
          borelWeightSpace ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) 0 0 :=
        rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ
          (by simpa using rPolyBMod_coact_algebraMap ℤ R₀ Finset.univ c)
      have hprod : ∀ (T : Finset (Fin m₀ × Fin 2 × Fin 2)),
          (∀ v ∈ T, ¬ (v.2.1 = 0 ∧ v.2.2 = 1)) →
          (rPolyMk R₀ Finset.univ (∏ v ∈ T, (MvPolynomial.X v : matrixCoordRing R₀ m₀) ^ s v) :
            rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
          borelWeightSpace ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ)
            (-((∑ v ∈ T, if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0 : ℕ) : ℤ))
            ((∑ v ∈ T, if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0 : ℕ) : ℤ) := by
        intro T hT
        induction T using Finset.induction with
        | empty =>
          simp only [Finset.prod_empty, map_one, Finset.sum_empty, Nat.cast_zero, neg_zero]
          exact rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ
            (by simpa using hpow_fixed 0 (rPolyBMod_coact_algebraMap ℤ R₀ Finset.univ 1))
        | @insert v T hv ih =>
          rw [Finset.prod_insert hv, map_mul, Finset.sum_insert hv]
          have hv_wt : (rPolyMk R₀ Finset.univ ((MvPolynomial.X v : matrixCoordRing R₀ m₀) ^ s v) :
              rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
              borelWeightSpace ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ)
                (-((if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0 : ℕ) : ℤ))
                ((if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0 : ℕ) : ℤ) := by
            rcases v with ⟨τ, a, b⟩
            fin_cases a <;> fin_cases b
            · simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, false_and, ↓reduceIte,
                Nat.cast_zero, neg_zero]
              rw [map_pow]
              exact rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ
                (hpow_fixed _ (rPolyMk_matAD_mem_borelFixed ℤ R₀ (Finset.mem_univ τ)).1)
            · exact absurd ⟨rfl, rfl⟩ (hT (τ, 0, 1) (Finset.mem_insert_self _ _))
            · simp only [Fin.mk_one, Fin.isValue, Fin.zero_eta, and_self, ↓reduceIte]
              induction s (τ, 1, 0) with
              | zero =>
                simp only [pow_zero, map_one, Nat.cast_zero, neg_zero]
                exact rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ
                  (by simpa using hpow_fixed 0 (rPolyBMod_coact_algebraMap ℤ R₀ Finset.univ 1))
              | succ k ihk =>
                rw [pow_succ, map_mul]
                change (rPolyMk R₀ Finset.univ (MvPolynomial.X (τ, 1, 0) ^ k) *
                    rPolyMk R₀ Finset.univ (matC R₀ τ) : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈ _
                have hmul := rPolyBMod_coactT_mul ℤ R₀ Finset.univ ihk
                  (rPolyMk_matC_mem_weight ℤ R₀ Finset.univ τ)
                convert hmul using 2
                · rw [Nat.cast_succ, neg_add]
                · rw [Nat.cast_succ]
            · dsimp only
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 one_ne_zero), Nat.cast_zero, neg_zero, map_pow]
              exact rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ
                (hpow_fixed _ (rPolyMk_matAD_mem_borelFixed ℤ R₀ (Finset.mem_univ τ)).2)
          have hmul := rPolyBMod_coactT_mul ℤ R₀ Finset.univ hv_wt
            (ih fun u hu ↦ hT u (Finset.mem_insert_of_mem hu))
          convert hmul using 2 <;> push_cast <;> omega
      have hT : ∀ v ∈ s.support, ¬ (v.2.1 = 0 ∧ v.2.2 = 1) := by
        intro ⟨τ, a, b⟩ hv ⟨ha, hb⟩
        subst ha hb
        exact (Finsupp.mem_support_iff.mp hv) (hsB τ)
      have hdeg : (∑ v ∈ s.support, if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0) = degC s := by
        have h1 : (∑ v ∈ s.support, if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0) =
            ∑ v : Fin m₀ × Fin 2 × Fin 2, if v.2.1 = 1 ∧ v.2.2 = 0 then s v else 0 :=
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
            simp only [Finsupp.mem_support_iff, not_not] at hv
            simp [hv]
        rw [h1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Fintype.sum_prod_type]
        simp [Fin.sum_univ_two]
      change (rPolyMk R₀ Finset.univ (MvPolynomial.C c *
          ∏ v ∈ s.support, (MvPolynomial.X v : matrixCoordRing R₀ m₀) ^ s v) :
        rPolyBMod ℤ R₀ m₀ Finset.univ) ∈ _
      rw [map_mul]
      have hmul := rPolyBMod_coactT_mul ℤ R₀ Finset.univ hC (hprod s.support hT)
      rw [hdeg] at hmul
      simpa using hmul
    have hcomp_wt : ∀ k : ℕ,
        (rPolyMk R₀ Finset.univ (pComp k) : rPolyBMod ℤ R₀ m₀ Finset.univ) ∈
          borelWeightSpace ℤ (rPolyBMod ℤ R₀ m₀ Finset.univ) (-(k : ℤ)) (k : ℤ) := by
      intro k
      rw [map_sum]
      refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      rw [← hs.2]
      exact hmon_wt s (p.coeff s) (hnoB p₀ s hs.1)
    let M_T := rPolyBMod ℤ R₀ m₀ Finset.univ
    let _ : TauCeti.Comodule ℤ (MonoidAlgebra ℤ (Multiplicative (ULift.{0} (Fin 2) →₀ ℤ))) M_T :=
      bResT ℤ M_T
    let proj := TauCeti.Comodule.weightProj ℤ
      (Multiplicative (ULift.{0} (Fin 2) →₀ ℤ)) M_T (torusWeight.{0} 0 0)
    have hproj_f : proj (f : M_T) = f :=
      TauCeti.Comodule.weightProj_of_mem (rPolyBMod_mem_weight0_of_fixed ℤ R₀ Finset.univ hf)
    have hproj_sum : proj (f : M_T) = rPolyMk R₀ Finset.univ (pComp 0) := by
      have hsum1 : proj (f : M_T) =
          ∑ k ∈ p.support.image degC,
            proj (rPolyMk R₀ Finset.univ (pComp k) : M_T) := by
        conv_lhs => rw [← hp_eq, hp_sum]
        rw [map_sum]
        exact map_sum proj _ _
      rw [hsum1, Finset.sum_eq_single 0]
      · have h0' : (rPolyMk R₀ Finset.univ (pComp 0) : M_T) ∈ borelWeightSpace ℤ M_T 0 0 := by
          simpa using hcomp_wt 0
        exact TauCeti.Comodule.weightProj_of_mem h0'
      · intro k _ hk0
        have hne : torusWeight.{0} 0 0 ≠ torusWeight.{0} (-(k : ℤ)) (k : ℤ) := fun h ↦
          hk0 (by obtain ⟨h1, _⟩ := torusWeight_injective h; omega)
        exact TauCeti.Comodule.weightProj_of_mem_of_ne hne (hcomp_wt k)
      · intro h0
        have hp0' : pComp 0 = 0 := Finset.sum_eq_zero fun s hs ↦ by
          rw [Finset.mem_filter] at hs
          exfalso; apply h0
          exact Finset.mem_image.mpr ⟨s, hs.1, hs.2⟩
        rw [hp0', map_zero]
        exact map_zero proj
    rw [← hproj_f, hproj_sum, map_sum]
    refine Subalgebra.sum_mem _ fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    rw [MvPolynomial.monomial_eq, map_mul]
    refine Subalgebra.mul_mem _ (by simp) ?_
    change rPolyMk R₀ Finset.univ (Finsupp.prod s fun n e ↦ MvPolynomial.X n ^ e) ∈ _
    rw [Finsupp.prod, map_prod]
    refine Subalgebra.prod_mem _ fun ⟨τ, a, b⟩ hv ↦ ?_
    rw [map_pow]
    refine Subalgebra.pow_mem _ ?_ _
    fin_cases a <;> fin_cases b
    · exact Algebra.subset_adjoin (Or.inl ⟨τ, rfl⟩)
    · exfalso; exact (Finsupp.mem_support_iff.mp hv) (hnoB p₀ s hs.1 τ)
    · exfalso
      have hle : s (τ, 1, 0) ≤ degC s :=
        Finset.single_le_sum (fun x _ ↦ Nat.zero_le (s (x, 1, 0))) (Finset.mem_univ τ)
      rw [hs.2] at hle
      exact (Finsupp.mem_support_iff.mp hv) (Nat.eq_zero_of_le_zero hle)
    · exact Algebra.subset_adjoin (Or.inr ⟨τ, rfl⟩)
  · intro hf
    refine mem_borelFixed_rPoly_adjoin ℤ R₀ Finset.univ (fun x hx ↦ ?_) hf
    rcases hx with ⟨τ, rfl⟩ | ⟨τ, rfl⟩
    · exact (rPolyMk_matAD_mem_borelFixed ℤ R₀ (Finset.mem_univ τ)).1
    · exact (rPolyMk_matAD_mem_borelFixed ℤ R₀ (Finset.mem_univ τ)).2

noncomputable def bTwistFunctor (R : Type u) [CommRing R] (j : ℤ) : BMod R ⥤ BMod R where
  obj M := bTwist R M j
  map f := bTwistMap R f j
  map_id M := TauCeti.Comodule.Hom.ext fun x ↦ by
    change TauCeti.Comodule.Hom.tensorMap (𝟙 M) (𝟙 (charModule R j (-j))) x = x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul m c => rfl
  map_comp f g := TauCeti.Comodule.Hom.ext fun x ↦ by
    change TauCeti.Comodule.Hom.tensorMap (f ≫ g) (𝟙 (charModule R j (-j))) x =
      TauCeti.Comodule.Hom.tensorMap g (𝟙 (charModule R j (-j)))
        (TauCeti.Comodule.Hom.tensorMap f (𝟙 (charModule R j (-j))) x)
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | tmul m c => rfl

instance (R : Type u) [CommRing R] (j : ℤ) : (bTwistFunctor R j).Additive where
  map_add {_ _ f g} := TauCeti.Comodule.Hom.ext fun x ↦ by
    change TauCeti.Comodule.Hom.tensorMap (f + g) (𝟙 (charModule R j (-j))) x =
      TauCeti.Comodule.Hom.tensorMap f (𝟙 (charModule R j (-j))) x +
        TauCeti.Comodule.Hom.tensorMap g (𝟙 (charModule R j (-j))) x
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]
    | tmul m c =>
      change (f m + g m) ⊗ₜ[R] c = f m ⊗ₜ[R] c + g m ⊗ₜ[R] c
      exact TensorProduct.add_tmul _ _ _

lemma bTwistFunctor_shortExact (R : Type u) [CommRing R] {S : ShortComplex (BMod R)}
    (hS : S.ShortExact) (j : ℤ) :
    (S.map (bTwistFunctor R j)).ShortExact := by
  have : Module.Flat R (charModule R j (-j)) := inferInstanceAs (Module.Flat R R)
  refine TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · exact Module.Flat.rTensor_exact (charModule R j (-j))
      (S.comoduleCat_exact_iff_function_exact.1 hS.exact)
  · exact Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f
  · exact LinearMap.rTensor_surjective (charModule R j (-j)) hS.comoduleCat_surjective_g

lemma bTwist_coact_tmul (R : Type u) [CommRing R] (M : BMod R) (j : ℤ)
    (m : M) (c : charModule R j (-j)) :
    letI := (bTwist R M j).instComodule
    TauCeti.Comodule.coact (R := R) (C := OB R) (M := bTwist R M j)
        ((m ⊗ₜ[R] c : M ⊗[R] charModule R j (-j)) : bTwist R M j) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m ⊗ₜ[R]
          (c ⊗ₜ[R] (weightChar R j (-j) : OB R))) := by
  erw [TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply]

noncomputable abbrev tensorBObj (R : Type u) [CommRing R] (M N : BMod R) : BMod R :=
  ⟨SemimoduleCat.of R (M ⊗[R] N), TauCeti.Comodule.tensor R (OB R) M N⟩

noncomputable def bTwistTwistIso (R : Type u) [CommRing R] (M : BMod R) (a b : ℤ) :
    bTwist R (bTwist R M a) b ≅ bTwist R M (a + b) := by
  letI : TauCeti.Comodule R (OB R) (M ⊗[R] charModule R a (-a)) :=
    TauCeti.Comodule.tensor R (OB R) M (charModule R a (-a))
  letI : TauCeti.Comodule R (OB R)
      ((M ⊗[R] charModule R a (-a)) ⊗[R] charModule R b (-b)) :=
    TauCeti.Comodule.tensor R (OB R)
      (tensorBObj R M (charModule R a (-a))) (charModule R b (-b))
  letI : TauCeti.Comodule R (OB R) (M ⊗[R] charModule R (a + b) (-(a + b))) :=
    TauCeti.Comodule.tensor R (OB R) M (charModule R (a + b) (-(a + b)))
  let e : tensorBObj R (tensorBObj R M (charModule R a (-a))) (charModule R b (-b)) ≃ₗ[R]
      tensorBObj R M (charModule R (a + b) (-(a + b))) :=
    (TensorProduct.assoc R M (charModule R a (-a)) (charModule R b (-b))).trans
      (LinearEquiv.lTensor M (TensorProduct.rid R R))
  refine TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := OB R)
    (M := tensorBObj R (tensorBObj R M (charModule R a (-a))) (charModule R b (-b)))
    (N := tensorBObj R M (charModule R (a + b) (-(a + b)))) e
    (TensorProduct.ext' fun x c₂ ↦ ?_)
  induction x using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [LinearMap.comp_apply, TensorProduct.add_tmul, map_add] at hu hv ⊢
    rw [hu, hv]
  | tmul m c₁ =>
    let r₁ : R := c₁; let r₂ : R := c₂
    have hm1 : TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorBObj R (tensorBObj R M (charModule R a (-a))) (charModule R b (-b)))
        ((m ⊗ₜ[R] c₁) ⊗ₜ[R] c₂) =
        TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
          ((TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
            (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m ⊗ₜ[R]
              (c₁ ⊗ₜ[R] (weightChar R a (-a) : OB R)))) ⊗ₜ[R]
            (c₂ ⊗ₜ[R] (weightChar R b (-b) : OB R))) := by
      erw [TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.tensorCoact_tmul,
        TauCeti.Comodule.groupLike_coact_apply, TauCeti.Comodule.groupLike_coact_apply]
    have he : e ((m ⊗ₜ[R] c₁) ⊗ₜ[R] c₂) =
        m ⊗ₜ[R] ((r₁ * r₂ : R) : charModule R (a + b) (-(a + b))) := by
      change m ⊗ₜ[R] (r₂ • r₁) = m ⊗ₜ[R] (r₁ * r₂)
      rw [smul_eq_mul, mul_comm]
    have hm2 : TauCeti.Comodule.coact (R := R) (C := OB R)
        (M := tensorBObj R M (charModule R (a + b) (-(a + b))))
        (e ((m ⊗ₜ[R] c₁) ⊗ₜ[R] c₂)) =
        TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m ⊗ₜ[R]
            (((r₁ * r₂ : R) : charModule R (a + b) (-(a + b))) ⊗ₜ[R]
              (weightChar R (a + b) (-(a + b)) : OB R))) := by
      rw [he]
      erw [TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply]; rfl
    erw [LinearMap.comp_apply, LinearMap.comp_apply, hm1]
    change _ = TauCeti.Comodule.coact (R := R) (C := OB R)
      (M := tensorBObj R M (charModule R (a + b) (-(a + b)))) (e ((m ⊗ₜ[R] c₁) ⊗ₜ[R] c₂))
    rw [hm2]
    generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m = zm
    induction zm using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢
      rw [hu, hv]; rfl
    | tmul m' g =>
      simp only [TauCeti.Comodule.tensorCombine_tmul_tmul]
      change (m' ⊗ₜ[R] ((r₂ • r₁ : R) : charModule R (a + b) (-(a + b)))) ⊗ₜ[R]
          (g * (weightChar R a (-a) : OB R) * (weightChar R b (-b) : OB R)) =
        (m' ⊗ₜ[R] ((r₁ * r₂ : R) : charModule R (a + b) (-(a + b)))) ⊗ₜ[R]
          (g * (weightChar R (a + b) (-(a + b)) : OB R))
      rw [smul_eq_mul, mul_comm r₂ r₁, mul_assoc, ← GroupLike.val_mul, ← weightChar_add, neg_add]

end

end BorelInvariantsRPolyHelper

end RationalGL2
