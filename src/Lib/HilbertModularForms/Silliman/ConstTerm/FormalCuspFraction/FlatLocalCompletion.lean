module

public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Flat Local Completions and Krull-Dimension Surjectivity Criterion

Provides pure commutative algebra helpers for `ClosedAndGenericIso` and `CompletedLocIso`:
1. `quotientMap_maximalIdeal_pow_surjective` and
   `adicCompletionLiftHom_surjective_of_map_maximalIdeal_eq`.
2. `adicCompletionEquiv_of_flat_isLocalHom`: flat local hom `f : A →+* B` with
   `(maximalIdeal A).map f = maximalIdeal B` and surjective residue-field map induces
   `AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B`.
3. `ringEquiv_of_surjective_of_krullDim_le`: surjective hom `φ : A →+* B` from a domain `A`
   with `ringKrullDim A ≤ d ≤ ringKrullDim B` (`d : ℕ`) is a ring isomorphism.
-/

@[expose] public section

noncomputable section

open IsLocalRing TauCeti
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section FlatLocalCompletion

lemma maximalIdeal_pow_le_comap {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] {f : A →+* B}
    (hmap : (maximalIdeal A).map f = maximalIdeal B) (n : ℕ) :
    maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, hmap]

private lemma exists_sub_mem_pow_succ_of_map_eq {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B)
    (hmap : (maximalIdeal A).map f = maximalIdeal B)
    (hres : Function.Surjective (Ideal.quotientMap (maximalIdeal B) f
      (Ideal.map_le_iff_le_comap.mp hmap.le)))
    {n : ℕ} {z : B} (hz : z ∈ maximalIdeal B ^ n) :
    ∃ c ∈ maximalIdeal A ^ n, z - f c ∈ maximalIdeal B ^ (n + 1) := by
  rw [← hmap, ← Ideal.map_pow] at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m, hm, rfl⟩ := h
    exact ⟨m, hm, by rw [sub_self]; exact Ideal.zero_mem _⟩
  | zero => exact ⟨0, Ideal.zero_mem _, by rw [map_zero, sub_zero]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, hc₁, h1⟩ := hx
    obtain ⟨c₂, hc₂, h2⟩ := hy
    refine ⟨c₁ + c₂, Ideal.add_mem _ hc₁ hc₂, ?_⟩
    rw [map_add, show x + y - (f c₁ + f c₂) = (x - f c₁) + (y - f c₂) by ring]
    exact Ideal.add_mem _ h1 h2
  | smul r x hx_mem hx =>
    obtain ⟨c, hc, h1⟩ := hx
    obtain ⟨u₀, hu₀⟩ := hres (Ideal.Quotient.mk (maximalIdeal B) r)
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u₀
    have hru : r - f u ∈ maximalIdeal B := by
      have hq : Ideal.Quotient.mk (maximalIdeal B) (f u) = Ideal.Quotient.mk _ r := by
        simpa using hu₀
      simpa [neg_sub] using (maximalIdeal B).neg_mem (Ideal.Quotient.eq.mp hq)
    refine ⟨u * c, Ideal.mul_mem_left _ u hc, ?_⟩
    rw [smul_eq_mul, map_mul, show r * x - f u * f c =
        (r - f u) * x + f u * (x - f c) by ring]
    have hx_pow : x ∈ maximalIdeal B ^ n := by
      rw [← hmap, ← Ideal.map_pow]
      exact hx_mem
    have hterm1 : (r - f u) * x ∈ maximalIdeal B ^ (n + 1) := by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hru hx_pow
    exact Ideal.add_mem _ hterm1 (Ideal.mul_mem_left _ (f u) h1)

/-- For any local hom `f : A →+* B` with `(maximalIdeal A).map f = maximalIdeal B` and surjective
residue-field map `A ⧸ maximalIdeal A →+* B ⧸ maximalIdeal B`, every quotient map
`A ⧸ maximalIdeal A ^ n →+* B ⧸ maximalIdeal B ^ n` is surjective. -/
theorem quotientMap_maximalIdeal_pow_surjective {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B)
    (hmap : (maximalIdeal A).map f = maximalIdeal B)
    (hres : Function.Surjective (Ideal.quotientMap (maximalIdeal B) f
      (Ideal.map_le_iff_le_comap.mp hmap.le))) (n : ℕ) :
    Function.Surjective (Ideal.quotientMap (maximalIdeal B ^ n) f
      (maximalIdeal_pow_le_comap hmap n)) := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction n generalizing b with
  | zero =>
    refine ⟨Ideal.Quotient.mk _ 0, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    obtain ⟨a₀, ha₀⟩ := ih b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a₀
    have hdiff : b - f a ∈ maximalIdeal B ^ n := by
      have hq : Ideal.Quotient.mk (maximalIdeal B ^ n) (f a) = Ideal.Quotient.mk _ b := by
        simpa using ha₀
      simpa [neg_sub] using (maximalIdeal B ^ n).neg_mem (Ideal.Quotient.eq.mp hq)
    obtain ⟨c, hc, hcb⟩ := exists_sub_mem_pow_succ_of_map_eq f hmap hres hdiff
    refine ⟨Ideal.Quotient.mk _ (a + c), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, map_add]
    have hrem : f a + f c - b = -((b - f a) - f c) := by ring
    rw [hrem]
    exact (maximalIdeal B ^ (n + 1)).neg_mem hcb

/-- Surjectivity of `adicCompletionLiftHom` onto an `maximalIdeal`-adically complete local ring `B`
whenever `(maximalIdeal A).map f = maximalIdeal B` and the residue-field map is surjective. -/
theorem adicCompletionLiftHom_surjective_of_map_maximalIdeal_eq {A B : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) (hmap : (maximalIdeal A).map f = maximalIdeal B)
    (hres : Function.Surjective (Ideal.quotientMap (maximalIdeal B) f
      (Ideal.map_le_iff_le_comap.mp hmap.le))) :
    Function.Surjective (adicCompletionLiftHom (maximalIdeal A) (maximalIdeal B) f hmap.le) := by
  intro y
  let step : (n : ℕ) → (p : { a : A // y - f a ∈ maximalIdeal B ^ n }) →
      { c : A // c ∈ maximalIdeal A ^ n ∧ y - f (p.1 + c) ∈ maximalIdeal B ^ (n + 1) } :=
    fun n p ↦
      let h := exists_sub_mem_pow_succ_of_map_eq f hmap hres p.2
      ⟨h.choose, h.choose_spec.1, by
        rw [map_add, show y - (f p.1 + f h.choose) = (y - f p.1) - f h.choose by ring]
        exact h.choose_spec.2⟩
  let seq : (n : ℕ) → { a : A // y - f a ∈ maximalIdeal B ^ n } :=
    Nat.rec ⟨0, by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top⟩
      fun n prev ↦ ⟨prev.1 + (step n prev).1, (step n prev).2.2⟩
  have hdiff (n : ℕ) : (seq (n + 1)).1 - (seq n).1 ∈ maximalIdeal A ^ n := by
    change (seq n).1 + (step n (seq n)).1 - (seq n).1 ∈ maximalIdeal A ^ n
    simpa only [add_sub_cancel_left] using (step n (seq n)).2.1
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      (seq n).1 ≡ (seq m).1 [SMOD (maximalIdeal A ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    induction hmn with
    | refl => exact SModEq.refl _
    | @step k hmk ih =>
      refine SModEq.trans ?_ ih
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      exact Ideal.pow_le_pow_right hmk (hdiff k)
  let acs : AdicCompletion.AdicCauchySequence (maximalIdeal A) A :=
    ⟨fun n ↦ (seq n).1, fun {m n} hmn ↦ (hcauchy hmn).symm⟩
  let x : AdicCompletion (maximalIdeal A) A := AdicCompletion.mk (maximalIdeal A) A acs
  refine ⟨x, IsHausdorff.eq_iff_smodEq (I := maximalIdeal B).mpr fun n ↦ ?_⟩
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
    adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom]
  dsimp only [RingHom.comp_apply, RingHom.coe_coe]
  have hev : AdicCompletion.evalₐ (maximalIdeal A) n x =
      Ideal.Quotient.mk (maximalIdeal A ^ n) (seq n).1 :=
    AdicCompletion.evalₐ_mk (maximalIdeal A) n acs
  rw [hev, Ideal.quotientMap_mk, Ideal.Quotient.eq]
  have hmem := (seq n).2
  rwa [← neg_mem_iff, neg_sub] at hmem

/-- A flat local homomorphism `f : A →+* B` of local rings with `(maximalIdeal A).map f = maximalIdeal B`
and surjective residue-field map induces an isomorphism on `maximalIdeal`-adic completions. -/
def adicCompletionEquiv_of_flat_isLocalHom {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hflat : f.Flat) (hmap : (maximalIdeal A).map f = maximalIdeal B)
    (hres : Function.Surjective (Ideal.quotientMap (maximalIdeal B) f
      (Ideal.map_le_iff_le_comap.mp hmap.le))) :
    AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B :=
  letI : Algebra A B := f.toAlgebra
  have hflat' : Module.Flat A B := RingHom.flat_algebraMap_iff.mp hflat
  have hloc' : IsLocalHom (algebraMap A B) := ‹_›
  have hff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hbij : ∀ n, Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ n) f
      (maximalIdeal_pow_le_comap hmap n)) := fun n ↦ by
    refine ⟨Ideal.quotientMap_injective' fun a ha ↦ ?_,
      quotientMap_maximalIdeal_pow_surjective f hmap hres n⟩
    rw [Ideal.mem_comap, ← hmap, ← Ideal.map_pow] at ha
    change f a ∈ (maximalIdeal A ^ n).map (algebraMap A B) at ha
    rwa [← Ideal.comap_map_eq_self_of_faithfullyFlat (A := A) (B := B) (maximalIdeal A ^ n)]
  have hle : maximalIdeal A ≤ (maximalIdeal B).comap (algebraMap A B) :=
    Ideal.map_le_iff_le_comap.mp hmap.le
  (AlgEquiv.ofBijective (AdicCompletion.mapₐ (Algebra.ofId A B) hle)
    (AdicCompletion.mapₐ_bijective (Algebra.ofId A B) hle hbij)).toRingEquiv

@[simp]
theorem adicCompletionEquiv_of_flat_isLocalHom_of {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (hflat : f.Flat) (hmap : (maximalIdeal A).map f = maximalIdeal B)
    (hres : Function.Surjective (Ideal.quotientMap (maximalIdeal B) f
      (Ideal.map_le_iff_le_comap.mp hmap.le))) (a : A) :
    adicCompletionEquiv_of_flat_isLocalHom f hflat hmap hres (AdicCompletion.of (maximalIdeal A) A a) =
      AdicCompletion.of (maximalIdeal B) B (f a) := by
  let _ : Algebra A B := f.toAlgebra
  exact AdicCompletion.mapₐ_of (Algebra.ofId A B) (Ideal.map_le_iff_le_comap.mp hmap.le) a

end FlatLocalCompletion

section KrullDimCriterion

/-- A surjective ring homomorphism `φ : A →+* B` from a domain `A` with `ringKrullDim A ≤ d` and
`d ≤ ringKrullDim B` for a finite `d : ℕ` is a ring isomorphism. -/
def ringEquiv_of_surjective_of_krullDim_le {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [Nontrivial B] (φ : A →+* B) (hsurj : Function.Surjective φ)
    {d : ℕ} (hdA : ringKrullDim A ≤ (d : WithBot ℕ∞))
    (hdB : (d : WithBot ℕ∞) ≤ ringKrullDim B) :
    A ≃+* B := by
  refine RingEquiv.ofBijective φ ⟨(RingHom.injective_iff_ker_eq_bot φ).mpr ?_, hsurj⟩
  by_contra hne
  let K := RingHom.ker φ
  have hK_pos : ⊥ < K := bot_lt_iff_ne_bot.mpr hne
  have hchain : ∀ n : ℕ, ∀ s : Fin (n + 1) → PrimeSpectrum B, StrictMono s →
      ∃ t : Fin (n + 2) → PrimeSpectrum A, StrictMono t := fun n s hs ↦ by
    let q (i : Fin (n + 1)) : PrimeSpectrum A := ⟨(s i).asIdeal.comap φ, inferInstance⟩
    have hq_mono : StrictMono q := fun i j hij ↦
      lt_of_le_of_ne (Ideal.comap_mono (hs hij).le) fun heq ↦
        (hs hij).ne (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective φ hsurj
          (PrimeSpectrum.ext_iff.mp heq)))
    have hbot_lt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) < q 0 := by
      refine lt_of_le_of_ne bot_le fun heq ↦ ?_
      have hK_le : K ≤ (q 0).asIdeal := fun a ha ↦ by
        rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]; exact Ideal.zero_mem _
      exact hK_pos.ne' (le_antisymm (hK_le.trans (congrArg PrimeSpectrum.asIdeal heq.symm).le) bot_le)
    refine ⟨Fin.cons ⟨⊥, Ideal.isPrime_bot⟩ q, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_⟩
    cases i using Fin.cases with
    | zero => simpa using hbot_lt
    | succ j => simpa using hq_mono Fin.castSucc_lt_succ
  have hlen : ∃ s : LTSeries (PrimeSpectrum B), d ≤ s.length := by
    by_cases hd0 : d = 0
    · obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
      exact ⟨RelSeries.singleton _ p, hd0 ▸ Nat.zero_le _⟩
    · by_contra hno
      push Not at hno
      have hdimB : ringKrullDim B ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
        refine iSup_le fun s ↦ ?_
        have hs : s.length ≤ d - 1 := Nat.le_pred_of_lt (hno s)
        exact_mod_cast hs
      have hlt : ((d - 1 : ℕ) : WithBot ℕ∞) < (d : WithBot ℕ∞) := by
        exact_mod_cast Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos
      exact not_lt_of_ge (hdB.trans hdimB) hlt
  obtain ⟨s, hs_len⟩ := hlen
  obtain ⟨t, ht⟩ := hchain s.length s.toFun s.strictMono
  have hdimA : ((s.length + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim A :=
    le_iSup_of_le (⟨s.length + 1, t, fun i ↦ ht Fin.castSucc_lt_succ⟩ : LTSeries (PrimeSpectrum A))
      le_rfl
  have hbad : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
    calc
      ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ((s.length + 1 : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast Nat.add_le_add_right hs_len 1
      _ ≤ ringKrullDim A := hdimA
      _ ≤ (d : WithBot ℕ∞) := hdA
  have hbad_nat : d + 1 ≤ d := by exact_mod_cast hbad
  omega

end KrullDimCriterion

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
