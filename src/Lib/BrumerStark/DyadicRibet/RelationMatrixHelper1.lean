module

public import Lib.BrumerStark.DyadicRibet.ModuleSetup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 1 for `RelationMatrix`: Minimal-Prime Field Reduction

Minimal-prime field instances (`Localization.AtPrime p`), joint injectivity from `FractionRing 𝕋`,
irreducibility lifting for BS2 Lemma 7.4, and finite simultaneous generating family for `Δ_ψ, Δ_χ`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.RelationMatrixHelper

section MinimalPrimeFields

variable {R : Type*} [CommRing R]

lemma isReduced_localization_atPrime [IsReduced R] (p : Ideal R) [p.IsPrime] :
    IsReduced (Localization.AtPrime p) := by
  constructor
  intro x ⟨n, hn⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
  obtain ⟨t, ht⟩ := hn
  have hnil : IsNilpotent ((t : R) * a) := ⟨n, by
    rw [mul_pow]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one] at ht
      exact absurd (ht ▸ Ideal.zero_mem p) t.2
    | succ k =>
      have hfac : (t : R) ^ (k + 1) * a ^ (k + 1) = (t : R) ^ k * ((t : R) * a ^ (k + 1)) := by
        ring
      rw [hfac, ht, mul_zero]⟩
  have hta : (t : R) * a = 0 := IsReduced.eq_zero _ hnil
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨t, hta⟩

lemma maximalIdeal_atPrime_eq_bot [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) :
    IsLocalRing.maximalIdeal (Localization.AtPrime p) = ⊥ := by
  have : IsReduced (Localization.AtPrime p) := isReduced_localization_atPrime p
  have h1 := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime p)
    p ⊥ hp
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), Ideal.map_bot] at h1
  rw [← h1, eq_bot_iff]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  exact Ideal.mem_bot.mpr (IsReduced.eq_zero x ⟨n, Ideal.mem_bot.mp hn⟩)

@[instance_reducible]
def fieldAtPrime [IsReduced R] (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    Field (Localization.AtPrime p) := by
  classical
  have hbot := maximalIdeal_atPrime_eq_bot p hp
  have hfield : IsField (Localization.AtPrime p) :=
    { exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ by
        have hnot : a ∉ IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
          rwa [hbot, Ideal.mem_bot]
        obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hnot
        exact ⟨(u⁻¹ : (Localization.AtPrime p)ˣ), u.mul_inv⟩ }
  exact hfield.toField

lemma algebraMap_atPrime_eq_zero_of_mem [IsReduced R] (p : Ideal R) [p.IsPrime]
    (hp : p ∈ minimalPrimes R) {r : R} (hr : r ∈ p) :
    algebraMap R (Localization.AtPrime p) r = 0 := by
  have hmem : algebraMap R (Localization.AtPrime p) r ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    exact Ideal.mem_map_of_mem _ hr
  rwa [maximalIdeal_atPrime_eq_bot p hp, Ideal.mem_bot] at hmem

def fracToAtPrime (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R) :
    FractionRing R →+* Localization.AtPrime p :=
  IsLocalization.lift (M := nonZeroDivisors R) (g := algebraMap R (Localization.AtPrime p)) fun y ↦ by
    have hny : (y : R) ∉ p :=
      Set.disjoint_right.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) y.2
    exact IsLocalization.map_units (M := p.primeCompl) (Localization.AtPrime p) ⟨(y : R), hny⟩

lemma fracToAtPrime_algebraMap (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R) (r : R) :
    fracToAtPrime p hp (algebraMap R (FractionRing R) r) = algebraMap R (Localization.AtPrime p) r :=
  IsLocalization.lift_eq _ r

lemma eq_zero_of_forall_fracToAtPrime [IsReduced R] {x : FractionRing R}
    (hx : ∀ (p : Ideal R) [p.IsPrime] (hp : p ∈ minimalPrimes R), fracToAtPrime p hp x = 0) :
    x = 0 := by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors R) x
  have ha : a = 0 := by
    have hmem : a ∈ (⊥ : Ideal R).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Ideal.mem_sInf.mpr fun p hp ↦ ?_
      have : p.IsPrime := hp.isPrime
      have h0 : fracToAtPrime p hp (IsLocalization.mk' (FractionRing R) a s) = 0 := hx p hp
      have h1 : algebraMap R (Localization.AtPrime p) a = 0 := by
        have hm := congrArg (· * algebraMap R (Localization.AtPrime p) (s : R)) h0
        rw [zero_mul, ← fracToAtPrime_algebraMap p hp (s : R), ← map_mul,
          IsLocalization.mk'_spec, fracToAtPrime_algebraMap] at hm
        exact hm
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl (Localization.AtPrime p) a).mp h1
      exact (hp.isPrime.mem_or_mem (by rw [ht]; exact Ideal.zero_mem p)).resolve_left t.2
    obtain ⟨n, hn⟩ := hmem
    exact IsReduced.eq_zero a ⟨n, Ideal.mem_bot.mp hn⟩
  rw [ha, IsLocalization.mk'_zero]

private lemma finset_prod_notMem_prime {ι : Type*} (p : Ideal R) [p.IsPrime]
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∉ p) :
    ∏ i ∈ s, f i ∉ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Ideal.IsPrime.ne_top ‹p.IsPrime› |> (Ideal.ne_top_iff_one p).mp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hmem
    rcases Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hmem with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) h2

lemma exists_notMem_and_mem_others [IsNoetherianRing R] (p : Ideal R)
    (hp : p ∈ minimalPrimes R) :
    ∃ u : R, u ∉ p ∧ ∀ q ∈ minimalPrimes R, q ≠ p → u ∈ q := by
  classical
  have : p.IsPrime := hp.isPrime
  have hfin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
  let others : Finset (Ideal R) := hfin.toFinset.erase p
  have hchoose : ∀ q ∈ others, ∃ x : R, x ∈ q ∧ x ∉ p := by
    intro q hq
    have hq_mem : q ∈ minimalPrimes R := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
    have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
    by_contra hall
    push Not at hall
    have hle : q ≤ p := fun x hx ↦ hall x hx
    exact hq_ne (le_antisymm hle (hp.2 ⟨hq_mem.isPrime, bot_le⟩ hle))
  choose f hf using hchoose
  refine ⟨∏ q : others, f q.1 q.2, ?_, ?_⟩
  · exact finset_prod_notMem_prime p Finset.univ (fun q : others ↦ f q.1 q.2)
      (fun q _ ↦ (hf q.1 q.2).2)
  · intro q hq hne
    have hq_in : q ∈ others := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr hq⟩
    have hdvd : f q hq_in ∣ ∏ r : others, f r.1 r.2 :=
      Finset.dvd_prod_of_mem (fun r : others ↦ f r.1 r.2) (Finset.mem_univ ⟨q, hq_in⟩)
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Ideal.mul_mem_right c q (hf q hq_in).1

lemma exists_rho_zero_one_ne_zero_atPrime (S : RibetInput) {r : ℕ} (g : Fin r → S.𝒢)
    (hspan : Submodule.span S.𝕋 (Set.range fun l ↦ ribetDeltaGen S.ρ S.ψ (g l)) =
      ribetDelta S.ρ S.ψ)
    (p : Ideal S.𝕋) [p.IsPrime] (hp : p ∈ minimalPrimes S.𝕋) :
    ∃ l : Fin r, fracToAtPrime p hp (ribetDeltaGen S.ρ S.ψ (g l) 0 1) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hdelta_all : ∀ M ∈ ribetDelta S.ρ S.ψ, fracToAtPrime p hp (M 0 1) = 0 := by
    intro M hM
    rw [← hspan] at hM
    refine Submodule.span_induction (p := fun M _ ↦ fracToAtPrime p hp (M 0 1) = 0)
      (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy])
      (fun a x _ hx ↦ by
        rw [Matrix.smul_apply, Algebra.smul_def, map_mul, hx, mul_zero]) hM
    rcases hx with ⟨l, rfl⟩
    exact hall l
  have hrho_all : ∀ γ : S.𝒢,
      fracToAtPrime p hp ((S.ρ γ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1) = 0 := by
    intro γ
    have h0 := hdelta_all (ribetDeltaGen S.ρ S.ψ γ) (Submodule.subset_span ⟨γ, rfl⟩)
    have hent : ribetDeltaGen S.ρ S.ψ γ 0 1 =
        (S.ρ γ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1 := by
      simp [ribetDeltaGen]
    rwa [hent] at h0
  obtain ⟨u, hu_not, hu_others⟩ := exists_notMem_and_mem_others p hp
  let uK : FractionRing S.𝕋 := algebraMap S.𝕋 (FractionRing S.𝕋) u
  let w : Fin 2 → FractionRing S.𝕋 := ![0, uK]
  have hw0 : w = 0 := by
    apply S.hirr w
    intro γ
    refine ⟨(S.ρ γ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 1 1, ?_⟩
    have h01 : (S.ρ γ : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) 0 1 * uK = 0 := by
      refine eq_zero_of_forall_fracToAtPrime fun q _ hq ↦ ?_
      rw [map_mul]
      by_cases hqp : q = p
      · subst hqp
        rw [hrho_all γ, zero_mul]
      · rw [fracToAtPrime_algebraMap, algebraMap_atPrime_eq_zero_of_mem q hq (hu_others q hq hqp),
          mul_zero]
    ext i
    fin_cases i
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
    · simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have huK : uK = 0 := by
    have := congrFun hw0 1
    simpa [w] using this
  have hu0 : u = 0 := IsFractionRing.injective S.𝕋 (FractionRing S.𝕋) (by simpa [uK] using huK)
  exact hu_not (hu0 ▸ Ideal.zero_mem p)

lemma exists_fin_gen_delta_psi_chi (S : RibetInput) :
    ∃ (k : ℕ) (g₀ : Fin k → S.𝒢),
      Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.ψ (g₀ i)) = ribetDelta S.ρ S.ψ ∧
      Submodule.span S.𝕋 (Set.range fun i ↦ ribetDeltaGen S.ρ S.χ (g₀ i)) = ribetDelta S.ρ S.χ := by
  classical
  have hle_chi : ribetDelta S.ρ S.χ ≤
      Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦ (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) := by
    rw [ribetDelta, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    have h1 : (1 : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) ∈
        Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦ (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) :=
      Submodule.subset_span ⟨1, by simp⟩
    have hg : (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)) ∈
        Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦ (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋))) :=
      Submodule.subset_span ⟨g, rfl⟩
    exact Submodule.sub_mem _ hg (Submodule.smul_mem _ _ h1)
  have hfin_chi : Module.Finite S.𝕋 (ribetDelta S.ρ S.χ) := by
    have : Module.Finite S.𝕋 (Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦
        (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)))) := S.hfin
    have hfg : (Submodule.comap (Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦
        (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)))).subtype (ribetDelta S.ρ S.χ)).FG :=
      IsNoetherian.noetherian _
    have hmap : (Submodule.comap (Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦
        (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)))).subtype (ribetDelta S.ρ S.χ)).map
        (Submodule.span S.𝕋 (Set.range fun g : S.𝒢 ↦
          (S.ρ g : Matrix (Fin 2) (Fin 2) (FractionRing S.𝕋)))).subtype = ribetDelta S.ρ S.χ :=
      Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hle_chi)
    have hfg' : (ribetDelta S.ρ S.χ).FG := hmap ▸ hfg.map _
    exact Module.Finite.iff_fg.mpr hfg'
  have hfin_psi : Module.Finite S.𝕋 (ribetDelta S.ρ S.ψ) := finite_ribetDelta S
  have extract : ∀ (θ : S.𝒢 →* S.𝕋ˣ), Module.Finite S.𝕋 (ribetDelta S.ρ θ) →
      ∃ s : Finset S.𝒢, Submodule.span S.𝕋 (Set.range fun g : s ↦ ribetDeltaGen S.ρ θ g.1) =
        ribetDelta S.ρ θ := by
    intro θ hfinθ
    obtain ⟨t, ht⟩ := Module.Finite.iff_fg.mp hfinθ
    have hrep : ∀ x ∈ t, ∃ c : S.𝒢 →₀ S.𝕋,
        c.sum (fun g a ↦ a • ribetDeltaGen S.ρ θ g) = x := by
      intro x hx
      have hx' : x ∈ Submodule.span S.𝕋 (Set.range (ribetDeltaGen S.ρ θ)) := by
        rw [← ribetDelta, ← ht]; exact Submodule.subset_span hx
      exact Finsupp.mem_span_range_iff_exists_finsupp.mp hx'
    choose c hc using hrep
    let s : Finset S.𝒢 := t.attach.biUnion fun x ↦ (c x.1 x.2).support
    refine ⟨s, le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨g.1, rfl⟩
    · rw [← ht, Submodule.span_le]
      intro x hx
      rw [← hc x hx, Finsupp.sum]
      refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
      have hgs : g ∈ s := Finset.mem_biUnion.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, hg⟩
      exact Submodule.subset_span ⟨⟨g, hgs⟩, rfl⟩
  obtain ⟨s₁, hs₁⟩ := extract S.ψ hfin_psi
  obtain ⟨s₂, hs₂⟩ := extract S.χ hfin_chi
  let s : Finset S.𝒢 := s₁ ∪ s₂
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine ⟨s.card, fun i ↦ (e i).1, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(e i).1, rfl⟩
  · rw [← hs₁, Submodule.span_le]
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    have hgs : g ∈ s := Finset.mem_union_left s₂ hg
    exact Submodule.subset_span ⟨e.symm ⟨g, hgs⟩, by simp⟩
  · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨(e i).1, rfl⟩
  · rw [← hs₂, Submodule.span_le]
    rintro _ ⟨⟨g, hg⟩, rfl⟩
    have hgs : g ∈ s := Finset.mem_union_right s₁ hg
    exact Submodule.subset_span ⟨e.symm ⟨g, hgs⟩, by simp⟩

end MinimalPrimeFields

end Lib.BrumerStark.DyadicRibet.RelationMatrixHelper
