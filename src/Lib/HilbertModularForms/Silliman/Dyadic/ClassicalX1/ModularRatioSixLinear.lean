module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
import TauCeti.RingTheory.Coherent.Basic

/-!
# `q`-Expansion Linear-Disjointness and Descent from `ℂ(X₁(N))` to `LOf`

Proves:
- `powOToLaurentK₀`, `expandLaurentK₀`, `hahnMapRingHom` and compatibility with `expandLaurent`
- `linearIndependent_yOneFieldEmb`: `K₀`-linearly independent elements of `LOf` remain
  `ℂ`-linearly independent in `FunctionFieldX1 N`
- `exists_descent_of_laurentQExpansion_range`: any element of `FunctionFieldX1 N` whose
  `q`-expansion at `∞` has coefficients in `ιK(K₀)` lies in `Set.range (yOneFieldEmb ...)`
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup HahnSeries PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section HahnMaps

lemma powerSeries_map_inj {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (PowerSeries.map f) := by
  intro p q hpq
  ext n
  have h := congrArg (PowerSeries.coeff n) hpq
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at h
  exact hf h

lemma powerSeries_expand_inj {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    Function.Injective (PowerSeries.expand m hm : PowerSeries R →ₐ[R] PowerSeries R) := by
  intro p q hpq
  ext n
  have h := congrArg (PowerSeries.coeff (m * n)) hpq
  simp only [PowerSeries.coeff_expand_mul] at h
  exact h

/-- `K₀((q))` embedding from `FractionRing (PowerSeries O)` (`K₀ = FractionRing O`). -/
def powOToLaurentK₀ (O : Type) [CommRing O] [IsDomain O] :
    FractionRing (PowerSeries O) →+* LaurentSeries (FractionRing O) :=
  let φ : PowerSeries O →+* LaurentSeries (FractionRing O) :=
    (algebraMap (PowerSeries (FractionRing O)) (LaurentSeries (FractionRing O))).comp
      (PowerSeries.map (algebraMap O (FractionRing O)))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (PowerSeries (FractionRing O)) (LaurentSeries (FractionRing O))).comp
      (powerSeries_map_inj (IsFractionRing.injective O (FractionRing O)))
  IsFractionRing.lift hφ

lemma powOToLaurentK₀_algebraMap (O : Type) [CommRing O] [IsDomain O] (p : PowerSeries O) :
    powOToLaurentK₀ O (algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) p) =
      ((p.map (algebraMap O (FractionRing O)) : PowerSeries (FractionRing O)) :
        LaurentSeries (FractionRing O)) := by
  let φ : PowerSeries O →+* LaurentSeries (FractionRing O) :=
    (algebraMap (PowerSeries (FractionRing O)) (LaurentSeries (FractionRing O))).comp
      (PowerSeries.map (algebraMap O (FractionRing O)))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (PowerSeries (FractionRing O)) (LaurentSeries (FractionRing O))).comp
      (powerSeries_map_inj (IsFractionRing.injective O (FractionRing O)))
  change IsFractionRing.lift hφ (algebraMap (PowerSeries O) _ p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Substitution `q ↦ q^m` on `K₀((q))`. -/
def expandLaurentK₀ {K₀ : Type} [Field K₀] (m : ℕ) (hm : m ≠ 0) :
    LaurentSeries K₀ →+* LaurentSeries K₀ :=
  let ψ : PowerSeries K₀ →+* LaurentSeries K₀ :=
    (algebraMap (PowerSeries K₀) (LaurentSeries K₀)).comp
      (PowerSeries.expand m hm : PowerSeries K₀ →ₐ[K₀] PowerSeries K₀).toRingHom
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (PowerSeries K₀) (LaurentSeries K₀)).comp
      (powerSeries_expand_inj hm)
  IsFractionRing.lift hψ

lemma expandLaurentK₀_powerSeries {K₀ : Type} [Field K₀] {m : ℕ} (hm : m ≠ 0)
    (p : PowerSeries K₀) :
    expandLaurentK₀ m hm (p : LaurentSeries K₀) =
      ((PowerSeries.expand m hm p : PowerSeries K₀) : LaurentSeries K₀) := by
  let ψ : PowerSeries K₀ →+* LaurentSeries K₀ :=
    (algebraMap (PowerSeries K₀) (LaurentSeries K₀)).comp
      (PowerSeries.expand m hm : PowerSeries K₀ →ₐ[K₀] PowerSeries K₀).toRingHom
  have hψ : Function.Injective ψ :=
    (IsFractionRing.injective (PowerSeries K₀) (LaurentSeries K₀)).comp
      (powerSeries_expand_inj hm)
  change IsFractionRing.lift hψ (algebraMap (PowerSeries K₀) (LaurentSeries K₀) p) = _
  rw [IsFractionRing.lift_algebraMap]
  rfl

/-- Coefficientwise `RingHom` on `LaurentSeries` induced by `φ : K₀ →+* ℂ`. -/
def hahnMapRingHom {K₀ : Type} [Field K₀] (φ : K₀ →+* ℂ) :
    LaurentSeries K₀ →+* LaurentSeries ℂ where
  toFun s := HahnSeries.map s φ
  map_zero' := by ext n; simp [HahnSeries.map_coeff]
  map_one' := by ext n; simp [HahnSeries.map_coeff, HahnSeries.coeff_one]
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

@[simp]
lemma hahnMapRingHom_coeff {K₀ : Type} [Field K₀] (φ : K₀ →+* ℂ) (s : LaurentSeries K₀) (n : ℤ) :
    (hahnMapRingHom φ s).coeff n = φ (s.coeff n) := by
  change (HahnSeries.map s φ).coeff n = φ (s.coeff n)
  exact HahnSeries.map_coeff s φ n

lemma hahnMapRingHom_injective {K₀ : Type} [Field K₀] {φ : K₀ →+* ℂ}
    (hφ : Function.Injective φ) : Function.Injective (hahnMapRingHom φ) := by
  intro s t hst; ext n
  exact hφ (by simpa only [hahnMapRingHom_coeff] using congrArg (fun u : LaurentSeries ℂ ↦ u.coeff n) hst)

lemma hahnMapRingHom_powerSeries {K₀ : Type} [Field K₀] (φ : K₀ →+* ℂ) (p : PowerSeries K₀) :
    hahnMapRingHom φ (p : LaurentSeries K₀) = ((p.map φ : PowerSeries ℂ) : LaurentSeries ℂ) := by
  ext n
  rcases lt_or_ge n 0 with hn | hn
  · simp [hahnMapRingHom_coeff, PowerSeries.coeff_coe, hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp [hahnMapRingHom_coeff, PowerSeries.coeff_coe, PowerSeries.coeff_map,
      not_lt.mpr (Int.natCast_nonneg k)]

lemma hahnMapRingHom_algebraMap {K₀ : Type} [Field K₀] (φ : K₀ →+* ℂ) (r : K₀) :
    hahnMapRingHom φ (algebraMap K₀ (LaurentSeries K₀) r) =
      algebraMap ℂ (LaurentSeries ℂ) (φ r) := by
  change hahnMapRingHom φ ((PowerSeries.C r : PowerSeries K₀) : LaurentSeries K₀) =
    ((PowerSeries.C (φ r) : PowerSeries ℂ) : LaurentSeries ℂ)
  rw [hahnMapRingHom_powerSeries]
  congr 1
  ext k; cases k <;> simp [PowerSeries.coeff_C]

lemma hahnMapRingHom_powOToLaurentK₀ {O : Type} [CommRing O] [IsDomain O]
    (ιK : FractionRing O →+* ℂ) (q : FractionRing (PowerSeries O)) :
    hahnMapRingHom ιK (powOToLaurentK₀ O q) = powOToLaurentℂ ιK q := by
  have h : (hahnMapRingHom ιK).comp (powOToLaurentK₀ O) = powOToLaurentℂ ιK := by
    refine IsFractionRing.ringHom_ext (A := PowerSeries O) fun p ↦ ?_
    rw [RingHom.comp_apply, powOToLaurentK₀_algebraMap, hahnMapRingHom_powerSeries,
      powOToLaurentℂ_algebraMap]
    congr 1
  exact congrArg (fun f ↦ f q) h

lemma hahnMapRingHom_expandLaurentK₀ {K₀ : Type} [Field K₀] (φ : K₀ →+* ℂ)
    {m : ℕ} (hm : m ≠ 0) (s : LaurentSeries K₀) :
    hahnMapRingHom φ (expandLaurentK₀ m hm s) = expandLaurent m hm (hahnMapRingHom φ s) := by
  have h : (hahnMapRingHom φ).comp (expandLaurentK₀ m hm) =
      (expandLaurent m hm).comp (hahnMapRingHom φ) := by
    refine IsFractionRing.ringHom_ext (A := PowerSeries K₀) fun p ↦ ?_
    simp only [RingHom.comp_apply]
    change hahnMapRingHom φ (expandLaurentK₀ m hm (p : LaurentSeries K₀)) =
      expandLaurent m hm (hahnMapRingHom φ (p : LaurentSeries K₀))
    rw [expandLaurentK₀_powerSeries, hahnMapRingHom_powerSeries, hahnMapRingHom_powerSeries,
      expandLaurent_powerSeries]
    congr 1
    ext k
    by_cases hk : m ∣ k
    · obtain ⟨j, rfl⟩ := hk
      simp [PowerSeries.coeff_map, PowerSeries.coeff_expand_mul]
    · simp [PowerSeries.coeff_expand_of_not_dvd m hm _ hk]
  exact congrArg (fun f ↦ f s) h

end HahnMaps

section LinearAlgebra

lemma finite_inter_ker_eq_bot {K₀ : Type} [Field K₀] {ι : Type*} [Fintype ι]
    (ℓ : ℤ → (ι → K₀) →ₗ[K₀] K₀)
    (hbot : (⨅ n : ℤ, LinearMap.ker (ℓ n)) = ⊥) :
    ∃ S : Finset ℤ, (⨅ n ∈ S, LinearMap.ker (ℓ n)) = ⊥ := by
  suffices h : ∀ (k : ℕ) (S : Finset ℤ),
      Module.finrank K₀ (⨅ n ∈ S, LinearMap.ker (ℓ n) : Submodule K₀ (ι → K₀)) = k →
      ∃ T : Finset ℤ, (⨅ n ∈ T, LinearMap.ker (ℓ n)) = ⊥ from h _ ∅ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S hS
    by_cases h0 : (⨅ n ∈ S, LinearMap.ker (ℓ n) : Submodule K₀ (ι → K₀)) = ⊥
    · exact ⟨S, h0⟩
    · obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have hv_not : ¬ ∀ n : ℤ, ℓ n v = 0 := by
        intro hall
        have hvbot : v ∈ (⨅ n : ℤ, LinearMap.ker (ℓ n)) := by
          rw [Submodule.mem_iInf]
          intro n; exact LinearMap.mem_ker.mpr (hall n)
        rw [hbot] at hvbot
        exact hv0 hvbot
      push Not at hv_not
      obtain ⟨n₀, hn₀⟩ := hv_not
      have hlt : (⨅ n ∈ insert n₀ S, LinearMap.ker (ℓ n) : Submodule K₀ (ι → K₀)) <
          ⨅ n ∈ S, LinearMap.ker (ℓ n) := by
        refine lt_of_le_of_ne (le_iInf₂ fun n hn ↦ iInf₂_le n (Finset.mem_insert_of_mem hn)) ?_
        intro heq
        have hv_in : v ∈ ⨅ n ∈ insert n₀ S, LinearMap.ker (ℓ n) := heq ▸ hvS
        rw [Submodule.mem_iInf] at hv_in
        have hv_n0 := hv_in n₀
        rw [Submodule.mem_iInf] at hv_n0
        exact hn₀ (LinearMap.mem_ker.mp (hv_n0 (Finset.mem_insert_self _ _)))
      have hfr : Module.finrank K₀
          (⨅ n ∈ insert n₀ S, LinearMap.ker (ℓ n) : Submodule K₀ (ι → K₀)) < k := by
        rw [← hS]; exact Submodule.finrank_lt_finrank_of_lt hlt
      exact ih _ hfr (insert n₀ S) rfl

lemma baseChange_exists_nonzero_ker {K₀ : Type} [Field K₀] (ιK : K₀ →+* ℂ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ℓ : ℤ → (ι → K₀) →ₗ[K₀] K₀)
    (c : ι → ℂ) (hc0 : c ≠ 0)
    (hc : ∀ n : ℤ, ∑ j : ι, ιK (ℓ n (Pi.single j 1)) * c j = 0) :
    (⨅ n : ℤ, LinearMap.ker (ℓ n)) ≠ ⊥ := by
  intro hbot
  obtain ⟨S, hS⟩ := finite_inter_ker_eq_bot ℓ hbot
  let f : (ι → K₀) →ₗ[K₀] (S → K₀) :=
    { toFun := fun a n ↦ ℓ n.1 a
      map_add' := fun a b ↦ by ext n; simp
      map_smul' := fun r a ↦ by ext n; simp }
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    have ha' : a ∈ ⨅ n ∈ S, LinearMap.ker (ℓ n) := by
      rw [Submodule.mem_iInf]; intro n; rw [Submodule.mem_iInf]; intro hn
      exact LinearMap.mem_ker.mpr (congrFun (LinearMap.mem_ker.mp ha) ⟨n, hn⟩)
    rwa [hS] at ha'
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  let A : S → ι → K₀ := fun n j ↦ ℓ n.1 (Pi.single j 1)
  let B : ι → S → K₀ := fun j' n ↦ g (Pi.single n 1) j'
  have hBA : ∀ j j' : ι, ∑ n : S, B j' n * A n j = if j = j' then 1 else 0 := by
    intro j j'
    have hgf := congrArg (fun x ↦ x j') (LinearMap.congr_fun hg (Pi.single j 1))
    have hfa : f (Pi.single j 1) = ∑ n : S, A n j • Pi.single n (1 : K₀) := by
      ext ⟨m₀, hm₀⟩
      simp [A, f, Finset.sum_apply, Pi.single_apply]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hfa, map_sum] at hgf
    simp only [Finset.sum_apply] at hgf
    simpa [B, mul_comm, Pi.single_apply, eq_comm] using hgf
  have hcc : c = 0 := by
    ext j'
    have h1 : c j' = ∑ j : ι, ιK (if j = j' then 1 else 0) * c j := by
      simp [apply_ite, ιK.map_one, ιK.map_zero]
    rw [h1]
    have h2 : ∑ j : ι, ιK (if j = j' then 1 else 0) * c j =
        ∑ j : ι, (∑ n : S, ιK (B j' n) * ιK (A n j)) * c j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hBA j j', map_sum]
      simp only [map_mul]
    rw [h2]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have hsum0 : ∀ n : S, ∑ j : ι, ιK (A n j) * c j = 0 := fun n ↦ hc n.1
    simp [hsum0]
  exact hc0 hcc

lemma linearIndependent_yOneFieldEmb
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0_inf : IsUnit (1 - ζ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)]
    {m : ℕ} (v : Fin m → LOf O hb (by omega : 4 ≤ M'))
    (hv : let _ : Algebra (FractionRing O) (LOf O hb (by omega : 4 ≤ M')) :=
        (lOfBaseHom O hb (by omega : 4 ≤ M')).toAlgebra
      LinearIndependent (FractionRing O) v) :
    LinearIndependent ℂ (fun i ↦ yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 (v i)) := by
  classical
  let K₀ := FractionRing O
  let L := LOf O hb (by omega : 4 ≤ M')
  let _ : Algebra K₀ L := (lOfBaseHom O hb (by omega : 4 ≤ M')).toAlgebra
  have h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ) := by
    simpa only [pow_zero, one_mul, map_sub, map_one] using h0_inf.map PowerSeries.C
  let inf := infCuspEval O hb hM'5 hM' hϖ hζ h0
  let qH : L →+* LaurentSeries K₀ :=
    (expandLaurentK₀ N (NeZero.ne N)).comp ((powOToLaurentK₀ O).comp inf.q_L)
  have hqH_inj : Function.Injective qH := RingHom.injective qH
  have hq_match : ∀ x : L,
      laurentQExpansion (cuspDatumInftyGamma N)
          (yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 x).1 =
        hahnMapRingHom ιK (qH x) := fun x ↦ by
    dsimp only [yOneFieldEmb, qH, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [← cuspInf_laurentQExpansion_eq O ιK hb hM'5 hM' hϖ hζ h0_inf hι_ζ hN_eq hN4 x]
    rw [hahnMapRingHom_expandLaurentK₀, hahnMapRingHom_powOToLaurentK₀]
  rw [linearIndependent_iff']
  intro s c hc i _
  by_contra hci
  let c' : Fin m → ℂ := fun j ↦ if j ∈ s then c j else 0
  have hc'0 : c' ≠ 0 := by
    intro h0; apply hci
    have := congrFun h0 i
    simpa [c', ‹i ∈ s›] using this
  have hc_sum : ∑ j : Fin m, c' j • yOneFieldEmb O ιK hb _ hN_eq hN4 (v j) = 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj ↦ by simp [c', hj])]
    refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans hc
    simp [c', hj]
  have hc_laur := congrArg (fun x ↦ laurentQExpansion (cuspDatumInftyGamma N) x.1) hc_sum
  change laurentQExpansion (cuspDatumInftyGamma N)
      ((FunctionFieldX1 N).val (∑ j : Fin m, c' j •
        yOneFieldEmb O ιK hb _ hN_eq hN4 (v j))) =
    laurentQExpansion (cuspDatumInftyGamma N) (0 : MeromorphicFunction _) at hc_laur
  rw [map_zero, map_sum, map_sum] at hc_laur
  let ℓ : ℤ → (Fin m → K₀) →ₗ[K₀] K₀ := fun n ↦
    { toFun := fun a ↦ ∑ j : Fin m, a j * (qH (v j)).coeff n
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hlaur_mul : ∀ {F : Type} [Field F] (r : F) (t : LaurentSeries F) (k : ℤ),
      (algebraMap F (LaurentSeries F) r * t).coeff k = r * t.coeff k := by
    intro F _ r t k
    have hs : algebraMap F (LaurentSeries F) r = HahnSeries.single (0 : ℤ) r := by
      change ((PowerSeries.C r : PowerSeries F) : LaurentSeries F) = HahnSeries.single 0 r
      ext m
      rcases lt_or_ge m 0 with hm | hm
      · simp [hm.ne]
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
        cases j <;> simp [HahnSeries.coeff_single]
    rw [hs, HahnSeries.coeff_single_mul, sub_zero]
  have hc_coeff : ∀ n : ℤ, ∑ j : Fin m, ιK (ℓ n (Pi.single j 1)) * c' j = 0 := by
    intro n
    have hcoeff := congrArg (fun t : LaurentSeries ℂ ↦ t.coeff n) hc_laur
    rw [HahnSeries.coeff_zero, HahnSeries.coeff_sum] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : (FunctionFieldX1 N).val (c' j • yOneFieldEmb O ιK hb _ hN_eq hN4 (v j)) =
        algebraMap ℂ (MeromorphicFunction _) (c' j) *
          (yOneFieldEmb O ιK hb _ hN_eq hN4 (v j)).1 :=
      Algebra.smul_def (c' j) _
    rw [h1, map_mul, AlgHom.commutes, hlaur_mul, hq_match (v j), hahnMapRingHom_coeff, mul_comm]
    congr 2
    simp [ℓ, Pi.single_apply]
  have hne := baseChange_exists_nonzero_ker ιK ℓ c' hc'0 hc_coeff
  obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hq0 : qH (∑ j : Fin m, a j • v j) = 0 := by
    ext n
    rw [map_sum, HahnSeries.coeff_sum, HahnSeries.coeff_zero]
    rw [Submodule.mem_iInf] at ha_mem
    have ha_n : ℓ n a = 0 := LinearMap.mem_ker.mp (ha_mem n)
    rw [← ha_n]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : a j • v j = lOfBaseHom O hb _ (a j) * v j := rfl
    rw [hsm, map_mul]
    have hq_base : qH (lOfBaseHom O hb _ (a j)) =
        algebraMap K₀ (LaurentSeries K₀) (a j) := by
      apply hahnMapRingHom_injective ιK.injective
      rw [← hq_match, yOneFieldEmb_lOfBaseHom, hahnMapRingHom_algebraMap]
      change laurentQExpansion (cuspDatumInftyGamma N)
          (algebraMap ℂ (MeromorphicFunction _) (ιK (a j))) = _
      exact AlgHom.commutes _ _
    rw [hq_base, hlaur_mul]
  exact ha0 (funext fun j ↦ (linearIndependent_iff'.mp hv) Finset.univ a
    (hqH_inj (hq0.trans (map_zero qH).symm)) j (Finset.mem_univ j))

end LinearAlgebra

end Lib.HilbertModularForms.Geometry.Classical.X1
