module

public import Lib.HilbertModularForms.Analytic.GroupRing
import Lib.HilbertModularForms.FiniteDim.FourierTail
import Lib.HilbertModularForms.FiniteDim.Sturm
import Mathlib.Tactic.TypeStar

/-!
# Finite-dimensionality of spaces of Hilbert modular forms

Deduces `FiniteDimensional ℂ` for `ModularForms k (K1 𝔫)`, `CuspForms k (K1 𝔫)`,
`ModularFormsChar k 𝔫 χ`, `CuspFormsChar k 𝔫 χ`, and their `q`-expansion images directly from
the Sturm-type vanishing bound `exists_vanishing_trace_bound` and `finite_dual_pos_trace_le`.

Also provides the two pure linear-algebra coordinate-projection lemmas (`exists_finset_injective_of_finiteDimensional`
and `exists_finset_saturated_retraction`) consumed by `IntegralLatticeFG`.
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `M_k(K₁(𝔫))` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_modularForms (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (ModularForms (F := F) k (K1 𝔫)) := by
  classical
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨H, B, -, hvan⟩ := exists_vanishing_trace_bound P k 𝔫
  let S : H → Type _ := fun h ↦
    {b : F // b ∈ FractionalIdeal.dual ℤ ℚ
        (cuspPeriodIdeal 𝔫 h.1 : FractionalIdeal (𝓞 F)⁰ F) ∧
      (b = 0 ∨ NumberField.IsTotallyPositive b) ∧
      ∑ w : InfinitePlace F, realEmb w b ≤ B}
  have : ∀ h : H, Finite (S h) := fun h ↦
    (finite_dual_pos_trace_le (cuspPeriodIdeal 𝔫 h.1) B).to_subtype
  have : Finite (Σ h : H, S h) := inferInstance
  let ev : ModularForms (F := F) k (K1 𝔫) →ₗ[ℂ] ((Σ h : H, S h) → ℂ) :=
    { toFun := fun f idx ↦ fourierCoeff (cuspPeriodIdeal 𝔫 idx.1.1) (fun z ↦ f.1 z idx.1.1) idx.2.1
      map_add' := fun f g ↦ funext fun idx ↦
        fourierCoeff_add (cuspPeriodIdeal 𝔫 idx.1.1) (f.2.1.2 idx.1.1) (g.2.1.2 idx.1.1) idx.2.1
      map_smul' := fun c f ↦ funext fun idx ↦
        fourierCoeff_smul (cuspPeriodIdeal 𝔫 idx.1.1) c (fun z ↦ f.1 z idx.1.1) idx.2.1 }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    refine hvan f.1 f.2 fun h hh b hb hpos htr ↦ ?_
    exact congr_fun hf ⟨⟨h, hh⟩, ⟨b, hb, hpos, htr⟩⟩
  exact FiniteDimensional.of_injective ev hev

instance instFiniteDimensional_modularForms (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (ModularForms (F := F) k (K1 𝔫)) :=
  finiteDimensional_modularForms k 𝔫

/-- `S_k(K₁(𝔫))` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cuspForms (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (CuspForms (F := F) k (K1 𝔫)) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (CuspForms_le_ModularForms k (K1 𝔫)))
    (Submodule.inclusion_injective _)

instance instFiniteDimensional_cuspForms (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (CuspForms (F := F) k (K1 𝔫)) :=
  finiteDimensional_cuspForms k 𝔫

/-- `M_k(𝔫, χ)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_modularFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    FiniteDimensional ℂ (ModularFormsChar (F := F) k 𝔫 χ) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (ModularFormsChar_le k 𝔫 χ))
    (Submodule.inclusion_injective _)

instance instFiniteDimensional_modularFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    FiniteDimensional ℂ (ModularFormsChar (F := F) k 𝔫 χ) :=
  finiteDimensional_modularFormsChar k 𝔫 χ

/-- `S_k(𝔫, χ)` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_cuspFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    FiniteDimensional ℂ (CuspFormsChar (F := F) k 𝔫 χ) :=
  FiniteDimensional.of_injective
    (Submodule.inclusion (CuspFormsChar_le_ModularFormsChar k 𝔫 χ))
    (Submodule.inclusion_injective _)

instance instFiniteDimensional_cuspFormsChar (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (χ : NarrowRayClassGroup 𝔫 →* ℂˣ) :
    FiniteDimensional ℂ (CuspFormsChar (F := F) k 𝔫 χ) :=
  finiteDimensional_cuspFormsChar k 𝔫 χ

/-- The `q`-expansion image of `M_k(K₁(𝔫))` inside `QExpansion F ℂ` is finite-dimensional. -/
theorem finiteDimensional_qExpImage_modularForms (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (qExpImage P k (ModularForms k (K1 𝔫))) := by
  let incl : (ModularForms k (K1 𝔫)).comap holomorphicSubmodule.subtype →ₗ[ℂ]
      ModularForms k (K1 𝔫) :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : FiniteDimensional ℂ ((ModularForms k (K1 𝔫)).comap holomorphicSubmodule.subtype) :=
    FiniteDimensional.of_injective incl
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun y : ModularForms k (K1 𝔫) ↦ y.1) h))
  exact Module.Finite.map _ (qExpLinear P k)

instance instFiniteDimensional_qExpImage_modularForms (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (qExpImage P k (ModularForms k (K1 𝔫))) :=
  finiteDimensional_qExpImage_modularForms P k 𝔫

/-- The `q`-expansion image of `S_k(K₁(𝔫))` inside `QExpansion F ℂ` is finite-dimensional. -/
theorem finiteDimensional_qExpImage_cuspForms (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (qExpImage P k (CuspForms k (K1 𝔫))) :=
  have hle : qExpImage P k (CuspForms k (K1 𝔫)) ≤ qExpImage P k (ModularForms k (K1 𝔫)) :=
    Submodule.map_mono (Submodule.comap_mono (CuspForms_le_ModularForms k (K1 𝔫)))
  FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

instance instFiniteDimensional_qExpImage_cuspForms (P : PolarizationData F) (k : ℤ)
    (𝔫 : (Ideal (𝓞 F))⁰) :
    FiniteDimensional ℂ (qExpImage P k (CuspForms k (K1 𝔫))) :=
  finiteDimensional_qExpImage_cuspForms P k 𝔫

/-- Any finite-dimensional `ℂ`-subspace `V ≤ (I → ℂ)` is separated by finitely many coordinates. -/
theorem exists_finset_injective_of_finiteDimensional {I : Type*} (V : Submodule ℂ (I → ℂ))
    [FiniteDimensional ℂ V] :
    ∃ J : Finset I, ∀ x ∈ V, (∀ i ∈ J, x i = 0) → x = 0 := by
  classical
  have h : ∀ (n : ℕ) (W : Submodule ℂ (I → ℂ)) [FiniteDimensional ℂ W],
      Module.finrank ℂ W = n → ∃ J : Finset I, ∀ x ∈ W, (∀ i ∈ J, x i = 0) → x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ hn
      by_cases hbot : W = ⊥
      · exact ⟨∅, fun x hx _ ↦ by simpa [hbot] using hx⟩
      · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
        let W' : Submodule ℂ (I → ℂ) := W ⊓ LinearMap.ker (LinearMap.proj i₀)
        have hle : W' ≤ W := inf_le_left
        have hlt : W' < W := lt_of_le_of_ne hle fun heq ↦
          hi₀ (LinearMap.mem_ker.mp ((heq ▸ hvW : v ∈ W').2))
        have : FiniteDimensional ℂ W' :=
          FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
        have hfr : Module.finrank ℂ W' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨J', hJ'⟩ := ih (Module.finrank ℂ W') hfr W' rfl
        refine ⟨insert i₀ J', fun x hxW hxJ ↦ hJ' x ⟨hxW, ?_⟩ fun i hi ↦
          hxJ i (Finset.mem_insert_of_mem hi)⟩
        exact LinearMap.mem_ker.mpr (hxJ i₀ (Finset.mem_insert_self i₀ J'))
  exact h (Module.finrank ℂ V) V rfl

/-- Any finitely generated saturated `ℤ`-submodule `L ≤ (I → ℤ)` admits a finite coordinate subset
`J` together with a `ℤ`-linear retraction `p : (J → ℤ) →ₗ[ℤ] L` inverting coordinate restriction. -/
theorem exists_finset_saturated_retraction {I : Type*} (L : Submodule ℤ (I → ℤ))
    [Module.Finite ℤ L] (hsat : ∀ (n : ℤ) (x : I → ℤ), n ≠ 0 → n • x ∈ L → x ∈ L) :
    ∃ (J : Finset I) (p : (J → ℤ) →ₗ[ℤ] L),
      ∀ x : L, p (fun j ↦ x.1 j.1) = x := by
  classical
  let res (J : Finset I) : L →ₗ[ℤ] (J → ℤ) :=
    { toFun := fun x j ↦ x.1 j.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ran (J : Finset I) : Submodule ℤ (J → ℤ) := LinearMap.range (res J)
  let sat (J : Finset I) : Submodule ℤ (J → ℤ) :=
    { carrier := {y | ∃ n : ℤ, n ≠ 0 ∧ n • y ∈ ran J}
      zero_mem' := ⟨1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨na, hna, ha⟩ ⟨nb, hnb, hb⟩
        refine ⟨na * nb, mul_ne_zero hna hnb, ?_⟩
        rw [smul_add]
        exact (ran J).add_mem (by rw [mul_comm, mul_smul]; exact (ran J).smul_mem nb ha)
          (by rw [mul_smul]; exact (ran J).smul_mem na hb)
      smul_mem' := fun c _ ⟨na, hna, ha⟩ ↦ ⟨na, hna, by rw [smul_comm]; exact (ran J).smul_mem c ha⟩ }
  let sub (J : Finset I) : Submodule ℤ (sat J) := (ran J).comap (sat J).subtype
  let Q (J : Finset I) := (sat J) ⧸ (sub J)
  have hfinQ : ∀ J : Finset I, Finite (Q J) := by
    intro J
    obtain ⟨n, ⟨_, bS, _, _, _⟩⟩ := (sat J).smithNormalForm (Pi.basisFun ℤ J)
    have : Module.Finite ℤ (sat J) := Module.Finite.of_basis bS
    have : Module.Finite ℤ (Q J) := Module.Finite.quotient ℤ (sub J)
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := ℤ) (M := Q J)
    have hd : ∀ k : Fin m, ∃ d : ℕ, 0 < d ∧ (d : ℤ) • g k = 0 := fun k ↦ by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (sub J) (g k)
      obtain ⟨c, hc0, hcy⟩ := y.2
      refine ⟨c.natAbs, Int.natAbs_pos.mpr hc0, ?_⟩
      have hmk : c • g k = 0 := by
        rw [← hy, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]; exact hcy
      rcases Int.natAbs_eq c with hc | hc
      · rw [← hc]; exact hmk
      · have hneg : -(c.natAbs : ℤ) • g k = 0 := by rw [← hc]; exact hmk
        rw [neg_smul, neg_eq_zero] at hneg; exact hneg
    choose d hd_pos hd_zero using hd
    let φ : (∀ k : Fin m, Fin (d k)) → Q J := fun a ↦ ∑ k, (a k : ℤ) • g k
    refine Finite.of_surjective φ fun q ↦ ?_
    obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hg ▸ Submodule.mem_top : q ∈ Submodule.span ℤ (Set.range g))
    have hpos : ∀ k, (0 : ℤ) < d k := fun k ↦ Int.natCast_pos.mpr (hd_pos k)
    refine ⟨fun k ↦ ⟨(coeff k % (d k : ℤ)).toNat, (Int.ofNat_lt).mp ?_⟩, ?_⟩
    · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (hpos k).ne')]
      exact Int.emod_lt_of_pos _ (hpos k)
    · rw [← hcoeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h2 := Int.emod_nonneg (coeff k) (hpos k).ne'
      have hcast : ((⟨(coeff k % (d k : ℤ)).toNat, (Int.ofNat_lt).mp (by
          rw [Int.toNat_of_nonneg h2]; exact Int.emod_lt_of_pos _ (hpos k))⟩ : Fin (d k)) : ℤ) =
          coeff k % (d k : ℤ) := Int.toNat_of_nonneg h2
      dsimp only; rw [hcast]
      conv_rhs => rw [← Int.mul_ediv_add_emod (coeff k) (d k : ℤ), add_smul,
        mul_comm (d k : ℤ), mul_smul, hd_zero k, smul_zero, zero_add]
  have hJ0 : ∃ J₀ : Finset I, Function.Injective (res J₀) := by
    obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := L)
    let v : Fin n → (I → ℂ) := fun k i ↦ ((s k).1 i : ℂ)
    let V : Submodule ℂ (I → ℂ) := Submodule.span ℂ (Set.range v)
    have : FiniteDimensional ℂ V := Module.Finite.span_of_finite ℂ (Set.finite_range v)
    obtain ⟨J₀, hJ₀⟩ := exists_finset_injective_of_finiteDimensional V
    refine ⟨J₀, (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
    obtain ⟨c, hc⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hs ▸ Submodule.mem_top : x ∈ _)
    let xC : I → ℂ := fun i ↦ (x.1 i : ℂ)
    have hxC_eq : xC = ∑ k, (c k : ℂ) • v k := by
      ext i
      have hi : x.1 i = ∑ k, c k * (s k).1 i := by
        simpa [Finset.sum_apply] using (congrArg (fun y : L ↦ y.1 i) hc).symm
      simp [xC, v, hi, Finset.sum_apply]
    have hxC_mem : xC ∈ V := hxC_eq ▸ V.sum_mem fun k _ ↦ V.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    have hxC_zero : xC = 0 := hJ₀ xC hxC_mem fun i hi ↦ by
      have h0 : x.1 i = 0 := congr_fun hx ⟨i, hi⟩
      simp [xC, h0]
    ext i; simpa [xC] using congr_fun hxC_zero i
  have hsatJ : ∀ (N : ℕ) (J : Finset I), Function.Injective (res J) →
      Nat.card (Q J) = N → ∃ J' : Finset I, Function.Injective (res J') ∧ sat J' ≤ ran J' := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro J hinj hcard
      by_cases hsub : Subsingleton (Q J)
      · refine ⟨J, hinj, fun y hy ↦ ?_⟩
        have hq : (Submodule.Quotient.mk ⟨y, hy⟩ : Q J) = 0 := Subsingleton.elim _ _
        exact (Submodule.Quotient.mk_eq_zero (sub J)).mp hq
      · have : Nontrivial (Q J) := not_subsingleton_iff_nontrivial.mp hsub
        have : Finite (Q J) := hfinQ J
        obtain ⟨q, hq0⟩ := exists_ne (0 : Q J)
        have hord_pos : 0 < addOrderOf q := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite q)
        have hord_ne1 : addOrderOf q ≠ 1 := fun h1 ↦ hq0 <| by
          simpa [h1] using addOrderOf_nsmul_eq_zero q
        let p : ℕ := (addOrderOf q).minFac
        have hp_prime : p.Prime := Nat.minFac_prime hord_ne1
        obtain ⟨k, hk⟩ := (addOrderOf q).minFac_dvd
        have hk_pos : 0 < k :=
          Nat.pos_of_ne_zero fun hk0 ↦ hord_pos.ne' (by rw [hk, hk0, mul_zero])
        let q' : Q J := k • q
        have hq'0 : q' ≠ 0 := fun h ↦ by
          have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h
          have hle := Nat.le_of_dvd hk_pos hdvd
          have hp2 := hp_prime.two_le; nlinarith
        have hpq' : (p : ℤ) • q' = 0 := by
          change (p : ℤ) • (k • q) = 0
          rw [← Nat.cast_smul_eq_nsmul ℤ, ← mul_smul, ← Nat.cast_mul, ← hk,
            Nat.cast_smul_eq_nsmul, addOrderOf_nsmul_eq_zero]
        obtain ⟨⟨y, hy_sat⟩, hy_mk⟩ := Submodule.Quotient.mk_surjective (sub J) q'
        have hy_not_ran : y ∉ ran J := fun hy_mem ↦ hq'0 <| by
          rw [← hy_mk, Submodule.Quotient.mk_eq_zero]; exact hy_mem
        have hpy_ran : (p : ℤ) • y ∈ ran J := by
          change (⟨(p : ℤ) • y, (sat J).smul_mem _ hy_sat⟩ : sat J) ∈ sub J
          rw [← Submodule.Quotient.mk_eq_zero (sub J)]
          change Submodule.Quotient.mk ((p : ℤ) • (⟨y, hy_sat⟩ : sat J)) = 0
          rw [Submodule.Quotient.mk_smul, hy_mk, hpq']
        obtain ⟨x, hx_res⟩ := hpy_ran
        have hp_ne0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp_prime.ne_zero
        have hnot_dvd : ∃ i₁ : I, ¬ ((p : ℤ) ∣ x.1 i₁) := by
          by_contra h_all; push Not at h_all
          let x' : I → ℤ := fun i ↦ x.1 i / (p : ℤ)
          have hpx' : (p : ℤ) • x' = x.1 := by ext i; exact Int.mul_ediv_cancel' (h_all i)
          have hx'_mem : x' ∈ L := hsat (p : ℤ) x' hp_ne0 (hpx' ▸ x.2)
          refine hy_not_ran ⟨⟨x', hx'_mem⟩, funext fun j ↦ mul_left_cancel₀ hp_ne0 ?_⟩
          simpa [res] using (congr_fun hpx' j.1).trans (congr_fun hx_res j)
        obtain ⟨i₁, hi₁⟩ := hnot_dvd
        let J' : Finset I := insert i₁ J
        have hinj' : Function.Injective (res J') := (injective_iff_map_eq_zero _).mpr fun w hw ↦
          (injective_iff_map_eq_zero _).mp hinj w
            (funext fun j ↦ congr_fun hw ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
        let π : (J' → ℤ) →ₗ[ℤ] (J → ℤ) :=
          { toFun := fun z j ↦ z ⟨j.1, Finset.mem_insert_of_mem j.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hπ_ran : ∀ {z}, z ∈ ran J' → π z ∈ ran J := by
          rintro z ⟨w, rfl⟩; exact ⟨w, rfl⟩
        have hπ_sat : ∀ {z}, z ∈ sat J' → π z ∈ sat J := by
          rintro z ⟨m, hm0, hm⟩; exact ⟨m, hm0, by rw [← map_smul]; exact hπ_ran hm⟩
        let πsat : sat J' →ₗ[ℤ] sat J :=
          { toFun := fun z ↦ ⟨π z.1, hπ_sat z.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let πQ : Q J' →ₗ[ℤ] Q J :=
          (sub J').liftQ ((sub J).mkQ.comp πsat) fun z hz ↦
            (Submodule.Quotient.mk_eq_zero _).mpr (hπ_ran hz)
        have hπQ_inj : Function.Injective πQ := (injective_iff_map_eq_zero _).mpr fun q'' hq'' ↦ by
          obtain ⟨⟨z, hz_sat⟩, rfl⟩ := Submodule.Quotient.mk_surjective (sub J') q''
          change (Submodule.Quotient.mk ⟨π z, hπ_sat hz_sat⟩ : Q J) = 0 at hq''
          have hπz_ran : π z ∈ ran J := (Submodule.Quotient.mk_eq_zero (sub J)).mp hq''
          obtain ⟨w₀, hw₀⟩ := hπz_ran
          let z' : J' → ℤ := z - res J' w₀
          have hz'_sat : z' ∈ sat J' :=
            (sat J').sub_mem hz_sat ⟨1, one_ne_zero, by simp only [one_smul]; exact ⟨_, rfl⟩⟩
          obtain ⟨m, hm0, w₁, hw₁⟩ := hz'_sat
          have hw₁_0 : res J w₁ = 0 := by
            ext j
            have h1 := congr_fun hw₁ ⟨j.1, Finset.mem_insert_of_mem j.2⟩
            have h2 := congr_fun hw₀ j
            simp only [z', π, res, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
            rw [h1, h2, sub_self, mul_zero]; rfl
          have w₁_0 : w₁ = 0 := hinj (hw₁_0.trans (map_zero (res J)).symm)
          have hm_zero : m • z' = 0 := by rw [← hw₁, w₁_0, map_zero]
          have hz'_0 : z' = 0 := by
            ext j; exact (mul_eq_zero.mp (congr_fun hm_zero j)).resolve_left hm0
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨w₀, (sub_eq_zero.mp hz'_0).symm⟩
        have hq'_not : q' ∉ Set.range πQ := by
          rintro ⟨q'', hq''⟩
          obtain ⟨⟨z, hz_sat⟩, rfl⟩ := Submodule.Quotient.mk_surjective (sub J') q''
          have hdiff : π z - y ∈ ran J := by
            have := congrArg (· - q') hq''
            rw [sub_self, ← hy_mk] at this
            change (Submodule.Quotient.mk ⟨π z, hπ_sat hz_sat⟩ : Q J) -
              Submodule.Quotient.mk ⟨y, hy_sat⟩ = 0 at this
            rw [← Submodule.Quotient.mk_sub] at this
            exact (Submodule.Quotient.mk_eq_zero (sub J)).mp this
          obtain ⟨w₀, hw₀⟩ := hdiff
          let u : J' → ℤ := (p : ℤ) • z - res J' (x + (p : ℤ) • w₀)
          have hu_sat : u ∈ sat J' := (sat J').sub_mem ((sat J').smul_mem (p : ℤ) hz_sat)
            ⟨1, one_ne_zero, by simp only [one_smul]; exact ⟨_, rfl⟩⟩
          obtain ⟨m, hm0, w₂, hw₂⟩ := hu_sat
          have hw₂_0 : res J w₂ = 0 := by
            ext j
            have h1 := congr_fun hw₂ ⟨j.1, Finset.mem_insert_of_mem j.2⟩
            have h2 := congr_fun hw₀ j
            have h3 := congr_fun hx_res j
            simp only [u, π, res, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Submodule.coe_add, Submodule.coe_smul, LinearMap.coe_mk, AddHom.coe_mk,
              Pi.zero_apply] at h1 h2 h3 ⊢
            rw [h1, h2, h3]; ring
          have w₂_0 : w₂ = 0 := hinj (hw₂_0.trans (map_zero (res J)).symm)
          have hu_0 : u = 0 := by
            have hm_zero : m • u = 0 := by rw [← hw₂, w₂_0, map_zero]
            ext j; exact (mul_eq_zero.mp (congr_fun hm_zero j)).resolve_left hm0
          have hi₁_eq := congr_fun (sub_eq_zero.mp hu_0) ⟨i₁, Finset.mem_insert_self i₁ J⟩
          refine hi₁ ⟨z ⟨i₁, Finset.mem_insert_self i₁ J⟩ - w₀.1 i₁, ?_⟩
          simp only [res, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_add,
            Submodule.coe_smul, LinearMap.coe_mk, AddHom.coe_mk] at hi₁_eq
          linarith
        have : Finite (Q J') := hfinQ J'
        have hlt : Nat.card (Q J') < N := by
          rw [← hcard, @Nat.card_eq_fintype_card (Q J') (Fintype.ofFinite _),
            @Nat.card_eq_fintype_card (Q J) (Fintype.ofFinite _)]
          exact @Fintype.card_lt_of_injective_of_notMem _ _ (Fintype.ofFinite _)
            (Fintype.ofFinite _) πQ hπQ_inj q' hq'_not
        exact ih (Nat.card (Q J')) hlt J' hinj' rfl
  obtain ⟨J₀, hinj₀⟩ := hJ0
  obtain ⟨J, hinj, hsat_ran⟩ := hsatJ (Nat.card (Q J₀)) J₀ hinj₀ rfl
  obtain ⟨n, bM, bN, f, a, snf⟩ := (ran J).smithNormalForm (Pi.basisFun ℤ J)
  have hbM_mem : ∀ k : Fin n, bM (f k) ∈ ran J := fun k ↦ by
    have ha0 : a k ≠ 0 := fun h ↦ bN.ne_zero k (Subtype.ext (by simpa [h] using snf k))
    exact hsat_ran ⟨a k, ha0, (snf k) ▸ (bN k).2⟩
  let r : (J → ℤ) →ₗ[ℤ] ran J := bM.constr ℤ fun j ↦ if h : bM j ∈ ran J then ⟨bM j, h⟩ else 0
  have hr_eq : r ∘ₗ (ran J).subtype = LinearMap.id := bN.ext fun k ↦ by
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply]
    rw [snf k, map_smul]
    change a k • r (bM (f k)) = bN k
    rw [bM.constr_basis]; simp only [hbM_mem k, dite_true]; exact Subtype.ext (snf k).symm
  let e : L ≃ₗ[ℤ] ran J := LinearEquiv.ofInjective (res J) hinj
  refine ⟨J, e.symm.toLinearMap ∘ₗ r, fun x ↦ ?_⟩
  change e.symm ((r ∘ₗ (ran J).subtype) (e x)) = x
  rw [hr_eq, LinearMap.id_apply, e.symm_apply_apply]

end Lib.HilbertModularForms
