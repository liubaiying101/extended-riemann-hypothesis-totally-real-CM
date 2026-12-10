module

public import Lib.HilbertGalois.Carayol.CarayolSelfDualBase
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Finiteness of `L₁ = carayolSelfDualFrameLat 𝒪 d α Q b 1` & `T_M`

Proves `carayolSelfDualFrameLat_fg` (`(carayolSelfDualFrameLat 𝒪 d α Q b 1).FG`) and
`finite_carayolDeepTorsionQuot` (`Finite (L₁ / M • L₁)`), plus `inv_nsmul_adelic` and
`nsmul_inv_adelic`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Submodule
open scoped NumberField Matrix Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LatticeFiniteness

variable {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
  (Q : Finset ℕ) (b : ℕ → ℤ)

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma inv_nsmul_adelic {E : Type} [Field E] [NumberField E] [Algebra F E] {M : ℕ} (hM : 0 < M)
    (v : carayolAdelicAlg D E) : ((M : ℚ)⁻¹ : E) • ((M : ℕ) • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℤ M, ← Int.cast_smul_eq_zsmul E, Int.cast_natCast, smul_smul,
    show ((M : ℚ)⁻¹ : E) * (M : E) = 1 from by
      push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_smul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma nsmul_inv_adelic {E : Type} [Field E] [NumberField E] [Algebra F E] {M : ℕ} (hM : 0 < M)
    (v : carayolAdelicAlg D E) : (M : ℕ) • (((M : ℚ)⁻¹ : E) • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℤ M, ← Int.cast_smul_eq_zsmul E, Int.cast_natCast, smul_smul,
    show (M : E) * ((M : ℚ)⁻¹ : E) = 1 from by
      push_cast; exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_smul]

/-- Global self-dual lattice `L₁ = carayolSelfDualFrameLat 𝒪 d α Q b 1` modulo `M • L₁`. -/
abbrev carayolDeepTorsionQuot (M : ℕ) : Type :=
  (carayolSelfDualFrameLat 𝒪 d α Q b 1) ⧸
    LinearMap.range ((M : ℤ) • (LinearMap.id :
      carayolSelfDualFrameLat 𝒪 d α Q b 1 →ₗ[ℤ] carayolSelfDualFrameLat 𝒪 d α Q b 1))

/-- Canonical adelic `M`-torsion representative `(M : ℚ)⁻¹ • carayolDiagEmbE t.out.1 ∈ M⁻¹ • ℳ`. -/
def carayolDeepTorsionAdele (M : ℕ) (t : carayolDeepTorsionQuot 𝒪 d α Q b M) :
    carayolAdelicAlg D (cmCompositum F d) :=
  ((M : ℚ)⁻¹ : cmCompositum F d) • carayolDiagEmbE D (cmCompositum F d) t.out.1

lemma carayolSelfDualFrameLat_fg :
    (carayolSelfDualFrameLat 𝒪 d α Q b 1).FG := by
  let L₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1
  obtain ⟨_, _, M₂, _, hM₂_pos, _, hM₂_mem⟩ := isOpen_and_commensurable_carayolSelfDual 𝒪 d α Q b 1
  let E := cmCompositum F d
  let B := carayolAlg D E
  let O_sub : Submodule ℤ B := (carayolOrder 𝒪 d).toAddSubgroup.toIntSubmodule
  have hO_fg : O_sub.FG := by
    obtain ⟨sE, hsE⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 E)
    obtain ⟨sD, hsD_mem, hsD_span⟩ := 𝒪.exists_fg
    let gens : Finset B := (sE ×ˢ sD).image fun p ↦ (p.1 : E) • quatMap (algebraMap F E) p.2
    let P : Submodule ℤ B := Submodule.span ℤ (gens : Set B)
    have hP_smul (r : 𝓞 E) {g : D.Carrier} (hg : g ∈ 𝒪.carrier) :
        (r : E) • quatMap (algebraMap F E) g ∈ P := by
      obtain ⟨c, rfl⟩ := hsD_span g hg
      have hmap : quatMap (algebraMap F E) (∑ x : sD, (c x : F) • x.1) =
          ∑ x : sD, algebraMap F E (c x : F) • quatMap (algebraMap F E) x.1 := by
        rw [map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rcases x.1 with ⟨_, _, _, _⟩; ext <;> simp [quatMap, Algebra.smul_def]
      rw [hmap, Finset.smul_sum]
      refine P.sum_mem fun x _ ↦ ?_
      have hc_int : IsIntegral ℤ (algebraMap F E (c x : F)) :=
        IsIntegral.map (IsScalarTower.toAlgHom ℤ F E) (c x).2
      let r' : 𝓞 E := r * ⟨algebraMap F E (c x : F), hc_int⟩
      rw [smul_smul, show (r : E) * algebraMap F E (c x : F) = (r' : E) from rfl]
      have hr' : r' ∈ Submodule.span ℤ (sE : Set (𝓞 E)) := by rw [hsE]; trivial
      refine Submodule.span_induction
        (p := fun (u : 𝓞 E) _ ↦ (u : E) • quatMap (algebraMap F E) x.1 ∈ P)
        (fun u hu ↦ Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨(u, x.1), Finset.mem_product.mpr ⟨hu, x.2⟩, rfl⟩)))
        (by simp)
        (fun u₁ u₂ _ _ h1 h2 ↦ by
          rw [show ((u₁ + u₂ : 𝓞 E) : E) = (u₁ : E) + (u₂ : E) from rfl, add_smul]
          exact P.add_mem h1 h2)
        (fun n u _ h1 ↦ by
          rw [show ((n • u : 𝓞 E) : E) = n • (u : E) from rfl, smul_assoc]
          exact P.smul_mem n h1) hr'
    let RP : Subring B :=
      { carrier := P, zero_mem' := P.zero_mem, add_mem' := P.add_mem, neg_mem' := P.neg_mem
        one_mem' := by simpa using hP_smul 1 𝒪.carrier.one_mem
        mul_mem' := fun {u v} hu hv ↦ by
          refine Submodule.span_induction (p := fun a _ ↦ ∀ b ∈ P, a * b ∈ P)
            (fun a ha b hb ↦ ?_) (fun _ _ ↦ by simp)
            (fun _ _ _ _ h1 h2 b hb ↦ by rw [add_mul]; exact P.add_mem (h1 b hb) (h2 b hb))
            (fun n _ _ h1 b hb ↦ by rw [smul_mul_assoc]; exact P.smul_mem n (h1 b hb)) hu v hv
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨⟨r₁, g₁⟩, h₁, rfl⟩
          dsimp only
          have hg₁ : g₁ ∈ 𝒪.carrier := hsD_mem g₁ (Finset.mem_product.mp h₁).2
          refine Submodule.span_induction (p := fun b _ ↦ ((r₁ : E) • quatMap (algebraMap F E) g₁) * b ∈ P)
            (fun b hb' ↦ ?_) (by simp)
            (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact P.add_mem h1 h2)
            (fun n _ _ h1 ↦ by rw [mul_smul_comm]; exact P.smul_mem n h1) hb
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨⟨r₂, g₂⟩, h₂, rfl⟩
          dsimp only
          have hg₂ : g₂ ∈ 𝒪.carrier := hsD_mem g₂ (Finset.mem_product.mp h₂).2
          rw [smul_mul_assoc, mul_smul_comm, smul_smul,
            show (r₁ : E) * (r₂ : E) = ((r₁ * r₂ : 𝓞 E) : E) from rfl,
            ← (quatMap (algebraMap F E)).map_mul]
          exact hP_smul (r₁ * r₂) (𝒪.carrier.mul_mem hg₁ hg₂) }
    have hle_R : carayolOrder 𝒪 d ≤ RP := Subring.closure_le.mpr fun x hx ↦ by
      change x ∈ P
      rcases hx with ⟨r, rfl⟩ | ⟨g, hg, rfl⟩
      · have h1 : (⟨(r : E), 0, 0, 0⟩ : B) = (r : E) • quatMap (algebraMap F E) 1 := by
          refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatMap]
          change (r : E) = (r : E) * 1
          rw [mul_one]
        change (⟨(r : E), 0, 0, 0⟩ : B) ∈ P
        rw [h1]; exact hP_smul r 𝒪.carrier.one_mem
      · simpa using hP_smul 1 hg
    have hle_P : O_sub ≤ P := fun x hx ↦ hle_R hx
    have _ : IsNoetherian ℤ P := isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Finset.finite_toSet _))
    exact (Submodule.map_comap_eq_self (by simpa using hle_P) : (O_sub.comap P.subtype).map P.subtype = O_sub) ▸
      (IsNoetherian.noetherian (O_sub.comap P.subtype)).map P.subtype
  let f_sc : B →ₗ[ℤ] B := ((M₂ : ℚ)⁻¹ • (LinearMap.id (R := ℚ) (M := B))).restrictScalars ℤ
  let scaled : Submodule ℤ B := O_sub.map f_sc
  have hsc_fg : scaled.FG := hO_fg.map f_sc
  have hle : L₁ ≤ scaled := fun x hx ↦ by
    refine ⟨(M₂ : ℤ) • x, hM₂_mem x hx, ?_⟩
    change (M₂ : ℚ)⁻¹ • ((M₂ : ℤ) • x) = x
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM₂_pos.ne'), one_smul]
  have _ : IsNoetherian ℤ scaled := isNoetherian_of_fg_of_noetherian _ hsc_fg
  have hfg_sub : (L₁.comap scaled.subtype).FG := IsNoetherian.noetherian _
  have heq : (L₁.comap scaled.subtype).map scaled.subtype = L₁ :=
    Submodule.map_comap_eq_self (by simpa using hle)
  change L₁.FG; exact heq ▸ hfg_sub.map scaled.subtype

lemma finite_carayolDeepTorsionQuot {M : ℕ} (hM : 0 < M) :
    Finite (carayolDeepTorsionQuot 𝒪 d α Q b M) := by
  obtain ⟨s, hs⟩ := carayolSelfDualFrameLat_fg 𝒪 d α Q b
  let B := carayolAlg D (cmCompositum F d)
  let L₁ := carayolSelfDualFrameLat 𝒪 d α Q b 1
  let e : (s → ZMod M) → carayolDeepTorsionQuot 𝒪 d α Q b M :=
    fun c ↦ Submodule.Quotient.mk (∑ x : s, (ZMod.val (c x) : ℤ) • (⟨x.1, by
      change x.1 ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1
      rw [← hs]; exact Submodule.subset_span x.2⟩ : L₁))
  have _ : NeZero M := ⟨hM.ne'⟩
  refine Finite.of_surjective e fun q ↦ Quotient.inductionOn' q fun y ↦ ?_
  have hy : y.1 ∈ Submodule.span ℤ (s : Set _) := hs.symm ▸ y.2
  rw [Finsupp.mem_span_iff_linearCombination] at hy
  obtain ⟨f, hf⟩ := hy
  let c : s → ZMod M := fun x ↦ (f x : ZMod M)
  refine ⟨c, (Submodule.Quotient.eq _).mpr ?_⟩
  rw [LinearMap.mem_range]
  have hdiff_val : ∀ x : s, ∃ k : ℤ, (ZMod.val (c x) : ℤ) - f x = (M : ℤ) * k := fun x ↦ by
    have h1 : ((ZMod.val (c x) : ℤ) : ZMod M) = ((f x : ℤ) : ZMod M) := by
      simp [c]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1.symm
  choose k hk using hdiff_val
  refine ⟨∑ x : s, k x • (⟨x.1, by
    change x.1 ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1
    rw [← hs]; exact Submodule.subset_span x.2⟩ : L₁), ?_⟩
  apply Subtype.ext
  have hy_eq : y.1 = ∑ x ∈ f.support, f x • x.1 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using hf.symm
  have hsum_s : y.1 = ∑ x : s, f x • x.1 := by
    rw [hy_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hx]
  have h_lhs : (((M : ℤ) • ∑ x : s, k x • (⟨x.1, by
      change x.1 ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1
      rw [← hs]; exact Submodule.subset_span x.2⟩ : L₁) : L₁) : B) =
      ∑ x : s, ((M : ℤ) * k x) • x.1 := by
    change L₁.subtype ((M : ℤ) • ∑ x : s, k x • (⟨x.1, _⟩ : L₁)) = _
    rw [map_zsmul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_zsmul, mul_smul]; rfl
  have h_rhs : ((∑ x : s, (ZMod.val (c x) : ℤ) • (⟨x.1, by
      change x.1 ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1
      rw [← hs]; exact Submodule.subset_span x.2⟩ : L₁) - y : L₁) : B) =
      ∑ x : s, ((ZMod.val (c x) : ℤ) - f x) • x.1 := by
    change L₁.subtype (∑ x : s, (ZMod.val (c x) : ℤ) • (⟨x.1, _⟩ : L₁) - y) = _
    rw [map_sub, map_sum, show L₁.subtype y = y.1 from rfl, hsum_s, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_zsmul, sub_smul]; rfl
  change (((M : ℤ) • ∑ x : s, k x • (⟨x.1, _⟩ : L₁) : L₁) : B) =
    ((∑ x : s, (ZMod.val (c x) : ℤ) • (⟨x.1, _⟩ : L₁) - y : L₁) : B)
  rw [h_lhs, h_rhs]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hk x]

end LatticeFiniteness

end Lib.HilbertGalois.Carayol
