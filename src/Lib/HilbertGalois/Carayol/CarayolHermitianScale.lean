module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
import Lib.HilbertGalois.Carayol.CarayolOrderCommensurable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Integral polarization scaling on `4g`-dim Carayol rational lattices

Proves `exists_integral_scale_on_ratLattice`: there exists a positive integer `N₀` clearing
denominators of `carayolForm α (√(-d) · α)` on `carayolRatLattice 𝒪 d g` (independent of `z ∈ ℍ`).
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section HermitianScale

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private def carayolInvHom {D : QuatAlg F} {E : Type*} [Field E] [Algebra F E] [StarRing E]
    (α : (carayolAlg D E)ˣ) : carayolAlg D E →+ carayolAlg D E where
  toFun y := carayolInv α y
  map_zero' := by
    have hs : carayolStar (0 : carayolAlg D E) = 0 := by ext <;> simp [carayolStar]
    simp [carayolInv, hs]
  map_add' a b := by
    have hs : carayolStar (a + b) = carayolStar a + carayolStar b := by
      rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, add_comm]
    simp [carayolInv, hs, mul_add, add_mul]

omit [NumberField.IsTotallyReal F] in
private lemma carayolForm_add_left {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (γ x₁ x₂ y : carayolAlg D (cmCompositum F d)) :
    carayolForm α γ (x₁ + x₂) y = carayolForm α γ x₁ y + carayolForm α γ x₂ y := by
  simp only [carayolForm, add_mul, map_add]

omit [NumberField.IsTotallyReal F] in
private lemma carayolForm_add_right {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (γ x y₁ y₂ : carayolAlg D (cmCompositum F d)) :
    carayolForm α γ x (y₁ + y₂) = carayolForm α γ x y₁ + carayolForm α γ x y₂ := by
  change Algebra.trace ℚ _ (quatTrd (x * γ * carayolInvHom α (y₁ + y₂))) = _
  rw [map_add, mul_add, map_add, map_add]; rfl

omit [NumberField.IsTotallyReal F] in
private lemma carayolForm_zsmul_left {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (γ : carayolAlg D (cmCompositum F d))
    (n : ℤ) (x y : carayolAlg D (cmCompositum F d)) :
    carayolForm α γ (n • x) y = n • carayolForm α γ x y := by
  simp only [carayolForm, smul_mul_assoc, map_zsmul]

omit [NumberField.IsTotallyReal F] in
private lemma carayolForm_zsmul_right {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (γ : carayolAlg D (cmCompositum F d))
    (n : ℤ) (x y : carayolAlg D (cmCompositum F d)) :
    carayolForm α γ x (n • y) = n • carayolForm α γ x y := by
  change Algebra.trace ℚ _ (quatTrd (x * γ * carayolInvHom α (n • y))) = _
  rw [map_zsmul, mul_smul_comm, map_zsmul, map_zsmul]; rfl

omit [NumberField.IsTotallyReal F] in
private lemma carayolOrder_subset_finite_span {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) :
    ∃ T : Finset (carayolAlg D (cmCompositum F d)),
      (carayolOrder 𝒪 d : Set (carayolAlg D (cmCompositum F d))) ⊆
        (Submodule.span ℤ (T : Set (carayolAlg D (cmCompositum F d))) :
          Set (carayolAlg D (cmCompositum F d))) := by
  classical
  let E := cmCompositum F d
  let ι := algebraMap F E
  let embE : E → carayolAlg D E := fun e ↦ ⟨e, 0, 0, 0⟩
  have hembE_add (e₁ e₂ : E) : embE (e₁ + e₂) = embE e₁ + embE e₂ := by
    ext <;> simp [embE]
  have hembE_mul (e₁ e₂ : E) : embE (e₁ * e₂) = embE e₁ * embE e₂ := by
    ext <;> simp [embE]
  have hembE_zsmul (n : ℤ) (e : E) : embE (n • e) = n • embE e := by
    ext <;> simp [embE]
  have hembE_comm (e : E) (x : carayolAlg D E) : x * embE e = embE e * x := by
    rcases x with ⟨_, _, _, _⟩; ext <;> simp [embE] <;> ring
  obtain ⟨s, hs_mem, hs_span⟩ := 𝒪.exists_fg
  obtain ⟨sE, hsE⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 E)
  let T : Finset (carayolAlg D E) :=
    (sE ×ˢ s).image fun p ↦ embE (p.1 : E) * quatMap ι p.2
  let M : Submodule ℤ (carayolAlg D E) := Submodule.span ℤ (T : Set (carayolAlg D E))
  have hgen : ∀ (r : 𝓞 E) (y : D.Carrier), y ∈ s → embE (r : E) * quatMap ι y ∈ M := by
    intro r y hy
    have hr : r ∈ Submodule.span ℤ (sE : Set (𝓞 E)) := hsE.symm ▸ Submodule.mem_top
    refine Submodule.span_induction
      (p := fun (r₀ : 𝓞 E) _ ↦ embE (r₀ : E) * quatMap ι y ∈ M)
      (fun r₀ hr₀ ↦ Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(r₀, y), Finset.mem_product.mpr ⟨hr₀, hy⟩, rfl⟩)))
      (by simp [embE])
      (fun r₁ r₂ _ _ h₁ h₂ ↦ by
        change embE ((r₁ : E) + (r₂ : E)) * quatMap ι y ∈ M
        rw [hembE_add, add_mul]; exact M.add_mem h₁ h₂)
      (fun n r₀ _ h₀ ↦ by
        change embE (n • (r₀ : E)) * quatMap ι y ∈ M
        rw [hembE_zsmul, smul_mul_assoc]; exact M.smul_mem n h₀)
      hr
  have hprod : ∀ (r : 𝓞 E) (g : D.Carrier), g ∈ 𝒪.carrier →
      embE (r : E) * quatMap ι g ∈ M := by
    intro r g hg
    obtain ⟨c, rfl⟩ := hs_span g hg
    have hsum : quatMap ι (∑ y : s, (c y : F) • (y : D.Carrier)) =
        ∑ y : s, embE (ι (c y : F)) * quatMap ι y.1 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases y.1 with ⟨_, _, _, _⟩
      ext <;> simp [embE, quatMap, Algebra.smul_def]
    rw [hsum, Finset.mul_sum]
    refine M.sum_mem fun y _ ↦ ?_
    let φ : F →ₐ[ℤ] E := { ι with commutes' := fun _ ↦ by simp }
    have hcy_int : IsIntegral ℤ (ι (c y : F)) := (c y).2.map φ
    let cyE : 𝓞 E := ⟨ι (c y : F), hcy_int⟩
    rw [← mul_assoc, ← hembE_mul]
    exact hgen (r * cyE) y.1 y.2
  have hemb_mem (r : 𝓞 E) : embE (r : E) ∈ M := by
    simpa [embE] using hprod r 1 𝒪.carrier.one_mem
  have hquat_mem {g : D.Carrier} (hg : g ∈ 𝒪.carrier) : quatMap ι g ∈ M := by
    simpa [embE] using hprod 1 g hg
  have hmul_mem : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ y ∈ M, x * y ∈ M)
      (fun t₁ ht₁ y hy ↦ ?_) (fun y _ ↦ by simp)
      (fun x₁ x₂ _ _ h₁ h₂ y hy ↦ by rw [add_mul]; exact M.add_mem (h₁ y hy) (h₂ y hy))
      (fun n x₀ _ h₀ y hy ↦ by rw [smul_mul_assoc]; exact M.smul_mem n (h₀ y hy)) hx
    refine Submodule.span_induction
      (p := fun y _ ↦ t₁ * y ∈ M)
      (fun t₂ ht₂ ↦ ?_) (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact M.add_mem h₁ h₂)
      (fun n y₀ _ h₀ ↦ by rw [mul_smul_comm]; exact M.smul_mem n h₀) hy
    obtain ⟨⟨r₁, y₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₁)
    obtain ⟨⟨r₂, y₂⟩, hp₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht₂)
    have hy₁ : y₁ ∈ 𝒪.carrier := hs_mem y₁ (Finset.mem_product.mp hp₁).2
    have hy₂ : y₂ ∈ 𝒪.carrier := hs_mem y₂ (Finset.mem_product.mp hp₂).2
    have heq : (embE (r₁ : E) * quatMap ι y₁) * (embE (r₂ : E) * quatMap ι y₂) =
        embE ((r₁ * r₂ : 𝓞 E) : E) * quatMap ι (y₁ * y₂) := by
      rw [mul_assoc, ← mul_assoc (quatMap ι y₁), hembE_comm, mul_assoc (embE (r₂ : E)),
        ← mul_assoc (embE (r₁ : E)), ← hembE_mul, ← (quatMap ι).map_mul]
      rfl
    rw [heq]
    exact hprod (r₁ * r₂) (y₁ * y₂) (𝒪.carrier.mul_mem hy₁ hy₂)
  refine ⟨T, fun x hx ↦ ?_⟩
  change x ∈ M
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨r, rfl⟩ | ⟨g, hg, rfl⟩
    · exact hemb_mem r
    · exact hquat_mem hg
  | zero => exact M.zero_mem
  | one => exact hemb_mem 1
  | add _ _ _ _ ha hb => exact M.add_mem ha hb
  | neg _ _ ha => exact M.neg_mem ha
  | mul _ _ _ _ ha hb => exact hmul_mem _ ha _ hb

/-- There exists a positive integer `N₀` clearing denominators of `carayolForm α (√(-d) · α)` on
`carayolRatLattice 𝒪 d g` (independent of `z ∈ ℍ`). -/
theorem exists_integral_scale_on_ratLattice {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ)
    [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (g : D.QuatAdelic) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ x ∈ carayolRatLattice 𝒪 d g, ∀ y ∈ carayolRatLattice 𝒪 d g,
      ∃ m : ℤ, (N₀ : ℚ) * carayolForm α (carayolTwistSkew F D d α) x y = m := by
  let γ := carayolTwistSkew F D d α
  obtain ⟨T, hT⟩ := carayolOrder_subset_finite_span (F := F) 𝒪 d
  let M : Submodule ℤ (carayolAlg D (cmCompositum F d)) := Submodule.span ℤ (T : Set _)
  let Dden : ℕ := ∏ p ∈ T ×ˢ T, (carayolForm α γ p.1 p.2).den
  have hD_pos : 0 < Dden := Finset.prod_pos fun p _ ↦ (carayolForm α γ p.1 p.2).pos
  have hM : ∀ x ∈ M, ∀ y ∈ M, ∃ z : ℤ, (Dden : ℚ) * carayolForm α γ x y = z := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ y ∈ M, ∃ z : ℤ, (Dden : ℚ) * carayolForm α γ x y = z)
      (fun t₁ ht₁ y hy ↦ ?_) (fun y _ ↦ ⟨0, by simp [carayolForm]⟩)
      (fun x₁ x₂ _ _ h₁ h₂ y hy ↦ by
        obtain ⟨z₁, hz₁⟩ := h₁ y hy
        obtain ⟨z₂, hz₂⟩ := h₂ y hy
        exact ⟨z₁ + z₂, by rw [carayolForm_add_left, mul_add, hz₁, hz₂]; push_cast; ring⟩)
      (fun n x₀ _ h₀ y hy ↦ by
        obtain ⟨z₀, hz₀⟩ := h₀ y hy
        exact ⟨n * z₀, by
          rw [carayolForm_zsmul_left, zsmul_eq_mul, mul_left_comm, hz₀]; push_cast; ring⟩) hx
    refine Submodule.span_induction
      (p := fun y _ ↦ ∃ z : ℤ, (Dden : ℚ) * carayolForm α γ t₁ y = z)
      (fun t₂ ht₂ ↦ ?_) ⟨0, by
        change (Dden : ℚ) * Algebra.trace ℚ _ (quatTrd (t₁ * γ * carayolInvHom α 0)) = _
        simp⟩
      (fun y₁ y₂ _ _ h₁ h₂ ↦ by
        obtain ⟨z₁, hz₁⟩ := h₁
        obtain ⟨z₂, hz₂⟩ := h₂
        exact ⟨z₁ + z₂, by rw [carayolForm_add_right, mul_add, hz₁, hz₂]; push_cast; ring⟩)
      (fun n y₀ _ h₀ ↦ by
        obtain ⟨z₀, hz₀⟩ := h₀
        exact ⟨n * z₀, by
          rw [carayolForm_zsmul_right, zsmul_eq_mul, mul_left_comm, hz₀]; push_cast; ring⟩) hy
    have hp : (t₁, t₂) ∈ T ×ˢ T := Finset.mem_product.mpr ⟨ht₁, ht₂⟩
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun p : _ × _ ↦ (carayolForm α γ p.1 p.2).den) hp
    let q := carayolForm α γ t₁ t₂
    refine ⟨(k : ℤ) * q.num, ?_⟩
    have hD_eq : (Dden : ℚ) = q.den * (k : ℚ) := by exact_mod_cast hk
    have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc (Dden : ℚ) * q
        = (q.den * (k : ℚ)) * (q.num / q.den) := by rw [hD_eq, Rat.num_div_den]
      _ = ((k : ℤ) * q.num : ℤ) := by push_cast; field_simp [hq_den]
  obtain ⟨m₁, m₂, _, hm₂_pos, _, hm₂⟩ := carayolRatLattice_commensurable_order 𝒪 d g
  refine ⟨Dden * m₂ ^ 2, mul_pos hD_pos (pow_pos hm₂_pos 2), fun x hx y hy ↦ ?_⟩
  obtain ⟨z, hz⟩ := hM ((m₂ : ℤ) • x) (hT (hm₂ x hx)) ((m₂ : ℤ) • y) (hT (hm₂ y hy))
  refine ⟨z, ?_⟩
  rw [← hz, carayolForm_zsmul_left, carayolForm_zsmul_right]
  simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  ring

end HermitianScale

end Lib.HilbertGalois.Carayol
