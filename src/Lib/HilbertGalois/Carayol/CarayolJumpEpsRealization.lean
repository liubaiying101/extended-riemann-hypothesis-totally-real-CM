module

public import Lib.HilbertGalois.Carayol.CarayolBergmanWoodsHole
public import Lib.HilbertGalois.Carayol.CarayolJumpEpsPkg
import Lib.HilbertGalois.Carayol.CarayolEigenJumpNull
import Lib.HilbertGalois.Carayol.CarayolJumpEpsSeparation

/-!
# `ε`-Twisted Woods Hole vs. Trace Nilpotency: Non-Vanishing of Hodge–Tate Jumps

`ε`-twisted analogue of `CarayolBergmanWoodsHole` combining `CarayolJumpEpsPkg`
with `CarayolJumpEpsSeparation`:
1. `carayol_woodsHole_exists_null_words_eps`
2. `carayol_woodsHole_exists_null_words_top_eps` / `_zero_eps`
3. `carayol_jump_top_ne_zero_of_trace_match_eps` / `carayol_jump_zero_ne_zero_of_trace_match_eps`
-/

@[expose] public section

noncomputable section

open NumberField Matrix Polynomial Finset CategoryTheory AlgebraicGeometry ModuleCat.Algebra
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol

section EpsRealization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]
variable {ℓ : ℕ} [New.ThePrime ℓ] [New.PadicIso ℓ] {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] {R : Subalgebra (𝓞 (cmCompositum F d)) (cmCompositum F d)}
  [IsNoetherianRing R] [Algebra (cmCompositum F d) ℂ]
  {G : CarayolGoodReductionDatum F (cmCompositum F d) R} {w : QuatWeight F} {σ : Type}
  {A : New.ClosurePlace} [New.GaloisRep.PadicPlaceEmbedding (cmCompositum F d) A ℓ]

private def sumOnE (J : Type) (J₀ : Finset J) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∑ j ∈ J₀, g j
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := by simp [Finset.mul_sum]

/-- **`ε`-twisted Woods Hole with a single nullifying word combination**: if `h_idx` is NOT a
Hodge–Tate jump, ONE `(S_words, c_w)` with `∑ c_w L * θ(L) = 1` nullifies the geometric local-term sum
of EVERY `ε`-twisted orbit datum `E_dat` realized (`CarayolWoodsHoleRealizationE`) for `(S_words, c_w)`. -/
theorem carayol_woodsHole_exists_null_words_eps (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_idx : ℕ) (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (h_idx : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatumE F d w,
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) →
        ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          ∑ j ∈ E_dat.J₀,
            (C (E_dat.c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ E_dat.τ₀},
              (E_dat.D_q.toGL2Complex τ.1 (E_dat.γ_pt j)).det.val ^ w.detPow τ.1) *
              carayolGeomLocalTerm E_dat.τ₀ (E_dat.μ₁ j) (E_dat.μ₂ j)
                (2 * (α * fun _ ↦ E_dat.ε j))).coeff h_idx = 0 := by
  obtain ⟨S_words, c_w, hc_one, h_ks⟩ := carayol_kugaSato_isNullFamily_of_jump_eq_zero G (kugaSatoExp w)
    eig.T eig.hT_gal eig.hTT eig.hR eig.h_eig eig.ha eig.h_emb h_jump
  refine ⟨S_words, c_w, hc_one, fun E_dat h_realize ↦ ?_⟩
  let rel := fun α ↦ Classical.choice (h_realize α)
  have hnull : ∀ α, New.Variety.IsNullFamily (rel α).base.u (rel α).base.β
      (kugaSatoExp w * carayolAbelianDim F + 1) h_idx := fun α ↦ by
    let _ := (rel α).hprop; let _ := (rel α).hred
    exact h_ks (rel α).hproj (rel α).hG (rel α).base.u (rel α).base.β (rel α).u_b (rel α).β_b
      (rel α).β_L (rel α).hβ (rel α).hpull
  exact carayol_geom_null_of_isNullFamily_eps E_dat (fun α ↦ (rel α).base) hnull

/-- `ε`-twisted top-weight (`h = w.k τ₀ - 1`) Cauchy form of `carayol_woodsHole_exists_null_words_eps`. -/
theorem carayol_woodsHole_exists_null_words_top_eps (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp ((w.k τ₀ - 1 : ℕ) : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatumE F d w, E_dat.τ₀ = τ₀ →
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) →
        ∑ b ∈ carayolCauchyIdx w E_dat.τ₀,
          ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b * E_dat.ellipticSumTopE b = 0 := by
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_eps eig (w.k τ₀ - 1) h_jump
  refine ⟨S_words, c_w, hc_one, fun E_dat hτ h_realize ↦ ?_⟩
  subst hτ
  exact carayol_geom_morita_separation_trace_of_null_eps hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.ε E_dat.hγ_tr E_dat.hγ_det (sumOnE E_dat.J E_dat.J₀) (hnull E_dat h_realize)

/-- `ε`-twisted bottom-weight (`h = 0`) Cauchy form of `carayol_woodsHole_exists_null_words_eps`. -/
theorem carayol_woodsHole_exists_null_words_zero_eps (hw : ∀ τ, 2 ≤ w.k τ)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (h_jump : New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (0 : ℤ) = 0) :
    ∃ (S_words : Finset (List σ)) (c_w : List σ → ℂ), ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 ∧
      ∀ E_dat : CarayolEllipticOrbitDatumE F d w,
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) →
        ∑ b ∈ carayolCauchyIdx w E_dat.τ₀,
          ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w E_dat.τ₀ b * E_dat.ellipticSumZeroE b = 0 := by
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_eps eig 0 (by simpa using h_jump)
  refine ⟨S_words, c_w, hc_one, fun E_dat h_realize ↦ ?_⟩
  exact carayol_geom_morita_separation_trace_of_null_zero_eps hw E_dat.c_pt E_dat.μ₁ E_dat.μ₂ E_dat.γ_pt
    E_dat.ε E_dat.hγ_tr E_dat.hγ_det (sumOnE E_dat.J E_dat.J₀) (hnull E_dat h_realize)

/-- **`ε`-twisted top Hodge–Tate jump is nonzero** if realized orbit data compute traces of powers of
a non-nilpotent operator family. -/
theorem carayol_jump_top_ne_zero_of_trace_match_eps (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (X : carayolCauchyIdx w τ₀ → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, Module.Finite ℂ (X b)]
    (Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b))
    (h_not_nil : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩))
    (h_real : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 → ∀ m : ℕ, 1 ≤ m →
      ∃ (E_dat : CarayolEllipticOrbitDatumE F d w) (hτ : E_dat.τ₀ = τ₀) (c : ℂ), c ≠ 0 ∧
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) ∧
        ∀ b : carayolCauchyIdx w τ₀, E_dat.ellipticSumTopE (carayolCauchyRecast hτ b.1) =
          c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) :
    New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp ((w.k τ₀ - 1 : ℕ) : ℤ) ≠ 0 := by
  intro h_jump
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_top_eps hw τ₀ eig h_jump
  refine carayol_cauchyIdx_nilpotent_contradiction hw τ₀ X (Aop S_words c_w)
    (h_not_nil S_words c_w hc_one) fun m hm ↦ ?_
  obtain ⟨E_dat, hτ, c, hc, h_realize, hmatch⟩ := h_real S_words c_w hc_one m hm
  have hsum := hnull E_dat hτ h_realize
  subst hτ
  rw [← Finset.sum_coe_sort] at hsum
  have hc_mul : c * ∑ b : carayolCauchyIdx w E_dat.τ₀, ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) *
      carayolCauchyMult w E_dat.τ₀ b.1 * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) = 0 := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show E_dat.ellipticSumTopE b.1 = c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) from hmatch b]
    ring
  exact (mul_eq_zero.mp hc_mul).resolve_left hc

/-- **`ε`-twisted bottom Hodge–Tate jump is nonzero** if realized orbit data compute traces of powers
of a non-nilpotent operator family via the `h = 0` Cauchy elliptic sums. -/
theorem carayol_jump_zero_ne_zero_of_trace_match_eps (hw : ∀ τ, 2 ≤ w.k τ) (τ₀ : InfinitePlace F)
    (eig : CarayolEigenSystemDatum G (kugaSatoExp w) σ A)
    (X : carayolCauchyIdx w τ₀ → Type*) [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    [∀ b, Module.Finite ℂ (X b)]
    (Aop : Finset (List σ) → (List σ → ℂ) → ∀ b, Module.End ℂ (X b))
    (h_not_nil : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 →
      ¬ IsNilpotent (Aop S_words c_w ⟨0, zero_mem_carayolCauchyIdx w τ₀⟩))
    (h_real : ∀ (S_words : Finset (List σ)) (c_w : List σ → ℂ),
      ∑ L ∈ S_words, c_w L * (L.map eig.θ).prod = 1 → ∀ m : ℕ, 1 ≤ m →
      ∃ (E_dat : CarayolEllipticOrbitDatumE F d w) (hτ : E_dat.τ₀ = τ₀) (c : ℂ), c ≠ 0 ∧
        (∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
          Nonempty (CarayolWoodsHoleRealizationE G E_dat eig S_words c_w α)) ∧
        ∀ b : carayolCauchyIdx w τ₀, E_dat.ellipticSumZeroE (carayolCauchyRecast hτ b.1) =
          c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m)) :
    New.Period.jump (New.GaloisRep.decompRep eig.r A) eig.γ_gp (0 : ℤ) ≠ 0 := by
  intro h_jump
  obtain ⟨S_words, c_w, hc_one, hnull⟩ := carayol_woodsHole_exists_null_words_zero_eps hw eig h_jump
  refine carayol_cauchyIdx_nilpotent_contradiction hw τ₀ X (Aop S_words c_w)
    (h_not_nil S_words c_w hc_one) fun m hm ↦ ?_
  obtain ⟨E_dat, hτ, c, hc, h_realize, hmatch⟩ := h_real S_words c_w hc_one m hm
  have hsum := hnull E_dat h_realize
  subst hτ
  rw [← Finset.sum_coe_sort] at hsum
  have hc_mul : c * ∑ b : carayolCauchyIdx w E_dat.τ₀, ((w.k E_dat.τ₀ - 1 : ℕ) : ℂ) *
      carayolCauchyMult w E_dat.τ₀ b.1 * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) = 0 := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show E_dat.ellipticSumZeroE b.1 = c * LinearMap.trace ℂ (X b) ((Aop S_words c_w b) ^ m) from hmatch b]
    ring
  exact (mul_eq_zero.mp hc_mul).resolve_left hc

end EpsRealization

end Lib.HilbertGalois.Carayol
