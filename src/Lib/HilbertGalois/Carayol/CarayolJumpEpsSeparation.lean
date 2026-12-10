module

public import Lib.HilbertGalois.Carayol.CarayolFiberCoincidence
public import Lib.HilbertGalois.Carayol.CarayolFiberLocalTerm
import Lib.HilbertGalois.Carayol.CarayolFiberLocalTermZero
import Lib.HilbertGalois.Carayol.CarayolGeomLocalTerm
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.PiTensorProduct

/-!
# `ε`-twisted Geometric Morita Separation

Fixed elements of `G'`-correspondences are `ε_j • ι(d₀_j)` with a CM scalar `ε_j ∈ 𝓞 E`; on the
Kuga–Sato fibres the multiplier `2 α i` becomes `2 (α i * ε_j)`. This file redoes
`carayol_geom_morita_separation_of_null` and both Hodge-weight trace extractions for
`carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j))`: the separated identity is the
untwisted one with `c_pt j` multiplied by `∏ τ, (cmEmbAt F d τ (ε j)) ^ (w.k τ - 2)`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Polynomial Finset
open scoped Quaternion Matrix NumberField UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section EpsSeparation

private lemma homog2_scale {R : Type*} [CommRing R] (s a b : R) (n : ℕ) :
    carayolCompleteHomog2 (s * a) (s * b) n = s ^ n * carayolCompleteHomog2 a b n := by
  unfold carayolCompleteHomog2; rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [mul_pow, mul_pow, show s ^ n = s ^ (n - i) * s ^ i by rw [← pow_add, Nat.sub_add_cancel hi']]; ring

private lemma homog4_scale {R : Type*} [CommRing R] (s a b c d : R) (n : ℕ) :
    carayolCompleteHomog4 ![s * a, s * b, s * c, s * d] n = s ^ n * carayolCompleteHomog4 ![a, b, c, d] n := by
  unfold carayolCompleteHomog4; rw [mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  change carayolCompleteHomog2 (s * a) (s * b) i * carayolCompleteHomog2 (s * c) (s * d) (n - i) =
    s ^ n * (carayolCompleteHomog2 a b i * carayolCompleteHomog2 c d (n - i))
  rw [homog2_scale, homog2_scale, show s ^ n = s ^ i * s ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]; ring

private lemma rootCoeffEval_scale4 {R : Type} [CommRing R] [IsDomain R] (s a b c d : R) (n : ℕ) :
    New.Variety.rootCoeffEval ((Multiset.ofList [a, b, c, d]).map fun t ↦ s * t) (carayolElemSymm4Poly n) =
      s ^ n * New.Variety.rootCoeffEval (Multiset.ofList [a, b, c, d]) (carayolElemSymm4Poly n) := by
  rw [show ((Multiset.ofList [a, b, c, d]).map fun t ↦ s * t) = Multiset.ofList [s * a, s * b, s * c, s * d] from rfl,
    rootCoeffEval_carayolElemSymm4Poly', rootCoeffEval_carayolElemSymm4Poly', homog4_scale]

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma cmEmbAt_proj_self {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (τ : InfinitePlace F) :
    InfinitePlace.mk ((cmEmbAt F d τ).comp (algebraMap F (cmCompositum F d))) = τ := by
  rw [← InfinitePlace.mk_embedding τ]; congr 1; ext1 c
  simpa [HilbertModularForms.realEmb, InfinitePlace.embedding_of_isReal_apply] using (cmEmbAt_spec (F := F) d τ).1 c

private lemma fiberLieRoots_scale {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ) (τ : InfinitePlace F) (s : Polynomial ℂ) (n : ℕ) :
    New.Variety.rootCoeffEval ((carayolFiberLieRoots τ₀ μ₁ μ₂ (cmEmbAt F d τ)).map fun t ↦ s * t)
        (carayolElemSymm4Poly n) =
      s ^ n * New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ μ₁ μ₂ (cmEmbAt F d τ)) (carayolElemSymm4Poly n) := by
  unfold carayolFiberLieRoots; dsimp only; rw [cmEmbAt_proj_self]
  split_ifs <;> exact rootCoeffEval_scale4 _ _ _ _ _ _

/-- **`ε`-twisted Geometric Morita Separation**: with multipliers `2 * (α i * ε j)`, the separated
identity acquires the factor `∏ τ, (cmEmbAt F d τ (ε j)) ^ (w.k τ - 2)` on `c_pt j`. -/
theorem carayol_geom_morita_separation_of_null_eps {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (ε : J → 𝓞 (cmCompositum F d))
    (L : (J → Polynomial ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      L (fun j ↦ C (c_pt j) * carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j))) = 0) :
    L (fun j ↦ C (c_pt j * ∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2)) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))) = 0 := by
  classical
  let E := cmCompositum F d
  let proj : (E →+* ℂ) → InfinitePlace F := fun σ ↦ InfinitePlace.mk (σ.comp (algebraMap F E))
  let q : (E →+* ℂ) → MvPolynomial (Fin 4) ℤ := fun σ ↦
    if σ = cmEmbAt F d (proj σ) then carayolElemSymm4Poly (w.k (proj σ) - 2) else 1
  have h_deg : ∀ σ : E →+* ℂ, (q σ).totalDegree ≤ Fintype.card (Fin (kugaSatoExp w)) := fun σ ↦ by
    rw [Fintype.card_fin]; dsimp only [q]; split_ifs
    · unfold kugaSatoExp
      exact (carayolElemSymm4Poly_totalDegree_le _).trans
        (Finset.single_le_sum (f := fun τ : InfinitePlace F ↦ w.k τ - 2) (fun _ _ ↦ Nat.zero_le _) (mem_univ (proj σ)))
    · simp
  let wgt (j : J) : Polynomial ℂ := C (c_pt j) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹))
  let L' : (J → Polynomial ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := L fun j ↦ wgt j * g j
      map_add' f g := by rw [show (fun j ↦ wgt j * (f + g) j) = (fun j ↦ wgt j * f j) + (fun j ↦ wgt j * g j) from
        funext fun j ↦ by simp only [Pi.add_apply, mul_add], map_add]
      map_smul' a f := by rw [show (fun j ↦ wgt j * (a • f) j) = a • fun j ↦ wgt j * f j from
        funext fun j ↦ by simp only [Pi.smul_apply, Algebra.smul_def, mul_left_comm], map_smul]; rfl }
  let R (j : J) (σ : E →+* ℂ) : Multiset (Polynomial ℂ) :=
    (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ).map fun t ↦ C (σ (ε j : E)) * t
  have hL' : ∀ α : Fin (kugaSatoExp w) → 𝓞 E, L' (fun j ↦ ∏ i : Fin (kugaSatoExp w), ∏ σ : E →+* ℂ,
      ((R j σ).map fun t ↦ 1 - algebraMap ℂ (Polynomial ℂ) (σ (2 * α i : 𝓞 E)) * t).prod) = 0 := fun α ↦ by
    have heq : (fun j ↦ wgt j * ∏ i : Fin (kugaSatoExp w), ∏ σ : E →+* ℂ, ((R j σ).map
        fun t ↦ 1 - algebraMap ℂ (Polynomial ℂ) (σ (2 * α i : 𝓞 E)) * t).prod) =
        fun j ↦ C (c_pt j) * carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j)) := funext fun j ↦ by
      dsimp only [E, wgt, R, carayolGeomLocalTerm]
      rw [mul_assoc]; congr 2
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [Multiset.map_map]; congr 1
      refine Multiset.map_congr rfl fun t _ ↦ ?_
      simp only [Function.comp_apply, Pi.mul_apply, Pi.ofNat_apply, C_eq_algebraMap, map_mul]
      ring
    rw [show L' _ = L _ from rfl, heq]; exact hnull α
  have hres := New.Variety.map_prod_rootCoeffEval_eq_zero h_deg
    (New.Variety.algebraicIndependent_embedding_two_mul (ι := Fin (kugaSatoExp w)) (E := E))
    (fun j σ ↦ by dsimp only [R]; rw [Multiset.card_map]; exact carayolGeomLieRoots_card τ₀ (μ₁ j) (μ₂ j) σ) L' hL'
  have hcm_inj : Function.Injective (cmEmbAt F d : InfinitePlace F → (E →+* ℂ)) :=
    fun τ₁ τ₂ h ↦ by
      simpa only [show proj (cmEmbAt F d τ₁) = τ₁ from cmEmbAt_proj_self τ₁,
        show proj (cmEmbAt F d τ₂) = τ₂ from cmEmbAt_proj_self τ₂] using congrArg proj h
  have hroot_eval (j : J) : (∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ)) =
      carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k *
            carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)) := by
    have hfilt : (Finset.univ.filter fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ)) = Finset.image (cmEmbAt F d) Finset.univ := by
      ext σ; simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨proj σ, h.symm⟩, fun ⟨τ, hτ⟩ ↦ by rw [← hτ]; exact congrArg (cmEmbAt F d) (cmEmbAt_proj_self τ).symm⟩
    have hsplit : ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ) =
        ∏ τ : InfinitePlace F, New.Variety.rootCoeffEval (carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ))
          (carayolElemSymm4Poly (w.k τ - 2)) := by
      rw [← prod_filter_mul_prod_filter_not Finset.univ (fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ))]
      have hnot : (∏ σ ∈ Finset.univ.filter (fun σ : E →+* ℂ ↦ σ ≠ cmEmbAt F d (proj σ)),
          New.Variety.rootCoeffEval (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ)) = 1 :=
        prod_eq_one fun σ hσ ↦ by dsimp only [q]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hσ).2, map_one]
      rw [hnot, mul_one, hfilt, prod_image (fun τ₁ _ τ₂ _ h ↦ hcm_inj h)]
      exact prod_congr rfl fun τ _ ↦ by
        simp only [q, show proj (cmEmbAt F d τ) = τ from cmEmbAt_proj_self τ, ↓reduceIte, carayolGeomLieRoots_eq_fiberLieRoots]
    rw [hsplit, ← mul_prod_erase Finset.univ _ (mem_univ τ₀)]; congr 1
    · have hlie0 : carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ₀) =
          Multiset.ofList [C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] := by
        unfold carayolFiberLieRoots; dsimp only; rw [cmEmbAt_proj_self τ₀]; simp only [↓reduceIte]
      rw [hlie0]; exact rootCoeffEval_carayolElemSymm4Poly' (C (μ₁ j τ₀) * X) (C (μ₁ j τ₀) * X) (C (μ₂ j τ₀)) (C (μ₂ j τ₀)) (w.k τ₀ - 2)
    · rw [Finset.prod_subtype (Finset.univ.erase τ₀) (p := (· ≠ τ₀)) (fun τ ↦ by simp only [Finset.mem_erase, Finset.mem_univ, and_true])]
      refine prod_congr rfl fun τ _ ↦ ?_
      have hlie1 : carayolFiberLieRoots τ₀ (μ₁ j) (μ₂ j) (cmEmbAt F d τ.1) =
          Multiset.ofList [C (μ₁ j τ.1), C (μ₂ j τ.1), C (μ₁ j τ.1), C (μ₂ j τ.1)] := by
        unfold carayolFiberLieRoots; dsimp only; rw [cmEmbAt_proj_self τ.1]; simp only [τ.2, ↓reduceIte]
      rw [hlie1, rootCoeffEval_carayolElemSymm4Poly', carayolCompleteHomog4_cauchy_ramified, map_sum]
      refine sum_congr rfl fun k hk ↦ ?_; have hk' := mem_range.mp hk; have hwk := hw τ.1
      rw [show w.k τ.1 - 2 + 1 - 2 * k = w.k τ.1 - 1 - 2 * k by omega, map_mul, map_mul, map_natCast, map_pow, map_mul]
      congr 2; dsimp only [carayolCompleteHomog2]; rw [map_sum]; exact sum_congr rfl fun i _ ↦ by simp only [map_mul, map_pow]
  have hfiltE : (Finset.univ.filter fun σ : E →+* ℂ ↦ σ = cmEmbAt F d (proj σ)) = Finset.image (cmEmbAt F d) Finset.univ := by
    ext σ; simp only [mem_filter, mem_univ, true_and, mem_image]
    exact ⟨fun h ↦ ⟨proj σ, h.symm⟩, fun ⟨τ, hτ⟩ ↦ by rw [← hτ]; exact congrArg (cmEmbAt F d) (cmEmbAt_proj_self τ).symm⟩
  have hχ (j : J) : ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (R j σ) (q σ) =
      C (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : E) ^ (w.k τ - 2)) *
        ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ) := by
    have hpt (σ : E →+* ℂ) : New.Variety.rootCoeffEval (R j σ) (q σ) =
        C (if σ = cmEmbAt F d (proj σ) then σ (ε j : E) ^ (w.k (proj σ) - 2) else 1) *
          New.Variety.rootCoeffEval (carayolGeomLieRoots τ₀ (μ₁ j) (μ₂ j) σ) (q σ) := by
      by_cases hσ : σ = cmEmbAt F d (proj σ)
      · obtain ⟨τ, rfl⟩ : ∃ τ, σ = cmEmbAt F d τ := ⟨_, hσ⟩
        simp only [q, R, show proj (cmEmbAt F d τ) = τ from cmEmbAt_proj_self τ, ↓reduceIte,
          carayolGeomLieRoots_eq_fiberLieRoots, map_pow]
        exact fiberLieRoots_scale τ₀ (μ₁ j) (μ₂ j) τ _ _
      · simp only [q, hσ, ↓reduceIte, map_one, one_mul]
    rw [Finset.prod_congr rfl fun σ _ ↦ hpt σ, Finset.prod_mul_distrib, ← map_prod]; congr 2
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfiltE, Finset.prod_image fun τ₁ _ τ₂ _ h ↦ hcm_inj h]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [show proj (cmEmbAt F d τ) = τ from cmEmbAt_proj_self τ]
  have hres' : (fun j ↦ wgt j * ∏ σ : E →+* ℂ, New.Variety.rootCoeffEval (R j σ) (q σ)) =
      fun j ↦ C (c_pt j * ∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2)) * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)) :=
    funext fun j ↦ by dsimp only [wgt]; rw [hχ j, hroot_eval j, map_mul]; ring
  rw [show L' _ = L _ from rfl, hres'] at hres; exact hres


omit [Algebra F New.Ω] in
private lemma carayol_geom_cauchy_prod_eq {D : QuatAlg F} {τ₀ : InfinitePlace F} (w : QuatWeight F)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (j : J) (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) :
    c_pt j * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀},
        ((w.k τ.1 - 1 - 2 * b τ : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ *
          carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * b τ)) =
    carayolCauchyMult w τ₀ b * (c_pt j * LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b))
      (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) := by
  classical
  have htr_b := trace_indefWeightRep_eq D τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j) (hγ_tr j) (hγ_det j)
  have hdet_b : (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ (carayolCauchyWeight w τ₀ b).detPow τ.1) =
      (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ := by
    rw [← prod_mul_distrib]; refine prod_congr rfl fun τ _ ↦ ?_
    dsimp only [carayolCauchyWeight]; split_ifs with h
    · exact absurd h τ.2
    · rw [zpow_add₀ (Units.ne_zero _), zpow_natCast, hγ_det j τ]; rfl
  have hprod_b : ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((w.k τ.1 - 1 - 2 * b τ : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ *
        carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * b τ) =
      carayolCauchyMult w τ₀ b * (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (μ₁ j τ.1 * μ₂ j τ.1) ^ b τ) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) ((carayolCauchyWeight w τ₀ b).k τ.1 - 2) := by
    simp only [carayolCauchyMult, ← prod_mul_distrib]; refine prod_congr rfl fun τ _ ↦ ?_
    dsimp only [carayolCauchyWeight]; split_ifs with h
    · exact absurd h τ.2
    · rw [show w.k τ.1 - 2 - 2 * b τ = w.k τ.1 - 2 * b ⟨τ.1, h⟩ - 2 by change _ = w.k τ.1 - 2 * b τ - 2; omega]
  rw [htr_b, hdet_b, hprod_b]; ring

private lemma trace_extract_of_sep {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F}
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (M : (J → ℂ) →ₗ[ℂ] ℂ) (hIdx : ℕ)
    (h_extract : ∀ μ₁₀ μ₂₀ : ℂ,
      ((C μ₁₀ * X - C μ₂₀) * carayolCompleteHomog4 ![C μ₁₀ * X, C μ₁₀ * X, C μ₂₀, C μ₂₀] (w.k τ₀ - 2)).coeff hIdx =
        -((w.k τ₀ - 1 : ℕ) : ℂ) * (if hIdx = 0 then μ₂₀ ^ (w.k τ₀ - 1) else -(μ₁₀ ^ (w.k τ₀ - 1))))
    (hsep : M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))).coeff hIdx) = 0) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b *
        M (fun j ↦ c_pt j *
          (if hIdx = 0 then μ₂ j τ₀ ^ (w.k τ₀ - 1) / (μ₂ j τ₀ - μ₁ j τ₀) else μ₁ j τ₀ ^ (w.k τ₀ - 1) / (μ₁ j τ₀ - μ₂ j τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b)) (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) = 0 := by
  classical
  let S := Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1))
  let term (b : {τ : InfinitePlace F // τ ≠ τ₀} → ℕ) (j : J) : ℂ := c_pt j *
    (if hIdx = 0 then μ₂ j τ₀ ^ (w.k τ₀ - 1) / (μ₂ j τ₀ - μ₁ j τ₀) else μ₁ j τ₀ ^ (w.k τ₀ - 1) / (μ₁ j τ₀ - μ₂ j τ₀)) *
    LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b)) (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))
  have hcoeff (j : J) :
      (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))).coeff hIdx =
      ∑ b ∈ S, ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b * term b j := by
    rw [← map_prod C _ _]
    set A := c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1
    set B := (μ₁ j τ₀ - μ₂ j τ₀)⁻¹
    set Pτ := ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
      ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k)
    set F₀ := (C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2)
    rw [show C A * ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C B) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) * C Pτ =
      C (A * B * Pτ) * F₀ by simp only [F₀, map_mul]; ring]
    rw [coeff_C_mul, h_extract (μ₁ j τ₀) (μ₂ j τ₀)]
    dsimp only [Pτ]; rw [Finset.prod_univ_sum, mul_sum, sum_mul]; refine sum_congr rfl fun b _ ↦ ?_
    have hmul := carayol_geom_cauchy_prod_eq w c_pt μ₁ μ₂ γ_pt hγ_tr hγ_det j b
    dsimp only [term, A, B]; split_ifs
    · have hB : -((μ₁ j τ₀ - μ₂ j τ₀)⁻¹) = (μ₂ j τ₀ - μ₁ j τ₀)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [div_eq_mul_inv, ← hB]; linear_combination -((μ₂ j τ₀ ^ (w.k τ₀ - 1) * (μ₁ j τ₀ - μ₂ j τ₀)⁻¹ * ((w.k τ₀ - 1 : ℕ) : ℂ)) * hmul)
    · rw [div_eq_mul_inv]; linear_combination ((μ₁ j τ₀ ^ (w.k τ₀ - 1) * (μ₁ j τ₀ - μ₂ j τ₀)⁻¹ * ((w.k τ₀ - 1 : ℕ) : ℂ)) * hmul)
  have hfun : (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))).coeff hIdx) =
      ∑ b ∈ S, (((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b) • term b :=
    funext fun j ↦ by rw [hcoeff j, Finset.sum_apply]; exact sum_congr rfl fun b _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun, map_sum] at hsep
  dsimp only [S, term] at hsep; simp only [map_smul, smul_eq_mul] at hsep; simp_rw [mul_assoc] at hsep ⊢; exact hsep


private lemma sep_coeff_eps {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (ε : J → 𝓞 (cmCompositum F d)) (M : (J → ℂ) →ₗ[ℂ] ℂ) (hIdx : ℕ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j))).coeff hIdx) = 0) :
    M (fun j ↦ (C (c_pt j * (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2)) * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        ((C (μ₁ j τ₀) * X - C (μ₂ j τ₀)) * C ((μ₁ j τ₀ - μ₂ j τ₀)⁻¹)) *
        carayolCompleteHomog4 ![C (μ₁ j τ₀) * X, C (μ₁ j τ₀) * X, C (μ₂ j τ₀), C (μ₂ j τ₀)] (w.k τ₀ - 2) *
        ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, C (∑ k ∈ range ((w.k τ.1 - 2) / 2 + 1),
          ((w.k τ.1 - 1 - 2 * k : ℕ) : ℂ) * (μ₁ j τ.1 * μ₂ j τ.1) ^ k * carayolCompleteHomog2 (μ₁ j τ.1) (μ₂ j τ.1) (w.k τ.1 - 2 - 2 * k))).coeff hIdx) = 0 := by
  classical
  let L : (J → Polynomial ℂ) →ₗ[ℂ] ℂ :=
    { toFun g := M fun j ↦ (g j).coeff hIdx
      map_add' f g := by rw [show (fun j ↦ ((f + g) j).coeff hIdx) = (fun j ↦ (f j).coeff hIdx) + (fun j ↦ (g j).coeff hIdx) from
        funext fun j ↦ by simp only [Pi.add_apply, coeff_add], map_add]
      map_smul' a f := by rw [show (fun j ↦ ((a • f) j).coeff hIdx) = a • fun j ↦ (f j).coeff hIdx from
        funext fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul], map_smul]; rfl }
  have h0 := carayol_geom_morita_separation_of_null_eps (d := d) hw
    (fun j ↦ c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) μ₁ μ₂ ε L hnull
  change M _ = 0 at h0
  refine Eq.trans (congrArg M (funext fun j ↦ ?_)) h0
  rw [mul_right_comm (c_pt j)]

/-- **`ε`-twisted top Hodge-weight extraction (`h = w.k τ₀ - 1`)**. -/
theorem carayol_geom_morita_separation_trace_of_null_eps {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (ε : J → 𝓞 (cmCompositum F d))
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (M : (J → ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j))).coeff (w.k τ₀ - 1)) = 0) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b *
        M (fun j ↦ c_pt j * (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2)) * (μ₁ j τ₀ ^ (w.k τ₀ - 1) / (μ₁ j τ₀ - μ₂ j τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b)) (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) = 0 := by
  have hne0 : w.k τ₀ - 1 ≠ 0 := by have := hw τ₀; omega
  have htop : ∀ μ₁₀ μ₂₀ : ℂ, ((C μ₁₀ * X - C μ₂₀) * carayolCompleteHomog4 ![C μ₁₀ * X, C μ₁₀ * X, C μ₂₀, C μ₂₀] (w.k τ₀ - 2)).coeff (w.k τ₀ - 1) =
      -((w.k τ₀ - 1 : ℕ) : ℂ) * (if w.k τ₀ - 1 = 0 then μ₂₀ ^ (w.k τ₀ - 1) else -(μ₁₀ ^ (w.k τ₀ - 1))) := fun μ₁₀ μ₂₀ ↦ by
    have hk' : w.k τ₀ - 2 + 1 = w.k τ₀ - 1 := by have := hw τ₀; omega
    simp only [hne0, ↓reduceIte]; rw [← hk', split_poly_coeff_top μ₁₀ μ₂₀ (w.k τ₀ - 2) (w.k τ₀ - 2) le_rfl]
    simp only [↓reduceIte, hk']; ring
  simpa [hne0] using trace_extract_of_sep (d := d) (fun j ↦ c_pt j * (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2))) μ₁ μ₂ γ_pt hγ_tr hγ_det M (w.k τ₀ - 1) htop
    (sep_coeff_eps hw c_pt μ₁ μ₂ γ_pt ε M (w.k τ₀ - 1) hnull)

/-- **`ε`-twisted zero Hodge-weight extraction (`h = 0`)**. -/
theorem carayol_geom_morita_separation_trace_of_null_zero_eps {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {w : QuatWeight F} (hw : ∀ τ, 2 ≤ w.k τ)
    {J : Type*} (c_pt : J → ℂ) (μ₁ μ₂ : J → InfinitePlace F → ℂ) (γ_pt : J → D.Carrierˣ)
    (ε : J → 𝓞 (cmCompositum F d))
    (hγ_tr : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 + μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.trace)
    (hγ_det : ∀ j (τ : {τ : InfinitePlace F // τ ≠ τ₀}), μ₁ j τ.1 * μ₂ j τ.1 = (D.toGL2Complex τ.1 (γ_pt j)).val.det)
    (M : (J → ℂ) →ₗ[ℂ] ℂ)
    (hnull : ∀ α : Fin (kugaSatoExp w) → 𝓞 (cmCompositum F d),
      M (fun j ↦ (C (c_pt j * ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (D.toGL2Complex τ.1 (γ_pt j)).det.val ^ w.detPow τ.1) *
        carayolGeomLocalTerm τ₀ (μ₁ j) (μ₂ j) (2 * (α * fun _ ↦ ε j))).coeff 0) = 0) :
    ∑ b ∈ Fintype.piFinset (fun τ : {τ : InfinitePlace F // τ ≠ τ₀} ↦ range ((w.k τ.1 - 2) / 2 + 1)),
      ((w.k τ₀ - 1 : ℕ) : ℂ) * carayolCauchyMult w τ₀ b *
        M (fun j ↦ c_pt j * (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2)) * (μ₂ j τ₀ ^ (w.k τ₀ - 1) / (μ₂ j τ₀ - μ₁ j τ₀)) *
          LinearMap.trace ℂ (IndefWeightSpace F τ₀ (carayolCauchyWeight w τ₀ b)) (D.indefWeightRep τ₀ (carayolCauchyWeight w τ₀ b) (γ_pt j))) = 0 := by
  have hzero : ∀ μ₁₀ μ₂₀ : ℂ, ((C μ₁₀ * X - C μ₂₀) * carayolCompleteHomog4 ![C μ₁₀ * X, C μ₁₀ * X, C μ₂₀, C μ₂₀] (w.k τ₀ - 2)).coeff 0 =
      -((w.k τ₀ - 1 : ℕ) : ℂ) * (if (0 : ℕ) = 0 then μ₂₀ ^ (w.k τ₀ - 1) else -(μ₁₀ ^ (w.k τ₀ - 1))) := fun μ₁₀ μ₂₀ ↦ by
    have hk' : w.k τ₀ - 2 + 1 = w.k τ₀ - 1 := by have := hw τ₀; omega
    simp only [↓reduceIte, split_poly_coeff_zero μ₁₀ μ₂₀ (w.k τ₀ - 2), hk']
  simpa using trace_extract_of_sep (d := d) (fun j ↦ c_pt j * (∏ τ : InfinitePlace F, cmEmbAt F d τ (ε j : cmCompositum F d) ^ (w.k τ - 2))) μ₁ μ₂ γ_pt hγ_tr hγ_det M 0 hzero
    (sep_coeff_eps hw c_pt μ₁ μ₂ γ_pt ε M 0 hnull)

end EpsSeparation

end Lib.HilbertGalois.Carayol
