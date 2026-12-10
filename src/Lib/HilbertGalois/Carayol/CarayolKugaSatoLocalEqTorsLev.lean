module

public import Lib.HilbertGalois.Carayol.CarayolHeckeIsogeny
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilEtaUntwistAux

/-!
# Level Points Under Morita Hecke Isogeny

1. `alpha_lev_notMem_starHalfPlaces`: `carayolLieDet α_lev ∉ w.asIdeal` implies
   `α_lev ∉ w'.asIdeal` for every `w' ∈ carayolStarHalfPlaces p b₀`.
2. `carayol_polarizedIsogeny_preserves_levelPoints`: `(ψA A).hom` preserves every
   level point `(l, t)` on `L.toThetaFamily`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section LevelPoints

/-- If `carayolLieDet α_lev ∉ w.asIdeal`, then `α_lev ∉ w'.asIdeal` for every place
`w' ∈ carayolStarHalfPlaces p b₀`. -/
theorem alpha_lev_notMem_starHalfPlaces {d p : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    {w : New.FinPlace (cmCompositum F d)}
    (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    {α_lev : 𝓞 (cmCompositum F d)} (hlie : carayolLieDet (F := F) α_lev ∉ w.asIdeal)
    {w' : New.FinPlace (cmCompositum F d)}
    (hw' : w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀) :
    α_lev ∉ w'.asIdeal := by
  intro hmem
  let K := New.QuadField d
  let _ : Algebra K (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  have hst_mem : star α_lev ∈ (star w').asIdeal := by
    rw [New.mem_star_place]; simpa [star_star] using hmem
  have hw'_K : w'.below K = star (w.below K) :=
    (starHalfPlaces_iff_below_K hp hdvd hcop hw_p hβ_w w').mp hw'
  have hstw'_K : (star w').below K = w.below K := by
    have hbel : (star w').below K = star (w'.below K) := by
      ext x
      change algebraMap (𝓞 K) (𝓞 (cmCompositum F d)) x ∈ (star w').asIdeal ↔
        algebraMap (𝓞 K) (𝓞 (cmCompositum F d)) (star x) ∈ w'.asIdeal
      rw [New.mem_star_place]
      have hst : star (algebraMap (𝓞 K) (𝓞 (cmCompositum F d)) x) =
          algebraMap (𝓞 K) (𝓞 (cmCompositum F d)) (star x) :=
        Subtype.ext (quadFieldToCompositum_star (F := F) (x : K))
      rw [hst]
    rw [hbel, hw'_K, star_star]
  have hα_ne : α_lev ≠ 0 := fun h0 ↦ by
    have h0' : carayolLieDet (F := F) α_lev = 0 := by simp [carayolLieDet, h0]
    exact hlie (h0' ▸ w.asIdeal.zero_mem)
  have hx_ne : ((star α_lev : 𝓞 (cmCompositum F d)) : cmCompositum F d) ≠ 0 := fun h0 ↦ by
    have h1 : star (star (α_lev : cmCompositum F d)) = star (0 : cmCompositum F d) := congrArg star h0
    rw [star_star, star_zero] at h1; exact hα_ne (Subtype.ext h1)
  have hprod_eq : (star α_lev : cmCompositum F d) * (carayolRelNormStarDiv (F := F) α_lev : cmCompositum F d) =
      carayolRelNormStar (F := F) α_lev := by
    change ((star α_lev : 𝓞 (cmCompositum F d)) : cmCompositum F d) *
      (if ((star α_lev : 𝓞 (cmCompositum F d)) : cmCompositum F d) = 0 then 0
      else carayolRelNormStar (F := F) α_lev / ((star α_lev : 𝓞 (cmCompositum F d)) : cmCompositum F d)) = _
    simp only [hx_ne, ↓reduceIte, mul_div_cancel₀ _ hx_ne]
  let n_K : K := Algebra.norm K ((star α_lev : 𝓞 (cmCompositum F d)) : cmCompositum F d)
  have hn_int : IsIntegral ℤ n_K := by
    have he_int : IsIntegral ℤ (quadFieldToCompositum F d n_K) := by
      change IsIntegral ℤ (carayolRelNormStar (F := F) α_lev)
      rw [← hprod_eq]
      exact ((star α_lev * carayolRelNormStarDiv (F := F) α_lev : 𝓞 (cmCompositum F d))).2
    exact (isIntegral_algHom_iff (quadFieldToCompositum F d).toIntAlgHom
      (quadFieldToCompositum F d).injective).mp he_int
  let n_int : 𝓞 K := ⟨n_K, hn_int⟩
  have hn_map : RingOfIntegers.mapRingHom (algebraMap K (cmCompositum F d)) n_int =
      star α_lev * carayolRelNormStarDiv (F := F) α_lev :=
    Subtype.ext hprod_eq.symm
  have hn_mem_stw' : n_int ∈ ((star w').below K).asIdeal := by
    rw [New.FinPlace.mem_comap (K := K) (L := cmCompositum F d), hn_map]
    exact (star w').asIdeal.mul_mem_right _ hst_mem
  have hn_mem_w : star α_lev * carayolRelNormStarDiv (F := F) α_lev ∈ w.asIdeal := by
    rw [← hn_map, ← New.FinPlace.mem_comap (K := K) (L := cmCompositum F d) (w := w)]
    change n_int ∈ (w.below K).asIdeal
    rw [← hstw'_K]; exact hn_mem_stw'
  rcases w.isPrime.mem_or_mem hn_mem_w with h1 | h2
  · exact hlie (by
      rw [carayolLieDet, mul_comm (α_lev ^ 2), mul_assoc, pow_two]
      exact w.asIdeal.mul_mem_right _ (w.asIdeal.mul_mem_right _ h1))
  · exact hlie (by
      rw [carayolLieDet, show (4 : ℕ) = 3 + 1 from rfl, pow_add, pow_one, ← mul_assoc]
      exact w.asIdeal.mul_mem_left _ h2)

private lemma evalAtE_singleAtE_ne_lev {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    {v w : New.FinPlace (cmCompositum F d)} (h : v ≠ w) (x : (carayolLocalAlg D (cmCompositum F d) w)ˣ) :
    carayolEvalAtE D (cmCompositum F d) v (carayolSingleAtE D d w x).val = 1 :=
  QuaternionAlgebra.ext (by change (1 + New.singleAdele w (x.val.re - 1)) v = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imI) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imJ) v = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele w x.val.imK) v = 0; simp [New.singleAdele_of_ne h])

private lemma evalAt_heckeIsogElem_eq_one {D : QuatAlg F} {d p f : ℕ} [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] (hp : p.Prime) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
    {w' : New.FinPlace (cmCompositum F d)} (hw' : w' ≠ w) (hw'_st : w' ≠ star w)
    (hw'_not : w' ∉ carayolStarHalfPlaces (F := F) (d := d) p b₀) :
    carayolEvalAtE D (cmCompositum F d) w'
        (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A).val.val = 1 := by
  have hc1 : carayolEvalAtE D (cmCompositum F d) w'
      (carayolCentralScalar D (f := f) hp hdvd hcop).val.val = 1 := by
    rw [carayolCentralScalar_evalAtE]; simp [hw'_not]
  dsimp only [carayolHeckeIsogElem]
  split_ifs with h0 h2
  · simp
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, Subgroup.coe_pow, Units.val_pow_eq_pow_val, map_pow,
      hc1, one_pow, one_mul]
    change carayolEvalAtE D (cmCompositum F d) w'
      (carayolSplitHeckeRaw w φ_v (New.uniformizer (w.below F)) (New.uniformizer (w.below F))).val = 1
    rw [carayolSplitHeckeRaw, Units.val_mul, map_mul, evalAtE_singleAtE_ne_lev d hw',
      evalAtE_singleAtE_ne_lev d hw'_st, mul_one]
  · rw [Subgroup.coe_mul, Units.val_mul, map_mul, hc1, one_mul]
    exact carayolSplitUnitElem_evalAtE_ne hstar hw' hw'_st _

private lemma mul_hecke_sub_one_mem_of_notMem_S {D : QuatAlg F} (𝒪 : D.QuatOrder) {d p f : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (hp : p.Prime) (hf : 1 ≤ f) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
        carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
    {c : 𝓞 (cmCompositum F d)}
    (hc_not : ∀ w' : New.FinPlace (cmCompositum F d),
      (w' = w ∨ w' = star w ∨ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀) → c ∉ w'.asIdeal)
    {z : carayolAdelicAlg D (cmCompositum F d)}
    (hcz : carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * z ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b) :
    z * ((carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A).val.val - 1) ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := by
  let E := cmCompositum F d
  let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A
  have hh_mem := carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st A
  intro w'
  by_cases hw' : w' = w ∨ w' = star w ∨ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀
  · have hc_val : Valued.v (algebraMap E (New.LocField w') (c : E)) = 1 := by
      rw [New.v_algebraMap_eq_intValuation]
      exact le_antisymm (w'.intValuation_le_one c)
        (not_lt.mp (by rw [w'.intValuation_lt_one_iff_mem]; exact hc_not w' hw'))
    have hcinv_mem : (algebraMap E (New.LocField w') (c : E))⁻¹ ∈ New.LocInt w' := by
      rw [New.mem_LocInt, map_inv₀, hc_val, inv_one]
    have hc_ne : algebraMap E (New.LocField w') (c : E) ≠ 0 := by
      intro h0; rw [h0, Valuation.map_zero] at hc_val; exact zero_ne_one hc_val
    let c_inv : New.LocInt w' := ⟨(algebraMap E (New.LocField w') (c : E))⁻¹, hcinv_mem⟩
    have hsub_ord : carayolEvalAtE D E w' (h.val.val - 1) ∈ localCarayolOrder 𝒪 d w' := by
      rw [map_sub, map_one]; exact sub_mem (hh_mem w') (one_mem _)
    have hm1 : carayolEvalAtE D E w'
        ((carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E)) * z) * (h.val.val - 1)) ∈
        carayolSelfDualLocal 𝒪 d α Q b w' := by
      rw [RingHom.map_mul]
      exact carayolSelfDualLocal_mul_right 𝒪 d α Q b w' (hcz w') hsub_ord
    have hcinv_ord : algebraMap (New.LocField w') (carayolLocalAlg D E w') (c_inv : New.LocField w') ∈
        localCarayolOrder 𝒪 d w' := Subring.subset_closure (Or.inl ⟨c_inv, rfl⟩)
    have hm2 := carayolSelfDualLocal_mul_right 𝒪 d α Q b w' hm1 hcinv_ord
    have heq : carayolEvalAtE D E w' (z * (h.val.val - 1)) =
        carayolEvalAtE D E w' ((carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E)) * z) * (h.val.val - 1)) *
          algebraMap (New.LocField w') (carayolLocalAlg D E w') (c_inv : New.LocField w') := by
      have hcm : carayolEvalAtE D E w' (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (c : E))) =
          algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (c : E)) :=
        QuaternionAlgebra.ext rfl (map_zero _) (map_zero _) (map_zero _)
      simp only [RingHom.map_mul, hcm]
      have hcomm : algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (c : E)) *
          (carayolEvalAtE D E w' z * carayolEvalAtE D E w' (h.val.val - 1)) =
          (carayolEvalAtE D E w' z * carayolEvalAtE D E w' (h.val.val - 1)) *
            algebraMap (New.LocField w') (carayolLocalAlg D E w') (algebraMap E (New.LocField w') (c : E)) :=
        Algebra.commutes _ _
      rw [mul_assoc (algebraMap (New.LocField w') (carayolLocalAlg D E w') _), hcomm, mul_assoc,
        ← map_mul (algebraMap (New.LocField w') (carayolLocalAlg D E w')),
        show algebraMap E (New.LocField w') (c : E) * (c_inv : New.LocField w') = 1 from
          mul_inv_cancel₀ hc_ne, map_one, mul_one]
    rwa [heq]
  · push Not at hw'
    rw [RingHom.map_mul, map_sub, map_one,
      evalAt_heckeIsogElem_eq_one hp hdvd hcop w hstar φ_v A hw'.1 hw'.2.1 hw'.2.2,
      sub_self, mul_zero]
    exact zero_mem _

/-- `(ψA A).hom` preserves every level point `(l, t)` on `L.toThetaFamily`. -/
theorem carayol_polarizedIsogeny_preserves_levelPoints {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {p f : ℕ} (hp : p.Prime) (hf : 1 ≤ f) {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (w : New.FinPlace (cmCompositum F d)) (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
        carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (A : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
    (hp_r : ¬ p ∣ pkg.r)
    (hp_J : ¬ p ∣ Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
    (hlie : carayolLieDet (F := F) α_lev ∉ w.asIdeal)
    {V : ValuationSubring ℂ} :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ {y y' : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V))}
    (ψ : CarayolPolarizedIsogeny (X := L.toThetaFamily) y y')
    {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) y)}
    {ψ_y' : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) y')},
    (∀ u : carayolAdelicAlg D (cmCompositum F d),
      ψ_y (QuotientAddGroup.mk u) ≫ ψ.hom =
        ψ_y' (QuotientAddGroup.mk (u * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A).val.val))) →
    Function.Injective ψ_y →
    (∀ (c : 𝓞 (cmCompositum F d)) u,
      ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
        (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) =
        c • ψ_y (QuotientAddGroup.mk u)) →
    (∀ l, ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y (l, 0)) →
    (∀ l, ψ_y' (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) l.out.1)) =
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y' (l, 0)) →
    (∀ j : Fin s, ψ_y (QuotientAddGroup.mk (a j)) =
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y (0, Pi.single j 1)) →
    (∀ j : Fin s, ψ_y' (QuotientAddGroup.mk (a j)) =
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y' (0, Pi.single j 1)) →
    ∀ (s_lev : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) pkg.r pkg.i_cut ×
      (Fin s → 𝓞 (cmCompositum F d))),
    CarayolThetaObject.levelPoints (X := L.toThetaFamily) y s_lev ≫ ψ.hom =
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y' s_lev := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro y y' ψ ψ_y ψ_y' h_comp hψ_y_inj hψ_y_cm hψ_y_base hψ_y'_base hψ_y_extra hψ_y'_extra s_lev
  let E := cmCompositum F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let h := carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A
  have hw'_p : ∀ w' : New.FinPlace E,
      (w' = w ∨ w' = star w ∨ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀) →
      (p : 𝓞 E) ∈ w'.asIdeal := by
    rintro w' (rfl | rfl | hw')
    · exact hw_p
    · exact New.mem_star_place.mp (by simpa using hw_p)
    · exact hw'.1
  have hbase (l : carayolLevelQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) pkg.r pkg.i_cut) :
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y (l, 0) ≫ ψ.hom =
        CarayolThetaObject.levelPoints (X := L.toThetaFamily) y' (l, 0) := by
    let M : ℕ := pkg.r ^ pkg.i_cut * Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))
    have hM_not_dvd : ¬ p ∣ M := fun hd ↦ by
      rcases hp.dvd_mul.mp hd with h1 | h2
      · exact hp_r (hp.dvd_of_dvd_pow h1)
      · exact hp_J h2
    have hM_not_w : ∀ w' : New.FinPlace E,
        (w' = w ∨ w' = star w ∨ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀) →
        (M : 𝓞 E) ∉ w'.asIdeal := fun w' hw' hmem ↦ by
      have hp_mem := hw'_p w' hw'
      have hcopM : IsCoprime (p : ℤ) (M : ℤ) := (hp.coprime_iff_not_dvd.mpr hM_not_dvd).cast
      obtain ⟨u, v, huv⟩ := hcopM
      have hone : (1 : 𝓞 E) ∈ w'.asIdeal := by
        have h1 : ((u * (p : ℤ) + v * (M : ℤ) : ℤ) : 𝓞 E) = 1 := by exact_mod_cast huv
        rw [← h1]; push_cast
        exact w'.asIdeal.add_mem (w'.asIdeal.mul_mem_left _ hp_mem) (w'.asIdeal.mul_mem_left _ hmem)
      exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hone)
    have hM_mem : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) ((M : 𝓞 E) : E)) *
        carayolDiagEmbE D E l.out.1 ∈ ℳ := by
      have hl_base : (pkg.r ^ pkg.i_cut : ℤ) • l.out.1 ∈
          carayolBaseDualLat 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) := l.out.2
      let q_base : carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀) :=
        QuotientAddGroup.mk ⟨_, hl_base⟩
      let _ := Fintype.ofFinite (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))
      have hkill_q : Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) • q_base = 0 := by
        rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
      have hmem_frame : (M : ℤ) • l.out.1 ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b 1 := by
        have hkill' : (QuotientAddGroup.mk ⟨Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) •
            ((pkg.r ^ pkg.i_cut : ℤ) • l.out.1), nsmul_mem hl_base _⟩ :
            carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) = 0 := by
          change QuotientAddGroup.mk' _ (Nat.card _ • (⟨_, hl_base⟩ : carayolBaseDualLat 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) = 0
          rw [map_nsmul]; exact hkill_q
        have hmem_sub := (QuotientAddGroup.eq_zero_iff _).mp hkill'
        change Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) •
            ((pkg.r ^ pkg.i_cut : ℤ) • l.out.1) ∈ carayolSelfDualFrameLat 𝒪 d pkg.P_pel.α Q pkg.b 1 at hmem_sub
        simpa only [M, ← natCast_zsmul, smul_smul, mul_comm (Nat.card _ : ℤ), Nat.cast_mul, Nat.cast_pow] using hmem_sub
      change carayolDiagEmbE D E ((M : ℤ) • l.out.1) * (1 : carayolAdelicUnits D E).val ∈ ℳ at hmem_frame
      rw [Units.val_one, mul_one] at hmem_frame
      have heq_cm : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) ((M : 𝓞 E) : E)) *
          carayolDiagEmbE D E l.out.1 = carayolDiagEmbE D E ((M : ℤ) • l.out.1) := by
        ext <;> simp [carayolCMInclAdelic, carayolDiagEmbE, zsmul_eq_mul]
      rwa [heq_cm]
    have hdiff := mul_hecke_sub_one_mem_of_notMem_S 𝒪 pkg.P_pel.α Q pkg.b hp hf hdvd hcop w hw_p
      hβ_w hstar φ_v hφ_w hφ_st A hM_not_w hM_mem
    have hmk : QuotientAddGroup.mk (carayolDiagEmbE D E l.out.1 * h.val.val) =
        (QuotientAddGroup.mk (carayolDiagEmbE D E l.out.1) : carayolAdelicAlg D E ⧸ ℳ) :=
      QuotientAddGroup.eq.mpr (by
        rw [show -(carayolDiagEmbE D E l.out.1 * h.val.val) + carayolDiagEmbE D E l.out.1 =
          -(carayolDiagEmbE D E l.out.1 * (h.val.val - 1)) from by rw [mul_sub, mul_one, neg_sub, neg_add_eq_sub]]
        exact neg_mem hdiff)
    rw [← hψ_y_base l, h_comp, hmk, hψ_y'_base l]
  have hextra (j : Fin s) :
      CarayolThetaObject.levelPoints (X := L.toThetaFamily) y (0, Pi.single j 1) ≫ ψ.hom =
        CarayolThetaObject.levelPoints (X := L.toThetaFamily) y' (0, Pi.single j 1) := by
    have hα_not : ∀ w' : New.FinPlace E,
        (w' = w ∨ w' = star w ∨ w' ∈ carayolStarHalfPlaces (F := F) (d := d) p b₀) →
        α_lev ∉ w'.asIdeal := by
      rintro w' (rfl | rfl | hw')
      · exact fun hmem ↦ hlie (by rw [carayolLieDet, pow_two]; exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hmem)))
      · exact fun hmem ↦ hlie (by
          rw [carayolLieDet, mul_comm (α_lev ^ 2), mul_assoc, pow_two]
          exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (New.mem_star_place.mp hmem)))
      · exact alpha_lev_notMem_starHalfPlaces hp hdvd hcop hw_p hβ_w hlie hw'
    have hα_mem : carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j ∈ ℳ := by
      have h0 : ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (α_lev : E)) * a j)) = 0 := by
        rw [hψ_y_cm α_lev (a j), hψ_y_extra j]
        change α_lev • y.isGroupBaseChange.pullSection (L.toThetaFamily.levelPoints (0, Pi.single j 1)) = 0
        have h1 : (L.toThetaFamily.levelPoints (0, Pi.single j 1) :
            𝟙_ (Over L.G_Y.base.left) ⟶ L.G_Y.univAb) = L.σ_extra j := by
          change L.h_gbc.pullSection (pkg.X.levelPoints 0) +
            ∑ i : Fin s, (Pi.single j (1 : 𝓞 E) : Fin s → 𝓞 E) i • L.σ_extra i = L.σ_extra j
          simp [Pi.single_apply]
        have h_kill_pt : α_lev • L.toThetaFamily.levelPoints (0, Pi.single j 1) = 0 :=
          (congrArg (α_lev • ·) h1).trans (L.hσ_extra_kill j)
        rw [← map_smul, h_kill_pt, map_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mp (hψ_y_inj (h0.trans (map_zero ψ_y).symm))
    have hdiff := mul_hecke_sub_one_mem_of_notMem_S 𝒪 pkg.P_pel.α Q pkg.b hp hf hdvd hcop w hw_p
      hβ_w hstar φ_v hφ_w hφ_st A hα_not hα_mem
    have hmk : QuotientAddGroup.mk (a j * h.val.val) =
        (QuotientAddGroup.mk (a j) : carayolAdelicAlg D E ⧸ ℳ) :=
      QuotientAddGroup.eq.mpr (by
        rw [show -(a j * h.val.val) + a j = -(a j * (h.val.val - 1)) from by rw [mul_sub, mul_one, neg_sub, neg_add_eq_sub]]
        exact neg_mem hdiff)
    rw [← hψ_y_extra j, h_comp, hmk, hψ_y'_extra j]
  have hs_decomp : s_lev = (s_lev.1, 0) + ∑ j : Fin s, s_lev.2 j • (0, Pi.single j 1) := by
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  have hcomp_sum {ι : Type} (t : Finset ι)
      (f : ι → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme)) :
      (∑ i ∈ t, f i) ≫ ψ.hom = ∑ i ∈ t, f i ≫ ψ.hom := by
    induction t using Finset.induction_on with
    | empty => simp [AddMonObj.zero_comp]
    | @insert x s hx ih => simp [Finset.sum_insert hx, AddMonObj.add_comp, ih]
  rw [hs_decomp, map_add, map_sum, AddMonObj.add_comp, hcomp_sum, hbase s_lev.1, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_smul, New.IsLinear.smul_comp (hf := ψ.isLinear), hextra j]

end LevelPoints

end Lib.HilbertGalois.Carayol
