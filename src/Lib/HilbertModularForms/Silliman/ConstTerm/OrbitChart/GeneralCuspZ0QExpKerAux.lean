module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpKerBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GeneralCuspZ0QExpMaps
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Kernel Lemma Helpers (`GeneralCuspZ0QExpKerAux`)

Algebraic (`z0Phi1_eq_div`, `z0Phi2_eq_div`, `map_sum_mul_prod_clear`) and analytic
(`ofSection_z0PiTens_sum`, `z0_pt_eval`) ingredients for `ker_z0PiTens_iff`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0QExpKerGeneric

lemma list_map_sum_eq_fin_sum {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  rw [← List.sum_ofFn]; exact congrArg List.sum (List.ofFn_getElem_eq_map l f).symm

/-- Clearing denominators in `∑ xᵢ yᵢ` through a ring hom `ι : R →+* K` into a field. -/
lemma map_sum_mul_prod_clear {R K : Type*} [CommRing R] [Field K] (ι : R →+* K) {n : ℕ}
    (x y : Fin n → K) (N₁ D₁ N₂ D₂ : Fin n → R) (hD₁ : ∀ i, ι (D₁ i) ≠ 0)
    (hD₂ : ∀ i, ι (D₂ i) ≠ 0) (hx : ∀ i, x i = ι (N₁ i) / ι (D₁ i))
    (hy : ∀ i, y i = ι (N₂ i) / ι (D₂ i)) :
    (∑ i, x i * y i) * ι (∏ j, D₁ j * D₂ j) =
      ι (∑ i, N₁ i * N₂ i * ∏ j ∈ Finset.univ.erase i, D₁ j * D₂ j) := by
  simp only [map_sum, map_prod, map_mul]
  exact fin_prod_clear_denom x y (fun i ↦ ι (N₁ i)) (fun i ↦ ι (D₁ i)) (fun i ↦ ι (N₂ i))
    (fun i ↦ ι (D₂ i)) hD₁ hD₂ hx hy

end Z0QExpKerGeneric

section Z0QExpKerAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma z0Phi1_eq_div {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) (a : Γ(orbitBaseScheme U.G 𝔫 ch.c₀, stp.V₁))
    {k : ℕ} {n : Γ(orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫), ch.td_q.qd.ch.W_K1)}
    (hM₁ : (ch.cp_q.M_big : FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch)
    (halg : let M := U.G; let c₀ := ch.c₀; let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      letI : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
      letI : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
      letI : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
      letI : Nonempty ch.td_q.qd.ch.W_K1 := ⟨⟨genericPoint U_K1, stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
      (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
          ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a) *
        ((U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom stp.r_K1) ^ k =
        (U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom n)
    {N_r D_r N_a D_a : FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)}
    (hNr0 : N_r ≠ 0) (hDr0 : D_r ≠ 0) (hDa0 : D_a ≠ 0)
    (hqr : let U_K1 := orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)
      letI : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)
      letI : Nonempty ch.td_q.qd.ch.W_K1 := ⟨⟨genericPoint U_K1, stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
      letI : IsDomain (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
      ch.td_q.qd.qExp ((U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom stp.r_K1) =
        algebraMap _ _ N_r / algebraMap _ _ D_r)
    (hqa : let U_K1 := orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)
      letI : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)
      letI : Nonempty ch.td_q.qd.ch.W_K1 := ⟨⟨genericPoint U_K1, stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
      letI : IsDomain (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
      ch.td_q.qd.qExp ((U_K1.germToFunctionField ch.td_q.qd.ch.W_K1).hom n) =
        algebraMap _ _ N_a / algebraMap _ _ D_a) :
    let M := U.G
    letI : NeZero ch.cp_q.D := ⟨ch.cp_q.hD_pos.ne'⟩
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
    mapFracFormalQSeriesRing (z0AmbLat ch) (oGlobToBigCyc_inj M 𝔫 ch.cp_q.D ch.cp_q.hD_div)
        (z0Phi₁ stp a) =
      algebraMap _ _ (formalQSeriesOfLe hM₁ _ (N_a * D_r ^ k)) /
        algebraMap _ _ (formalQSeriesOfLe hM₁ _ (N_r ^ k * D_a)) := by
  let M := U.G; let c₀ := ch.c₀; let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : IsDomain M.OGlob := M.isDomain_OGlob
  have : NeZero ch.cp_q.D := ⟨ch.cp_q.hD_pos.ne'⟩
  have : IsDomain (FormalQSeries F ch.cp_q.M_big M.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) M.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)) := isDomain_formalQSeries
  have : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  have : Nonempty ch.td_q.qd.ch.W_K1 := ⟨⟨genericPoint U_K1, stp.hW_K1'_le_W stp.hgen_K1'⟩⟩
  have : Nonempty stp.V₁ := ⟨⟨genericPoint _, stp.hgenV₁⟩⟩
  have hιC := oGlobToBigCyc_inj M 𝔫 ch.cp_q.D ch.cp_q.hD_div
  change mapFracFormalQSeriesRing (z0AmbLat ch) hιC (formalQSeriesFracOfLe hM₁ M.OGlob
      (ch.td_q.qExpO (kZToTwistedField M 𝔫 c₀ ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a)))) = _
  rw [formalQSeriesFracOfLe_comm_mapFrac hM₁ hιC,
    ch.td_q.hqExpO_fromK1 (kZToTwistedField M 𝔫 c₀ ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a)) _ rfl]
  have hqmul := congrArg ch.td_q.qd.qExp halg
  rw [map_mul, map_pow, hqr, hqa] at hqmul
  have h1 : algebraMap _ (FractionRing (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)))
      (N_r ^ k * D_a) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (mul_ne_zero (pow_ne_zero _ hNr0) hDa0)
  have hpowDr : (algebraMap _ (FractionRing (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)))
      D_r) ^ k ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDr0)
  have hDa_ne : algebraMap _ (FractionRing (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)))
      D_a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDa0
  have hNr_ne : algebraMap _ (FractionRing (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)))
      N_r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hNr0
  have hDr_ne : algebraMap _ (FractionRing (FormalQSeries F ch.cp_q.M_big (CyclotomicField ch.cp_q.D ℚ)))
      D_r ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDr0
  have ha_eq : ch.td_q.qd.qExp ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom
      ((orbitBaseScheme M 𝔫 c₀).germToFunctionField stp.V₁ a)) =
      algebraMap _ _ (N_a * D_r ^ k) / algebraMap _ _ (N_r ^ k * D_a) := by
    rw [eq_div_iff h1, map_mul, map_mul, map_pow, map_pow]
    rw [div_pow, eq_div_iff hDa_ne] at hqmul
    field_simp at hqmul
    linear_combination hqmul
  rw [ha_eq, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]

lemma hW_K1_nhd_wit {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch) :
    ∀ᶠ z in 𝓝 (fun w ↦ (stp.τ_wit w : ℂ)),
      LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point
        (ch.g_q • fun w ↦ UpperHalfPlane.ofComplex (z w))).left ch.td_q.qd.ch.W_K1 := by
  let g_q := ch.g_q
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hcont : ContinuousAt mob (fun w ↦ (stp.τ_wit w : ℂ)) :=
    (analyticAt_gl2Plus_mobius ch.hg_q_gl2 (fun w ↦ (stp.τ_wit w).im_pos)).continuousAt
  have hmob_eq : mob (fun w ↦ (stp.τ_wit w : ℂ)) = fun w ↦ ((g_q • stp.τ_wit) w : ℂ) := by
    ext w; dsimp only [mob]
    rw [show (fun v ↦ UpperHalfPlane.ofComplex (stp.τ_wit v : ℂ)) = stp.τ_wit from
      funext fun v ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (stp.τ_wit v).im_pos]
  have hnhd := hcont.eventually (by
    rw [hmob_eq]
    exact ch.td_q.qd.ch.hW_K1_nhd (g_q • stp.τ_wit) (fun _ h ↦ stp.hW_K1'_le_W (stp.hτ_wit_K1 h)))
  filter_upwards [hnhd] with z hz
  have heq : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g_q • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
      ((g_q • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  rwa [heq] at hz

lemma z0Phi2_eq_div {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q} [NeZero ch.cp_q.D]
    (stp : Z0QExpSetup U 𝔫 q ch)
    (hM₂ : (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) :
      FractionalIdeal (𝓞 F)⁰ F) ≤ z0AmbLat ch)
    (b : Γ((U.G.C0_aug ch.c_q).scheme.left, stp.V₂))
    {N_b D_b : FormalQSeries F (rmAugQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q))
      U.G.OGlob}
    (hDb : formalQSeriesOfLe hM₂ (CyclotomicField ch.cp_q.D ℚ)
      (TateCuspData.mapFormalQSeries (oGlobToBigCyc U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div) D_b) ≠ 0)
    (hbmul : (rmAugNullChartToFormalRingQ0 U.G.hιO stp.ζ_T stp.hζ_T (U.G.C0_aug ch.c_q)
        (((U.G.C0_aug ch.c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom b)).1 * D_b =
      N_b) :
    letI := openAlgebraO (U.G.C0_aug ch.c_q).scheme.hom stp.V₂
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)) :=
      isDomain_formalQSeries
    mapFracFormalQSeriesRing (z0AmbLat ch) (oGlobToBigCyc_inj U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div)
        (z0Phi₂ stp b) =
      algebraMap _ _ (formalQSeriesOfLe hM₂ _
          (TateCuspData.mapFormalQSeries (oGlobToBigCyc U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div) N_b)) /
        algebraMap _ _ (formalQSeriesOfLe hM₂ _
          (TateCuspData.mapFormalQSeries (oGlobToBigCyc U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div) D_b)) := by
  have : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  have : IsDomain (FormalQSeries F (z0AmbLat ch) U.G.OGlob) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)) :=
    isDomain_formalQSeries
  have hDb_ne : algebraMap _ (FractionRing (FormalQSeries F (z0AmbLat ch) (CyclotomicField ch.cp_q.D ℚ)))
      (formalQSeriesOfLe hM₂ _
        (TateCuspData.mapFormalQSeries (oGlobToBigCyc U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div) D_b)) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hDb
  change mapFracFormalQSeriesRing (z0AmbLat ch) _ (algebraMap _ _ (formalQSeriesOfLe hM₂ U.G.OGlob
      (rmAugNullChartToFormalRingQ0 U.G.hιO stp.ζ_T stp.hζ_T (U.G.C0_aug ch.c_q)
        (((U.G.C0_aug ch.c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom b)).1)) = _
  rw [mapFracFormalQSeriesRing_algebraMap, mapFormalQSeries_formalQSeriesOfLe, eq_div_iff hDb_ne,
    ← map_mul, ← map_mul (formalQSeriesOfLe hM₂ _),
    ← map_mul (TateCuspData.mapFormalQSeries (oGlobToBigCyc U.G 𝔫 ch.cp_q.D ch.cp_q.hD_div)), hbmul]

lemma ofSection_z0PiTens_sum {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch)
    (l : List (Γ(orbitBaseScheme U.G 𝔫 ch.c₀, stp.V₁) × Γ((U.G.C0_aug ch.c_q).scheme.left, stp.V₂)))
    (τ : HilbertHalfSpace F)
    (hW : LandsIn ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point τ).left stp.W₀) :
    letI := openAlgebraO (orbitBaseClosure U.G 𝔫 ch.c₀).scheme.hom stp.V₁
    letI := openAlgebraO (U.G.C0_aug ch.c_q).scheme.hom stp.V₂
    ofSection (z0PiTens stp (l.map fun p ↦ p.1 ⊗ₜ[U.G.OGlob] p.2).sum) (.of ℂ)
        ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point τ).left =
      ∑ i : Fin l.length,
        ofSection l[i].1 (.of ℂ) ((orbitBaseClosure U.G 𝔫 ch.c₀).point (ch.g_q • τ)).left *
          ofSection l[i].2 (.of ℂ) ((U.G.C0_aug ch.c_q).point τ).left := by
  let M := U.G; let c₀ := ch.c₀; let c_q := ch.c_q; let g_q := ch.g_q
  let _ := openAlgebraO (orbitBaseClosure M 𝔫 c₀).scheme.hom stp.V₁
  let _ := openAlgebraO (M.C0_aug c_q).scheme.hom stp.V₂
  let _ := openAlgebraO (Z0JoinGlob M 𝔫 c₀ c_q g_q).scheme.hom stp.W₀
  rw [list_map_sum_eq_fin_sum, map_sum, ofSection_eq hW, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [z0PiTens]
  rw [Algebra.TensorProduct.lift_tmul, map_mul, ← ofSection_eq hW, ← ofSection_eq hW]
  congr 1
  · change ofSection ((joinToBase M 𝔫 c₀ c_q g_q).left.appLE stp.V₁ stp.W₀ stp.hW₀_le₁ l[i].1)
        (.of ℂ) ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left = _
    rw [ofSection_appLE _ _ _ hW, ← Over.comp_left, joinToBase_point]
  · change ofSection ((joinToC0 M 𝔫 c₀ c_q g_q).left.appLE stp.V₂ stp.W₀ stp.hW₀_le₂ l[i].2)
        (.of ℂ) ((Z0JoinGlob M 𝔫 c₀ c_q g_q).point τ).left = _
    rw [ofSection_appLE _ _ _ hW, ← Over.comp_left, joinToC0_point]

/-- Pointwise evaluation identity for the cleared-denominator analytic sum on `Z0JoinGlob`. -/
lemma z0_pt_eval {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} {ch : GeneralCuspLiftChoice U 𝔫 q}
    (stp : Z0QExpSetup U 𝔫 q ch)
    (l : List (Γ(orbitBaseScheme U.G 𝔫 ch.c₀, stp.V₁) × Γ((U.G.C0_aug ch.c_q).scheme.left, stp.V₂)))
    (k_of : Fin l.length → ℕ)
    (n_of : Fin l.length → Γ(orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫), ch.td_q.qd.ch.W_K1))
    (hev_k1 : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F),
      LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left
        ((orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen stp.r_K1) →
      ofSection l[i].1 (.of ℂ) ((orbitBaseClosure U.G 𝔫 ch.c₀).point (ch.g_q • τ)).left *
        (ofSection stp.r_K1 (.of ℂ)
          ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left) ^ k_of i =
        ofSection (n_of i) (.of ℂ) ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left)
    {fNr fDr : HilbertHalfSpace F → ℂ}
    (hev_r : ∀ τ : HilbertHalfSpace F,
      LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left ch.td_q.qd.ch.W_K1 →
      fDr τ ≠ 0 ∧ fNr τ = fDr τ * ofSection stp.r_K1 (.of ℂ)
        ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left)
    {fNa fDa : Fin l.length → HilbertHalfSpace F → ℂ}
    (hev_a : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F),
      LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left ch.td_q.qd.ch.W_K1 →
      fDa i τ ≠ 0 ∧ fNa i τ = fDa i τ * ofSection (n_of i) (.of ℂ)
        ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left)
    {fNb fDb : Fin l.length → HilbertHalfSpace F → ℂ}
    (hev_b : ∀ (i : Fin l.length) (τ : HilbertHalfSpace F),
      LandsIn ((U.G.C0_aug ch.c_q).point τ).left ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) →
      fDb i τ ≠ 0 ∧ fNb i τ = fDb i τ * ofSection
        (((U.G.C0_aug ch.c_q).scheme.left.presheaf.map (homOfLE stp.hV₂_eq.ge).op).hom l[i].2) (.of ℂ)
        ((U.G.C0_aug ch.c_q).point τ).left)
    (τ : HilbertHalfSpace F)
    (hz_W0 : LandsIn ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point τ).left stp.W₀)
    (hz_WK1 : LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left
      ch.td_q.qd.ch.W_K1)
    (hz_Nr : fNr τ ≠ 0) :
    letI := openAlgebraO (orbitBaseClosure U.G 𝔫 ch.c₀).scheme.hom stp.V₁
    letI := openAlgebraO (U.G.C0_aug ch.c_q).scheme.hom stp.V₂
    ∃ c_nz : ℂ, c_nz ≠ 0 ∧
      z0FP_sum k_of fNr fDr fNa fDa fNb fDb τ =
        c_nz * ofSection (z0PiTens stp (l.map fun p ↦ p.1 ⊗ₜ[U.G.OGlob] p.2).sum) (.of ℂ)
          ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point τ).left := by
  have hV2_lands : LandsIn ((U.G.C0_aug ch.c_q).point τ).left
      ((rmAugC0Bundle (U.G.C0_aug ch.c_q)).opens (Sum.inl 0)) := by
    have h0 : LandsIn ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).point τ ≫
        joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left stp.V₂ := fun _ ht ↦ stp.hW₀_le₂ (hz_W0 ht)
    rw [joinToC0_point, stp.hV₂_eq] at h0; exact h0
  have hk1_open : LandsIn ((orbitK1Closure U.G 𝔫 ch.c₀ (muLine P 𝔫)).point (ch.g_q • τ)).left
      ((orbitK1Scheme U.G 𝔫 ch.c₀ (muLine P 𝔫)).basicOpen stp.r_K1) :=
    landsIn_iff_mem.mpr ((mem_basicOpen_iff_ofSection_ne ch.td_q.qd.ch.hW_K1_aff stp.r_K1 _ hz_WK1).mpr
      fun h0 ↦ hz_Nr ((hev_r τ hz_WK1).2.trans (by rw [h0, mul_zero])))
  refine ⟨∏ i : Fin l.length, (fNr τ ^ k_of i * fDa i τ) * fDb i τ,
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz_Nr) (hev_a i τ hz_WK1).1) (hev_b i τ hV2_lands).1, ?_⟩
  rw [ofSection_z0PiTens_sum stp l τ hz_W0]
  exact fin_prod_eval_mul (fun i ↦ fNa i τ * fDr τ ^ k_of i) (fun i ↦ fNr τ ^ k_of i * fDa i τ)
    (fun i ↦ fNb i τ) (fun i ↦ fDb i τ)
    (fun i ↦ ofSection l[i].1 (.of ℂ) ((orbitBaseClosure U.G 𝔫 ch.c₀).point (ch.g_q • τ)).left)
    (fun i ↦ ofSection l[i].2 (.of ℂ) ((U.G.C0_aug ch.c_q).point τ).left)
    (fun i ↦ by rw [(hev_r τ hz_WK1).2, (hev_a i τ hz_WK1).2, mul_pow, ← hev_k1 i τ hk1_open]; ring)
    (fun i ↦ by rw [(hev_b i τ hV2_lands).2, ofSection_presheaf_map stp.hV₂_eq.ge l[i].2 _ hV2_lands])

end Z0QExpKerAux

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
