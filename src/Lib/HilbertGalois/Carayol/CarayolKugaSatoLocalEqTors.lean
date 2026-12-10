module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
public import Lib.HilbertGalois.Carayol.CarayolTorusModel
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Morita Section Map & Hecke Kernel

1. `carayol_arc_torsion_comp_isog`: compatibility of `ψ_y` with `carayol_exists_polarizedIsogeny_of_integral`.
2. `carayolMoritaSectionMap` (`σ_w : (Fin 2 → ResField w) →+ (B(𝔸_f) ⧸ ℳ)`), injectivity, and
   `carayol_moritaSectionMap_mul_mem_iff` (`σ_w v * h_A ∈ ℳ ↔ v ∈ A_w`).
3. `carayol_morita_ker_ann_and_rows`: if `u * h_A ∈ ℳ`, then `w` kills `(star β - b)^(2f) • u`
   and `q₁₁, q₁₂` map it into `σ_w '' A_w`.
4. `carayol_polarizedIsogeny_preserves_levelPoints`: `(ψA A).hom` preserves `(l, 0)` and `(0, Pi.single j 1)`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ArcIsogCompat

variable {D : QuatAlg F} {τ₀ : InfinitePlace F}
  {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
  [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
  {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
  {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
  {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
  {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
  {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
    (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
    carayolLieDet (F := F) α_lev ∉ w.asIdeal}

/-- Compatibility of `ψ_y` with `carayol_exists_polarizedIsogeny_of_integral` (`u ↦ u * h`). -/
theorem carayol_arc_torsion_comp_isog (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {V : ValuationSubring ℂ} (g h : carayolSimilAdelic D d) (hh_int : h.val.val ∈ adelicCarayolOrder 𝒪 d)
    (z : UpperHalfPlane) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (y y' : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (_hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
    (_hy'_gen : New.ValuativeArc.genericPt (O := V) ≫ y' =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z)))
    (m₁ : CarayolTorusModel (X := L.toThetaFamily) y)
    (m₂ : CarayolTorusModel (X := L.toThetaFamily) y')
    (ψ : CarayolPolarizedIsogeny (X := L.toThetaFamily) y y')
    (_hm₁ : ∀ u, (carayolPullbackMapBC (X := L.toThetaFamily) _hy_gen).pullSection (m₁.uniformisation.expMap u) =
      ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily) _).pointEquiv (T := 𝟙_ _)).symm
        (L.e_Y (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z) u))
    (_hm₂ : ∀ u, (carayolPullbackMapBC (X := L.toThetaFamily) _hy'_gen).pullSection (m₂.uniformisation.expMap u) =
      ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily) _).pointEquiv (T := 𝟙_ _)).symm
        (L.e_Y (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z) u))
    (_hψ_exp : ∀ u, m₁.uniformisation.expMap u ≫ ψ.hom =
      m₂.uniformisation.expMap (carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z u))
    {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) y)}
    (_hψ : ∀ u q₀, carayolDiagEmbE D (cmCompositum F d) q₀ *
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g).x.val - u ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b →
      (carayolPullbackMapBC (X := L.toThetaFamily) _hy_gen).pullSection (ψ_y (QuotientAddGroup.mk u)) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily) _).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)
            (carayolBetaPeriodMap
              (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) g)
              (carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z) q₀)))
    {ψ_y' : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ CarayolThetaObject.groupScheme (X := L.toThetaFamily) y')}
    (_hψ' : ∀ u q₀, carayolDiagEmbE D (cmCompositum F d) q₀ *
        (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) (g * h)).x.val - u ∈
        carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b →
      (carayolPullbackMapBC (X := L.toThetaFamily) _hy'_gen).pullSection (ψ_y' (QuotientAddGroup.mk u)) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily) _).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y (g * h, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z)
            (carayolBetaPeriodMap
              (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d (Classical.choice hindef.1)) (g * h))
              (carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h) z) q₀)))
    (u : carayolAdelicAlg D (cmCompositum F d)),
    ψ_y (QuotientAddGroup.mk u) ≫ ψ.hom = ψ_y' (QuotientAddGroup.mk (u * h.val.val)) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  intro y y' hy_gen hy'_gen m₁ m₂ ψ hm₁ hm₂ hψ_exp ψ_y hψ ψ_y' hψ' u
  let e₀ := Classical.choice hindef.1
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) (g * h)
  obtain ⟨q₀, hq₀⟩ := exists_carayol_adelic_approx 𝒪 d pkg.P_pel.α Q pkg.b f₁ u
  have hf₂_eq : f₂.x.val = f₁.x.val * h.val.val := by
    simp [f₁, f₂, carayolSignedFrameMulSimil, mul_assoc]
  have hq₂ : carayolDiagEmbE D (cmCompositum F d) q₀ * f₂.x.val - u * h.val.val ∈
      carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b := by
    rw [hf₂_eq]
    have heq : carayolDiagEmbE D (cmCompositum F d) q₀ * (f₁.x.val * h.val.val) - u * h.val.val =
        (carayolDiagEmbE D (cmCompositum F d) q₀ * f₁.x.val - u) * h.val.val := by
      rw [← mul_assoc, sub_mul]
    rw [heq]; exact carayolSelfDualAdelicLat_mul_right 𝒪 d pkg.P_pel.α Q pkg.b hq₀ hh_int
  have h_inj₁ : Function.Injective (carayolPullbackMapBC (X := L.toThetaFamily) hy_gen).pullSection :=
    ((carayolPullbackMapBC (X := L.toThetaFamily) hy_gen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have h_inj₂ : Function.Injective (carayolPullbackMapBC (X := L.toThetaFamily) hy'_gen).pullSection :=
    ((carayolPullbackMapBC (X := L.toThetaFamily) hy'_gen).pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
  have hu_exp : ψ_y (QuotientAddGroup.mk u) =
      m₁.uniformisation.expMap (carayolBetaPeriodMap f₁ (carayolCanonZ hindef d (e₀ := e₀) g z) q₀) :=
    h_inj₁ ((hψ u q₀ hq₀).trans (hm₁ _).symm)
  have hper : carayolSimilTorusIso hindef hindef.1 d g (g * h) 1 z
        (carayolBetaPeriodMap f₁ (carayolCanonZ hindef d (e₀ := e₀) g z) q₀) =
      carayolBetaPeriodMap f₂ (carayolCanonZ hindef d (e₀ := e₀) (g * h) z) q₀ := by
    have hmap (k : carayolSimilAdelic D d) :
        carayolCanonTorusIso hindef hindef.1 d k z (carayolCanonPeriodMap d e₀ z q₀) =
          carayolBetaPeriodMap (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) k)
            (carayolCanonZ hindef d (e₀ := e₀) k z) q₀ := by
      have htz := carayolTangentMap_intertwines τ₀ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ Or.inr rfl) z
      have hinv : carayolTangentInvMap τ₀ (fun _ ↦ (-1 : ℝ)) z
          (fun τ'' ↦ Matrix.of (carayolCanonPeriodMap d e₀ z q₀ τ'')) = carayolRealEmb F d e₀ q₀ := htz.1 _
      ext τ i j
      change carayolTangentMap τ₀ (fun _ ↦ (-1 : ℝ)) _
        (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ (-1 : ℝ)) z
          (fun τ'' ↦ Matrix.of (carayolCanonPeriodMap d e₀ z q₀ τ'')) τ' * (carayolBetaRightMat _ τ').val) τ i j = _
      rw [hinv]; rfl
    rw [← hmap g, carayolSimilTorusIso_comp_canonTorusIso,
      carayolSimilActUHP_one τ₀ hindef.1 d z, carayolCanonRightMul_one, hmap (g * h)]
  apply h_inj₂; rw [hu_exp, hψ_exp, hper]; exact (hm₂ _).trans (hψ' _ q₀ hq₂).symm

end ArcIsogCompat

section MoritaSectionMap

def resLift {E : Type} [Field E] [NumberField E] (w : New.FinPlace E) :
    New.ResField w → New.LocInt w := fun r ↦ (IsLocalRing.residue_surjective r).choose

lemma residue_resLift {E : Type} [Field E] [NumberField E] (w : New.FinPlace E) (r : New.ResField w) :
    IsLocalRing.residue (New.LocInt w) (resLift w r) = r :=
  (IsLocalRing.residue_surjective r).choose_spec

lemma residue_locInt_eq_zero_iff {E : Type} [Field E] [NumberField E] (w : New.FinPlace E)
    (x : New.LocInt w) :
    IsLocalRing.residue (New.LocInt w) x = 0 ↔ Valued.v x.val < 1 := by
  rw [← New.residueOrZero_coe x]
  exact New.residueOrZero_eq_zero_iff_lt (New.mem_LocInt.mp x.2)

lemma sectionMap_res_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (x : Fin 2 → New.LocInt w) (hx : ∀ j, IsLocalRing.residue (New.LocInt w) (x j) = 0) :
    carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![(New.uniformizer w).val⁻¹ * (x 0).val, (New.uniformizer w).val⁻¹ * (x 1).val; 0, 0]) ∈
      carayolSelfDualAdelicLat 𝒪 d α Q b := fun w' ↦ by
  by_cases hw' : w' = w
  · rcases hw' with rfl
    simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte]
    change carayolEvalAtE D (cmCompositum F d) w' _ ∈ localCarayolOrder 𝒪 d w'
    rw [carayolEvalAtE_singleAdd_same, hφ_w, AlgEquiv.apply_symm_apply]
    intro i j; fin_cases i
    · fin_cases j
      · exact New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr
          ((residue_locInt_eq_zero_iff w' _).mp (hx 0)))
      · exact New.mem_LocInt.mpr (New.v_uniformizer_inv_mul_le_one_iff.mpr
          ((residue_locInt_eq_zero_iff w' _).mp (hx 1)))
    · fin_cases j <;> simp
  · simp [carayolEvalAtE_singleAdd_ne hw']

lemma sectionMap_raw_diff {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (v₁ v₂ : Fin 2 → New.ResField w) :
    let ϖ := (New.uniformizer w).val;
    let raw (v : Fin 2 → New.ResField w) := carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
      !![ϖ⁻¹ * (resLift w (v 0)).val, ϖ⁻¹ * (resLift w (v 1)).val; 0, 0]);
    let c₀ := ϖ⁻¹ * (resLift w (v₁ 0) + resLift w (v₂ 0) - resLift w ((v₁ + v₂) 0)).val;
    let c₁ := ϖ⁻¹ * (resLift w (v₁ 1) + resLift w (v₂ 1) - resLift w ((v₁ + v₂) 1)).val;
    -(raw (v₁ + v₂)) + (raw v₁ + raw v₂) =
      carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm !![c₀, c₁; 0, 0]) := by
  intro ϖ raw c₀ c₁
  rw [neg_add_eq_sub]
  change carayolSingleAddHom D d w _ + carayolSingleAddHom D d w _ -
      carayolSingleAddHom D d w _ = carayolSingleAddHom D d w _
  rw [← map_add, ← map_sub]
  congr 1; rw [← map_add, ← map_sub]; congr 1
  apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j
  · dsimp [c₀]; ring
  · dsimp [c₁]; ring
  · simp
  · simp

/-- Unquotiented Morita section vector at `w`. -/
def carayolMoritaSectionMapRaw {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : New.FinPlace (cmCompositum F d))
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (v : Fin 2 → New.ResField w) : carayolAdelicAlg D (cmCompositum F d) :=
  carayolSingleAdd D d w ((carayolSplitMatIso d w φ_v).symm
    !![(New.uniformizer w).val⁻¹ * (resLift w (v 0)).val,
       (New.uniformizer w).val⁻¹ * (resLift w (v 1)).val; 0, 0])

/-- Morita section map `σ_w : (Fin 2 → ResField w) →+ (B(𝔸_f) ⧸ ℳ)` at `w ∉ carayolSplitNegHalf`. -/
def carayolMoritaSectionMap {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w) :
    (Fin 2 → New.ResField w) →+ (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d α Q b) :=
  AddMonoidHom.mk' (fun v ↦ QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v)) fun v₁ v₂ ↦ by
    change QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v (v₁ + v₂)) =
      QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v₁) +
        QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v₂)
    rw [← QuotientAddGroup.mk_add]
    refine QuotientAddGroup.eq.mpr ?_
    dsimp only [carayolMoritaSectionMapRaw]
    rw [sectionMap_raw_diff w φ_v v₁ v₂]
    exact sectionMap_res_mem 𝒪 α Q b w hw_not_neg φ_v hφ_w
      (fun j ↦ resLift w (v₁ j) + resLift w (v₂ j) - resLift w ((v₁ + v₂) j))
      fun j ↦ by simp [residue_resLift]

theorem carayolMoritaSectionMap_injective {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ) (Q : Finset ℕ) (b : ℕ → ℤ)
    (w : New.FinPlace (cmCompositum F d)) (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w) :
    Function.Injective (carayolMoritaSectionMap 𝒪 d α Q b w hw_not_neg φ_v hφ_w) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ funext fun j ↦ ?_
  change QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v) = 0 at hv
  have hw := (QuotientAddGroup.eq_zero_iff _).mp hv w
  simp only [carayolSelfDualLocal, hw_not_neg, ↓reduceIte] at hw
  change carayolEvalAtE D (cmCompositum F d) w (carayolMoritaSectionMapRaw d w φ_v v) ∈ localCarayolOrder 𝒪 d w at hw
  rw [carayolMoritaSectionMapRaw, carayolEvalAtE_singleAdd_same, hφ_w, AlgEquiv.apply_symm_apply] at hw
  have hj : Valued.v (resLift w (v j)).val < 1 := by
    fin_cases j
    · exact New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp (hw 0 0))
    · exact New.v_uniformizer_inv_mul_le_one_iff.mp (New.mem_LocInt.mp (hw 0 1))
  rw [← residue_resLift w (v j)]
  exact (residue_locInt_eq_zero_iff w _).mpr hj

lemma locMap_residueOrZero {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q)
    (x : New.LocField (w.below F)) (hx : Valued.v x ≤ 1) :
    New.residueOrZero (carayolLocFieldIncl d w x) =
      carayolSplitResEquiv w hw_q (New.residueOrZero x) := by
  let v := w.below F; let ι := carayolLocFieldIncl d w
  have hv_iso (y : New.LocField v) : Valued.v (ι y) = Valued.v y := v_carayolLocFieldIncl_of_isSplit hstar y
  have hO (a : 𝓞 F) : IsLocalRing.residue (New.LocInt w) ⟨ι (algebraMap F (New.LocField v) (a : F)),
        by rw [New.mem_LocInt, hv_iso, New.v_algebraMap_eq_intValuation]; exact v.intValuation_le_one a⟩ =
      carayolSplitResEquiv w hw_q (algebraMap (𝓞 F) (New.ResField v) a) := by
    have h1 : ι (algebraMap F (New.LocField v) (a : F)) =
        (algebraMap (𝓞 (cmCompositum F d)) (New.LocInt w) (RingOfIntegers.mapRingHom (algebraMap F _) a)).val := by
      simpa [ι] using carayolLocFieldIncl_algebraMap d w (a : F)
    rw [congrArg (IsLocalRing.residue (New.LocInt w)) (Subtype.ext h1)]
    let e₀ := RingHom.quotientKerEquivOfSurjective (New.algebraMap_ResField_surjective v)
    let ψ₀ : 𝓞 F →+* New.ResField w :=
      (algebraMap (𝓞 (cmCompositum F d)) (New.ResField w)).comp (RingOfIntegers.mapRingHom (algebraMap F _))
    have hker : ∀ b ∈ RingHom.ker (algebraMap (𝓞 F) (New.ResField v)), ψ₀ b = 0 := fun b hb ↦ by
      rw [RingHom.mem_ker, New.algebraMap_ResField_eq_zero, New.FinPlace.mem_comap] at hb
      exact New.algebraMap_ResField_eq_zero.mpr hb
    change _ = Ideal.Quotient.lift (RingHom.ker (algebraMap (𝓞 F) (New.ResField v))) ψ₀ hker
      (e₀.symm (e₀ (Ideal.Quotient.mk _ a)))
    rw [e₀.symm_apply_apply]; rfl
  obtain ⟨a, ha⟩ := New.algebraMap_ResField_surjective v (IsLocalRing.residue (New.LocInt v) ⟨x, New.mem_LocInt.mpr hx⟩)
  have ha_v : Valued.v (algebraMap F (New.LocField v) (a : F)) ≤ 1 := by
    rw [New.v_algebraMap_eq_intValuation]; exact v.intValuation_le_one a
  have hdiff_v : Valued.v (x - algebraMap F (New.LocField v) (a : F)) < 1 := by
    have hle : Valued.v (x - algebraMap F (New.LocField v) (a : F)) ≤ 1 :=
      New.mem_LocInt.mp (sub_mem (New.mem_LocInt.mpr hx) (New.mem_LocInt.mpr ha_v))
    have hsub_coe : x - algebraMap F (New.LocField v) (a : F) =
        ((⟨x, New.mem_LocInt.mpr hx⟩ - ⟨algebraMap F _ (a : F), New.mem_LocInt.mpr ha_v⟩ : New.LocInt v) : New.LocField v) := rfl
    rw [← New.residueOrZero_eq_zero_iff_lt hle, hsub_coe, New.residueOrZero_coe, map_sub, ← ha]; exact sub_self _
  have hdiff_w : New.residueOrZero (ι x) - New.residueOrZero (ι (algebraMap F (New.LocField v) (a : F))) = 0 := by
    have hle : Valued.v (ι x - ι (algebraMap F (New.LocField v) (a : F))) ≤ 1 := by
      rw [← map_sub, hv_iso]; exact hdiff_v.le
    have hsub_coe : ι x - ι (algebraMap F (New.LocField v) (a : F)) =
        ((⟨ι x, New.mem_LocInt.mpr (by rw [hv_iso]; exact hx)⟩ -
          ⟨ι (algebraMap F _ (a : F)), New.mem_LocInt.mpr (by rw [hv_iso]; exact ha_v)⟩ : New.LocInt w) : New.LocField w) := rfl
    rw [New.residueOrZero_coe ⟨ι x, New.mem_LocInt.mpr (by rw [hv_iso]; exact hx)⟩,
      New.residueOrZero_coe ⟨ι _, New.mem_LocInt.mpr (by rw [hv_iso]; exact ha_v)⟩,
      ← map_sub, ← New.residueOrZero_coe, ← hsub_coe,
      New.residueOrZero_eq_zero_iff_lt hle, ← map_sub, hv_iso]
    exact hdiff_v
  have h1 := New.residueOrZero_coe ⟨ι (algebraMap F (New.LocField v) (a : F)),
    New.mem_LocInt.mpr (by rw [hv_iso]; exact ha_v)⟩
  have h2 := New.residueOrZero_coe ⟨x, New.mem_LocInt.mpr hx⟩
  rw [sub_eq_zero.mp hdiff_w]
  rw [show New.residueOrZero (ι (algebraMap F (New.LocField v) (a : F))) = _ from h1,
    show New.residueOrZero x = _ from h2, hO a, ha]

end MoritaSectionMap

end Lib.HilbertGalois.Carayol
