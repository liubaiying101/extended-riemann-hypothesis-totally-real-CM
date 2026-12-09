module

public import Lib.HilbertGalois.Carayol.CarayolKugaSatoDatumPt
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
public import Lib.HilbertGalois.Carayol.CarayolSplitMatIso
import Lib.HilbertGalois.Carayol.CarayolCongruenceFactorization
import Lib.HilbertGalois.Carayol.CarayolKugaSatoBaseArc
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeAnn
import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeLocal
import Lib.HilbertGalois.Carayol.CarayolKugaSatoIsog
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqCore0Aux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqHecke
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqKer0
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTorsKer
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTorsLev
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTorsV
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.RingTheory.Valuation.LocalSubring

/-!
# Valuative-arc `FactorsThrough (· ⊔ U)` on `kugaSato ν`

Combines `carayol_exists_polarizedIsogeny_of_integral`, `carayol_arc_torsionMap_V`,
`carayol_morita_exists_nonzero_reduction_kernel_on_arc`,
`carayol_morita_twistedReduction_exists_comp_eq_smul`, and
`carayol_factorsThrough_sup_on_kugaSato` into `carayolLevelCover_arc_factorsThrough_sup`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory AddMonObj
open scoped Matrix NumberField Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CoreArcFactorization

/-- **Arc-wise `FactorsThrough (· ⊔ U)` on `kugaSato ν`** for any valuative arc whose `wE`-isogeny
tower matches `CarayolLevelCoverDatum` at a good split place `w ∣ p`. -/
theorem carayolLevelCover_arc_factorsThrough_sup {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ)
    {v : Valuation ℂ NNReal} (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (w : New.FinPlace (cmCompositum F d)) {p f : ℕ} (hp : p.Prime) [Fact p.Prime] (hf : 1 ≤ f)
    [CharP (ResidueField v.valuationSubring) p] {b₀ : ℤ}
    (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
      (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
      (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
    (hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
    (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q) (hw_q_pf : w.q = p ^ f)
    (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
    (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
      Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
    (hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
      ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
        M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
    (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
      z ∈ localCarayolOrder 𝒪 d w ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
    (hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
      z ∈ localCarayolOrder 𝒪 d (star w) ↔
        ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d (star w)
          ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
    (hlie : carayolLieDet (F := F) α_lev ∉ w.asIdeal)
    (h_pr : ¬ p ∣ pkg.r)
    (h_pN : ¬ p ∣ Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
    (hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
      carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
    (hstar_unit : IsUnit ((algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) pkg.hw))
      (star (carayolHalfInt F d) - carayolHalfInt F d)))
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring)
    (hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
    (yA : letI := pkg.hfinJ; letI := pkg.hModI
      Submodule (New.ResField w) (Fin 2 → New.ResField w) →
        CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
    (hx₀_base : letI := pkg.hfinJ; letI := pkg.hModI
      let x₀ := New.specMap (IsLocalRing.residue v.valuationSubring) ≫ yA ⊥
      Spec.preimage (x₀ ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)) =
        CommRingCat.ofHom ρ₀_k)
    (QA_V : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ A, Fin ν → (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶ (yA A).groupScheme))
    (hyA_gen : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ A, New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ yA A =
        L.G_Y.complexPts (L.hκ_Y.symm.mp
          (g * carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v
              ((carayolSplitSubmoduleEquiv w hw_q).symm A),
            carayolCanonZ hindef d (e₀ := Classical.choice hindef.1)
              (g * carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v
                ((carayolSplitSubmoduleEquiv w hw_q).symm A)) z)))
    (m_pt : Fin ν → carayolTangentSpace F)
    (hQA_gen : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ A i, (carayolPullbackMapBC (X := L.toThetaFamily) (hyA_gen A)).pullSection (QA_V A i) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
            (L.G_Y.complexPts (L.hκ_Y.symm.mp _))).pointEquiv (T := 𝟙_ _)).symm
          (L.e_Y _ (carayolCanonTorusIso hindef hindef.1 d
            (g * carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v
              ((carayolSplitSubmoduleEquiv w hw_q).symm A)) z (m_pt i)))) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∃ (U : Submodule (New.ResField w) (Fin 2 → New.ResField w))
      (v_pt : Submodule (New.ResField w) (Fin 2 → New.ResField w) →
        (Spec (CommRingCat.of (ResidueField v.valuationSubring)) ⟶
          (L.G_Y.toUniversalData.toIntegralCurve.kugaSato ν).left)),
      U ≠ ⊥ ∧
      Function.FactorsThrough v_pt (fun A ↦ A ⊔ U) ∧
      ∀ A : Submodule (New.ResField w) (Fin 2 → New.ResField w),
        New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p
            ((2 - Module.finrank (New.ResField w) A) * f)).comp
          (IsLocalRing.residue v.valuationSubring)) ≫
            (yA A).pointOf (QA_V A) ≫ (carayolKugaSatoIso L.G_Y L.toThetaFamily rfl ν).hom.left = v_pt A := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let V := v.valuationSubring; let k := ResidueField V; let π := IsLocalRing.residue V
  let E := cmCompositum F d; let β := carayolHalfInt F d
  let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let e₀ := Classical.choice hindef.1
  let _ : IsAlgClosed k :=
    ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn (B := V) ℂ).of_surjective
      IsLocalRing.residue_surjective).isAlgClosed
  let y := yA ⊥
  have hy_gen : New.ValuativeArc.genericPt (O := V) ≫ y =
      L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z)) := by
    have hbot : carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v
        ((carayolSplitSubmoduleEquiv w hw_q).symm ⊥) = 1 := by
      rw [carayolSplitSubmoduleEquiv_symm_bot]; simp [carayolHeckeIsogElem]
    have hgen0 := hyA_gen ⊥
    rw [hbot, mul_one] at hgen0
    exact hgen0
  let x₀ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of k)) := New.specMap π ≫ y
  let hx₀ : New.specMap π ≫ y = x₀ := rfl
  let qx₀ : New.IsGroupBaseChange (New.specMap π) (y.pullbackMap hx₀) := carayolPullbackMapBC hx₀
  have hx₀_spec : (Spec.preimage (x₀ ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 E) _))).hom = ρ₀_k :=
    congrArg CommRingCat.Hom.hom hx₀_base
  have hb_ρk : ρ₀_k (β - (b₀ : 𝓞 E)) = 0 := by
    rw [← RingHom.mem_ker, hker_ρk]; exact hβ_w
  let fA : Submodule (New.ResField w) (Fin 2 → New.ResField w) → ℕ :=
    fun A ↦ (2 - Module.finrank (New.ResField w) A) * f
  let h_el : Submodule (New.ResField w) (Fin 2 → New.ResField w) → carayolSimilAdelic D d :=
    fun A ↦ carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v ((carayolSplitSubmoduleEquiv w hw_q).symm A)
  have h_isog_data (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :=
    carayol_exists_polarizedIsogeny_of_integral L g (h_el A)
      (carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st _)
      (μ := p ^ (Module.finrank (New.ResField w) A * f))
      (pow_pos hp.pos _)
      (by rw [carayolHeckeIsogElem_scale, carayolSplitSubmoduleEquiv_finrank_symm, ← pow_mul, mul_comm f])
      z y (yA A) hy_gen (hyA_gen A)
  let m₁ : Submodule (New.ResField w) (Fin 2 → New.ResField w) → CarayolTorusModel y :=
    fun A ↦ (h_isog_data A).choose
  let m₂ : ∀ A, CarayolTorusModel (yA A) := fun A ↦ (h_isog_data A).choose_spec.choose
  let ψA : ∀ A, CarayolPolarizedIsogeny y (yA A) :=
    fun A ↦ (h_isog_data A).choose_spec.choose_spec.choose
  have hψ_mult (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      (ψA A).mult = p ^ (Module.finrank (New.ResField w) A * f) :=
    (h_isog_data A).choose_spec.choose_spec.choose_spec.1
  have hm₁_pull (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (u : carayolTangentSpace F) :
      (carayolPullbackMapBC (X := L.toThetaFamily) hy_gen).pullSection ((m₁ A).uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
            (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z)))).pointEquiv
          (T := 𝟙_ _)).symm (L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z) u) :=
    (h_isog_data A).choose_spec.choose_spec.choose_spec.2.1 u
  have hm₂_pull (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (u : carayolTangentSpace F) :
      (carayolPullbackMapBC (X := L.toThetaFamily) (hyA_gen A)).pullSection ((m₂ A).uniformisation.expMap u) =
        ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
            (L.G_Y.complexPts (L.hκ_Y.symm.mp _))).pointEquiv (T := 𝟙_ _)).symm (L.e_Y _ u) :=
    (h_isog_data A).choose_spec.choose_spec.choose_spec.2.2.1 u
  have hψ_exp (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (u : carayolTangentSpace F) :
      (m₁ A).uniformisation.expMap u ≫ (ψA A).hom =
        (m₂ A).uniformisation.expMap (carayolSimilTorusIso hindef hindef.1 d g (g * h_el A) 1 z u) :=
    (h_isog_data A).choose_spec.choose_spec.choose_spec.2.2.2.1 u
  have hψ_quat (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (q : 𝒪.carrier) :
      y.quatAct q ≫ (ψA A).hom = (ψA A).hom ≫ (yA A).quatAct q :=
    (h_isog_data A).choose_spec.choose_spec.choose_spec.2.2.2.2 q
  have _ (A) : New.IsLinear (R := 𝓞 E) (ψA A).hom := (ψA A).isLinear
  have _ (A) : New.IsIsogeny (ψA A).hom := (ψA A).isIsogeny
  have _ : NeZero (p ^ (2 * f)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hmult_eq (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      p ^ fA A * (ψA A).mult = p ^ (2 * f) := by
    have hle : Module.finrank (New.ResField w) A ≤ 2 :=
      (Submodule.finrank_le A).trans (by simp)
    dsimp only [fA]
    rw [hψ_mult, ← pow_add, ← add_mul, Nat.sub_add_cancel hle]
  choose xA hxA qx₀_A qxA gA hgA_tr hpic _hgA_isog using
    fun A : Submodule (New.ResField w) (Fin 2 → New.ResField w) ↦
      exists_carayolTwistedReduction_isIsogeny (X := L.toThetaFamily) IsLocalRing.residue_surjective
        (l := p) (f := fA A) hx₀ (ψA A).hom (ψA A).pull_picClass (hmult_eq A)
  have _ (A) : New.IsLinear (R := 𝓞 E) (gA A) := (hgA_tr A).isLinear
  have hrig (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      CarayolHasSpanningCoords (xA A) := by
    have h1 := carayol_hasSpanningCoords_comp_ring (X := L.toThetaFamily)
      (iterateFrobenius k p (fA A)) (carayol_hasSpanningCoords_of_torusModel (m₂ A))
    change (Spec.map (CommRingCat.ofHom (iterateFrobenius k p (fA A))) ≫
      Spec.map (CommRingCat.ofHom π) ≫ yA A) |> CarayolHasSpanningCoords at h1
    rwa [← Category.assoc, ← Spec.map_comp,
      show CommRingCat.ofHom π ≫ CommRingCat.ofHom (iterateFrobenius k p (fA A)) =
        CommRingCat.ofHom ((iterateFrobenius k p (fA A)).comp π) from rfl,
      hxA A] at h1
  have hbot_el : h_el ⊥ = 1 := by
    dsimp [h_el]; rw [carayolSplitSubmoduleEquiv_symm_bot]; simp [carayolHeckeIsogElem]
  have h_tors0 :=
    carayol_arc_torsionMap_V L
      (g, carayolCanonZ hindef d (e₀ := e₀) g z) y hy_gen hα_unit
  have h_tors (B_sub : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :=
    carayol_arc_torsionMap_V L
      (g * h_el B_sub, carayolCanonZ hindef d (e₀ := e₀) (g * h_el B_sub) z)
      (yA B_sub) (hyA_gen B_sub) hα_unit
  let ψ_y := h_tors0.choose
  have hψ_surj : ∀ s : New.specOver V ℂ ⟶ y.groupScheme, IsOfFinAddOrder s →
      ∃ m, toUnit (New.specOver V ℂ) ≫ ψ_y m = s :=
    h_tors0.choose_spec.2.2.2.2.2.2
  have h_cartier {A' : Over (Spec (CommRingCat.of V))} [New.IsAbelianScheme A']
      (ψ : y.groupScheme ⟶ A') [New.IsIsogeny ψ] :=
    carayol_arc_torsion_cartier (A := y.groupScheme) (A' := A') ψ_y hψ_surj ψ
  have hψA_comp (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (u_ad : carayolAdelicAlg D E) :
      ψ_y (QuotientAddGroup.mk u_ad) ≫ (ψA A).hom =
        (h_tors A).choose (QuotientAddGroup.mk (u_ad * (h_el A).val.val)) :=
    carayol_arc_torsion_comp_isog L g (h_el A)
      (carayolHeckeIsogElem_mem_order hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st _)
      z y (yA A) hy_gen (hyA_gen A) (m₁ A) (m₂ A) (ψA A) (hm₁_pull A) (hm₂_pull A) (hψ_exp A)
      (ψ_y := ψ_y) (ψ_y' := (h_tors A).choose) h_tors0.choose_spec.1 ((h_tors A).choose_spec.1) u_ad
  have hcard_unit : IsUnit (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)) : k) :=
    isUnit_iff_ne_zero.mpr ((CharP.cast_eq_zero_iff k p _).not.mpr h_pN)
  have hx₀_rig : CarayolHasSpanningCoords x₀ := carayol_hasSpanningCoords_of_torusModel (m₁ ⊥)
  have hkill (A : Submodule (New.ResField w) (Fin 2 → New.ResField w))
      (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B]
      (u : New.specOver k B ⟶ x₀.groupScheme) (hu : u ≫ gA A = 0) :
      u ≫ ((p ^ (2 * f)) • 𝟙 x₀.groupScheme) = 0 := by
    have h_a_kill : ∀ ⦃T : Over (Spec (CommRingCat.of V))⦄ (a : T ⟶ y.groupScheme),
        a ≫ (ψA A).hom = 0 → a ≫ ((p ^ (2 * f)) • 𝟙 y.groupScheme) = 0 := fun {T} a ha ↦ by
      have h_mult_kill : a ≫ ((ψA A).mult • 𝟙 y.groupScheme) = 0 := by
        rw [← Nat.cast_smul_eq_nsmul (𝓞 E)]
        refine New.Variety.eq_zero_iff_factors_zero_section.mpr <|
          h_cartier (ψA A).hom (((ψA A).mult : 𝓞 E) • 𝟙 y.groupScheme) (i := ζ[y.groupScheme].left) ?_ a ha
        intro m hm
        obtain ⟨s_m, rfl⟩ := QuotientAddGroup.mk_surjective m
        have hm_ker : s_m * (h_el A).val.val ∈ ℳ := by
          have h0 : (h_tors A).choose (QuotientAddGroup.mk (s_m * (h_el A).val.val)) = 0 := by
            rw [← hψA_comp A s_m]; exact hm
          exact (QuotientAddGroup.eq_zero_iff _).mp ((h_tors A).choose_spec.2.1 (h0.trans (map_zero _).symm))
        have hann := carayolHeckeIsogElem_inv_ann_exact hp hf hdvd hcop w hw_p hβ_w hstar φ_v hφ_w hφ_st
          ((carayolSplitSubmoduleEquiv w hw_q).symm A)
        have hmul : (s_m * (h_el A).val.val) * ((h_el A)⁻¹).val.val = s_m := by
          rw [mul_assoc, show (h_el A).val.val * ((h_el A)⁻¹).val.val = 1 from by
            rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl, mul_one]
        have hsm_mem : ((ψA A).mult : ℕ) • s_m ∈ ℳ := fun w' ↦ by
          have h1 := carayolSelfDualLocal_mul_right 𝒪 d pkg.P_pel.α Q pkg.b w' (hm_ker w') (hann w')
          have hfin : Module.finrank (New.ResField (w.below F)) ((carayolSplitSubmoduleEquiv w hw_q).symm A) =
              Module.finrank (New.ResField w) A := carayolSplitSubmoduleEquiv_finrank_symm w hw_q A
          rw [← mul_assoc, ← Algebra.commutes _ ((carayolEvalAtE D (cmCompositum F d) w') (s_m * (h_el A).val.val)),
            mul_assoc, ← RingHom.map_mul, hmul, hfin, ← hψ_mult A] at h1
          simpa only [map_nsmul, ← Algebra.smul_def, Nat.cast_smul_eq_nsmul] using h1
        have h0 : (ψA A).mult • ψ_y (QuotientAddGroup.mk s_m) = 0 := by
          rw [← map_nsmul, show ((ψA A).mult : ℕ) • (QuotientAddGroup.mk s_m : carayolAdelicAlg D E ⧸ ℳ) = 0 from
            (QuotientAddGroup.eq_zero_iff _).mpr (by simpa using hsm_mem), map_zero]
        refine (New.Variety.eq_zero_iff_factors_zero_section
          (A := 𝟙_ (Over (Spec (CommRingCat.of V)))) (B := y.groupScheme)
          (f := ψ_y (QuotientAddGroup.mk s_m) ≫ (((ψA A).mult : 𝓞 E) • 𝟙 y.groupScheme))).mp ?_
        rwa [New.ModuleObj.comp_smul, Category.comp_id, Nat.cast_smul_eq_nsmul]
      rw [← hmult_eq A, mul_smul]
      change a ≫ (p ^ fA A • ((ψA A).mult • 𝟙 y.groupScheme)) = 0
      rw [comp_nsmul, h_mult_kill, nsmul_zero]
    exact (hgA_tr A).comp_nsmul_id_eq_zero hx₀_rig hcard_unit (hpic A) h_a_kill B u hu
  obtain ⟨W_ker, hW_ne, hW_eq⟩ := carayol_arc_morita_exists_nonzero_ker L g z y hy_gen hx₀ w hp hdvd hcop
    hw_p hstar hw_not_neg φ_v hmax_v hφ_w hstar_unit hx₀_spec hker_ρk hb_ρk hα_unit
    h_tors0.choose_spec.2.1
    (fun c u_ad ↦ (h_tors0.choose_spec.2.2.1 c u_ad).symm)
    (fun q u_ad ↦ (h_tors0.choose_spec.2.2.2.1 q u_ad).symm) h_cartier
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
  let U : Submodule (New.ResField w) (Fin 2 → New.ResField w) := Submodule.span (New.ResField w) {v₀}
  have hU_ne : U ≠ ⊥ := mt (Submodule.eq_bot_iff _ |>.mp · v₀ (Submodule.subset_span (Set.mem_singleton v₀))) hv₀_ne
  have hU_le : U ≤ W_ker := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)
  have hbase (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      xA (A ⊔ U) ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 E) _) =
        xA A ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 E) _) := by
    have hs := carayolLevelCover_arc_base_compat L g z w hw_q_pf ρ₀_k hker_ρk h_el yA hyA_gen hx₀_spec
    rw [← hxA (A ⊔ U), ← hxA A]
    exact (hs (A ⊔ U)).trans (hs A).symm
  have hcomp_gen (B₁ B₂ : Submodule (New.ResField w) (Fin 2 → New.ResField w))
      (hBW : (carayolSplitSubmoduleEquiv w hw_q).symm B₁ ⊔ (carayolSplitSubmoduleEquiv w hw_q).symm U =
        (carayolSplitSubmoduleEquiv w hw_q).symm B₂ ⊔ (carayolSplitSubmoduleEquiv w hw_q).symm U) :
      ∃ ν : (xA B₁).groupScheme ⟶ (xA B₂).groupScheme,
        New.IsAdditive ν ∧ gA B₁ ≫ ν = (star β - (b₀ : 𝓞 E)) ^ (2 * f) • gA B₂ := by
    refine carayol_morita_twistedReduction_exists_comp_eq_smul L g z y hy_gen hx₀ qx₀ w hp hf hdvd hcop
      hw_p hβ_w hstar hw_q hw_not_neg φ_v hmax_v hφ_w hφ_st hstar_unit hx₀_spec hker_ρk hb_ρk hα_unit
      h_tors0.choose_spec.2.1 (fun c u_ad ↦ (h_tors0.choose_spec.2.2.1 c u_ad).symm)
      (fun q u_ad ↦ (h_tors0.choose_spec.2.2.2.1 q u_ad).symm) h_cartier
      W_ker hW_eq _ _ _ ((carayolSplitSubmoduleEquiv w hw_q).symm.monotone hU_le) hBW
      (hxA B₁) (hxA B₂) (qxA B₁) (qxA B₂)
      (by dsimp only [fA]; rw [hw_q_pf, ← pow_mul, mul_comm, carayolSplitSubmoduleEquiv_finrank_symm])
      (by dsimp only [fA]; rw [hw_q_pf, ← pow_mul, mul_comm, carayolSplitSubmoduleEquiv_finrank_symm])
      (ψA B₁) (ψA B₂) (gA B₁) (gA B₂) (hgA_tr B₁) (hgA_tr B₂) (hψ_quat B₂) (hkill B₁)
      (h_tors B₁).choose_spec.2.1 (hψA_comp B₁) fun v_w hv_w ↦ ?_
    have h0 : carayolMoritaSectionMapRaw d w φ_v v_w * (h_el B₂).val.val ∈ ℳ :=
      (carayol_moritaSectionMap_mul_mem_iff 𝒪 pkg.P_pel.α Q pkg.b hp hdvd hcop w hβ_w hstar hw_q
        hw_not_neg φ_v hφ_w ((carayolSplitSubmoduleEquiv w hw_q).symm B₂) v_w).mpr hv_w
    change ψ_y (QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w)) ≫ (ψA B₂).hom = 0
    rw [hψA_comp B₂, (QuotientAddGroup.eq_zero_iff _).mpr h0, map_zero]
  have hgA_pull (B : Submodule (New.ResField w) (Fin 2 → New.ResField w))
      (s_V : 𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y.groupScheme) :
      qx₀.pullSection s_V ≫ gA B = (qxA B).pullSection (s_V ≫ (ψA B).hom) :=
    (hgA_tr B).pullSection_comp s_V
  have hlev : ∀ A (j : (xA (A ⊔ U)).groupScheme ⟶ (xA A).groupScheme),
      New.IsAdditive j → gA (A ⊔ U) ≫ j = gA A →
      ∀ s_lev, (xA (A ⊔ U)).levelPoints s_lev ≫ j = (xA A).levelPoints s_lev := by
    intro A j _ hj s_lev
    have hψ_lev := carayol_polarizedIsogeny_preserves_levelPoints L hp hf hdvd hcop w hw_p hβ_w hstar
      φ_v hφ_w hφ_st ((carayolSplitSubmoduleEquiv w hw_q).symm A) h_pr h_pN hlie (ψA A)
      (hψA_comp A) h_tors0.choose_spec.2.1 (fun c u ↦ (h_tors0.choose_spec.2.2.1 c u).symm)
      (fun l ↦ h_tors0.choose_spec.2.2.2.2.1 l) (fun l ↦ (h_tors A).choose_spec.2.2.2.2.1 l)
      (fun i ↦ h_tors0.choose_spec.2.2.2.2.2.1 i) (fun i ↦ (h_tors A).choose_spec.2.2.2.2.2.1 i) s_lev
    have hψ_levU := carayol_polarizedIsogeny_preserves_levelPoints L hp hf hdvd hcop w hw_p hβ_w hstar
      φ_v hφ_w hφ_st ((carayolSplitSubmoduleEquiv w hw_q).symm (A ⊔ U)) h_pr h_pN hlie (ψA (A ⊔ U))
      (hψA_comp (A ⊔ U)) h_tors0.choose_spec.2.1 (fun c u ↦ (h_tors0.choose_spec.2.2.1 c u).symm)
      (fun l ↦ h_tors0.choose_spec.2.2.2.2.1 l) (fun l ↦ (h_tors (A ⊔ U)).choose_spec.2.2.2.2.1 l)
      (fun i ↦ h_tors0.choose_spec.2.2.2.2.2.1 i) (fun i ↦ (h_tors (A ⊔ U)).choose_spec.2.2.2.2.2.1 i) s_lev
    rw [← carayol_pullSection_levelPoints_gen (hxA (A ⊔ U)) s_lev, ← hψ_levU,
      ← hgA_pull (A ⊔ U) (y.levelPoints s_lev), Category.assoc, hj,
      hgA_pull A (y.levelPoints s_lev), hψ_lev, carayol_pullSection_levelPoints_gen (hxA A) s_lev]
  let QA : ∀ A, Fin ν → (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ (xA A).groupScheme) :=
    fun A i ↦ (qxA A).pullSection (QA_V A i)
  have hQA_ψ (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) (i : Fin ν) :
      QA_V ⊥ i ≫ (ψA A).hom = QA_V A i := by
    let bc_A := carayolPullbackMapBC (X := L.toThetaFamily) (hyA_gen A)
    let bc_bot := carayolPullbackMapBC (X := L.toThetaFamily) hy_gen
    have h_inj_A : Function.Injective bc_A.pullSection :=
      (bc_A.pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
    apply h_inj_A
    let u_0 := carayolCanonTorusIso hindef hindef.1 d g z (m_pt i)
    have hQA_bot : QA_V ⊥ i = (m₁ A).uniformisation.expMap u_0 := by
      have h_inj_bot : Function.Injective bc_bot.pullSection :=
        (bc_bot.pointEquiv.symm.bijective.comp New.bijective_restrict_genericPt).1
      apply h_inj_bot
      have h1 : bc_bot.pullSection (QA_V ⊥ i) =
          ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
              (L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := e₀) g z)))).pointEquiv
            (T := 𝟙_ _)).symm ((L.e_Y (g, carayolCanonZ hindef d (e₀ := e₀) g z)) u_0) := by
        have hP : ∀ (n : carayolSimilAdelic D d × UpperHalfPlane)
            (hn : New.ValuativeArc.genericPt (O := V) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n))
            (v_t : carayolTangentSpace F),
            ((carayolPullbackMapBC (X := L.toThetaFamily) hn).pullSection (QA_V ⊥ i) =
              ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
                  (L.G_Y.complexPts (L.hκ_Y.symm.mp n))).pointEquiv (T := 𝟙_ _)).symm (L.e_Y n v_t)) →
            ∀ {n' : carayolSimilAdelic D d × UpperHalfPlane}
              (hn' : New.ValuativeArc.genericPt (O := V) ≫ y = L.G_Y.complexPts (L.hκ_Y.symm.mp n'))
              {v_t' : carayolTangentSpace F}, n = n' → v_t = v_t' →
            (carayolPullbackMapBC (X := L.toThetaFamily) hn').pullSection (QA_V ⊥ i) =
              ((CarayolThetaObject.isGroupBaseChange (X := L.toThetaFamily)
                  (L.G_Y.complexPts (L.hκ_Y.symm.mp n'))).pointEquiv (T := 𝟙_ _)).symm (L.e_Y n' v_t') := by
          rintro n hn v_t H n' hn' v_t' rfl rfl; exact H
        exact hP _ (hyA_gen ⊥) _ (hQA_gen ⊥ i) hy_gen
          (by simp [carayolHeckeIsogElem]) (by simp [u_0, carayolHeckeIsogElem])
      exact h1.trans (hm₁_pull A u_0).symm
    rw [hQA_bot, hψ_exp A u_0, hm₂_pull A]
    have h_iso : carayolSimilTorusIso hindef hindef.1 d g (g * h_el A) 1 z u_0 =
        carayolCanonTorusIso hindef hindef.1 d (g * h_el A) z (m_pt i) := by
      dsimp only [u_0]
      rw [carayolSimilTorusIso_comp_canonTorusIso, carayolSimilActUHP_one, carayolCanonRightMul_one]
    rw [h_iso]; exact (hQA_gen A i).symm
  have hQA : ∀ A (j : (xA (A ⊔ U)).groupScheme ⟶ (xA A).groupScheme),
      New.IsAdditive j → gA (A ⊔ U) ≫ j = gA A → ∀ i : Fin ν, QA (A ⊔ U) i ≫ j = QA A i := by
    intro A j _ hj i
    dsimp only [QA]
    rw [← hQA_ψ (A ⊔ U) i, ← hgA_pull (A ⊔ U) (QA_V ⊥ i), Category.assoc, hj,
      hgA_pull A (QA_V ⊥ i), hQA_ψ A i]
  obtain ⟨hx_fac, hpt_fac⟩ := carayol_factorsThrough_sup_on_kugaSato hcop hcard_unit w U xA gA hrig hpic hbase
    hkill (fun A ↦ hcomp_gen A (A ⊔ U) (by rw [← carayolSplitSubmoduleEquiv_symm_sup,
      ← carayolSplitSubmoduleEquiv_symm_sup, sup_assoc, sup_idem]))
    (fun A ↦ hcomp_gen (A ⊔ U) A (by rw [← carayolSplitSubmoduleEquiv_symm_sup,
      ← carayolSplitSubmoduleEquiv_symm_sup, sup_assoc, sup_idem])) hlev QA hQA
  refine ⟨U, fun A ↦ (xA A).pointOf (QA A) ≫ (carayolKugaSatoIso L.G_Y L.toThetaFamily rfl ν).hom.left,
    hU_ne, fun A B hAB ↦ by simp only [hpt_fac hAB], fun A ↦ ?_⟩
  rw [← Category.assoc, carayolLevelCover_arc_pointOf_twist L ν π (fA A) p (yA A) (xA A) (hxA A) (qxA A) (QA_V A)]

end CoreArcFactorization

end Lib.HilbertGalois.Carayol
