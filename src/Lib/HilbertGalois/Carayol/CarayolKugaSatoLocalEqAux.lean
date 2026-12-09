module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoHeckeElem
public import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTors
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux0
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux1
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAuxBase
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAuxKill
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAuxRow
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqTorsKer
import Lib.HilbertGalois.Carayol.CarayolSimilNormOne
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation

/-!
# Morita Twisted-Reduction Factoring

Proves `carayol_morita_twistedReduction_exists_comp_eq_smul`:
for any two subspaces `A₁, A₂ ≤ (ResField (w.below F))²` with `A₁ ⊔ W_x = A₂ ⊔ W_x`
(`W_x ≤ ker red`), there exists an additive morphism `ν` with
`g₁ ≫ ν = (star (carayolHalfInt F d) - b₀) ^ (2 * f) • g₂`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped NumberField ComplexOrder DualNumber Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section MoritaTwistedReduction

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

/-- **Morita Twisted-Reduction Factoring on `L.toThetaFamily`**:
whenever `A₁ ⊔ W_x = A₂ ⊔ W_x` with `W_x ≤ ker red`, `g₁ ≫ ν = (star β - b₀) ^ (2 * f) • g₂`. -/
theorem carayol_morita_twistedReduction_exists_comp_eq_smul
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {v : Valuation ℂ NNReal} (g : carayolSimilAdelic D d) (z : UpperHalfPlane) :
    letI := pkg.hfinJ; letI := pkg.hModI
    ∀ (y : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
      (_hy_gen : New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ y =
        L.G_Y.complexPts (L.hκ_Y.symm.mp (g, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) g z)))
      {x₀ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
      (hx₀ : New.specMap (IsLocalRing.residue v.valuationSubring) ≫ y = x₀)
      (qx₀ : New.IsGroupBaseChange (New.specMap (IsLocalRing.residue v.valuationSubring)) (y.pullbackMap hx₀))
      (w : New.FinPlace (cmCompositum F d)) {p f : ℕ} (hp : p.Prime) [Fact p.Prime] (_hf : 1 ≤ f)
      [CharP (ResidueField v.valuationSubring) p] [IsAlgClosed (ResidueField v.valuationSubring)]
      {b₀ : ℤ}
      (hdvd : (p : 𝓞 (cmCompositum F d)) ∣
        (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d))) *
          (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (hcop : IsCoprime (carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)))
        (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))))
      (_hw_p : (p : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      (_hβ_w : carayolHalfInt F d - (b₀ : 𝓞 (cmCompositum F d)) ∈ w.asIdeal)
      (hstar : star w ≠ w) (hw_q : w.q = (w.below F).q)
      (hw_not_neg : w ∉ carayolSplitNegHalf (F := F) d Q pkg.b)
      (φ_v : D.atFinPlace (w.below F) ≃ₐ[New.LocField (w.below F)]
        Matrix (Fin 2) (Fin 2) (New.LocField (w.below F)))
      (_hmax_v : ∀ x : D.atFinPlace (w.below F), x ∈ D.localOrder 𝒪 (w.below F) ↔
        ∃ M : Matrix (Fin 2) (Fin 2) (New.LocInt (w.below F)),
          M.map (algebraMap (New.LocInt (w.below F)) (New.LocField (w.below F))) = φ_v x)
      (hφ_w : ∀ z : carayolLocalAlg D (cmCompositum F d) w,
        z ∈ localCarayolOrder 𝒪 d w ↔ ∀ i j : Fin 2, carayolSplitMatIso (F := F) (D := D) d w φ_v z i j ∈ New.LocInt w)
      (_hφ_st : ∀ z : carayolLocalAlg D (cmCompositum F d) (star w),
        z ∈ localCarayolOrder 𝒪 d (star w) ↔ ∀ i j : Fin 2,
          carayolSplitMatIso (F := F) (D := D) d (star w) ((star_place_below_eq w).symm ▸ φ_v) z i j ∈ New.LocInt (star w))
      (_hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad pkg.r
        (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) pkg.hw)
        (star (carayolHalfInt F d) - carayolHalfInt F d)))
      {ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring}
      (_hx₀_base : (Spec.preimage (x₀ ≫ L.G_Y.base.hom ≫
        New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))).hom = ρ₀_k)
      (_hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
      (_hb_ρk : ρ₀_k (carayolHalfInt F d - b₀) = 0)
      (_hα_unit : ∀ w' : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w'.asIdeal) →
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ pkg.P_pel.α.val) ∈ localCarayolOrder 𝒪 d w' ∧
        carayolEvalAtE D _ w' (carayolDiagEmbE D _ (pkg.P_pel.α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w')
      {ψ_y : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶
          CarayolThetaObject.groupScheme (X := L.toThetaFamily) y)}
      (_hψ_y_inj : Function.Injective ψ_y)
      (_hψ_y_cm : ∀ (c : 𝓞 (cmCompositum F d)) u,
        ψ_y (QuotientAddGroup.mk (carayolCMInclAdelic D (cmCompositum F d)
          (algebraMap (cmCompositum F d) (New.𝔸f (cmCompositum F d)) (c : cmCompositum F d)) * u)) =
          c • ψ_y (QuotientAddGroup.mk u))
      (_hψ_y_quat : ∀ (q : 𝒪.carrier) u,
        ψ_y (QuotientAddGroup.mk (carayolDiagEmbE D (cmCompositum F d) (quatMap (algebraMap F _) q.val) * u)) =
          ψ_y (QuotientAddGroup.mk u) ≫ CarayolThetaObject.quatAct y q)
      (_h_cartier :
        ∀ {A' : Over (Spec (CommRingCat.of v.valuationSubring))} [New.IsAbelianScheme A']
          (ψ : y.groupScheme ⟶ A') [New.IsIsogeny ψ]
          (φ : y.groupScheme ⟶ y.groupScheme) [New.IsAdditive φ]
          {Z : Scheme} {i : Z ⟶ y.groupScheme.left} [IsClosedImmersion i],
          (∀ m, ψ_y m ≫ ψ = 0 → ∃ l : Spec (CommRingCat.of v.valuationSubring) ⟶ Z, l ≫ i = (ψ_y m ≫ φ).left) →
          ∀ {W : Over (Spec (CommRingCat.of v.valuationSubring))} (w' : W ⟶ y.groupScheme),
            w' ≫ ψ = 0 → ∃ l : W.left ⟶ Z, l ≫ i = (w' ≫ φ).left)
      (W_ker : Submodule (New.ResField w) (Fin 2 → New.ResField w))
      (_hW_ker_eq : ∀ v_w : Fin 2 → New.ResField w, v_w ∈ W_ker ↔
        toUnit ((Over.map (New.specMap (IsLocalRing.residue v.valuationSubring))).obj
          (New.specOver (ResidueField v.valuationSubring) (ResidueField v.valuationSubring))) ≫
            ψ_y (carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w) = 0)
      (A₁ A₂ W_x : Submodule (New.ResField (w.below F)) (Fin 2 → New.ResField (w.below F)))
      (_hW_sub : W_x ≤ (carayolSplitSubmoduleEquiv w hw_q).symm W_ker)
      (_hAW : A₁ ⊔ W_x = A₂ ⊔ W_x)
      {y₁ y₂ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring))}
      {x₁ x₂ : CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of (ResidueField v.valuationSubring)))}
      {f₁ f₂ : ℕ}
      (hx₁ : New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
        (IsLocalRing.residue v.valuationSubring)) ≫ y₁ = x₁)
      (hx₂ : New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₂).comp
        (IsLocalRing.residue v.valuationSubring)) ≫ y₂ = x₂)
      (qx₁ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₁).comp
          (IsLocalRing.residue v.valuationSubring))) (y₁.pullbackMap hx₁))
      (qx₂ : New.IsGroupBaseChange (New.specMap ((iterateFrobenius (ResidueField v.valuationSubring) p f₂).comp
          (IsLocalRing.residue v.valuationSubring))) (y₂.pullbackMap hx₂))
      (_h_dim₁ : p ^ f₁ = w.q ^ (2 - Module.finrank (New.ResField (w.below F)) A₁))
      (_h_dim₂ : p ^ f₂ = w.q ^ (2 - Module.finrank (New.ResField (w.below F)) A₂))
      (ψ₁ : CarayolPolarizedIsogeny (X := L.toThetaFamily) y y₁)
      (ψ₂ : CarayolPolarizedIsogeny (X := L.toThetaFamily) y y₂)
      (g₁ : x₀.groupScheme ⟶ x₁.groupScheme) (g₂ : x₀.groupScheme ⟶ x₂.groupScheme)
      [New.IsIsogeny g₁]
      (_hg₁ : CarayolTwistedReduction qx₀ qx₁ ψ₁.hom g₁)
      (_hg₂ : CarayolTwistedReduction qx₀ qx₂ ψ₂.hom g₂)
      (_hψ₂_quat : ∀ q : 𝒪.carrier,
        CarayolThetaObject.quatAct y q ≫ ψ₂.hom = ψ₂.hom ≫ CarayolThetaObject.quatAct y₂ q)
      (_hkill₁ : ∀ (B : Type) [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
        [Algebra (ResidueField v.valuationSubring) B]
        (u : New.specOver (ResidueField v.valuationSubring) B ⟶ x₀.groupScheme),
        u ≫ g₁ = 0 → u ≫ (p ^ (2 * f) • 𝟙 x₀.groupScheme) = 0)
      {ψ_y₁ : (carayolAdelicAlg D (cmCompositum F d) ⧸ carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b) →+
        (𝟙_ (Over (Spec (CommRingCat.of v.valuationSubring))) ⟶
          CarayolThetaObject.groupScheme (X := L.toThetaFamily) y₁)}
      (_hψ_y₁_inj : Function.Injective ψ_y₁)
      (_hψ₁_comp : ∀ u, ψ_y (QuotientAddGroup.mk u) ≫ ψ₁.hom =
        ψ_y₁ (QuotientAddGroup.mk (u * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val)))
      (_hψ₂_kill : ∀ v_w ∈ carayolSplitSubmoduleEquiv w hw_q A₂,
        ψ_y (carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w) ≫ ψ₂.hom = 0),
    ∃ ν : x₁.groupScheme ⟶ x₂.groupScheme,
      New.IsAdditive ν ∧ g₁ ≫ ν = (star (carayolHalfInt F d) - (b₀ : 𝓞 (cmCompositum F d))) ^ (2 * f) • g₂ := by
  intro y hy_gen x₀ hx₀ qx₀ w p f hp _ hf _ _ b₀ hdvd hcop hw_p hβ_w hstar hw_q hw_not_neg φ_v
    hmax_v hφ_w hφ_st hstar_unit ρ₀_k hx₀_base hker_ρk hb_ρk hα_unit ψ_y hψ_y_inj hψ_y_cm
    hψ_y_quat h_cartier W_ker hW_ker_eq A₁ A₂ W_x hW_sub hAW y₁ y₂ x₁ x₂ f₁ f₂ hx₁ hx₂ qx₁ qx₂
    h_dim₁ h_dim₂ ψ₁ ψ₂ g₁ g₂ _ hg₁ hg₂ hψ₂_quat hkill₁ ψ_y₁ hψ_y₁_inj hψ₁_comp hψ₂_kill
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let V := v.valuationSubring; let k := ResidueField V; let π := IsLocalRing.residue V
  let E := cmCompositum F d; let β := carayolHalfInt F d; let ℳ := carayolSelfDualAdelicLat 𝒪 d pkg.P_pel.α Q pkg.b
  let σ_w := carayolMoritaSectionMap 𝒪 d pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w
  have hσ_inj := carayolMoritaSectionMap_injective pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w
  let u_v := w.below F
  have hu_p : (p : 𝓞 F) ∈ u_v.asIdeal := by simpa [u_v, New.FinPlace.mem_comap] using hw_p
  obtain ⟨K, e_u, e_J, hK_ge, he_sum, heJ, heu_nmem, heu_mul, hpN_mem⟩ :=
    carayol_prime_pow_idem_split u_v hp (by omega : 1 ≤ 2 * f) hu_p
  have hK_pos : 1 ≤ K := (by omega : 1 ≤ 2 * f).trans hK_ge
  obtain ⟨U_K, hU_q11, hU_q12, -, -⟩ := exists_carayol_localMatrixUnitsPow 𝒪 u_v hK_pos φ_v hmax_v
  have h_row_mat (q : 𝒪.carrier) (idx : Fin 2)
      (hq : ∀ r c : Fin 2, Valued.v (φ_v (quatMap (algebraMap F (New.LocField u_v)) q.val) r c -
        (if r = 0 ∧ c = idx then 1 else 0)) < 1) :
      ∀ r c : Fin 2, Valued.v (carayolSplitMatIso d w φ_v
        (carayolEvalAtE D E w (carayolDiagEmbE D E (quatMap (algebraMap F E) q.val))) r c -
        if r = 0 ∧ c = idx then 1 else 0) < 1 := fun r c ↦ by
    rw [diagEmb_quatMap_evalAt, carayolSplitMatIso_localQuatIncl, Matrix.map_apply,
      show (if r = 0 ∧ c = idx then (1 : New.LocField w) else 0) =
        carayolLocFieldIncl d w (if r = 0 ∧ c = idx then 1 else 0) by split_ifs <;> simp,
      ← map_sub, v_carayolLocFieldIncl_of_isSplit hstar]
    exact hq r c
  have hq₁₁ := h_row_mat U_K.q₁₁ 0 hU_q11
  have hq₁₂ := h_row_mat U_K.q₁₂ 1 hU_q12
  obtain ⟨⟨L_Y, hL_Y⟩, hetale⟩ := carayolLevelCover_base_isLieLine L g z y hy_gen hx₀ w
    hK_pos (U_K.toLocalMatrixUnits hK_pos) hx₀_base hker_ρk hb_ρk hstar_unit
  have h_I_ker : ∀ a ∈ u_v.asIdeal ^ K, ρ₀_k (algebraMap (𝓞 F) (𝓞 E) a) = 0 := fun a ha ↦ by
    rw [← RingHom.mem_ker, hker_ρk]
    exact (New.FinPlace.mem_comap (f := algebraMap F E)).mp (Ideal.pow_le_self (by omega : K ≠ 0) ha)
  have _ : New.IsIsogeny (((p : 𝓞 E) ^ (2 * f)) • 𝟙 y.groupScheme) := carayol_isIsogeny_smul_id y (by simp [hp.ne_zero])
  have _ : New.IsIsogeny (((p : 𝓞 E) ^ K) • 𝟙 y.groupScheme) := carayol_isIsogeny_smul_id y (by simp [hp.ne_zero])
  have hq_add (q₁ q₂ : 𝒪.carrier) : y.quatAct (q₁ + q₂) = y.quatAct q₁ + y.quatAct q₂ :=
    y.isGroupBaseChange.pointEquiv.injective (by
      rw [← Category.id_comp (y.quatAct (q₁ + q₂)), y.pointEquiv_quatAct, L.toThetaFamily.quatAct_add,
        New.comp_add, map_add, ← Category.id_comp (y.quatAct q₁), y.pointEquiv_quatAct,
        ← Category.id_comp (y.quatAct q₂), y.pointEquiv_quatAct])
  have hq_sub (q₁ q₂ : 𝒪.carrier) : y.quatAct (q₁ - q₂) = y.quatAct q₁ - y.quatAct q₂ :=
    eq_sub_of_add_eq (by rw [← hq_add, sub_add_cancel])
  have hq_mul (q₁ q₂ : 𝒪.carrier) : y.quatAct (q₁ * q₂) = y.quatAct q₂ ≫ y.quatAct q₁ :=
    y.isGroupBaseChange.pointEquiv.injective (by rw [← Category.id_comp (y.quatAct (q₁ * q₂)),
      y.pointEquiv_quatAct, L.toThetaFamily.quatAct_mul, ← Category.assoc,
      ← y.pointEquiv_quatAct, ← y.pointEquiv_quatAct, Category.id_comp])
  have hq_one : y.quatAct 1 = 𝟙 y.groupScheme := y.isGroupBaseChange.pointEquiv.injective (by
    rw [← Category.id_comp (y.quatAct 1), y.pointEquiv_quatAct, L.toThetaFamily.quatAct_one, Category.comp_id])
  have hq_int (a : 𝓞 F) : y.quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      algebraMap (𝓞 F) (𝓞 E) a • 𝟙 y.groupScheme := y.isGroupBaseChange.pointEquiv.injective (by
    rw [← Category.id_comp (y.quatAct _), y.pointEquiv_quatAct, L.toThetaFamily.quatAct_int,
      New.ModuleObj.comp_smul, Category.comp_id, map_smul])
  obtain ⟨S₁, _, _, _, _, ι₁, hι₁_mono, _, hι₁_univ⟩ := carayol_morita_pow_direct_summand
    (A := y.groupScheme) U_K (hdvd := hdvd) (hcop := hcop) (he_sum := he_sum) (heJ := heJ)
    (heu_mul := heu_mul) (hpN_mem := hpN_mem) (y.quatAct)
    (fun q ↦ CarayolThetaObject.quatAct_isLinear y q) hq_add hq_mul hq_int
  have _ : Module.Finite V S₁ := inferInstance; have _ : Module.Flat V S₁ := inferInstance
  have h_sup_w := carayolSplitSubmoduleEquiv_sup_ker w hw_q W_ker A₁ A₂ W_x hW_sub hAW
  have hσ_mem (v_w : Fin 2 → New.ResField w) :
      (β - (b₀ : 𝓞 E)) ^ (2 * f) • ψ_y (σ_w v_w) = 0 ∧
      (∀ a ∈ u_v.asIdeal ^ K, algebraMap (𝓞 F) (𝓞 E) a • ψ_y (σ_w v_w) = 0) ∧
      ψ_y (σ_w v_w) ≫ CarayolThetaObject.quatAct y U_K.q₁₁ = ψ_y (σ_w v_w) := by
    refine ⟨?_, fun a ha ↦ ?_, ?_⟩
    · have h0 := congrArg ψ_y ((QuotientAddGroup.eq_zero_iff _).mpr
        (carayolMoritaSectionMap_ann_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w
          ((β - (b₀ : 𝓞 E)) ^ (2 * f))
          (Ideal.pow_le_self (by omega : 2 * f ≠ 0) (Ideal.pow_mem_pow hβ_w (2 * f)))))
      rw [map_zero, hψ_y_cm] at h0; exact h0
    · have h0 := congrArg ψ_y ((QuotientAddGroup.eq_zero_iff _).mpr
        (carayolMoritaSectionMap_ann_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w v_w
          (algebraMap (𝓞 F) (𝓞 E) a)
          ((New.FinPlace.mem_comap (f := algebraMap F E)).mp (Ideal.pow_le_self (by omega : K ≠ 0) ha))))
      rw [map_zero, hψ_y_cm] at h0; exact h0
    · change ψ_y (QuotientAddGroup.mk (carayolMoritaSectionMapRaw d w φ_v v_w)) ≫ y.quatAct U_K.q₁₁ = _
      rw [← hψ_y_quat U_K.q₁₁]
      dsimp only [carayolMoritaSectionMapRaw]
      rw [carayolMoritaSectionMap_q11_raw 𝒪 pkg.P_pel.α Q pkg.b w hw_not_neg φ_v hφ_w hq₁₁]
  have _ := hg₂.isLinear
  refine New.Variety.exists_isAdditive_comp_eq_of_isIsogeny g₁
    ((star β - (b₀ : 𝓞 E)) ^ (2 * f) • g₂) fun B _ _ _ _ _ u hu ↦ ?_
  let _ : Algebra.IsAlgebraic k (IsLocalRing.ResidueField B) := Algebra.IsAlgebraic.of_finite k _
  let res_k : IsLocalRing.ResidueField B →ₐ[k] k := IsAlgClosed.lift
  let res : B →ₐ[k] k := res_k.comp { toRingHom := IsLocalRing.residue B, commutes' := fun _ ↦ rfl }
  have hB_charP : (p : B) = 0 := New.Variety.natCast_eq_zero_of_over_charP (l := p) (New.specOver k B).hom
  have hu_pN : ((p : 𝓞 E) ^ (2 * f)) • u = 0 := by
    have h := hkill₁ B u hu
    rw [← Nat.cast_smul_eq_nsmul (𝓞 E) _ (𝟙 _), New.ModuleObj.comp_smul, Category.comp_id] at h
    simpa only [Nat.cast_pow] using h
  let a_u := qx₀.pointEquiv u
  have hau_pN : ((p : 𝓞 E) ^ (2 * f)) • a_u = 0 := by rw [← map_smul, hu_pN, map_zero]
  let u_st : New.specOver k B ⟶ x₀.groupScheme := (star β - (b₀ : 𝓞 E)) ^ (2 * f) • u
  let z_arc := qx₀.pointEquiv u_st; let z_u := algebraMap (𝓞 F) (𝓞 E) e_u • z_arc
  have hu_J_zero : algebraMap (𝓞 F) (𝓞 E) e_J • u_st = 0 :=
    carayol_morita_kill_away_component L y hx₀ qx₀ w hp hf hdvd hcop hw_p hβ_w hstar hw_q
      hw_not_neg φ_v hφ_w hφ_st hK_pos hK_ge heu_nmem heJ heu_mul hq₁₁ hq₁₂ hker_ρk hα_unit
      hψ_y_cm h_cartier A₁ hx₁ qx₁ ψ₁ g₁ hg₁ hkill₁ hψ_y₁_inj hψ₁_comp hetale u hu
  have hz_eq_zu : z_arc = z_u := by
    have h1 : (1 : 𝓞 E) • z_arc = algebraMap (𝓞 F) (𝓞 E) e_u • z_arc + algebraMap (𝓞 F) (𝓞 E) e_J • z_arc := by
      rw [← add_smul, ← map_add, he_sum, map_one]
    have hzJ : algebraMap (𝓞 F) (𝓞 E) e_J • z_arc = 0 := by
      dsimp only [z_arc]; rw [← map_smul, hu_J_zero, map_zero]
    rw [one_smul] at h1; rw [h1, hzJ, add_zero]
  have hz_u_I (a : 𝓞 F) (ha : a ∈ u_v.asIdeal ^ K) : algebraMap (𝓞 F) (𝓞 E) a • z_u = 0 := by
    obtain ⟨k_a, hk_a⟩ := heu_mul a ha
    have hk_E : algebraMap (𝓞 F) (𝓞 E) a * algebraMap (𝓞 F) (𝓞 E) e_u =
        (p : 𝓞 E) ^ (2 * f) * algebraMap (𝓞 F) (𝓞 E) k_a := by
      rw [← map_mul, mul_comm a, hk_a, map_mul, map_pow, map_natCast]
    have hp_comm : (p : 𝓞 E) ^ (2 * f) • z_arc = (star β - (b₀ : 𝓞 E)) ^ (2 * f) • ((p : 𝓞 E) ^ (2 * f) • a_u) := by
      dsimp only [z_arc, u_st, a_u]; rw [← map_smul, ← map_smul, smul_smul, mul_comm ((p : 𝓞 E) ^ (2 * f)), ← smul_smul, map_smul]
    rw [smul_smul, hk_E, mul_comm ((p : 𝓞 E) ^ (2 * f)), mul_smul, hp_comm, hau_pN, smul_zero, smul_zero]
  have hz_u_kill_q {q_err : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 (u_v.asIdeal ^ K) q_err) :
      z_u ≫ CarayolThetaObject.quatAct y q_err = 0 :=
    comp_quatAct_eq_zero_of_memQuatOrderIdeal_ideal (y.quatAct) (CarayolThetaObject.quatAct_isLinear y)
      hq_add hq_mul hq_int hz_u_I hq
  have _ := ψ₁.isIsogeny; have _ := ψ₂.isIsogeny
  have hz_ann_row (q_op : 𝒪.carrier) (hq_id : z_u ≫ CarayolThetaObject.quatAct y q_op ≫
        CarayolThetaObject.quatAct y U_K.q₁₁ = z_u ≫ CarayolThetaObject.quatAct y q_op)
      (h_row : ∀ s_m, s_m * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val ∈ ℳ →
        ∃ v_w ∈ carayolSplitSubmoduleEquiv w hw_q A₁,
          QuotientAddGroup.mk (carayolDiagEmbE D E (quatMap (algebraMap F E) q_op.val) *
            (carayolCMInclAdelic D E (algebraMap E (New.𝔸f E) (((star β - (b₀ : 𝓞 E)) ^ (2 * f) : 𝓞 E) : E)) * s_m)) =
            σ_w v_w) :
      (carayolFrobeniusTwist π p f₂).app (New.specOver k B) ≫
        (z_u ≫ CarayolThetaObject.quatAct y q_op) ≫ ψ₂.hom = 0 :=
    carayol_morita_ann_row hp hf hdvd hcop w hβ_w hstar hw_q pkg.P_pel.α Q pkg.b hw_not_neg φ_v hφ_w
      ψ₁.hom ψ₂.hom hg₁ hker_ρk (CarayolThetaObject.quatAct_isLinear y U_K.q₁₁) hL_Y h_I_ker
      ι₁ hι₁_univ hψ_y_inj hψ_y_cm hψ_y_quat h_cartier W_ker hW_ker_eq h_sup_w h_dim₁ h_dim₂
      hψ_y₁_inj hψ₁_comp hψ₂_kill hσ_mem heu_mul res hu hau_pN q_op hq_id h_row
  have h_decomp : z_u = z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₁ +
      (z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₂) ≫ CarayolThetaObject.quatAct y U_K.q₂₁ := by
    have h1 := hz_u_kill_q U_K.sum_one; have h2 := hz_u_kill_q U_K.mul₂₁₁₂
    rw [hq_sub, hq_add, hq_one, AddGrpObj.comp_sub, AddMonObj.comp_add, Category.comp_id, sub_eq_zero] at h1
    rw [hq_sub, hq_mul, AddGrpObj.comp_sub, ← Category.assoc, sub_eq_zero] at h2
    exact h1.symm.trans (congrArg (_ + ·) h2.symm)
  have hid₁₁ : z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₁ ≫ CarayolThetaObject.quatAct y U_K.q₁₁ =
      z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₁ := by
    have h1 := hz_u_kill_q U_K.idem₁₁; rw [hq_sub, hq_mul, AddGrpObj.comp_sub, sub_eq_zero] at h1; simpa [Category.assoc] using h1
  have hid₁₂ : z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₂ ≫ CarayolThetaObject.quatAct y U_K.q₁₁ =
      z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₂ := by
    have h1 := hz_u_kill_q U_K.mul₁₁₁₂; rw [hq_sub, hq_mul, AddGrpObj.comp_sub, sub_eq_zero] at h1; simpa [Category.assoc] using h1
  refine qx₂.pointEquiv.map_eq_zero_iff.mp ?_
  rw [New.ModuleObj.comp_smul, ← hg₂.isLinear.smul_comp, hg₂.pointEquiv_comp]
  change (carayolFrobeniusTwist π p f₂).app (New.specOver k B) ≫ z_arc ≫ ψ₂.hom = 0
  have hrow₁ (s_m : carayolAdelicAlg D E)
      (hs_m : s_m * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val ∈ ℳ) :=
    (carayol_morita_ker_ann_and_rows 𝒪 pkg.P_pel.α Q pkg.b hp hf hdvd hcop w hw_p hβ_w hstar hw_q
      hw_not_neg φ_v hφ_w hφ_st A₁ hq₁₁ hq₁₂ pkg.P_pel.α_herm hα_unit hs_m).2.1
  have hrow₂ (s_m : carayolAdelicAlg D E)
      (hs_m : s_m * (carayolHeckeIsogElem (f := f) hp hdvd hcop w hstar φ_v A₁).val.val ∈ ℳ) :=
    (carayol_morita_ker_ann_and_rows 𝒪 pkg.P_pel.α Q pkg.b hp hf hdvd hcop w hw_p hβ_w hstar hw_q
      hw_not_neg φ_v hφ_w hφ_st A₁ hq₁₁ hq₁₂ pkg.P_pel.α_herm hα_unit hs_m).2.2
  have hz1 := hz_ann_row U_K.q₁₁ hid₁₁ hrow₁
  have hz2 := hz_ann_row U_K.q₁₂ hid₁₂ hrow₂
  have hz2' : (carayolFrobeniusTwist π p f₂).app (New.specOver k B) ≫
      ((z_u ≫ CarayolThetaObject.quatAct y U_K.q₁₂) ≫ CarayolThetaObject.quatAct y U_K.q₂₁) ≫ ψ₂.hom = 0 := by
    rw [Category.assoc (z_u ≫ y.quatAct U_K.q₁₂) (y.quatAct U_K.q₂₁) ψ₂.hom,
      hψ₂_quat U_K.q₂₁, ← Category.assoc (z_u ≫ y.quatAct U_K.q₁₂) ψ₂.hom,
      ← Category.assoc ((carayolFrobeniusTwist π p f₂).app (New.specOver k B))
        ((z_u ≫ y.quatAct U_K.q₁₂) ≫ ψ₂.hom), hz2, AddMonObj.zero_comp]
  rw [hz_eq_zu, h_decomp, AddMonObj.add_comp, AddMonObj.comp_add, hz1, hz2', add_zero]

end MoritaTwistedReduction

end Lib.HilbertGalois.Carayol
