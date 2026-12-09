module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

structure CarayolStep2Data {D : QuatAlg F} (τ₀ : InfinitePlace F) {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    (ηn : Spec (CommRingCat.of ℂ) ⟶ M.left)
    (z : UpperHalfPlane)
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
    (b : ℤ) (k : Type) [Field k]
    (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))))) where
  B_M : CommRingCat
  hB_M_local : IsLocalRing B_M
  s_M : Spec B_M ⟶ M.left
  V_M : X.total.left.Opens
  z_M : Fin (carayolAbelianDim F) → Γ(X.total.left, V_M)
  mE_M : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M
  mD_M : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M
  hmE_lie : ∀ {C : CommRingCat} {t : Spec C ⟶ M.left} {φ : B_M ⟶ C}, Spec.map φ ≫ s_M = t →
    New.IsLieChart X.total t V_M z_M fun a ↦ (mE_M a).map φ
  hmD_act : ∀ {C : CommRingCat} {t : Spec C ⟶ M.left} {φ : B_M ⟶ C}, Spec.map φ ≫ s_M = t →
    ∀ {C' : CommRingCat} {ψ : C ⟶ C'} [New.IsSqZeroExt ψ] {y : Over.mk t ⟶ X.total},
      New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
      New.tangentCoords z_M (y ≫ X.quatAct q) = (mD_M q).map φ *ᵥ New.tangentCoords z_M y
  φ_η : B_M ⟶ CommRingCat.of ℂ
  hφ_η : Spec.map φ_η ≫ s_M = ηn
  D_η : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ)
  hD_η : ∀ a w, D_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z a w) = (mE_M a).map φ_η.hom *ᵥ D_η w
  V_τ : τ_k.groupScheme.left.Opens
  z_τ : Fin (carayolAbelianDim F) → Γ(τ_k.groupScheme.left, V_τ)
  ρ_τ : 𝓞 (cmCompositum F d) →+* TrivSqZeroExt k (Module.Dual k (Fin 2 → k))
  hρ_τ_eq : ρ_τ = (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))).comp ρ₀_k
  k₁ : Fin (carayolAbelianDim F)
  ω₁ : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄,
    (Over.mk t ⟶ τ_k.groupScheme) → C
  hω₁_def : ∀ ⦃C : CommRingCat⦄
      ⦃t : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄
      (y : Over.mk t ⟶ τ_k.groupScheme),
    ω₁ y = New.tangentCoords z_τ
      (((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • y) ≫
        (Over.pullback τ_k).map (X.quatAct U.q₁₁)) k₁
  hω₁ : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄
      ⦃y : Over.mk t ⟶ τ_k.groupScheme⦄, New.IsInfinitesimal ψ y →
      (∀ a : 𝓞 (cmCompositum F d), ω₁ (a • y) = Spec.preimage t (ρ_τ a) * ω₁ y) ∧
      (ω₁ y = 0 → ω₁ (y ≫ (Over.pullback τ_k).map (X.quatAct U.q₁₂)) = 0 →
        (star (carayolHalfInt F d) - b) • y = 0) ∧
      (∀ ⦃y' : Over.mk t ⟶ τ_k.groupScheme⦄, New.IsInfinitesimal ψ y' →
        ω₁ (y + y') = ω₁ y + ω₁ y') ∧
      ψ (ω₁ y) = 0 ∧
      (∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄
        ⦃t₁ : Spec C₁ ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄
        (a : Over.mk t₁ ⟶ Over.mk t), a.left = Spec.map χ → ω₁ (a ≫ y) = χ (ω₁ y))
  h_u_kill_ω : ∀ ⦃C : CommRingCat⦄
      ⦃t : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄
      ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃y : Over.mk t ⟶ τ_k.groupScheme⦄, New.IsInfinitesimal ψ y →
      ∀ ⦃q : 𝒪.carrier⦄, MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q →
      ((star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))) • y) ≫
        (Over.pullback τ_k).map (X.quatAct q) = 0
  hω₁_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))⦄,
    New.tangentCoords z_τ (0 : Over.mk t ⟶ τ_k.groupScheme) = 0
  V_k : x₀_k.groupScheme.left.Opens
  z_k : Fin (carayolAbelianDim F) → Γ(x₀_k.groupScheme.left, V_k)
  mE_k : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  mD_k : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  hlie_k : New.IsLieChart x₀_k.groupScheme (𝟙 (Spec (CommRingCat.of k))) V_k z_k mE_k
  hmD_k_act : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of k ⟶ C⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of k)⦄,
    Spec.map φ ≫ 𝟙 _ = t → ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃y : Over.mk t ⟶ x₀_k.groupScheme⦄, New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
      New.tangentCoords z_k (y ≫ (Over.pullback x₀_k).map (X.quatAct q)) =
        (mD_k q).map φ *ᵥ New.tangentCoords z_k y
  h_in_k_eps : New.LandsIn (0 : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶
    x₀_k.groupScheme).left V_k
  X₁₀ : Fin (carayolAbelianDim F) → k
  ξ₁₀ : Fin (carayolAbelianDim F) → k
  hX₁₀_unit : IsUnit (X₁₀ k₁)
  h_mat_red : mD_k U.q₁₁ * mE_k (star (carayolHalfInt F d) - b) = Matrix.vecMulVec X₁₀ ξ₁₀
  y_L_pt : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀_k.groupScheme
  hy_L_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) y_L_pt
  hy_L_wE : ∀ a ∈ wE.asIdeal, a • y_L_pt = 0
  hy_L_q11 : y_L_pt ≫ (Over.pullback x₀_k).map (X.quatAct U.q₁₁) = y_L_pt
  hy_L_ne0 : y_L_pt ≠ 0
  hy_L_coords : New.tangentCoords z_k y_L_pt =
    fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ j)


end Lib.HilbertGalois.Carayol
