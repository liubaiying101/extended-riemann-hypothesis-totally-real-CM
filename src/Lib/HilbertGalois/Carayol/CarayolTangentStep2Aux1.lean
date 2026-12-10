module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentLieChart
import Lib.HilbertGalois.Carayol.CarayolTangentUniform
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_m1_map_smul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (r : S₁) (A : Matrix (Fin g) (Fin g) S₁) :
    (r • A).map f = f r • A.map f := by ext i j; simp

private lemma carayol_m1_map_one {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) : (1 : Matrix (Fin g) (Fin g) S₁).map f = 1 := by
  ext i j; simp [Matrix.one_apply, apply_ite f]

private lemma carayol_m1_map_sub {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A - B).map f = A.map f - B.map f := by ext i j; simp

private lemma carayol_m1_map_mul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma carayol_m1_map_pow {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A : Matrix (Fin g) (Fin g) S₁) :
    (A ^ 2).map f = (A.map f) ^ 2 := by
  rw [pow_two, carayol_m1_map_mul, ← pow_two]

private lemma carayol_cm_proj_at {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {B_M : CommRingCat} {s_M : Spec B_M ⟶ M.left}
    {V_M : X.total.left.Opens} {z_M : Fin (carayolAbelianDim F) → Γ(X.total.left, V_M)}
    {mE_M : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    (hmE_lie : ∀ {C : CommRingCat} {t : Spec C ⟶ M.left} {φ : B_M ⟶ C}, Spec.map φ ≫ s_M = t →
      New.IsLieChart X.total t V_M z_M fun a ↦ (mE_M a).map φ)
    {x_C : Spec (CommRingCat.of ℂ) ⟶ M.left}
    (hx_over : x_C ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    {ψ : B_M ⟶ CommRingCat.of ℂ} (hψ : Spec.map ψ ≫ s_M = x_C)
    (z_C : UpperHalfPlane) {L_C : Submodule ℤ (carayolTangentSpace F)}
    [New.IsFullRankLattice L_C] (e_C : carayolTangentSpace F →+ (Over.mk x_C ⟶ X.total))
    (he_ker_C : ∀ u, e_C u = 0 ↔ u ∈ L_C)
    (he_smul_C : ∀ a u, a • e_C u = e_C (carayolCMActionFun τ₀ (fun _ ↦ -1) d z_C a u))
    (he_hol_C : New.HolomorphicAt (fun w ↦ (e_C w).left) 0) :
    let E := cmCompositum F d
    let β := carayolHalfInt F d
    let ρ_M : 𝓞 E →+* B_M := (Spec.preimage (s_M ≫ M.hom)).hom.comp
      (algebraMap (𝓞 E) (carayolGoodLocRing D d S_bad r N_T hw))
    let emb₀ : 𝓞 E →+* ℂ := (cmEmbAt F d τ₀).comp (algebraMap (𝓞 E) E)
    let mE_C := fun a ↦ (mE_M a).map ψ.hom
    ψ.hom.comp ρ_M = emb₀ ∧
    (∀ a : 𝓞 E, mE_C a * (mE_C (star β) - emb₀ β • 1) = emb₀ a • (mE_C (star β) - emb₀ β • 1)) ∧
    ((mE_C (star β) - emb₀ β • 1) ^ 2 = emb₀ (star β - β) • (mE_C (star β) - emb₀ β • 1)) ∧
    ∃ D_C : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ),
      ∀ a v, D_C (carayolCMActionFun τ₀ (fun _ ↦ -1) d z_C a v) = mE_C a *ᵥ D_C v := by
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  let ρ_X : 𝓞 E →+* carayolGoodLocRing D d S_bad r N_T hw := algebraMap (𝓞 E) _
  let ρ_M : 𝓞 E →+* B_M := (Spec.preimage (s_M ≫ M.hom)).hom.comp ρ_X
  let emb₀ : 𝓞 E →+* ℂ := (cmEmbAt F d τ₀).comp (algebraMap (𝓞 E) E)
  have hρC : ψ.hom.comp ρ_M = emb₀ := by
    have hcomp : ψ.hom.comp ρ_M = (Spec.preimage ((Spec.map ψ ≫ s_M) ≫ M.hom)).hom.comp ρ_X := by
      ext a; simp [ρ_M, ρ_X, Category.assoc]
    rw [hcomp, hψ, hx_over]; ext a
    simp only [RingHom.comp_apply, Spec.preimage_map, CommRingCat.hom_ofHom]; rfl
  obtain ⟨u_C, hu_exp, -⟩ := carayol_exists_uniformisation X x_C e_C he_ker_C he_hol_C
  let Fcm_C (a : 𝓞 E) : carayolTangentSpace F →L[ℂ] carayolTangentSpace F :=
    LinearMap.toContinuousLinearMap
      { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z_C a
        map_add' := fun u v ↦ by ext τ' i j; simp [carayolCMActionFun_apply_eq, mul_add]
        map_smul' := fun r u ↦ by ext τ' i j; simp [carayolCMActionFun_apply_eq]; ring_nf }
  have hF_C (a : 𝓞 E) (w : carayolTangentSpace F) : u_C.expMap (Fcm_C a w) = a • u_C.expMap w := by
    let xC_obj : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := x_C
    let ptEq := xC_obj.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    have h_exp (v : carayolTangentSpace F) : ptEq (u_C.expMap v) = e_C v := by
      have hv := DFunLike.congr_fun hu_exp v
      change u_C.expMap v = ptEq.symm (e_C v) at hv
      erw [hv, ptEq.apply_symm_apply]
    apply ptEq.injective
    rw [h_exp (Fcm_C a w), map_smul, h_exp w]
    exact (he_smul_C a w).symm
  obtain ⟨D_C, hD_C⟩ := carayol_chartLinearEquiv u_C hF_C (hmE_lie hψ)
  obtain ⟨h_im, h_sq, -⟩ := carayolCMActionFun_beta_proj_props τ₀ d z_C
  have h_mat_eq {A B : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) ℂ}
      (h_vec : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
    ext i j; simpa [Matrix.mulVec_single_one] using congrFun (h_vec (Pi.single j 1)) i
  have h_sub_w (w : carayolTangentSpace F) :
      ((mE_M (star β)).map ψ.hom - emb₀ β • 1) *ᵥ D_C w = D_C (Fcm_C (star β) w - emb₀ β • w) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hD_C (star β) w, ← map_smul, ← map_sub]
  refine ⟨hρC, fun a ↦ h_mat_eq fun v ↦ ?_, h_mat_eq fun v ↦ ?_, D_C, hD_C⟩
  · obtain ⟨w, rfl⟩ := D_C.surjective v
    rw [← Matrix.mulVec_mulVec, h_sub_w, ← hD_C a, Matrix.smul_mulVec, h_sub_w, ← map_smul, h_im a w]
  · obtain ⟨w, rfl⟩ := D_C.surjective v
    rw [pow_two, ← Matrix.mulVec_mulVec, h_sub_w, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, ← hD_C (star β) _, ← map_smul, ← map_sub, Matrix.smul_mulVec, h_sub_w,
      ← map_smul, h_sq w]

structure CarayolStep2ProjData {D : QuatAlg F} (τ₀ : InfinitePlace F) {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    (ηn : Spec (CommRingCat.of ℂ) ⟶ M.left) (z : UpperHalfPlane)
    (k : Type) [Field k] (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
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
  hmD_add : ∀ q₁ q₂, mD_M (q₁ + q₂) = mD_M q₁ + mD_M q₂
  hmD_mul : ∀ q₁ q₂, mD_M (q₁ * q₂) = mD_M q₁ * mD_M q₂
  hmD_one : mD_M 1 = 1
  hmD_int : ∀ a : 𝓞 F, mD_M ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
    mE_M (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a)
  hcomm_M : ∀ a q, mE_M a * mD_M q = mD_M q * mE_M a
  hmE_add : ∀ a₁ a₂, mE_M (a₁ + a₂) = mE_M a₁ + mE_M a₂
  hmE_mul : ∀ a₁ a₂, mE_M (a₁ * a₂) = mE_M a₁ * mE_M a₂
  hmE_one : mE_M 1 = 1
  ρ_M : 𝓞 (cmCompositum F d) →+* B_M
  hρ_M_def : ρ_M = (Spec.preimage (s_M ≫ M.hom)).hom.comp
    (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))
  φ_η : B_M ⟶ CommRingCat.of ℂ
  hφ_η : Spec.map φ_η ≫ s_M = ηn
  D_η : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ)
  hD_η : ∀ a w, D_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z a w) = (mE_M a).map φ_η.hom *ᵥ D_η w
  φ_τ : B_M ⟶ CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))
  hφ_τ : Spec.map φ_τ ≫ s_M = τ_k
  φ_k : B_M ⟶ CommRingCat.of k
  hφ_k : Spec.map φ_k ≫ s_M = x₀_k
  hφ_k_eq : φ_k = φ_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom
  u_M : B_M
  hu_M : u_M * ρ_M (star (carayolHalfInt F d) - carayolHalfInt F d) = 1
  P_E_M : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M
  hP_E_M_def : P_E_M = u_M • (mE_M (star (carayolHalfInt F d)) - ρ_M (carayolHalfInt F d) • 1)
  hP_E_idem : P_E_M * P_E_M = P_E_M
  hmE_im_eig_M : ∀ a : 𝓞 (cmCompositum F d),
    mE_M a * (mE_M (star (carayolHalfInt F d)) - ρ_M (carayolHalfInt F d) • 1) =
      ρ_M a • (mE_M (star (carayolHalfInt F d)) - ρ_M (carayolHalfInt F d) • 1)
  h_finrank_PE_k : Module.finrank k (LinearMap.range (P_E_M.map φ_k.hom).mulVecLin) = 2

lemma carayol_step2_proj_setup {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    [AlgebraicGeometry.IsReduced M.left]
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    {ι : Type} [Finite ι] {η_i : ι → (Spec (CommRingCat.of ℂ) ⟶ M.left)}
    (hη_dense : New.IsDenseFamily η_i)
    (hη_over_i : ∀ i, η_i i ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (z_i : ι → UpperHalfPlane)
    {L_i : ι → Submodule ℤ (carayolTangentSpace F)} [∀ i, New.IsFullRankLattice (L_i i)]
    (e_i : ∀ i, carayolTangentSpace F →+ (Over.mk (η_i i) ⟶ X.total))
    (he_ker_i : ∀ i u, e_i i u = 0 ↔ u ∈ L_i i)
    (he_smul_i : ∀ i c u, c • e_i i u = e_i i (carayolCMActionFun τ₀ (fun _ ↦ -1) d (z_i i) c u))
    (he_hol_i : ∀ i, New.HolomorphicAt (fun w ↦ (e_i i w).left) 0)
    {v : Valuation ℂ NNReal} {α : Spec (CommRingCat.of v.valuationSubring) ⟶ M.left}
    {ηn : Spec (CommRingCat.of ℂ) ⟶ M.left} (hα : New.specMap v.valuationSubring.subtype ≫ α = ηn)
    (hη_over : ηn ≫ M.hom = Spec.map (CommRingCat.ofHom
      ((cmEmbAt F d τ₀).comp (carayolGoodLocRing D d S_bad r N_T hw).val)))
    (z : UpperHalfPlane) {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (e_η : carayolTangentSpace F →+ (Over.mk ηn ⟶ X.total))
    (he_ker : ∀ u, e_η u = 0 ↔ u ∈ L)
    (he_smul : ∀ c u, c • e_η u = e_η (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u))
    (he_hol_η : New.HolomorphicAt (fun w ↦ (e_η w).left) 0)
    (hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)
      (star (carayolHalfInt F d) - carayolHalfInt F d)))
    {k : Type} [Field k] (ι_k : IsLocalRing.ResidueField v.valuationSubring →+* k)
    (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
    (hx₀_k_eq : x₀_k = New.specMap ι_k ≫ New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))))
    (hred_k : New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ τ_k = x₀_k) :
    Nonempty (CarayolStep2ProjData τ₀ X ηn z k x₀_k τ_k) := by
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  let R := carayolGoodLocRing D d S_bad r N_T hw
  let ρ_X : 𝓞 E →+* R := algebraMap (𝓞 E) R
  let T_k := Fin 2 → k
  let R_τ := TrivSqZeroExt k (Module.Dual k T_k)
  let x₀_pt : M.left := α (IsLocalRing.closedPoint v.valuationSubring)
  let B_M : CommRingCat := M.left.presheaf.stalk x₀_pt
  let s_M : Spec B_M ⟶ M.left := M.left.fromSpecStalk x₀_pt
  obtain ⟨V_M, z_M, mE_M, mD_M, hmE_lie, hmD_act, hmD_add, hmD_mul, hmD_one, hmD_int,
    hcomm_M, hmE_add, hmE_mul, hmE_one⟩ := carayol_exists_lieChart_with_quatAct X s_M
  let ρ_M : 𝓞 E →+* B_M := (Spec.preimage (s_M ≫ M.hom)).hom.comp ρ_X
  have h_stalk_factor {A : Type} [CommRing A] [IsLocalRing A]
      (f : Spec (CommRingCat.of A) ⟶ M.left) (hf : f (IsLocalRing.closedPoint A) = x₀_pt) :
      ∃ φ : B_M ⟶ CommRingCat.of A, Spec.map φ ≫ s_M = f := by
    have h_aux (y : M.left) (hy : f (IsLocalRing.closedPoint A) = y) :
        ∃ φ : M.left.presheaf.stalk y ⟶ CommRingCat.of A,
          Spec.map φ ≫ M.left.fromSpecStalk y = f := by
      subst hy; exact ⟨Scheme.stalkClosedPointTo f, Scheme.Spec_stalkClosedPointTo_fromSpecStalk f⟩
    exact h_aux x₀_pt hf
  obtain ⟨φ_α, hφ_α⟩ := h_stalk_factor α rfl
  let φ_η : B_M ⟶ CommRingCat.of ℂ := φ_α ≫ CommRingCat.ofHom v.valuationSubring.subtype
  have hφ_η : Spec.map φ_η ≫ s_M = ηn := by rw [Spec.map_comp, Category.assoc, hφ_α, hα]
  have hx₀k_cl : x₀_k (IsLocalRing.closedPoint k) = x₀_pt := by
    rw [hx₀_k_eq]
    change α (New.specMap (IsLocalRing.residue v.valuationSubring)
      (New.specMap ι_k (IsLocalRing.closedPoint k))) = x₀_pt
    have h_ι : New.specMap ι_k (IsLocalRing.closedPoint k) =
        IsLocalRing.closedPoint (IsLocalRing.ResidueField v.valuationSubring) := Subsingleton.elim _ _
    have h_res : New.specMap (IsLocalRing.residue v.valuationSubring)
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField v.valuationSubring)) =
        IsLocalRing.closedPoint v.valuationSubring := PrimeSpectrum.ext <| by
      change Ideal.comap (IsLocalRing.residue v.valuationSubring)
          (IsLocalRing.maximalIdeal (IsLocalRing.ResidueField v.valuationSubring)) =
        IsLocalRing.maximalIdeal v.valuationSubring
      rw [IsLocalRing.maximalIdeal_eq_bot (R := IsLocalRing.ResidueField v.valuationSubring),
        ← RingHom.ker_eq_comap_bot, IsLocalRing.ker_residue]
    rw [h_ι, h_res]
  have hτk_cl : τ_k (IsLocalRing.closedPoint R_τ) = x₀_pt := by
    have h1 : New.Variety.sqZeroReduction k (Module.Dual k T_k)
        (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R_τ := PrimeSpectrum.ext <| by
      change Ideal.comap (TrivSqZeroExt.fstHom k k (Module.Dual k T_k)).toRingHom
          (IsLocalRing.maximalIdeal k) = IsLocalRing.maximalIdeal R_τ
      ext a
      rw [Ideal.mem_comap, IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst,
        isUnit_iff_ne_zero, not_not]; rfl
    rw [← h1]
    change (New.Variety.sqZeroReduction k (Module.Dual k T_k) ≫ τ_k) (IsLocalRing.closedPoint k) = x₀_pt
    rw [hred_k]; exact hx₀k_cl
  obtain ⟨φ_τ, hφ_τ⟩ := h_stalk_factor τ_k hτk_cl
  let φ_k : B_M ⟶ CommRingCat.of k :=
    φ_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Module.Dual k T_k)).toRingHom
  have hφ_k : Spec.map φ_k ≫ s_M = x₀_k := by rw [Spec.map_comp, Category.assoc, hφ_τ]; exact hred_k
  let emb₀ : 𝓞 E →+* ℂ := (cmEmbAt F d τ₀).comp (algebraMap (𝓞 E) E)
  have hmE_im_eig_M : ∀ a : 𝓞 E,
      mE_M a * (mE_M (star β) - ρ_M β • 1) = ρ_M a • (mE_M (star β) - ρ_M β • 1) := fun a ↦ by
    ext p q
    have h0 : (mE_M a * (mE_M (star β) - ρ_M β • 1) -
        ρ_M a • (mE_M (star β) - ρ_M β • 1)) p q = 0 := by
      apply New.stalk_eq_zero_of_forall_factor hη_dense
      intro i ψ hψ
      obtain ⟨hρC, h_im, -⟩ := carayol_cm_proj_at X hmE_lie (hη_over_i i) hψ
        (z_i i) (e_i i) (he_ker_i i) (he_smul_i i) (he_hol_i i)
      have hρC' (x : 𝓞 E) : ψ.hom (ρ_M x) = emb₀ x := RingHom.congr_fun hρC x
      have h_eq : (mE_M a * (mE_M (star β) - ρ_M β • 1) -
          ρ_M a • (mE_M (star β) - ρ_M β • 1)).map ψ.hom = 0 := by
        rw [carayol_m1_map_sub ψ.hom, carayol_m1_map_mul ψ.hom, carayol_m1_map_smul ψ.hom,
          carayol_m1_map_sub ψ.hom, carayol_m1_map_smul ψ.hom, carayol_m1_map_one ψ.hom,
          hρC' β, hρC' a]
        exact sub_eq_zero.mpr (h_im a)
      simpa using congrArg (fun M : Matrix _ _ ℂ ↦ M p q) h_eq
    exact sub_eq_zero.mp h0
  have hmE_sq_M : (mE_M (star β) - ρ_M β • 1) ^ 2 =
      ρ_M (star β - β) • (mE_M (star β) - ρ_M β • 1) := by
    ext p q
    let sqDiff := (mE_M (star β) - ρ_M β • 1) ^ 2 - ρ_M (star β - β) • (mE_M (star β) - ρ_M β • 1)
    have h0 : sqDiff p q = 0 := by
      apply New.stalk_eq_zero_of_forall_factor hη_dense
      intro i ψ hψ
      obtain ⟨hρC, -, h_sq, -⟩ := carayol_cm_proj_at X hmE_lie (hη_over_i i) hψ
        (z_i i) (e_i i) (he_ker_i i) (he_smul_i i) (he_hol_i i)
      have hρC' (x : 𝓞 E) : ψ.hom (ρ_M x) = emb₀ x := RingHom.congr_fun hρC x
      have h_eq : sqDiff.map ψ.hom = 0 := by
        dsimp only [sqDiff]
        rw [carayol_m1_map_sub ψ.hom, carayol_m1_map_pow ψ.hom, carayol_m1_map_sub ψ.hom,
          carayol_m1_map_smul ψ.hom, carayol_m1_map_one ψ.hom, carayol_m1_map_smul ψ.hom,
          carayol_m1_map_sub ψ.hom, carayol_m1_map_smul ψ.hom, carayol_m1_map_one ψ.hom,
          hρC' β, hρC' (star β - β)]
        exact sub_eq_zero.mpr h_sq
      simpa using congrArg (fun M : Matrix _ _ ℂ ↦ M p q) h_eq
    exact sub_eq_zero.mp h0
  let hstar_M : IsUnit (ρ_M (star β - β)) := hstar_unit.map (Spec.preimage (s_M ≫ M.hom)).hom
  let u_M : B_M := hstar_M.unit⁻¹.val
  have hu_M : u_M * ρ_M (star β - β) = 1 := hstar_M.val_inv_mul
  let P_E_M := u_M • (mE_M (star β) - ρ_M β • 1)
  have hP_E_idem : P_E_M * P_E_M = P_E_M := by
    dsimp only [P_E_M]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two (mE_M (star β) - ρ_M β • 1),
      hmE_sq_M, smul_smul, show u_M * u_M * ρ_M (star β - β) = u_M by rw [mul_assoc, hu_M, mul_one]]
  obtain ⟨hρC_η, -, -, D_η, hD_η⟩ :=
    carayol_cm_proj_at X hmE_lie hη_over hφ_η z e_η he_ker he_smul he_hol_η
  have h_finrank_PE_C : Module.finrank ℂ (LinearMap.range (P_E_M.map φ_η.hom).mulVecLin) = 2 := by
    obtain ⟨-, -, h_fin2⟩ := carayolCMActionFun_beta_proj_props τ₀ d z
    let P_op : carayolTangentSpace F →ₗ[ℂ] carayolTangentSpace F :=
      (emb₀ (star β - β))⁻¹ •
        ((LinearMap.toContinuousLinearMap
          { toFun := carayolCMActionFun τ₀ (fun _ ↦ -1) d z (star β)
            map_add' := fun u v ↦ by ext τ' i j; simp [carayolCMActionFun_apply_eq, mul_add]
            map_smul' := fun r u ↦ by ext τ' i j; simp [carayolCMActionFun_apply_eq]; ring_nf }).toLinearMap -
          emb₀ β • LinearMap.id)
    have hu_C : φ_η.hom u_M = (emb₀ (star β - β))⁻¹ := by
      have h1 : φ_η.hom u_M * φ_η.hom (ρ_M (star β - β)) = 1 := by rw [← map_mul, hu_M, map_one]
      have h2 : φ_η.hom (ρ_M (star β - β)) = emb₀ (star β - β) :=
        RingHom.congr_fun hρC_η (star β - β)
      rw [h2] at h1
      exact eq_inv_of_mul_eq_one_left h1
    have h_conj (v : carayolTangentSpace F) :
        (P_E_M.map φ_η.hom).mulVecLin (D_η v) = D_η (P_op v) := by
      change (P_E_M.map φ_η.hom) *ᵥ D_η v = D_η (P_op v)
      have hρC_η' (x : 𝓞 E) : φ_η.hom (ρ_M x) = emb₀ x := RingHom.congr_fun hρC_η x
      dsimp only [P_E_M, P_op]
      rw [carayol_m1_map_smul φ_η.hom, carayol_m1_map_sub φ_η.hom, carayol_m1_map_smul φ_η.hom,
        carayol_m1_map_one φ_η.hom, hu_C, hρC_η' β, Matrix.smul_mulVec, Matrix.sub_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, D_η.map_smul]
      congr 1; rw [map_sub, D_η.map_smul]; congr 1; exact (hD_η (star β) v).symm
    have h_range_eq : LinearMap.range (P_E_M.map φ_η.hom).mulVecLin =
        (LinearMap.range P_op).map D_η.toLinearMap := by
      ext y; constructor
      · rintro ⟨x, rfl⟩; obtain ⟨v, rfl⟩ := D_η.surjective x; exact ⟨P_op v, ⟨v, rfl⟩, (h_conj v).symm⟩
      · rintro ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨D_η v, h_conj v⟩
    rw [h_range_eq, ← (D_η.submoduleMap (LinearMap.range P_op)).finrank_eq]; exact h_fin2
  have h_finrank_PE_k : Module.finrank k (LinearMap.range (P_E_M.map φ_k.hom).mulVecLin) = 2 := by
    have hB := carayol_idem_finrank_eq_of_ringHom φ_η.hom hP_E_idem
    have hk := carayol_idem_finrank_eq_of_ringHom φ_k.hom hP_E_idem
    change Module.finrank ℂ _ = _ at hB; change Module.finrank k _ = _ at hk
    rw [hk, ← hB, h_finrank_PE_C]
  exact ⟨⟨B_M, inferInstance, s_M, V_M, z_M, mE_M, mD_M, hmE_lie, hmD_act,
    hmD_add, hmD_mul, hmD_one, hmD_int, hcomm_M, hmE_add, hmE_mul, hmE_one, ρ_M, rfl,
    φ_η, hφ_η, D_η, hD_η, φ_τ, hφ_τ, φ_k, hφ_k, rfl, u_M, hu_M, P_E_M, rfl,
    hP_E_idem, hmE_im_eig_M, h_finrank_PE_k⟩⟩

end Lib.HilbertGalois.Carayol
