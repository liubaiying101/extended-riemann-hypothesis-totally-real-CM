module

public import Lib.HilbertGalois.Carayol.CarayolTangentStep2Data
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Lib.HilbertGalois.Carayol.CarayolTangentMoritaLog
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import Lib.HilbertGalois.Carayol.CarayolTangentStep2Aux1
import Lib.HilbertGalois.Carayol.CarayolTangentStep2Aux2
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_s2_map_zero {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) : (0 : Matrix (Fin g) (Fin g) S₁).map f = 0 := by ext i j; simp

private lemma carayol_s2_map_smul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (r : S₁) (A : Matrix (Fin g) (Fin g) S₁) :
    (r • A).map f = f r • A.map f := by ext i j; simp

private lemma carayol_s2_map_sub {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A - B).map f = A.map f - B.map f := by ext i j; simp

private lemma carayol_s2_map_mul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

lemma carayol_step2_rank_one_setup {D : QuatAlg F} {τ₀ : InfinitePlace F} {𝒪 : D.QuatOrder}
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
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
    (b : ℤ)
    (hstar_unit : IsUnit (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)
      (star (carayolHalfInt F d) - carayolHalfInt F d)))
    {k : Type} [Field k] (ι_k : IsLocalRing.ResidueField v.valuationSubring →+* k)
    (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
    (hx₀_k_eq : x₀_k = New.specMap ι_k ≫ New.specMap (IsLocalRing.residue v.valuationSubring) ≫ α)
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    (hx₀k_base_ring : (Spec.preimage (x₀_k ≫ (M.hom ≫ New.specMap
      (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))).hom = ρ₀_k)
    (hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal)
    (hb_ρk : ρ₀_k (carayolHalfInt F d - b) = 0)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))))
    (hred_k : New.Variety.sqZeroReduction k (Module.Dual k (Fin 2 → k)) ≫ τ_k = x₀_k)
    (hover_k : τ_k ≫ M.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ≫
      x₀_k ≫ M.hom) :
    Nonempty (CarayolStep2Data τ₀ X ηn z wE U b k x₀_k ρ₀_k τ_k) := by
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  let T_k := Fin 2 → k
  let R_τ := TrivSqZeroExt k (Module.Dual k T_k)
  let fst_k : R_τ →+* k := (TrivSqZeroExt.fstHom k k (Module.Dual k T_k)).toRingHom
  obtain ⟨P⟩ := carayol_step2_proj_setup X hη_dense hη_over_i z_i e_i he_ker_i he_smul_i he_hol_i
    hα hη_over z e_η he_ker he_smul he_hol_η hstar_unit ι_k x₀_k hx₀_k_eq τ_k hred_k
  have _ : IsLocalRing P.B_M := P.hB_M_local
  obtain ⟨Q⟩ := carayol_step2_morita_setup X wE U b x₀_k ρ₀_k hx₀k_base_ring hker_ρk hb_ρk τ_k hover_k
    P.hmD_add P.hmD_mul P.hmD_one P.hmD_int P.hcomm_M P.hmE_add P.hmE_mul P.hmE_one
    P.hφ_τ P.hφ_k_eq (P.hρ_M_def ▸ P.hu_M) (P.hρ_M_def ▸ P.hP_E_M_def) P.hP_E_idem
    (P.hρ_M_def ▸ P.hmE_im_eig_M) P.h_finrank_PE_k
  obtain ⟨hlie_τ, hmD_τ_act⟩ := carayol_isLieChart_pullback X P.hmE_lie P.hmD_act (x := τ_k) P.hφ_τ
  obtain ⟨hlie_k, hmD_k_act⟩ := carayol_isLieChart_pullback X P.hmE_lie P.hmD_act (x := x₀_k) P.hφ_k
  let V_τ := τ_k.toFamily.left ⁻¹ᵁ P.V_M
  let z_τ : Fin (carayolAbelianDim F) → Γ(τ_k.groupScheme.left, V_τ) :=
    fun i ↦ τ_k.toFamily.left.appLE P.V_M V_τ (le_refl _) (P.z_M i)
  let quatAct_τ : 𝒪.carrier → (τ_k.groupScheme ⟶ τ_k.groupScheme) :=
    fun q ↦ (Over.pullback τ_k).map (X.quatAct q)
  have hquat_τ := carayol_pullback_quatAct_laws X τ_k
  let ω₁ : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of R_τ)⦄,
      (Over.mk t ⟶ τ_k.groupScheme) → C :=
    fun ⦃_⦄ ⦃_⦄ y ↦ New.tangentCoords z_τ (((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ U.q₁₁) Q.k₁
  have hlie_τ' : New.IsLieChart τ_k.groupScheme (𝟙 (Spec (CommRingCat.of R_τ))) V_τ z_τ Q.mE_τ := by
    rw [show Q.mE_τ = fun a ↦ (P.mE_M a).map P.φ_τ.hom from funext Q.hmE_τ_def]
    exact hlie_τ
  have hmD_τ_act' : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of R_τ ⟶ C⦄
      ⦃t : Spec C ⟶ Spec (CommRingCat.of R_τ)⦄, Spec.map φ ≫ 𝟙 _ = t →
      ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ] ⦃y : Over.mk t ⟶ τ_k.groupScheme⦄,
        New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z_τ (y ≫ quatAct_τ q) = (Q.mD_τ q).map φ *ᵥ New.tangentCoords z_τ y :=
    fun ⦃_ _ _⦄ ht ⦃_ _⦄ _ ⦃_⦄ hy q ↦ by simpa only [Q.hmD_τ_def] using hmD_τ_act ht hy q
  have hω₁ := carayol_morita_lie_log_of (A := τ_k.groupScheme) U quatAct_τ hquat_τ.1 hquat_τ.2.1
    hquat_τ.2.2.1 hquat_τ.2.2.2.1 hquat_τ.2.2.2.2.1 Q.ρ_τ b Q.hb_τ Q.h_u_kill_τ (mD := Q.mD_τ) hlie_τ'
    hmD_τ_act' Q.hk₁_unit Q.heig₁_τ Q.hmE_im_eig_τ' Q.hrank₁_τ
  have h_u_kill_ω : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of R_τ)⦄
      ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃y : Over.mk t ⟶ τ_k.groupScheme⦄, New.IsInfinitesimal ψ y →
      ∀ ⦃q : 𝒪.carrier⦄, MemQuatOrderIdeal 𝒪 (wE.below F).asIdeal q →
      ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ q = 0 := by
    intro C t C' ψ _ y hy q hq
    let φ : CommRingCat.of R_τ ⟶ C := Spec.preimage t
    have ht : Spec.map φ ≫ 𝟙 (Spec (CommRingCat.of R_τ)) = t := by simp [φ]
    have h_in : New.LandsIn (0 : Over.mk t ⟶ τ_k.groupScheme).left V_τ := (hlie_τ'.2 ht).1
    have h_u_kill (a : 𝓞 F) (ha : a ∈ (wE.below F).asIdeal) :
        algebraMap (𝓞 F) (𝓞 E) a • ((star β - (b : 𝓞 E)) • y) = 0 := by
      refine hlie_τ'.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in
        ((hy.smul (star β - b)).smul _) ?_
      have hmE_im_pure (a' : 𝓞 E) : Q.mE_τ a' * Q.mE_τ (star β - b) = Q.ρ_τ a' • Q.mE_τ (star β - b) := by
        simpa [Q.hb_τ] using Q.hmE_im_eig_τ' a'
      rw [((hlie_τ'.2 ht).2 (hy.smul (star β - b))).1 _, ((hlie_τ'.2 ht).2 hy).1 (star β - b),
        Matrix.mulVec_mulVec, ← carayol_s2_map_mul φ.hom, hmE_im_pure _, Q.h_u_kill_τ a ha, zero_smul,
        carayol_s2_map_zero φ.hom, Matrix.zero_mulVec]
    obtain ⟨s_q, hs_mem, rfl⟩ := hq
    have hadd : ∀ r₁ r₂, ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ (r₁ + r₂) =
        ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ r₁ +
          ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ r₂ := fun r₁ r₂ ↦ by
      rw [show quatAct_τ (r₁ + r₂) = quatAct_τ r₁ + quatAct_τ r₂ from hquat_τ.2.1 r₁ r₂,
        AddMonObj.comp_add]
    let f_qa : 𝒪.carrier →+ (Over.mk t ⟶ τ_k.groupScheme) :=
      AddMonoidHom.mk' (fun r ↦ ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ r) hadd
    change f_qa (∑ p ∈ s_q, _) = 0; rw [map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have hlin := hquat_τ.1 p.2
      change ((star β - (b : 𝓞 E)) • y) ≫ quatAct_τ (_ * p.2) = 0
      rw [show quatAct_τ (⟨(algebraMap F D.Carrier) (p.1 : F), 𝒪.int_mem p.1⟩ * p.2) =
          quatAct_τ p.2 ≫ quatAct_τ ⟨(algebraMap F D.Carrier) (p.1 : F), 𝒪.int_mem p.1⟩ from
          hquat_τ.2.2.1 _ p.2,
        ← Category.assoc,
        show quatAct_τ ⟨(algebraMap F D.Carrier) (p.1 : F), 𝒪.int_mem p.1⟩ =
          algebraMap (𝓞 F) (𝓞 E) p.1 • 𝟙 τ_k.groupScheme from hquat_τ.2.2.2.2.1 p.1,
        New.ModuleObj.comp_smul, Category.comp_id, ← hlin.smul_comp,
        h_u_kill p.1 (hs_mem p hp)]
      exact AddMonObj.zero_comp (quatAct_τ p.2)
  have hω₁_zero : ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of R_τ)⦄,
      New.tangentCoords z_τ (0 : Over.mk t ⟶ τ_k.groupScheme) = 0 := fun C C' ψ _ t ↦ by
    have h0 : New.IsInfinitesimal ψ (0 : Over.mk t ⟶ τ_k.groupScheme) := by
      rw [New.IsInfinitesimal, AddMonObj.comp_zero]
    have h := hlie_τ.tangentCoords_add (by simp : Spec.map (Spec.preimage t) ≫ 𝟙 _ = t) h0 h0
    rw [add_zero] at h; exact left_eq_add.mp h
  let X₁₀ : Fin (carayolAbelianDim F) → k := fst_k ∘ Q.X₁
  let ξ₁₀ : Fin (carayolAbelianDim F) → k := fst_k ∘ Q.ξ₁'
  have hX₁₀_unit : IsUnit (X₁₀ Q.k₁) := Q.hk₁_unit.map fst_k
  have hmD_q11_X₁₀ : Q.mD_k U.q₁₁ *ᵥ X₁₀ = X₁₀ := by
    have h0 := carayol_memQuatOrderIdeal_mul_P_eq_zero ρ₀_k Q.h_u_kill_k Q.mE_k Q.mD_k
      (fun q₁ q₂ ↦ by simp [Q.hmD_k_def, P.hmD_add, Matrix.map_add])
      (fun q₁ q₂ ↦ by simp only [Q.hmD_k_def]; rw [P.hmD_mul, carayol_s2_map_mul P.φ_k.hom])
      (fun a ↦ by simp only [Q.hmD_k_def, Q.hmE_k_def]; rw [P.hmD_int])
      Q.hP_eig_k Q.h_comm_PE_k U.idem₁₁
    have h_sub_md : Q.mD_k (U.q₁₁ * U.q₁₁ - U.q₁₁) = Q.mD_k U.q₁₁ * Q.mD_k U.q₁₁ - Q.mD_k U.q₁₁ := by
      let mdAdd : 𝒪.carrier →+ Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k :=
        AddMonoidHom.mk' Q.mD_k (fun q₁ q₂ ↦ by simp [Q.hmD_k_def, P.hmD_add, Matrix.map_add])
      change mdAdd (U.q₁₁ * U.q₁₁ - U.q₁₁) = _; rw [mdAdd.map_sub]
      change Q.mD_k (U.q₁₁ * U.q₁₁) - Q.mD_k U.q₁₁ = _
      simp only [Q.hmD_k_def]; rw [P.hmD_mul, carayol_s2_map_mul P.φ_k.hom]
    rw [h_sub_md, sub_mul, sub_eq_zero] at h0
    have h1 : Q.mD_k U.q₁₁ * Q.E₁_k = Q.E₁_k := by
      rw [Q.hE₁_k_def, ← Matrix.mul_assoc, h0]
    have hE₁_k_fix : Q.E₁_k *ᵥ X₁₀ = X₁₀ := Q.hE₁_k_fix
    rw [← hE₁_k_fix, Matrix.mulVec_mulVec, h1, hE₁_k_fix]
  have heig₁_k : ∀ a : 𝓞 E, Q.mE_k a *ᵥ X₁₀ = ρ₀_k a • X₁₀ := fun a ↦ by
    have h1 := congrArg (fun v ↦ fst_k ∘ v) (Q.heig₁_τ a)
    have h_ρ : fst_k (Q.ρ_τ a) = ρ₀_k a := by rw [Q.hρ_τ_eq]; rfl
    ext i
    have hi := congrFun h1 i
    dsimp only [X₁₀] at hi ⊢
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Q.hmE_τ_def, Q.hmE_k_def,
      Matrix.map_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, h_ρ] at hi ⊢
    simpa only [show ∀ x, fst_k (P.φ_τ.hom x) = P.φ_k.hom x from fun x ↦ by
      rw [P.hφ_k_eq]; rfl] using hi
  have h_mat_red : Q.mD_k U.q₁₁ * Q.mE_k (star β - b) = Matrix.vecMulVec X₁₀ ξ₁₀ := by
    have h1 := congrArg (Matrix.map · fst_k) Q.hrank₁_τ
    have h_fst_comp : ∀ M : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) P.B_M,
        (M.map P.φ_τ.hom).map fst_k = M.map P.φ_k.hom := fun M ↦ by
      rw [P.hφ_k_eq]; ext i j; rfl
    have h_mE : (Q.mE_τ (star β - b) - Q.ρ_τ (β - b) • 1).map fst_k = Q.mE_k (star β - b) := by
      have h_fst_ρ : fst_k (Q.ρ_τ (β - b)) = 0 := by
        rw [Q.hρ_τ_eq, RingHom.comp_apply, hb_ρk, map_zero, map_zero]
      rw [carayol_s2_map_sub fst_k, carayol_s2_map_smul fst_k, h_fst_ρ, zero_smul, sub_zero,
        Q.hmE_τ_def, Q.hmE_k_def, h_fst_comp]
    have h_mD : (Q.mD_τ U.q₁₁).map fst_k = Q.mD_k U.q₁₁ := by
      rw [Q.hmD_τ_def, Q.hmD_k_def, h_fst_comp]
    rw [carayol_s2_map_mul fst_k, h_mD, h_mE] at h1
    refine h1.trans ?_; ext i j; simp [Matrix.vecMulVec, X₁₀, ξ₁₀]
  let V_k := x₀_k.toFamily.left ⁻¹ᵁ P.V_M
  let z_k : Fin (carayolAbelianDim F) → Γ(x₀_k.groupScheme.left, V_k) :=
    fun i ↦ x₀_k.toFamily.left.appLE P.V_M V_k (le_refl _) (P.z_M i)
  let quatAct_k : 𝒪.carrier → (x₀_k.groupScheme ⟶ x₀_k.groupScheme) :=
    fun q ↦ (Over.pullback x₀_k).map (X.quatAct q)
  have hquat_k := carayol_pullback_quatAct_laws X x₀_k
  have hlie_k' : New.IsLieChart x₀_k.groupScheme (𝟙 (Spec (CommRingCat.of k))) V_k z_k Q.mE_k := by
    rw [show Q.mE_k = fun a ↦ (P.mE_M a).map P.φ_k.hom from funext Q.hmE_k_def]
    exact hlie_k
  have hmD_k_act' : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of k ⟶ C⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of k)⦄,
      Spec.map φ ≫ 𝟙 _ = t → ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
        ⦃y : Over.mk t ⟶ x₀_k.groupScheme⦄, New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z_k (y ≫ quatAct_k q) = (Q.mD_k q).map φ *ᵥ New.tangentCoords z_k y :=
    fun ⦃_ _ _⦄ ht ⦃_ _⦄ _ ⦃_⦄ hy q ↦ by simpa only [Q.hmD_k_def] using hmD_k_act ht hy q
  have h_ht_eps : Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) ≫
      𝟙 (Spec (CommRingCat.of k)) = New.specMap (algebraMap k (DualNumber k)) := Category.comp_id _
  have h_in_k_eps : New.LandsIn
      (0 : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀_k.groupScheme).left V_k :=
    (hlie_k'.2 h_ht_eps).1
  have h_fst_isSq : New.IsSqZeroExt (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) :=
    New.isSqZeroExt_fstHom
  obtain ⟨y_L_pt, ⟨hy_L_inf, hy_L_coords⟩, -⟩ :=
    hlie_k'.isEtaleChart.existsUnique_tangentCoords_eq h_in_k_eps h_fst_isSq
      (fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ j)) (fun j ↦ by simp)
  have h_dual_mulVec (M_k : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k)
      (v : Fin (carayolAbelianDim F) → k) :
      M_k.map (algebraMap k (DualNumber k)) *ᵥ
          (fun i ↦ DualNumber.eps * algebraMap k (DualNumber k) (v i)) =
        fun j ↦ DualNumber.eps * algebraMap k (DualNumber k) ((M_k *ᵥ v) j) := by
    ext1 j; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_left_comm, ← map_mul]
  have hy_L_wE : ∀ a ∈ wE.asIdeal, a • y_L_pt = 0 := fun a ha ↦ by
    refine hlie_k'.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in_k_eps (hy_L_inf.smul a) ?_
    rw [((hlie_k'.2 h_ht_eps).2 hy_L_inf).1 a, hy_L_coords]
    have ha0 : ρ₀_k a = 0 := by rw [← RingHom.mem_ker, hker_ρk]; exact ha
    change (Q.mE_k a).map (algebraMap k (DualNumber k)) *ᵥ
      (fun i ↦ DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ i)) = 0
    rw [h_dual_mulVec, heig₁_k a, ha0, zero_smul]; ext1 j; simp
  have hy_L_q11 : y_L_pt ≫ quatAct_k U.q₁₁ = y_L_pt := by
    have hinf_q : New.IsInfinitesimal
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (y_L_pt ≫ quatAct_k U.q₁₁) := by
      have _ := hquat_k.1 U.q₁₁
      rw [New.IsInfinitesimal, ← Category.assoc, hy_L_inf, AddMonObj.zero_comp]
    have h_sub_inf : New.IsInfinitesimal
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) (y_L_pt ≫ quatAct_k U.q₁₁ - y_L_pt) := by
      rw [New.IsInfinitesimal, AddGrpObj.comp_sub, hinf_q, hy_L_inf, sub_zero]
    rw [← sub_eq_zero]
    apply hlie_k'.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in_k_eps h_sub_inf
    have h_add := hlie_k'.tangentCoords_add h_ht_eps h_sub_inf hy_L_inf
    rw [sub_add_cancel] at h_add
    have h_eq_tc : New.tangentCoords z_k (y_L_pt ≫ quatAct_k U.q₁₁) = New.tangentCoords z_k y_L_pt := by
      rw [hmD_k_act' h_ht_eps hy_L_inf U.q₁₁, hy_L_coords]
      change (Q.mD_k U.q₁₁).map (algebraMap k (DualNumber k)) *ᵥ
          (fun i ↦ DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ i)) =
        fun i ↦ DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ i)
      rw [h_dual_mulVec, hmD_q11_X₁₀]
    rw [h_eq_tc] at h_add; exact right_eq_add.mp h_add
  have hy_L_ne0 : y_L_pt ≠ 0 := fun h0 ↦ by
    have h1 := congrFun hy_L_coords Q.k₁
    have h0_inf : New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
        (0 : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀_k.groupScheme) := by
      rw [New.IsInfinitesimal, AddMonObj.comp_zero]
    have h_tc_zero : New.tangentCoords z_k
        (0 : Over.mk (New.specMap (algebraMap k (DualNumber k))) ⟶ x₀_k.groupScheme) = 0 := by
      have h := hlie_k'.tangentCoords_add h_ht_eps h0_inf h0_inf
      rw [add_zero] at h; exact left_eq_add.mp h
    rw [h0, h_tc_zero] at h1
    have h2 : (0 : k) = (DualNumber.eps * algebraMap k (DualNumber k) (X₁₀ Q.k₁)).snd :=
      congrArg TrivSqZeroExt.snd h1
    rw [mul_comm, DualNumber.eps, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_mul_inr, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one] at h2
    exact hX₁₀_unit.ne_zero h2.symm
  exact ⟨⟨P.B_M, P.hB_M_local, P.s_M, P.V_M, P.z_M, P.mE_M, P.mD_M, P.hmE_lie, P.hmD_act,
    P.φ_η, P.hφ_η, P.D_η, P.hD_η, V_τ, z_τ, Q.ρ_τ, Q.hρ_τ_eq, Q.k₁, ω₁,
    fun ⦃_⦄ ⦃_⦄ _ ↦ rfl, hω₁, h_u_kill_ω, hω₁_zero, V_k, z_k, Q.mE_k, Q.mD_k, hlie_k',
    hmD_k_act', h_in_k_eps, X₁₀, ξ₁₀, hX₁₀_unit, h_mat_red, y_L_pt, hy_L_inf, hy_L_wE,
    hy_L_q11, hy_L_ne0, hy_L_coords⟩⟩

end Lib.HilbertGalois.Carayol
