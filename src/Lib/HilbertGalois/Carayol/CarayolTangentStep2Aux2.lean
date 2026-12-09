module

public import Lib.HilbertGalois.Carayol.CarayolGoodLocalization
public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
import Lib.HilbertGalois.Carayol.CarayolTangentMoritaLog
import Lib.HilbertGalois.Carayol.CarayolTangentRankOne
import TauCeti.RingTheory.TrivSqZeroExt

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma carayol_m2_map_smul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (r : S₁) (A : Matrix (Fin g) (Fin g) S₁) :
    (r • A).map f = f r • A.map f := by ext i j; simp

private lemma carayol_m2_map_one {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) : (1 : Matrix (Fin g) (Fin g) S₁).map f = 1 := by
  ext i j; simp [Matrix.one_apply, apply_ite f]

private lemma carayol_m2_map_sub {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A - B).map f = A.map f - B.map f := by ext i j; simp

private lemma carayol_m2_map_mul {g : ℕ} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    (f : S₁ →+* S₂) (A B : Matrix (Fin g) (Fin g) S₁) :
    (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

structure CarayolStep2MoritaData {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F))
    (b : ℤ) (k : Type) [Field k] (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    {B_M : CommRingCat} (mE_M : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M)
    (mD_M : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M)
    (φ_τ : B_M ⟶ CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))
    (φ_k : B_M ⟶ CommRingCat.of k) where
  mE_τ : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F))
    (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))
  mD_τ : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F))
    (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))
  hmE_τ_def : ∀ a, mE_τ a = (mE_M a).map φ_τ.hom
  hmD_τ_def : ∀ q, mD_τ q = (mD_M q).map φ_τ.hom
  ρ_τ : 𝓞 (cmCompositum F d) →+* TrivSqZeroExt k (Module.Dual k (Fin 2 → k))
  hρ_τ_eq : ρ_τ = (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))).comp ρ₀_k
  h_u_kill_τ : ∀ a : 𝓞 F, a ∈ (wE.below F).asIdeal → ρ_τ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0
  hb_τ : ρ_τ (carayolHalfInt F d - b) = 0
  mE_k : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  mD_k : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  hmE_k_def : ∀ a, mE_k a = (mE_M a).map φ_k.hom
  hmD_k_def : ∀ q, mD_k q = (mD_M q).map φ_k.hom
  P_E_k : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  E₁_k : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) k
  h_u_kill_k : ∀ a : 𝓞 F, a ∈ (wE.below F).asIdeal → ρ₀_k (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0
  hP_eig_k : ∀ a : 𝓞 (cmCompositum F d), mE_k a * P_E_k = ρ₀_k a • P_E_k
  h_comm_PE_k : ∀ q : 𝒪.carrier, mD_k q * P_E_k = P_E_k * mD_k q
  X₁ : Fin (carayolAbelianDim F) → TrivSqZeroExt k (Module.Dual k (Fin 2 → k))
  ξ₁' : Fin (carayolAbelianDim F) → TrivSqZeroExt k (Module.Dual k (Fin 2 → k))
  k₁ : Fin (carayolAbelianDim F)
  hk₁_unit : IsUnit (X₁ k₁)
  hE₁_k_fix : E₁_k *ᵥ ((TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom ∘ X₁) =
    (TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom ∘ X₁
  hE₁_k_def : E₁_k = mD_k U.q₁₁ * P_E_k
  heig₁_τ : ∀ a : 𝓞 (cmCompositum F d), mE_τ a *ᵥ X₁ = ρ_τ a • X₁
  hmE_im_eig_τ : ∀ a : 𝓞 (cmCompositum F d),
    mE_τ a * (mE_τ (carayolHalfInt F d |> star) - ρ_τ (carayolHalfInt F d) • 1) =
      ρ_τ a • (mE_τ (carayolHalfInt F d |> star) - ρ_τ (carayolHalfInt F d) • 1)
  hmE_im_eig_τ' : ∀ a : 𝓞 (cmCompositum F d),
    mE_τ a * (mE_τ (star (carayolHalfInt F d) - b) - ρ_τ (carayolHalfInt F d - b) • 1) =
      ρ_τ a • (mE_τ (star (carayolHalfInt F d) - b) - ρ_τ (carayolHalfInt F d - b) • 1)
  hrank₁_τ : mD_τ U.q₁₁ * (mE_τ (star (carayolHalfInt F d) - b) - ρ_τ (carayolHalfInt F d - b) • 1) =
    Matrix.vecMulVec X₁ ξ₁'

lemma carayol_step2_morita_setup {D : QuatAlg F} {𝒪 : D.QuatOrder}
    {d : ℕ} [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {S_bad : Finset (New.FinPlace F)} {r N_T : ℕ}
    {hw : ∃ w, CarayolGoodPlace D d S_bad r N_T w}
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {M : Over (Spec (CommRingCat.of (carayolGoodLocRing D d S_bad r N_T hw)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH M.left
      (M.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))
    (wE : New.FinPlace (cmCompositum F d)) (U : CarayolLocalMatrixUnits 𝒪 (wE.below F)) (b : ℤ)
    {k : Type} [Field k] (x₀_k : CarayolThetaObject X (Spec (CommRingCat.of k)))
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* k)
    (hx₀k_base_ring : (Spec.preimage (x₀_k ≫ (M.hom ≫ New.specMap
      (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))))).hom = ρ₀_k)
    (hker_ρk : RingHom.ker ρ₀_k = wE.asIdeal) (hb_ρk : ρ₀_k (carayolHalfInt F d - b) = 0)
    (τ_k : CarayolThetaObject X (Spec (CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k))))))
    (hover_k : τ_k ≫ M.hom = New.specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))) ≫
      x₀_k ≫ M.hom)
    {B_M : CommRingCat} [IsLocalRing B_M] {s_M : Spec B_M ⟶ M.left}
    {mE_M : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    {mD_M : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    (hmD_add : ∀ q₁ q₂, mD_M (q₁ + q₂) = mD_M q₁ + mD_M q₂)
    (hmD_mul : ∀ q₁ q₂, mD_M (q₁ * q₂) = mD_M q₁ * mD_M q₂) (hmD_one : mD_M 1 = 1)
    (hmD_int : ∀ a : 𝓞 F, mD_M ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      mE_M (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a))
    (hcomm_M : ∀ a q, mE_M a * mD_M q = mD_M q * mE_M a)
    (hmE_add : ∀ a₁ a₂, mE_M (a₁ + a₂) = mE_M a₁ + mE_M a₂)
    (hmE_mul : ∀ a₁ a₂, mE_M (a₁ * a₂) = mE_M a₁ * mE_M a₂) (hmE_one : mE_M 1 = 1)
    {φ_τ : B_M ⟶ CommRingCat.of (TrivSqZeroExt k (Module.Dual k (Fin 2 → k)))}
    (hφ_τ : Spec.map φ_τ ≫ s_M = τ_k)
    {φ_k : B_M ⟶ CommRingCat.of k}
    (hφ_k_eq : φ_k = φ_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Module.Dual k (Fin 2 → k))).toRingHom)
    {u_M : B_M}
    (hu_M : u_M * ((Spec.preimage (s_M ≫ M.hom)).hom.comp
      (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))
        (star (carayolHalfInt F d) - carayolHalfInt F d) = 1)
    {P_E_M : Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) B_M}
    (hP_E_M_def : P_E_M = u_M • (mE_M (star (carayolHalfInt F d)) -
      ((Spec.preimage (s_M ≫ M.hom)).hom.comp
        (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))
        (carayolHalfInt F d) • 1))
    (hP_E_idem : P_E_M * P_E_M = P_E_M)
    (hmE_im_eig_M : ∀ a : 𝓞 (cmCompositum F d),
      mE_M a * (mE_M (star (carayolHalfInt F d)) -
        ((Spec.preimage (s_M ≫ M.hom)).hom.comp
          (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))
          (carayolHalfInt F d) • 1) =
        ((Spec.preimage (s_M ≫ M.hom)).hom.comp
          (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw))) a •
          (mE_M (star (carayolHalfInt F d)) -
            ((Spec.preimage (s_M ≫ M.hom)).hom.comp
              (algebraMap (𝓞 (cmCompositum F d)) (carayolGoodLocRing D d S_bad r N_T hw)))
              (carayolHalfInt F d) • 1))
    (h_finrank_PE_k : Module.finrank k (LinearMap.range (P_E_M.map φ_k.hom).mulVecLin) = 2) :
    Nonempty (CarayolStep2MoritaData wE U b k ρ₀_k mE_M mD_M φ_τ φ_k) := by
  let E := cmCompositum F d
  let β := carayolHalfInt F d
  let R := carayolGoodLocRing D d S_bad r N_T hw
  let ρ_X : 𝓞 E →+* R := algebraMap (𝓞 E) R
  let ρ_M : 𝓞 E →+* B_M := (Spec.preimage (s_M ≫ M.hom)).hom.comp ρ_X
  let T_k := Fin 2 → k
  let R_τ := TrivSqZeroExt k (Module.Dual k T_k)
  let mE_τ : 𝓞 E → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) R_τ :=
    fun a ↦ (mE_M a).map φ_τ.hom
  let mD_τ : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) R_τ :=
    fun q ↦ (mD_M q).map φ_τ.hom
  let ρ_τ : 𝓞 E →+* R_τ := φ_τ.hom.comp ρ_M
  have hρ_τ_eq : ρ_τ = (algebraMap k R_τ).comp ρ₀_k := by
    have hcomp : φ_τ.hom.comp ρ_M = (Spec.preimage ((Spec.map φ_τ ≫ s_M) ≫ M.hom)).hom.comp ρ_X :=
      RingHom.ext fun a ↦ by simp [ρ_M, ρ_X, Category.assoc]
    rw [show ρ_τ = φ_τ.hom.comp ρ_M from rfl, hcomp, hφ_τ]
    refine RingHom.ext fun a ↦ ?_
    have h_over' : τ_k ≫ M.hom ≫ New.specMap ρ_X =
        New.specMap (algebraMap k R_τ) ≫ x₀_k ≫ (M.hom ≫ New.specMap ρ_X) := by
      rw [← Category.assoc, hover_k, Category.assoc, Category.assoc]
    have h_lhs : (Spec.preimage (τ_k ≫ M.hom ≫ New.specMap ρ_X)).hom a =
        (Spec.preimage (τ_k ≫ M.hom)).hom (ρ_X a) := by
      rw [← Category.assoc, Spec.preimage_comp, CommRingCat.hom_comp, Spec.preimage_map]; rfl
    have h_rhs : (Spec.preimage (New.specMap (algebraMap k R_τ) ≫ x₀_k ≫ (M.hom ≫ New.specMap ρ_X))).hom a =
        (algebraMap k R_τ) (ρ₀_k a) := by
      rw [Spec.preimage_comp, CommRingCat.hom_comp, RingHom.comp_apply, Spec.preimage_map]
      exact congrArg (algebraMap k R_τ) (RingHom.congr_fun hx₀k_base_ring a)
    change (Spec.preimage (τ_k ≫ M.hom)).hom (ρ_X a) = (algebraMap k R_τ) (ρ₀_k a)
    rw [← h_lhs, ← h_rhs]
    exact congrArg (fun f ↦ (Spec.preimage f).hom a) h_over'
  have h_u_kill_τ : ∀ a : 𝓞 F, a ∈ (wE.below F).asIdeal →
      ρ_τ (algebraMap (𝓞 F) (𝓞 E) a) = 0 := fun a ha ↦ by
    rw [hρ_τ_eq, RingHom.comp_apply]
    have ha_wE : algebraMap (𝓞 F) (𝓞 E) a ∈ wE.asIdeal :=
      (New.FinPlace.mem_comap (f := algebraMap F _)).mpr ha
    rw [← hker_ρk] at ha_wE; rw [ha_wE, map_zero]
  have hb_τ : ρ_τ (β - b) = 0 := by rw [hρ_τ_eq, RingHom.comp_apply, hb_ρk, map_zero]
  let fst_k : R_τ →+* k := (TrivSqZeroExt.fstHom k k (Module.Dual k T_k)).toRingHom
  let P_E_τ := P_E_M.map φ_τ.hom
  let P_E_k := P_E_M.map φ_k.hom
  have hP_E_τ_idem : P_E_τ * P_E_τ = P_E_τ := by rw [← Matrix.map_mul, hP_E_idem]
  have hP_eig_τ : ∀ a : 𝓞 E, mE_τ a * P_E_τ = ρ_τ a • P_E_τ := fun a ↦ by
    have h1 := congrArg (fun M ↦ φ_τ.hom u_M • (M.map φ_τ.hom)) (hmE_im_eig_M a)
    change φ_τ.hom u_M • ((mE_M a * (mE_M (star β) - ρ_M β • 1)).map φ_τ.hom) =
      φ_τ.hom u_M • ((ρ_M a • (mE_M (star β) - ρ_M β • 1)).map φ_τ.hom) at h1
    have hP_def : P_E_τ = φ_τ.hom u_M • ((mE_M (star β) - ρ_M β • 1).map φ_τ.hom) := by
      simpa only [P_E_τ, hP_E_M_def] using carayol_m2_map_smul φ_τ.hom u_M _
    rw [carayol_m2_map_mul φ_τ.hom, carayol_m2_map_smul φ_τ.hom, ← Matrix.mul_smul,
      smul_comm (φ_τ.hom u_M), ← hP_def] at h1
    exact h1
  have h_comm_PE_τ (q : 𝒪.carrier) : mD_τ q * P_E_τ = P_E_τ * mD_τ q := by
    have h1 : mD_M q * P_E_M = P_E_M * mD_M q := by
      rw [hP_E_M_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hcomm_M]
    simpa [P_E_τ, mD_τ, Matrix.map_mul] using congrArg (Matrix.map · φ_τ.hom) h1
  have hfst_comp : φ_k.hom = fst_k.comp φ_τ.hom := by
    rw [hφ_k_eq]; ext x; rfl
  have hP_E_τ_map : P_E_τ.map fst_k = P_E_k := by
    dsimp only [P_E_τ, P_E_k]; rw [hfst_comp]; simp [Matrix.map_map]
  have hP_E_τ_rank_k : Module.finrank k (LinearMap.range (P_E_τ.map fst_k).mulVecLin) = 2 := by
    rw [hP_E_τ_map]; exact h_finrank_PE_k
  obtain ⟨h_E₁_τ_idem, h_E₁_k_rank_fst⟩ := carayol_morita_matrix_relations fst_k U ρ_τ h_u_kill_τ
    mE_τ mD_τ
    (fun q₁ q₂ ↦ by simp [mD_τ, hmD_add, Matrix.map_add])
    (fun q₁ q₂ ↦ by simp [mD_τ, hmD_mul, Matrix.map_mul])
    (by simp [mD_τ, hmD_one])
    (fun a ↦ by dsimp only [mD_τ, mE_τ]; rw [hmD_int])
    hP_E_τ_idem hP_eig_τ h_comm_PE_τ hP_E_τ_rank_k
  let mE_k := fun a ↦ (mE_M a).map φ_k.hom
  let mD_k := fun q ↦ (mD_M q).map φ_k.hom
  have hmE_k_map (a : 𝓞 E) : (mE_τ a).map fst_k = mE_k a := by
    dsimp only [mE_τ, mE_k]; rw [hfst_comp]; simp [Matrix.map_map]
  have hmD_k_map (q : 𝒪.carrier) : (mD_τ q).map fst_k = mD_k q := by
    dsimp only [mD_τ, mD_k]; rw [hfst_comp]; simp [Matrix.map_map]
  have h_u_kill_k : ∀ a : 𝓞 F, a ∈ (wE.below F).asIdeal →
      ρ₀_k (algebraMap (𝓞 F) (𝓞 E) a) = 0 := fun a ha ↦ by
    have ha_wE : algebraMap (𝓞 F) (𝓞 E) a ∈ wE.asIdeal :=
      (New.FinPlace.mem_comap (f := algebraMap F _)).mpr ha
    rwa [← hker_ρk] at ha_wE
  have hP_eig_k : ∀ a : 𝓞 E, mE_k a * P_E_k = ρ₀_k a • P_E_k := fun a ↦ by
    have h1 := congrArg (Matrix.map · fst_k) (hP_eig_τ a)
    have h_r : fst_k (ρ_τ a) = ρ₀_k a := by simp [fst_k, hρ_τ_eq]
    rw [Matrix.map_mul, carayol_m2_map_smul fst_k, hP_E_τ_map, hmE_k_map a, h_r] at h1
    exact h1
  have h_comm_PE_k (q : 𝒪.carrier) : mD_k q * P_E_k = P_E_k * mD_k q := by
    simpa [Matrix.map_mul, hP_E_τ_map, hmD_k_map q] using congrArg (Matrix.map · fst_k) (h_comm_PE_τ q)
  let E₁_τ := mD_τ U.q₁₁ * P_E_τ
  let E₁_k := mD_k U.q₁₁ * P_E_k
  have h_E₁_red : E₁_τ.map fst_k = E₁_k := by
    simp only [E₁_τ, E₁_k, Matrix.map_mul, hmD_k_map, hP_E_τ_map]
  have h_E₁_k_rank : Module.finrank k (LinearMap.range E₁_k.mulVecLin) = 1 := by rwa [← h_E₁_red]
  obtain ⟨X₁, ξ₁, k₁, hk₁_unit, hE₁_fac, hE₁_fix⟩ :=
    carayol_exists_rank_one_factor fst_k h_E₁_τ_idem (h_E₁_red ▸ h_E₁_k_rank)
  have hP_E_fix : P_E_τ *ᵥ X₁ = X₁ := by
    calc P_E_τ *ᵥ X₁ = P_E_τ *ᵥ (E₁_τ *ᵥ X₁) := by rw [hE₁_fix]
      _ = (P_E_τ * (mD_τ U.q₁₁ * P_E_τ)) *ᵥ X₁ := by rw [Matrix.mulVec_mulVec]
      _ = (mD_τ U.q₁₁ * (P_E_τ * P_E_τ)) *ᵥ X₁ := by
          rw [← Matrix.mul_assoc, ← h_comm_PE_τ U.q₁₁, Matrix.mul_assoc]
      _ = E₁_τ *ᵥ X₁ := by rw [hP_E_τ_idem]
      _ = X₁ := hE₁_fix
  have heig₁_τ : ∀ a : 𝓞 E, mE_τ a *ᵥ X₁ = ρ_τ a • X₁ := fun a ↦ by
    rw [← hP_E_fix, Matrix.mulVec_mulVec, hP_eig_τ a, Matrix.smul_mulVec, hP_E_fix]
  let mE_τ_hom : 𝓞 E →+* Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) R_τ :=
    { toFun := mE_τ
      map_one' := by simp [mE_τ, hmE_one]
      map_mul' := fun x y ↦ by simp [mE_τ, hmE_mul, Matrix.map_mul]
      map_zero' := by
        have h0 : mE_M 0 = 0 := by have h1 := hmE_add 0 0; rw [add_zero] at h1; exact left_eq_add.mp h1
        simp [mE_τ, h0]
      map_add' := fun x y ↦ by simp [mE_τ, hmE_add, Matrix.map_add] }
  have h_P_raw_τ_eq : mE_τ (star β - b) - ρ_τ (β - b) • 1 = mE_τ (star β) - ρ_τ β • 1 := by
    have hm_int : mE_τ (b : 𝓞 E) = (b : R_τ) • 1 := by
      change mE_τ_hom (b : 𝓞 E) = (b : R_τ) • 1
      rw [map_intCast, ← zsmul_one, ← Int.cast_smul_eq_zsmul (R := R_τ)]
    have h_sub_E : mE_τ (star β - (b : 𝓞 E)) = mE_τ (star β) - (b : R_τ) • 1 := by
      change mE_τ_hom (star β - (b : 𝓞 E)) = _; rw [map_sub]; exact congrArg (mE_τ (star β) - ·) hm_int
    rw [h_sub_E, map_sub, map_intCast, sub_smul, show ((b : ℤ) : R_τ) • (1 : Matrix _ _ _) =
      (b : R_τ) • 1 from rfl]; abel
  have hmE_im_eig_τ : ∀ a : 𝓞 E,
      mE_τ a * (mE_τ (star β) - ρ_τ β • 1) = ρ_τ a • (mE_τ (star β) - ρ_τ β • 1) := fun a ↦ by
    have h1 := congrArg (Matrix.map · φ_τ.hom) (hmE_im_eig_M a)
    rw [carayol_m2_map_mul φ_τ.hom, carayol_m2_map_sub φ_τ.hom, carayol_m2_map_smul φ_τ.hom,
      carayol_m2_map_one φ_τ.hom, carayol_m2_map_smul φ_τ.hom, carayol_m2_map_sub φ_τ.hom,
      carayol_m2_map_smul φ_τ.hom, carayol_m2_map_one φ_τ.hom] at h1
    exact h1
  have hmE_im_eig_τ' : ∀ a : 𝓞 E,
      mE_τ a * (mE_τ (star β - b) - ρ_τ (β - b) • 1) =
        ρ_τ a • (mE_τ (star β - b) - ρ_τ (β - b) • 1) := fun a ↦ by
    rw [h_P_raw_τ_eq]; exact hmE_im_eig_τ a
  let ξ₁' : Fin (carayolAbelianDim F) → R_τ := ρ_τ (star β - β) • ξ₁
  have hrank₁_τ : mD_τ U.q₁₁ * (mE_τ (star β - b) - ρ_τ (β - b) • 1) = Matrix.vecMulVec X₁ ξ₁' := by
    rw [h_P_raw_τ_eq]
    have h_lhs : mD_τ U.q₁₁ * (mE_τ (star β) - ρ_τ β • 1) = ρ_τ (star β - β) • E₁_τ := by
      dsimp only [E₁_τ, P_E_τ]; rw [hP_E_M_def]
      have h_mul_u : ρ_τ (star β - β) * φ_τ.hom u_M = 1 := by
        change φ_τ.hom (ρ_M (star β - β)) * φ_τ.hom u_M = 1
        rw [← map_mul, mul_comm, hu_M, map_one]
      rw [carayol_m2_map_smul φ_τ.hom, Matrix.mul_smul, smul_smul, h_mul_u, one_smul]
      dsimp only [mE_τ, ρ_τ]
      rw [carayol_m2_map_sub φ_τ.hom, carayol_m2_map_smul φ_τ.hom, carayol_m2_map_one φ_τ.hom]; rfl
    dsimp only [E₁_τ] at h_lhs
    rw [h_lhs, hE₁_fac]
    ext1 i j; simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, ξ₁']; ring
  have hE₁_k_fix : E₁_k *ᵥ (fst_k ∘ X₁) = fst_k ∘ X₁ := by
    have h1 := congrArg (fun v ↦ fst_k ∘ v) hE₁_fix
    rw [← h_E₁_red]; ext i
    simpa [E₁_τ, Matrix.mulVec, dotProduct, map_sum, map_mul] using congrFun h1 i
  exact ⟨⟨mE_τ, mD_τ, fun _ ↦ rfl, fun _ ↦ rfl, ρ_τ, hρ_τ_eq,
    h_u_kill_τ, hb_τ, mE_k, mD_k, fun _ ↦ rfl, fun _ ↦ rfl, P_E_k, E₁_k,
    h_u_kill_k, hP_eig_k, h_comm_PE_k, X₁, ξ₁', k₁, hk₁_unit, hE₁_k_fix, rfl, heig₁_τ,
    hmE_im_eig_τ, hmE_im_eig_τ', hrank₁_τ⟩⟩

end Lib.HilbertGalois.Carayol
