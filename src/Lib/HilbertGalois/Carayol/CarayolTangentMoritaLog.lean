module

public import Lib.HilbertGalois.Carayol.CarayolMoritaSplitting
import Lib.HilbertGalois.Carayol.CarayolTangentCMAction
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

variable {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ} [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)]
  {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
  {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
  (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)

omit [NumberField F] [NumberField.IsTotallyReal F] [Fact (d % 4 = 3)]
  [IsCMField (cmCompositum F d)] in
lemma carayol_morita_matrix_relations {g : ℕ} {R K : Type} [CommRing R] [Field K]
    (φ : R →+* K) {u : New.FinPlace F} (U : CarayolLocalMatrixUnits 𝒪 u)
    (ρ : 𝓞 (cmCompositum F d) →+* R)
    (hu : ∀ a : 𝓞 F, a ∈ u.asIdeal → ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    (mE : 𝓞 (cmCompositum F d) → Matrix (Fin g) (Fin g) R)
    (mD : 𝒪.carrier → Matrix (Fin g) (Fin g) R)
    (hmD_add : ∀ q₁ q₂, mD (q₁ + q₂) = mD q₁ + mD q₂)
    (hmD_mul : ∀ q₁ q₂, mD (q₁ * q₂) = mD q₁ * mD q₂)
    (hmD_one : mD 1 = 1)
    (hmD_int : ∀ a : 𝓞 F, mD ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
      mE (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a))
    {P : Matrix (Fin g) (Fin g) R}
    (hP_idem : P * P = P)
    (hP_eig : ∀ a : 𝓞 (cmCompositum F d), mE a * P = ρ a • P)
    (hP_comm : ∀ q : 𝒪.carrier, mD q * P = P * mD q)
    (hP_rank : Module.finrank K (LinearMap.range (P.map φ).mulVecLin) = 2) :
    let E₁ := mD U.q₁₁ * P
    E₁ * E₁ = E₁ ∧
    Module.finrank K (LinearMap.range (E₁.map φ).mulVecLin) = 1 := by
  intro E₁
  have hzero {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 u.asIdeal q) : mD q * P = 0 :=
    carayol_memQuatOrderIdeal_mul_P_eq_zero ρ hu mE mD hmD_add hmD_mul hmD_int hP_eig hP_comm hq
  let mdAdd : 𝒪.carrier →+ Matrix (Fin g) (Fin g) R := AddMonoidHom.mk' mD hmD_add
  have hmD_sub (q₁ q₂ : 𝒪.carrier) : mD (q₁ - q₂) = mD q₁ - mD q₂ := mdAdd.map_sub q₁ q₂
  have hcong {q₁ q₂ : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 u.asIdeal (q₁ - q₂)) :
      mD q₁ * P = mD q₂ * P := by
    have h0 := hzero hq
    rwa [hmD_sub, sub_mul, sub_eq_zero] at h0
  let E₂ := mD U.q₂₂ * P
  let M₁₂ := mD U.q₁₂ * P
  let M₂₁ := mD U.q₂₁ * P
  have hE₁_idem : E₁ * E₁ = E₁ := by
    calc E₁ * E₁ = mD U.q₁₁ * (P * mD U.q₁₁) * P := by simp only [E₁, mul_assoc]
      _ = (mD U.q₁₁ * mD U.q₁₁) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₁₁ * U.q₁₁) * P := by rw [hP_idem, hmD_mul]
      _ = E₁ := hcong U.idem₁₁
  have hE₂_idem : E₂ * E₂ = E₂ := by
    calc E₂ * E₂ = mD U.q₂₂ * (P * mD U.q₂₂) * P := by simp only [E₂, mul_assoc]
      _ = (mD U.q₂₂ * mD U.q₂₂) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₂₂ * U.q₂₂) * P := by rw [hP_idem, hmD_mul]
      _ = E₂ := hcong U.idem₂₂
  have hsum : E₁ + E₂ = P := by
    simpa [E₁, E₂, hmD_add, hmD_one, add_mul] using hcong U.sum_one
  have h12 : E₁ * E₂ = 0 := by
    calc E₁ * E₂ = mD U.q₁₁ * (P * mD U.q₂₂) * P := by simp only [E₁, E₂, mul_assoc]
      _ = (mD U.q₁₁ * mD U.q₂₂) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₁₁ * U.q₂₂) * P := by rw [hP_idem, hmD_mul]
      _ = 0 := hzero U.orth₁₂
  have h21 : E₂ * E₁ = 0 := by
    calc E₂ * E₁ = mD U.q₂₂ * (P * mD U.q₁₁) * P := by simp only [E₁, E₂, mul_assoc]
      _ = (mD U.q₂₂ * mD U.q₁₁) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₂₂ * U.q₁₁) * P := by rw [hP_idem, hmD_mul]
      _ = 0 := hzero U.orth₂₁
  have hM1221 : M₁₂ * M₂₁ = E₁ := by
    calc M₁₂ * M₂₁ = mD U.q₁₂ * (P * mD U.q₂₁) * P := by simp only [M₁₂, M₂₁, mul_assoc]
      _ = (mD U.q₁₂ * mD U.q₂₁) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₁₂ * U.q₂₁) * P := by rw [hP_idem, hmD_mul]
      _ = E₁ := hcong U.mul₁₂₂₁
  have hM2112 : M₂₁ * M₁₂ = E₂ := by
    calc M₂₁ * M₁₂ = mD U.q₂₁ * (P * mD U.q₁₂) * P := by simp only [M₁₂, M₂₁, mul_assoc]
      _ = (mD U.q₂₁ * mD U.q₁₂) * (P * P) := by rw [← hP_comm]; simp only [mul_assoc]
      _ = mD (U.q₂₁ * U.q₁₂) * P := by rw [hP_idem, hmD_mul]
      _ = E₂ := hcong U.mul₂₁₁₂
  have hM1112 : E₁ * M₁₂ = M₁₂ := by
    calc E₁ * M₁₂ = mD U.q₁₁ * (P * mD U.q₁₂) * P := by simp only [E₁, M₁₂, mul_assoc]
      _ = mD (U.q₁₁ * U.q₁₂) * P := by rw [← hP_comm]; simp only [mul_assoc, hP_idem, hmD_mul]
      _ = M₁₂ := hcong U.mul₁₁₁₂
  have hM2111 : M₂₁ * E₁ = M₂₁ := by
    calc M₂₁ * E₁ = mD U.q₂₁ * (P * mD U.q₁₁) * P := by simp only [M₂₁, E₁, mul_assoc]
      _ = mD (U.q₂₁ * U.q₁₁) * P := by rw [← hP_comm]; simp only [mul_assoc, hP_idem, hmD_mul]
      _ = M₂₁ := hcong U.mul₂₁₁₁
  have hM2221 : E₂ * M₂₁ = M₂₁ := by
    calc E₂ * M₂₁ = (M₂₁ * M₁₂) * M₂₁ := by rw [hM2112]
      _ = M₂₁ * (M₁₂ * M₂₁) := mul_assoc _ _ _
      _ = M₂₁ * E₁ := by rw [hM1221]
      _ = M₂₁ := hM2111
  have hM1222 : M₁₂ * E₂ = M₁₂ := by
    calc M₁₂ * E₂ = M₁₂ * (M₂₁ * M₁₂) := by rw [hM2112]
      _ = (M₁₂ * M₂₁) * M₁₂ := (mul_assoc _ _ _).symm
      _ = E₁ * M₁₂ := by rw [hM1221]
      _ = M₁₂ := hM1112
  let fP : (Fin g → K) →ₗ[K] (Fin g → K) := (P.map φ).mulVecLin
  let f₁ : (Fin g → K) →ₗ[K] (Fin g → K) := (E₁.map φ).mulVecLin
  let f₂ : (Fin g → K) →ₗ[K] (Fin g → K) := (E₂.map φ).mulVecLin
  let g₁₂ : (Fin g → K) →ₗ[K] (Fin g → K) := (M₁₂.map φ).mulVecLin
  let g₂₁ : (Fin g → K) →ₗ[K] (Fin g → K) := (M₂₁.map φ).mulVecLin
  have hfP_eq : fP = f₁ + f₂ := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (P.map φ).mulVecLin v i = ((E₁.map φ).mulVecLin + (E₂.map φ).mulVecLin) v i
    rw [LinearMap.add_apply]
    change (P.map φ *ᵥ v) i = (E₁.map φ *ᵥ v + E₂.map φ *ᵥ v) i
    rw [← Matrix.add_mulVec, ← Matrix.map_add (⇑φ) (map_add _) E₁ E₂, hsum]
  have hf₁₂ : f₁.comp f₂ = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (E₁.map φ *ᵥ (E₂.map φ *ᵥ v)) i = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), h12,
      show (0 : Matrix (Fin g) (Fin g) R).map φ = 0 from Matrix.map_zero (⇑φ) (map_zero _),
      Matrix.zero_mulVec]; rfl
  have hf₂₁ : f₂.comp f₁ = 0 := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (E₂.map φ *ᵥ (E₁.map φ *ᵥ v)) i = 0
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), h21,
      show (0 : Matrix (Fin g) (Fin g) R).map φ = 0 from Matrix.map_zero (⇑φ) (map_zero _),
      Matrix.zero_mulVec]; rfl
  have hf₁₁ : f₁.comp f₁ = f₁ := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (E₁.map φ *ᵥ (E₁.map φ *ᵥ v)) i = (E₁.map φ *ᵥ v) i
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hE₁_idem]
  have hf₂₂ : f₂.comp f₂ = f₂ := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (E₂.map φ *ᵥ (E₂.map φ *ᵥ v)) i = (E₂.map φ *ᵥ v) i
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hE₂_idem]
  have hf₁₁' (v) : f₁ (f₁ v) = f₁ v := LinearMap.congr_fun hf₁₁ v
  have hf₂₂' (v) : f₂ (f₂ v) = f₂ v := LinearMap.congr_fun hf₂₂ v
  have hf₁₂' (v) : f₁ (f₂ v) = 0 := LinearMap.congr_fun hf₁₂ v
  have hf₂₁' (v) : f₂ (f₁ v) = 0 := LinearMap.congr_fun hf₂₁ v
  have h_sup : LinearMap.range fP = LinearMap.range f₁ ⊔ LinearMap.range f₂ := by
    apply le_antisymm
    · rintro y ⟨v, rfl⟩
      rw [hfP_eq]
      exact Submodule.add_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
    · refine sup_le ?_ ?_
      · rintro y ⟨v, rfl⟩
        refine ⟨f₁ v, ?_⟩
        rw [hfP_eq, LinearMap.add_apply, hf₁₁' v, hf₂₁' v, add_zero]
      · rintro y ⟨v, rfl⟩
        refine ⟨f₂ v, ?_⟩
        rw [hfP_eq, LinearMap.add_apply, hf₁₂' v, hf₂₂' v, zero_add]
  have h_disj : Disjoint (LinearMap.range f₁) (LinearMap.range f₂) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro y ⟨⟨v₁, rfl⟩, ⟨v₂, hv₂⟩⟩
    have h1 := congrArg f₁ hv₂
    rw [← hf₁₁' v₁, ← h1, hf₁₂' v₂]
    rfl
  have h_dim_sum : Module.finrank K (LinearMap.range fP) =
      Module.finrank K (LinearMap.range f₁) + Module.finrank K (LinearMap.range f₂) := by
    rw [h_sup, ← Submodule.finrank_sup_add_finrank_inf_eq, h_disj.eq_bot, finrank_bot, add_zero]
  let e_iso : LinearMap.range f₁ ≃ₗ[K] LinearMap.range f₂ :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨g₂₁ y, by
        obtain ⟨v, hv⟩ := hy
        refine ⟨M₂₁.map φ *ᵥ (E₁.map φ *ᵥ v), ?_⟩
        rw [← hv]
        change E₂.map φ *ᵥ (M₂₁.map φ *ᵥ (E₁.map φ *ᵥ v)) = M₂₁.map φ *ᵥ (E₁.map φ *ᵥ v)
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hM2221]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨g₁₂ y, by
        obtain ⟨v, hv⟩ := hy
        refine ⟨M₁₂.map φ *ᵥ (E₂.map φ *ᵥ v), ?_⟩
        rw [← hv]
        change E₁.map φ *ᵥ (M₁₂.map φ *ᵥ (E₂.map φ *ᵥ v)) = M₁₂.map φ *ᵥ (E₂.map φ *ᵥ v)
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hM1112]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add g₂₁ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul g₂₁ _ _)
      left_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        obtain ⟨v, hv⟩ := hy
        change M₁₂.map φ *ᵥ (M₂₁.map φ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hM1221, ← hv]
        exact hf₁₁' v
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext <| by
        obtain ⟨v, hv⟩ := hy
        change M₂₁.map φ *ᵥ (M₁₂.map φ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := φ), hM2112, ← hv]
        exact hf₂₂' v }
  have h_eq_dim : Module.finrank K (LinearMap.range f₁) = Module.finrank K (LinearMap.range f₂) :=
    e_iso.finrank_eq
  refine ⟨hE₁_idem, ?_⟩
  have hP2 : Module.finrank K (LinearMap.range fP) = 2 := hP_rank
  change Module.finrank K (LinearMap.range f₁) = 1
  omega

omit [NumberField.IsTotallyReal F] in
lemma carayol_morita_lie_log_of {u : New.FinPlace F} (U : CarayolLocalMatrixUnits 𝒪 u)
    {R : Type} [CommRing R] [IsLocalRing R]
    {A : Over (Spec (CommRingCat.of R))} [New.AddObj A]
    [New.ModuleObj (𝓞 (cmCompositum F d)) A]
    (quatAct : 𝒪.carrier → (A ⟶ A))
    (hquat_lin : ∀ q, New.IsLinear (R := 𝓞 (cmCompositum F d)) (quatAct q))
    (hquat_add : ∀ q₁ q₂, quatAct (q₁ + q₂) = quatAct q₁ + quatAct q₂)
    (hquat_mul : ∀ q₁ q₂, quatAct (q₁ * q₂) = quatAct q₂ ≫ quatAct q₁)
    (hquat_one : quatAct 1 = 𝟙 A)
    (hquat_int : ∀ a : 𝓞 F,
      quatAct ⟨algebraMap F D.Carrier (a : F), 𝒪.int_mem a⟩ =
        algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • 𝟙 A)
    (ρ : 𝓞 (cmCompositum F d) →+* R) (b : ℤ)
    (hb : ρ (carayolHalfInt F d - b) = 0)
    (hu : ∀ a : 𝓞 F, a ∈ u.asIdeal → ρ (algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a) = 0)
    {V : A.left.Opens} {z : Fin (carayolAbelianDim F) → Γ(A.left, V)}
    {mE : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) R}
    {mD : 𝒪.carrier → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) R}
    (hlie : New.IsLieChart A (𝟙 (Spec (CommRingCat.of R))) V z mE)
    (hmD : ∀ ⦃C : CommRingCat⦄ ⦃φ : CommRingCat.of R ⟶ C⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄,
      Spec.map φ ≫ 𝟙 _ = t → ∀ ⦃C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
        ⦃y : Over.mk t ⟶ A⦄, New.IsInfinitesimal ψ y → ∀ q : 𝒪.carrier,
        New.tangentCoords z (y ≫ quatAct q) = (mD q).map φ *ᵥ New.tangentCoords z y)
    {X₁ ξ₁ : Fin (carayolAbelianDim F) → R} {k₁ : Fin (carayolAbelianDim F)}
    (hk₁ : IsUnit (X₁ k₁))
    (heig₁ : ∀ a : 𝓞 (cmCompositum F d), mE a *ᵥ X₁ = ρ a • X₁)
    (h_im_eig : ∀ a : 𝓞 (cmCompositum F d),
      mE a * (mE (star (carayolHalfInt F d) - b) - ρ (carayolHalfInt F d - b) • 1) =
        ρ a • (mE (star (carayolHalfInt F d) - b) - ρ (carayolHalfInt F d - b) • 1))
    (hrank₁ : mD U.q₁₁ * (mE (star (carayolHalfInt F d) - b) - ρ (carayolHalfInt F d - b) • 1) =
      Matrix.vecMulVec X₁ ξ₁) :
    let ω₁ : ∀ ⦃C : CommRingCat⦄ ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄, (Over.mk t ⟶ A) → C :=
      fun ⦃_⦄ ⦃_⦄ y ↦ New.tangentCoords z (((star (carayolHalfInt F d) - b) • y) ≫ quatAct U.q₁₁) k₁
    ∀ ⦃C C' : CommRingCat⦄ ⦃ψ : C ⟶ C'⦄ [New.IsSqZeroExt ψ]
      ⦃t : Spec C ⟶ Spec (CommRingCat.of R)⦄ ⦃y : Over.mk t ⟶ A⦄, New.IsInfinitesimal ψ y →
      (∀ a : 𝓞 (cmCompositum F d), ω₁ (a • y) = Spec.preimage t (ρ a) * ω₁ y) ∧
      (ω₁ y = 0 → ω₁ (y ≫ quatAct U.q₁₂) = 0 → (star (carayolHalfInt F d) - b) • y = 0) ∧
      (∀ ⦃y' : Over.mk t ⟶ A⦄, New.IsInfinitesimal ψ y' → ω₁ (y + y') = ω₁ y + ω₁ y') ∧
      ψ (ω₁ y) = 0 ∧
      (∀ ⦃C₁ : CommRingCat⦄ ⦃χ : C ⟶ C₁⦄ ⦃t₁ : Spec C₁ ⟶ Spec (CommRingCat.of R)⦄
        (a : Over.mk t₁ ⟶ Over.mk t), a.left = Spec.map χ → ω₁ (a ≫ y) = χ (ω₁ y)) := by
  intro ω₁ C C' ψ hψ t y hy
  let βstar := star (carayolHalfInt F d) - (b : 𝓞 (cmCompositum F d))
  let φ : CommRingCat.of R ⟶ C := Spec.preimage t
  have ht : Spec.map φ ≫ 𝟙 (Spec (CommRingCat.of R)) = t := by simp [φ]
  have h_in : New.LandsIn (0 : Over.mk t ⟶ A).left V := (hlie.2 ht).1
  have h_smul {x : Over.mk t ⟶ A} (hx : New.IsInfinitesimal ψ x) (a) :
      New.tangentCoords z (a • x) = (mE a).map φ *ᵥ New.tangentCoords z x := ((hlie.2 ht).2 hx).1 a
  have hinf {x : Over.mk t ⟶ A} (hx : New.IsInfinitesimal ψ x) (q) :
      New.IsInfinitesimal ψ (x ≫ quatAct q) := by
    have _ := hquat_lin q
    rw [New.IsInfinitesimal, ← Category.assoc, hx, AddMonObj.zero_comp]
  let w : Over.mk t ⟶ A := βstar • y
  have hw : New.IsInfinitesimal ψ w := hy.smul βstar
  have hM₀ : mE βstar - ρ (carayolHalfInt F d - b) • 1 = mE βstar := by simp [hb]
  have h_coords (x : Over.mk t ⟶ A) (hx : New.IsInfinitesimal ψ x) :
      New.tangentCoords z ((βstar • x) ≫ quatAct U.q₁₁) =
        ((fun i ↦ φ (ξ₁ i)) ⬝ᵥ New.tangentCoords z x) • (fun i ↦ φ (X₁ i)) := by
    have h1 := hmD ht (hx.smul βstar) U.q₁₁
    rw [h_smul hx βstar, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← hM₀, hrank₁] at h1
    rw [h1]; ext i
    simp only [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h_u_kill_gen {T : Over (Spec (CommRingCat.of R))} {v : T ⟶ A}
      (hv : ∀ a ∈ u.asIdeal, algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • v = 0)
      {q : 𝒪.carrier} (hq : MemQuatOrderIdeal 𝒪 u.asIdeal q) : v ≫ quatAct q = 0 := by
    obtain ⟨s, hs_mem, rfl⟩ := hq
    let qa : 𝒪.carrier →+ (T ⟶ A) := AddMonoidHom.mk' (fun r ↦ v ≫ quatAct r) fun r₁ r₂ ↦ by
      rw [hquat_add, AddMonObj.comp_add]
    change qa (∑ p ∈ s, _) = 0; rw [map_sum]
    exact Finset.sum_eq_zero fun p hp ↦ by
      have := hquat_lin p.2
      change v ≫ quatAct (_ * p.2) = 0
      rw [hquat_mul, ← Category.assoc, hquat_int, New.ModuleObj.comp_smul, Category.comp_id,
        ← New.IsLinear.smul_comp, hv p.1 (hs_mem p hp), AddMonObj.zero_comp]
  refine ⟨fun a ↦ ?_, fun h1 h2 ↦ ?_, fun y' hy' ↦ ?_,
    New.IsEtaleChart.map_tangentCoords_eq_zero h_in (hinf hw U.q₁₁) k₁, fun C₁ χ t₁ a ha ↦ ?_⟩
  · have h_eq : (βstar • (a • y)) ≫ quatAct U.q₁₁ = a • (w ≫ quatAct U.q₁₁) := by
      have := hquat_lin U.q₁₁; rw [smul_comm, New.IsLinear.smul_comp]
    rw [show ω₁ (a • y) = New.tangentCoords z ((βstar • (a • y)) ≫ quatAct U.q₁₁) k₁ from rfl,
      h_eq, h_smul (hinf hw U.q₁₁) a, h_coords y hy]
    have he := congrArg (fun v : Fin (carayolAbelianDim F) → R ↦
      ((fun i ↦ φ (ξ₁ i)) ⬝ᵥ New.tangentCoords z y) * φ (v k₁)) (heig₁ a)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul] at he
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      show ((mE a).map φ *ᵥ fun i ↦ φ (X₁ i)) k₁ = φ ((mE a *ᵥ X₁) k₁) from by
        simp [Matrix.mulVec, dotProduct],
      he, show ω₁ y = ((fun i ↦ φ (ξ₁ i)) ⬝ᵥ New.tangentCoords z y) * φ (X₁ k₁) from
        congrFun (h_coords y hy) k₁]
    ring
  · have h_zero {x : Over.mk t ⟶ A} (hx : New.IsInfinitesimal ψ x) (hω : ω₁ x = 0) :
        (βstar • x) ≫ quatAct U.q₁₁ = 0 :=
      hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in (hinf (hx.smul βstar) U.q₁₁) <| by
        rw [h_coords x hx, show (fun i ↦ φ (ξ₁ i)) ⬝ᵥ New.tangentCoords z x = 0 from
          (hk₁.map φ.hom).mul_right_eq_zero.mp (by rw [mul_comm]; exact (congrFun (h_coords x hx) k₁).symm.trans hω),
          zero_smul]
    have hw_q11 : w ≫ quatAct U.q₁₁ = 0 := h_zero hy h1
    have hw_q12_q11 : (w ≫ quatAct U.q₁₂) ≫ quatAct U.q₁₁ = 0 := by
      have := hquat_lin U.q₁₂; simpa [w] using h_zero (hinf hy U.q₁₂) h2
    have h_u_kill (a : 𝓞 F) (ha : a ∈ u.asIdeal) :
        algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a • w = 0 := by
      let a' := algebraMap (𝓞 F) (𝓞 (cmCompositum F d)) a
      exact hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in (hw.smul a') <| by
        rw [h_smul hw a', h_smul hy βstar, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← hM₀,
          h_im_eig a', hu a ha, zero_smul]; simp [Matrix.zero_mulVec]
    have hq_sub (q₁ q₂ : 𝒪.carrier) : quatAct (q₁ - q₂) = quatAct q₁ - quatAct q₂ :=
      (AddMonoidHom.mk' quatAct hquat_add).map_sub q₁ q₂
    have hw_q12 : w ≫ quatAct U.q₁₂ = 0 := by
      have hk := h_u_kill_gen h_u_kill U.mul₁₁₁₂
      rwa [hq_sub, AddGrpObj.comp_sub, hquat_mul, ← Category.assoc, hw_q12_q11, zero_sub, neg_eq_zero] at hk
    have hw_q22 : w ≫ quatAct U.q₂₂ = 0 := by
      have hk := h_u_kill_gen h_u_kill U.mul₂₁₁₂
      rwa [hq_sub, AddGrpObj.comp_sub, hquat_mul, ← Category.assoc, hw_q12, AddMonObj.zero_comp, zero_sub, neg_eq_zero] at hk
    have hk := h_u_kill_gen h_u_kill U.sum_one
    rwa [hq_sub, AddGrpObj.comp_sub, hquat_add, AddMonObj.comp_add, hquat_one, Category.comp_id,
      hw_q11, hw_q22, add_zero, zero_sub, neg_eq_zero] at hk
  · have hlin := hquat_lin U.q₁₁
    have h_eq : (βstar • (y + y')) ≫ quatAct U.q₁₁ =
        (βstar • y) ≫ quatAct U.q₁₁ + (βstar • y') ≫ quatAct U.q₁₁ := by
      rw [smul_add, AddMonObj.add_comp]
    change New.tangentCoords z ((βstar • (y + y')) ≫ quatAct U.q₁₁) k₁ = _
    rw [h_eq, hlie.tangentCoords_add ht (hinf hw U.q₁₁) (hinf (hy'.smul βstar) U.q₁₁)]
    rfl
  · have hlin := hquat_lin U.q₁₁
    have h_eq : (βstar • (a ≫ y)) ≫ quatAct U.q₁₁ = a ≫ ((βstar • y) ≫ quatAct U.q₁₁) := by
      rw [← New.ModuleObj.comp_smul, Category.assoc]
    change New.tangentCoords z ((βstar • (a ≫ y)) ≫ quatAct U.q₁₁) k₁ = _
    rw [h_eq, New.IsEtaleChart.tangentCoords_comp (hlie.2 ht).1 (hinf hw U.q₁₁) a ha]
    rfl


end Lib.HilbertGalois.Carayol
