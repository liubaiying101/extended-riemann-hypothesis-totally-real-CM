module

public import Lib.HilbertModularForms.Geometry.Engine.RMAddModuleObj
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertModularForms.Geometry.Engine.RMAppTopFiniteLocal
import Lib.HilbertModularForms.Geometry.Engine.RMChartLinear
import Lib.HilbertModularForms.Geometry.Engine.RMLieChartHelpers
import Lib.HilbertModularForms.Geometry.Engine.RMLieDualHelpers
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Lib.Shimura.Deformation.TangentBound
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma exists_dual_generator_of_rmModuli2 [IsNoetherianRing O]
    (hdiscr : IsUnit (NumberField.discr F : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    (h_relDim : PureRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom)
    (toBase : rmModuli2 Xsh ⟶ Spec (.of O))
    (hred : IsReduced (rmModuli2 Xsh))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (x₀ : Spec (.of k) ⟶ rmModuli2 Xsh) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    ∃ (W : (rmModuli2 Xsh).Opens) (hW : IsAffineOpen W)
      (φ₀ : Γ(rmModuli2 Xsh, W) ⟶ .of k) (_ : Spec.map φ₀ ≫ hW.fromSpec = x₀)
      (V : A₂.toOver.left.Opens) (z : Fin (Module.finrank ℚ F) → Γ(A₂.toOver.left, V))
      (m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(rmModuli2 Xsh, W))
      (l₀ : Fin (Module.finrank ℚ F) → k),
      IsLieChart A₂.toOver hW.fromSpec V z m ∧
      Submodule.span k (Set.range fun a : 𝓞 F ↦ ((m a).map φ₀.hom)ᵀ *ᵥ l₀) = ⊤ := by
  classical
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
  have hA_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr ⟨A₂.smooth, h_relDim⟩
  obtain ⟨V, z, hxV, hz⟩ := exists_isEtaleChart
    ((AddMonObj.zero (X := A₂.toOver)).left (x₀ (IsLocalRing.closedPoint k))) hA_sm
  obtain ⟨W, hW, hxW, hW_le⟩ := exists_isAffineOpen_mem_and_subset
    (U := (AddMonObj.zero (X := A₂.toOver)).left ⁻¹ᵁ V) hxV
  obtain ⟨m, hlie⟩ := isLieChart_of_etale_zero_preimage hW hz hW_le
  obtain ⟨φ₀, hφ₀⟩ := landsIn_opensRange.mp (by rw [hW.opensRange_fromSpec]; exact landsIn_iff_mem.mpr hxW)
  obtain ⟨hm1, hm_add, hm_mul⟩ := ringHom_of_isLieChart (isLieChart_map hφ₀ hlie)
  let g := Module.finrank ℚ F
  let b := rmIntBasis F
  let m₀ (a : 𝓞 F) := (m a).map φ₀.hom
  have hdiscr_k : (NumberField.discr F : k) ≠ 0 := by
    let f : (.of O : CommRingCat) ⟶ .of k := Spec.preimage (x₀ ≫ toBase)
    have h := (IsUnit.map (f.hom : O →+* k) hdiscr).ne_zero
    rwa [map_intCast] at h
  obtain ⟨v₀, hdet_ne⟩ := exists_cyclic_vec_over_field hdiscr_k b m₀ hm1 hm_add hm_mul
    fun c ↦ rmModuli2_lieChart_generic_charpoly Xsh A₂ eA act h_act_eA hred hW
      ⟨x₀ (IsLocalRing.closedPoint k), hxW⟩ hlie b φ₀.hom c
  have hunit : IsUnit (Matrix.of fun row j ↦ (m₀ (b j) *ᵥ v₀) row).det := Ne.isUnit hdet_ne
  obtain ⟨toDual, htoDual_inj, htoDual_mul⟩ := exists_frobenius_dual_charP (F := F) (k := k) (p := p)
  let act₀ := rmMatrixAlgHom m₀ hm1 hm_add hm_mul
  let ψ₀ : (k ⊗[ℤ] 𝓞 F) →ₗ[k] (Fin g → k) :=
    { toFun x := act₀ x *ᵥ v₀
      map_add' _ _ := by simp [map_add, add_mulVec]
      map_smul' _ _ := by simp [map_smul, smul_mulVec] }
  have : Nonempty (Fin g) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hψ₀_surj : Function.Surjective ψ₀ := by
    have hspan := (basisOfLinearIndependentOfCardEqFinrank
      (Matrix.linearIndependent_cols_of_det_ne_zero hunit.ne_zero) (by simp)).span_eq
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨1 ⊗ₜ[ℤ] b j, ?_⟩
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank, ψ₀] using
      congrArg (· *ᵥ v₀) (rmMatrixAlgHom_tmul m₀ hm1 hm_add hm_mul (b j))
  let ψ := LinearEquiv.ofBijective ψ₀
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis k b), Module.finrank_fin_fun,
        Fintype.card_fin])).mpr hψ₀_surj,
    hψ₀_surj⟩
  let l₀ : Fin g → k := fun j ↦ toDual 1 (ψ.symm (Pi.single j 1))
  have hl_dual (a : 𝓞 F) (w : Fin g → k) :
      w ⬝ᵥ (m₀ a)ᵀ *ᵥ l₀ = toDual (1 ⊗ₜ[ℤ] a) (ψ.symm w) := by
    have hm_ψ : ψ ((1 ⊗ₜ[ℤ] a) * ψ.symm w) = m₀ a *ᵥ w := by
      change act₀ ((1 ⊗ₜ[ℤ] a) * ψ.symm w) *ᵥ v₀ = _
      rw [map_mul, rmMatrixAlgHom_tmul, ← Matrix.mulVec_mulVec]
      exact congrArg (m₀ a *ᵥ ·) (ψ.apply_symm_apply w)
    have hdot (u : Fin g → k) : u ⬝ᵥ l₀ = toDual 1 (ψ.symm u) := by
      conv_rhs => rw [← Finset.univ_sum_single u]
      simp only [map_sum, dotProduct, l₀]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show Pi.single j (u j) = u j • Pi.single j 1 by ext l; by_cases h : l = j <;> simp [h],
        LinearEquiv.map_smul, LinearMap.map_smul, smul_eq_mul, mul_comm]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hdot (m₀ a *ᵥ w), ← hm_ψ, ψ.symm_apply_apply]
    simpa [mul_one] using (htoDual_mul (1 ⊗ₜ[ℤ] a) 1 (ψ.symm w)).symm
  have hli : LinearIndependent k (fun j ↦ (m₀ (b j))ᵀ *ᵥ l₀) :=
    linearIndependent_iff'.mpr fun s c hc j hj ↦ by
      have hsum : ∑ j ∈ s, c j • (1 ⊗ₜ[ℤ] b j : k ⊗[ℤ] 𝓞 F) = 0 := by
        apply htoDual_inj
        refine LinearMap.ext fun u ↦ ?_
        obtain ⟨w, rfl⟩ := ψ.symm.surjective u
        simpa [dotProduct_sum, dotProduct_smul, hl_dual, map_sum, map_smul] using
          congrArg (w ⬝ᵥ ·) hc
      simp only [← Algebra.TensorProduct.basis_apply b] at hsum
      exact linearIndependent_iff'.mp (Algebra.TensorProduct.basis k b).linearIndependent s c hsum j hj
  have hspan : Submodule.span k (Set.range fun j ↦ (m₀ (b j))ᵀ *ᵥ l₀) = ⊤ := by
    simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using
      (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).span_eq
  exact ⟨W, hW, φ₀, hφ₀, V, z, m, l₀, hlie, eq_top_iff.mpr fun w _ ↦
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨b j, rfl⟩) (hspan ▸ Submodule.mem_top)⟩

omit [NumberField F] [IsTotallyReal F] in
open scoped MonObj in
lemma isMonHom_of_isAddMonHom_baseChange {S : Scheme.{0}}
    {k R : Type} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R] [FiniteDimensional k R]
    (π_R : R →ₐ[k] k) (t₀ t₁ : Spec (.of R) ⟶ S)
    (A₂ : AbelianScheme S) [IsCommMonObj A₂.toOver]
    (ν : (Over.pullback t₀).obj A₂.toOver ⟶ (Over.pullback t₁).obj A₂.toOver) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    IsAddMonHom ν →
      IsMonHom (M := (A₂.baseChange t₀).toOver) (N := (A₂.baseChange t₁).toOver) ν := by
  intro _ _ h
  have one_eq (t : Spec (.of R) ⟶ S) :
      η[(A₂.baseChange t).toOver] =
        (0 : 𝟙_ (Over (Spec (.of R))) ⟶ (Over.pullback t).obj A₂.toOver) := by
    refine over_pullback_hom_ext ?_
    have h1 : η[(A₂.baseChange t).toOver].left ≫
        ((Over.mapPullbackAdj t).counit.app A₂.toOver).left = t ≫ A₂.zeroSection := by
      change (A₂.baseChange t).zeroSection ≫ pullback.fst A₂.toOver.hom t = _
      rw [A₂.zeroSection_baseChange t]
      exact pullback.lift_fst _ _ _
    have h0 : (0 : 𝟙_ (Over (Spec (.of R))) ⟶ (Over.pullback t).obj A₂.toOver).left ≫
        ((Over.mapPullbackAdj t).counit.app A₂.toOver).left = t ≫ A₂.zeroSection := by
      let _ : ModuleObj ℤ A₂.toOver := inferInstance
      have hbc := isGroupBaseChange_counit (O := ℤ) (A := A₂.toOver) t
      have hpt_l := congrArg Over.Hom.left
        (LinearEquiv.map_zero (hbc.pointEquiv (T := 𝟙_ (Over (Spec (.of R))))))
      change (0 : 𝟙_ (Over (Spec (.of R))) ⟶ (Over.pullback t).obj A₂.toOver).left ≫ _ =
        (0 : (Over.map t).obj (𝟙_ (Over (Spec (.of R)))) ⟶ A₂.toOver).left at hpt_l
      rw [hpt_l]
      change (SemiCartesianMonoidalCategory.toUnit ((Over.map t).obj (𝟙_ (Over (Spec (.of R))))) ≫
        (AddMonObj.zero : 𝟙_ _ ⟶ A₂.toOver)).left = _
      dsimp [Over.comp_left, Over.toUnit_left, Over.map_obj_hom, Over.tensorUnit_hom]
      rw [Category.id_comp]
      rfl
    exact h1.trans h0.symm
  let ν' : (A₂.baseChange t₀).toOver ⟶ (A₂.baseChange t₁).toOver := ν
  have h_one : η[(A₂.baseChange t₀).toOver] ≫ ν' = η[(A₂.baseChange t₁).toOver] := by
    rw [one_eq t₀, one_eq t₁]
    exact h.zero_hom
  exact isMonHom_of_one_hom_of_flat
    (abelianScheme_isIso_appTop_of_finiteLocal π_R (A₂.baseChange t₀)) ν' h_one

noncomputable def rmModuli2FiberMap {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A]
    {S' S'' : Scheme.{0}} {b : S' ⟶ S''} {t' : S' ⟶ S} {t : S'' ⟶ S} (h : b ≫ t = t') :
    (Over.map b).obj ((Over.pullback t').obj A) ⟶ (Over.pullback t).obj A :=
  let φ : (Over.map t).obj ((Over.map b).obj ((Over.pullback t').obj A)) ⟶ A :=
    Over.homMk ((Over.mapPullbackAdj t').counit.app A).left (by
      erw [Over.w ((Over.mapPullbackAdj t').counit.app A)]
      simp only [Over.map_obj_hom, Category.assoc, h]
      rfl)
  (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.symm φ

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2FiberMap_comp_counit {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A]
    {S' S'' : Scheme.{0}} {b : S' ⟶ S''} {t' : S' ⟶ S} {t : S'' ⟶ S} (h : b ≫ t = t') :
    (rmModuli2FiberMap A h).left ≫ ((Over.mapPullbackAdj t).counit.app A).left =
      ((Over.mapPullbackAdj t').counit.app A).left := by
  dsimp only [rmModuli2FiberMap]
  exact congrArg CommaMorphism.left <|
    (isGroupBaseChange_counit (O := 𝓞 F) t).pointEquiv.apply_symm_apply _

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2FiberMap_isGroupBaseChange {S : Scheme.{0}} (A : Over S) [AddObj A] [ModuleObj (𝓞 F) A]
    {S' S'' : Scheme.{0}} {b : S' ⟶ S''} {t' : S' ⟶ S} {t : S'' ⟶ S} (h : b ≫ t = t') :
    IsGroupBaseChange (R := 𝓞 F) b (rmModuli2FiberMap A h) := by
  rcases h with rfl
  have ht := isGroupBaseChange_counit (O := 𝓞 F) (A := A) t
  have ht' := isGroupBaseChange_counit (O := 𝓞 F) (A := A) (b ≫ t)
  have h_left := rmModuli2FiberMap_comp_counit A (rfl : b ≫ t = b ≫ t)
  refine ⟨IsPullback.of_right (by simpa only [h_left] using ht'.isPullback)
    (rmModuli2FiberMap A rfl).w ht.isPullback, fun {U} ↦ ?_⟩
  let eIso : (Over.map t).obj ((Over.map b).obj U) ≅ (Over.map (b ≫ t)).obj U :=
    Over.isoMk (Iso.refl _) (by simp)
  have h_eq (u : U ⟶ (Over.pullback (b ≫ t)).obj A) :
      ht.pointEquiv ((Over.map b).map u ≫ rmModuli2FiberMap A rfl) = eIso.hom ≫ ht'.pointEquiv u := by
    apply Over.OverMorphism.ext
    change u.left ≫ (rmModuli2FiberMap A rfl).left ≫ ((Over.mapPullbackAdj t).counit.app A).left =
      𝟙 _ ≫ u.left ≫ ((Over.mapPullbackAdj (b ≫ t)).counit.app A).left
    rw [h_left, Category.id_comp]
  exact ⟨fun u v ↦ ht.pointEquiv.injective <| by
      simp only [h_eq, ht'.pointEquiv.map_add, comp_add, ht.pointEquiv.map_add],
    fun c u ↦ ht.pointEquiv.injective <| by
      simp only [h_eq, ht'.pointEquiv.map_smul, ModuleObj.comp_smul, ht.pointEquiv.map_smul]⟩

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_agreeModEps_kill {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A] (g : ℕ) (hg : SmoothOfRelativeDimension g A.hom)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ S} {z : Spec (.of (TrivSqZeroExt k k)) ⟶ S}
    (_hq : sqZeroReduction k k ≫ z = x₀) {T : Over (Spec (.of (TrivSqZeroExt k k)))}
    {y : T ⟶ (Over.pullback z).obj A}
    (h_agree : ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
      (t : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z).pointEquiv (t ≫ y) = 0) :
    p • y = 0 := by
  refine Over.OverMorphism.ext (hom_ext_of_cover .one fun _ A₀ t _ ↦ ?_)
  obtain ⟨B, ψ, b, h_over, h_sq, -⟩ := exists_isReductionModEps (t ≫ T.hom)
  let τ : Over.mk (t ≫ T.hom) ⟶ T := Over.homMk t
  have h_tiny : IsInfinitesimal ψ (τ ≫ y) := by
    simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section] using
      h_agree B b (Over.homMk _ h_over ≫ τ)
  have hA_pb : SmoothOfRelativeDimension g ((Over.pullback z).obj A).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z).isPullback hg
  have h_kill := h_tiny.nsmul_eq_zero hA_pb (mkIdTerminal.from _)
    (natCast_eq_zero_of_over_charP (l := p) ((t ≫ T.hom) ≫ (specOver k _).hom))
  change (τ ≫ (p • y)).left = (τ ≫ 0).left
  rw [comp_nsmul, h_kill, AddMonObj.comp_zero]

omit [NumberField.IsTotallyReal F] in
lemma rmModuli2_drinfeld_lift_ringChar {S : Scheme.{0}} (A : Over S)
    [AddObj A] [ModuleObj (𝓞 F) A] (hg : SmoothOfRelativeDimension (Module.finrank ℚ F) A.hom)
    (hA_ab : New.IsAbelianScheme A)
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ S} {z z' : Spec (.of (TrivSqZeroExt k k)) ⟶ S}
    (hq : sqZeroReduction k k ≫ z = x₀) (hq' : sqZeroReduction k k ≫ z' = x₀) :
    ∃ G : (Over.pullback z).obj A ⟶ (Over.pullback z').obj A,
      IsAdditive G ∧
      rmModuli2FiberMap A hq ≫ G = p • rmModuli2FiberMap A hq' ∧
      ∀ (T : Over (Spec (.of (TrivSqZeroExt k k))))
        (y' : T ⟶ (Over.pullback z').obj A) (y : T ⟶ (Over.pullback z).obj A),
        (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
          (t : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
          (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z').pointEquiv (t ≫ y') =
            Over.homMk (𝟙 (Spec B)) (by simp [hq, hq']) ≫
              (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z).pointEquiv (t ≫ y)) →
        y ≫ G = p • y' := by
  let _ := hA_ab
  choose V c hV_mem hV using fun a : A.left ↦ exists_isEtaleChart a hg
  let p_z : ((Over.map z).obj ((Over.pullback z).obj A)).left ⟶ A.left :=
    ((Over.mapPullbackAdj z).counit.app A).left
  have h_aff : ∀ a : ((Over.map z).obj ((Over.pullback z).obj A)).left,
      ∃ (D : CommRingCat) (j : Spec D ⟶ ((Over.map z).obj ((Over.pullback z).obj A)).left),
        IsOpenImmersion j ∧ a ∈ Set.range j ∧
          Set.range j ⊆ ↑(p_z ⁻¹ᵁ V (p_z a)) := fun a ↦ by
    obtain ⟨W, hW, haW, hWU⟩ :=
      exists_isAffineOpen_mem_and_subset (U := p_z ⁻¹ᵁ V (p_z a)) (hV_mem _)
    have h_coe : Set.range hW.fromSpec = (W : Set _) := by
      rw [← Scheme.Hom.coe_opensRange, hW.opensRange_fromSpec]
    refine ⟨Γ(((Over.map z).obj ((Over.pullback z).obj A)).left, W), hW.fromSpec, inferInstance,
      ?_, ?_⟩
    · rw [h_coe]; exact haW
    · rw [h_coe]; exact SetLike.coe_subset_coe.mpr hWU
  choose D j hj_open hj_mem hj_sub using h_aff
  let AgreeMod (T : Over (Spec (.of (TrivSqZeroExt k k))))
      (y' : T ⟶ (Over.pullback z').obj A) (y : T ⟶ (Over.pullback z).obj A) : Prop :=
    ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
      (t : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z').pointEquiv (t ≫ y') =
        Over.homMk (𝟙 (Spec B)) (by simp [hq, hq']) ≫
          (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z).pointEquiv (t ≫ y)
  have hcomp_nat (m : ℕ) (u : (Over.pullback z').obj A ⟶ (Over.pullback z').obj A) :
      u = 𝟙 _ → (m : 𝓞 F) • u = m • 𝟙 _ := by
    rintro rfl; exact Nat.cast_smul_eq_nsmul (𝓞 F) m _
  obtain ⟨G, hG_add, hG⟩ := exists_hom_of_rel ((p : 𝓞 F) • 𝟙 _) (AgreeMod _)
    (fun g h_agree B b t ↦ h_agree B b (t ≫ g))
    (fun {T} {y₁' y₂' y₁ y₂} h₁ h₂ B b t ↦ by
      rw [AddGrpObj.comp_sub, map_sub, h₁ B b t, h₂ B b t, AddGrpObj.comp_sub, map_sub,
        AddGrpObj.comp_sub])
    (fun {T} y' h_agree ↦ by
      rw [ModuleObj.comp_smul, Category.comp_id, Nat.cast_smul_eq_nsmul (𝓞 F)]
      exact rmModuli2_agreeModEps_kill A (Module.finrank ℚ F) hg hq' fun B b t ↦ by
        simpa [AddMonObj.comp_zero] using h_agree B b t)
    (.ofArrows _ j)
    (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ ((Scheme.ofArrows_mem_precoverage_iff _).mpr
      ⟨fun a ↦ ⟨a, hj_mem a⟩, hj_open⟩))
    fun _ _ ⟨a⟩ ↦ by
      obtain ⟨B, ψ, b, h_sq, hψ, -, h_fac⟩ :=
        exists_isReductionModEps (j a ≫ ((Over.pullback z).obj A).hom)
      have h_base :
          (Spec.map ψ ≫ j a ≫ p_z) ≫ A.hom =
            Spec.map ψ ≫ (j a ≫ ((Over.pullback z).obj A).hom) ≫ z' := by
        erw [Category.assoc, Category.assoc, Over.w ((Over.mapPullbackAdj z).counit.app A)]
        change Spec.map ψ ≫ j a ≫ (((Over.pullback z).obj A).hom ≫ z) = _
        rw [← Category.assoc (j a), ← Category.assoc (Spec.map ψ), h_sq,
          Category.assoc, hq, ← hq', ← Category.assoc _ _ z', ← h_sq, Category.assoc, Category.assoc]
      obtain ⟨y, ⟨hy_red, -⟩, -⟩ :=
        hV (p_z a)
          (t := (j a ≫ ((Over.pullback z).obj A).hom) ≫ z')
          (Spec.map ψ ≫ j a ≫ p_z) _
          (fun x _ ↦ hj_sub a ⟨Spec.map ψ x, rfl⟩) h_base (hψ.coe_surjective.comp_left _).choose_spec
      refine ⟨(isGroupBaseChange_counit (O := 𝓞 F) (A := A) z').pointEquiv.symm y, fun _ _ t ↦ ?_⟩
      obtain ⟨l, hl⟩ := h_fac t.w
      ext
      simp [IsGroupBaseChange.pointEquiv, ← hl, hy_red, p_z]
  have h_val (T : Over (Spec (.of (TrivSqZeroExt k k))))
      (y' : T ⟶ (Over.pullback z').obj A) (y : T ⟶ (Over.pullback z).obj A)
      (h_agree : AgreeMod T y' y) : y ≫ G = p • y' := by
    have h := hG T y' y h_agree
    rwa [ModuleObj.comp_smul, Category.comp_id, Nat.cast_smul_eq_nsmul (𝓞 F)] at h
  refine ⟨G, hG_add, h_val _ (rmModuli2FiberMap A hq') (rmModuli2FiberMap A hq) fun B b t ↦ ?_, h_val⟩
  rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]; ext
  have hl1 : (rmModuli2FiberMap A hq').left ≫ ((Over.mapPullbackAdj z').counit.app A).left =
      ((Over.mapPullbackAdj x₀).counit.app A).left := rmModuli2FiberMap_comp_counit A hq'
  have hl2 : (rmModuli2FiberMap A hq).left ≫ ((Over.mapPullbackAdj z).counit.app A).left =
      ((Over.mapPullbackAdj x₀).counit.app A).left := rmModuli2FiberMap_comp_counit A hq
  simp only [Over.comp_left, Over.homMk_left, Over.map_map_left, Category.assoc]
  change t.left ≫ (rmModuli2FiberMap A hq').left ≫ ((Over.mapPullbackAdj z').counit.app A).left =
    𝟙 (Spec B) ≫ t.left ≫ (rmModuli2FiberMap A hq).left ≫ ((Over.mapPullbackAdj z).counit.app A).left
  rw [hl1, Category.id_comp, hl2]


end Lib.HilbertModularForms.Geometry.Engine
