module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaJointHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

public section
noncomputable section
open AlgebraicGeometry CategoryTheory CommRingCat Limits Matrix NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField
namespace Lib.HilbertModularForms.Geometry.Engine
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section Helpers
open TrivSqZeroExt
open scoped TensorProduct

noncomputable def rmIntBasis (F : Type) [Field F] [NumberField F] :
    Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F) :=
  (NumberField.RingOfIntegers.basis F).reindex (Fintype.equivFinOfCardEq <| by
    rw [← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis F), NumberField.RingOfIntegers.rank])

omit [NumberField.IsTotallyReal F] in
lemma isLieChart_map {S : Scheme} {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {B C : CommRingCat} {s : Spec B ⟶ S} {t : Spec C ⟶ S} {φ : B ⟶ C} (h : Spec.map φ ≫ s = t)
    {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) B}
    (hlie : IsLieChart A s V z m) : IsLieChart A t V z (fun a ↦ (m a).map φ.hom) :=
  IsLieChart.of_isEtaleChart hlie.1 (fun _ _ _ ht ↦ hlie.zero_landsIn (by rw [Spec.map_comp_assoc, h, ht]))
    (fun _ _ _ ht _ _ _ _ hy a ↦ by
      rw [Matrix.map_map]; exact ((hlie.2 (by rw [Spec.map_comp_assoc, h, ht])).2 hy).1 a)
    (fun _ _ _ ht _ _ _ _ _ hy hx ↦ hlie.tangentCoords_add (by rw [Spec.map_comp_assoc, h, ht]) hy hx)

omit [NumberField.IsTotallyReal F] in
lemma ringHom_of_isLieChart {S : Scheme} {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {B : CommRingCat} {s : Spec B ⟶ S} {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) B} (hlie : IsLieChart A s V z m) :
    m 1 = 1 ∧ (∀ a c, m (a + c) = m a + m c) ∧ (∀ a c, m (a * c) = m a * m c) := by
  let g := Module.finrank ℚ F; let φ : B ⟶ .of (TrivSqZeroExt B B) := ofHom (inlHom B B)
  have h_in : LandsIn (0 : Over.mk (Spec.map φ ≫ s) ⟶ A).left V := hlie.zero_landsIn rfl
  choose y hy hy_c using fun k : Fin g ↦
    (hlie.1.existsUnique_tangentCoords_eq h_in isSqZeroExt_fstHom (inr ∘ Pi.single k 1) (by simp)).exists
  have hact := fun k a ↦ ((hlie.2 rfl).2 (hy k)).1 a
  have hcol (M N : Matrix (Fin g) (Fin g) B) (h : ∀ k, M.map φ.hom *ᵥ (inr ∘ Pi.single k 1) =
      N.map φ.hom *ᵥ (inr ∘ Pi.single k 1)) : M = N := by
    ext i k; simpa [mulVec, dotProduct, φ, inlHom] using congrArg (fun f : Fin g → _ ↦ (f i).snd) (h k)
  refine ⟨hcol _ 1 fun k ↦ by simpa [hy_c k] using (hact k 1).symm, fun a c ↦ hcol _ _ fun k ↦ ?_,
    fun a c ↦ hcol _ _ fun k ↦ ?_⟩
  · have h1 := ((hlie.2 rfl).2 ((hy k).smul a)).2 _ ((hy k).smul c)
    rw [← add_smul] at h1; simpa [hact k, add_mulVec, Matrix.map_add, hy_c k] using h1
  · have h1 := ((hlie.2 rfl).2 ((hy k).smul c)).1 a
    rw [← mul_smul, hact k (a * c), hact k c, hy_c k] at h1; simpa [Matrix.map_mul, Matrix.mulVec_mulVec] using h1

omit [NumberField.IsTotallyReal F] in
lemma isLieChart_of_etale_zero_preimage {S : Scheme} {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {W : S.Opens} (hW : IsAffineOpen W) {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    (hz : IsEtaleChart A.hom V z) (hW_le : W ≤ (AddMonObj.zero (X := A)).left ⁻¹ᵁ V) :
    ∃ m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(S, W), IsLieChart A hW.fromSpec V z m := by
  let g := Module.finrank ℚ F; let B := Γ(S, W)
  let inl : B ⟶ .of (TrivSqZeroExt B (Fin g ⊕ Fin g → B)) := ofHom (inlHom B _)
  let fst : .of (TrivSqZeroExt B (Fin g ⊕ Fin g → B)) ⟶ B := ofHom (fstHom (B : Type) B _).toRingHom
  have h_in {C : CommRingCat} {φ : B ⟶ C} : LandsIn (0 : Over.mk (Spec.map φ ≫ hW.fromSpec) ⟶ A).left V := by
    rw [Hom.zero_def]; exact ((landsIn_fromSpec hW (𝟙 _)).mono hW_le).comp _
  choose Y hY hY_c using fun c : Fin g → Fin g ⊕ Fin g ↦
    (hz.existsUnique_tangentCoords_eq (t := Spec.map inl ≫ hW.fromSpec) (h_in (φ := inl))
      (isSqZeroExt_fstHom (R := B) (M := Fin g ⊕ Fin g → B)) (inr ∘ (Pi.single · 1) ∘ c) (by simp)).exists
  let bmat (a : 𝓞 F) : Fin g → Fin g ⊕ Fin g → B := snd ∘ tangentCoords z (a • (Y Sum.inl + Y Sum.inr))
  have h_sa (a : 𝓞 F) {C C' : CommRingCat} {φ : B ⟶ C} {ψ : C ⟶ C'} [hψ : IsSqZeroExt ψ]
      {y y' : Over.mk (Spec.map φ ≫ hW.fromSpec) ⟶ A} (hy : IsInfinitesimal ψ y) (hy' : IsInfinitesimal ψ y') :
      tangentCoords z (a • (y + y')) = fun k ↦ φ ∘ bmat a k ⬝ᵥ (tangentCoords z y ⊕ᵥ tangentCoords z y') := by
    let L := tangentCoords z y ⊕ᵥ tangentCoords z y'
    have hL (i : Fin g ⊕ Fin g) : ψ (L i) = 0 := by
      cases i <;> simp [L, IsEtaleChart.map_tangentCoords_eq_zero h_in hy, IsEtaleChart.map_tangentCoords_eq_zero h_in hy']
    have h_univ : IsInfinitesimal fst (a • (Y Sum.inl + Y Sum.inr)) :=
      (show IsInfinitesimal fst (Y Sum.inl + Y Sum.inr) by rw [IsInfinitesimal, AddMonObj.comp_add, hY, hY, add_zero]).smul a
    algebraize [φ.hom]
    have hlc (u : Fin g ⊕ Fin g → B) : ψ (Fintype.linearCombination B L u) = 0 := by
      rw [Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [Algebra.smul_def, map_mul, hL i, mul_zero]
    let f_alg : TrivSqZeroExt B (Fin g ⊕ Fin g → B) →ₐ[B] C :=
      liftEquivOfComm ⟨Fintype.linearCombination B L, fun u v ↦ hψ.mul_eq_zero (hlc u) (hlc v)⟩
    let q : Over.mk (Spec.map φ ≫ hW.fromSpec) ⟶ Over.mk (Spec.map inl ≫ hW.fromSpec) :=
      Over.homMk (Spec.map (ofHom f_alg.toRingHom)) (by
        change Spec.map (ofHom f_alg.toRingHom) ≫ Spec.map inl ≫ hW.fromSpec = Spec.map φ ≫ hW.fromSpec
        rw [← Spec.map_comp_assoc, ← ofHom_comp]; congr 2; exact CommRingCat.hom_ext (RingHom.ext f_alg.commutes))
    have h_pb (c : Fin g → Fin g ⊕ Fin g) {x : Over.mk (Spec.map (ofHom (algebraMap B C)) ≫ hW.fromSpec) ⟶ A}
        (hx : IsInfinitesimal ψ x) (hx_c : tangentCoords z x = L ∘ c) : q ≫ Y c = x := by
      refine (hz.existsUnique_tangentCoords_eq h_in hψ (tangentCoords z x)
        (IsEtaleChart.map_tangentCoords_eq_zero h_in hx)).unique ⟨(hY c).precomp q rfl (φ ≫ ψ) ?_, ?_⟩ ⟨hx, rfl⟩
      · exact CommRingCat.hom_ext (RingHom.ext fun u ↦ by simp [f_alg, lift, hlc]; rfl)
      · rw [IsEtaleChart.tangentCoords_comp (z := z) h_in (hY c) q rfl]; simp [hY_c, hx_c, f_alg, funext_iff]
    have h_fst (k : Fin g) : (tangentCoords z (a • Y Sum.inl + a • Y Sum.inr) k).fst = 0 := by
      have h := IsEtaleChart.map_tangentCoords_eq_zero (z := z) h_in h_univ k; rw [← smul_add]; exact h
    have h_alg : algebraMap B C = φ.hom := rfl
    simpa [f_alg, h_pb Sum.inl hy rfl, h_pb Sum.inr hy' rfl, lift, h_fst, funext_iff, bmat,
      AddMonObj.comp_add, ModuleObj.comp_smul, Fintype.linearCombination_apply, Algebra.smul_def,
      Fintype.sum_sum_type, dotProduct, L, h_alg] using!
      IsEtaleChart.tangentCoords_comp (z := z) h_in h_univ q rfl
  refine ⟨fun a ↦ Matrix.toCols₁ (bmat a), IsLieChart.of_isEtaleChart hz (fun _ _ _ ht ↦ ht ▸ h_in) ?_ ?_⟩
  · intro _ φ₁ t₁ ht₁ _ _ _ y hy a; obtain rfl : Spec.map (𝟙 B ≫ φ₁) ≫ hW.fromSpec = t₁ := by simpa using ht₁
    simpa [dotProduct] using! h_sa a hy (AddMonObj.comp_zero _)
  · intro _ φ₁ t₁ ht₁ _ _ _ y x hy hx; obtain rfl : Spec.map (𝟙 B ≫ φ₁) ≫ hW.fromSpec = t₁ := by simpa using ht₁
    have hs : tangentCoords z ((1 : 𝓞 F) • (y + x)) =
        tangentCoords z ((1 : 𝓞 F) • (y + 0)) + tangentCoords z ((1 : 𝓞 F) • (0 + x)) := by
      simp only [h_sa 1 hy hx, h_sa 1 hy (AddMonObj.comp_zero _), h_sa 1 (AddMonObj.comp_zero _) hx]
      simp [funext_iff, dotProduct]
    simpa using hs

lemma rmComplexSpace_finrank : Module.finrank ℂ (RMComplexSpace F) = Module.finrank ℚ F := by
  have heqv : InfinitePlace F ≃ (F →ₐ[ℚ] ℂ) :=
    ⟨fun w ↦ (RingHom.equivRatAlgHom F ℂ) w.embedding, fun σ ↦ InfinitePlace.mk σ.toRingHom,
     fun w ↦ InfinitePlace.ext _ _ (by simp [RingHom.equivRatAlgHom]), fun σ ↦ AlgHom.ext fun x ↦ by
       simp [RingHom.equivRatAlgHom, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]⟩
  rw [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, Fintype.card_congr heqv, AlgHom.card ℚ F ℂ]

noncomputable def rmChartLinearEquiv {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F)
    {V : X.A_U.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(X.A_U.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ}
    (hlie : IsLieChart X.A_U (X.ηU τ) V z m) :
    { D : RMComplexSpace F ≃ₗ[ℂ] (Fin (Module.finrank ℚ F) → ℂ) //
      ∀ a v, D (rmIntAction a v) = m a *ᵥ D v } := by
  let u := X.u τ; let p := X.toFamily (X.ηU τ); let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)
  choose τ₀ jet using fun v : RMComplexSpace F ↦ (u.immersive 0).1.exists_isJet (M := ℂ) (.applyₗ v)
  let τv (v : RMComplexSpace F) : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ X.fiber (X.ηU τ) :=
    Over.homMk (τ₀ v) (by simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w)
  have zero_p : (AddMonObj.zero (X := X.fiber (X.ηU τ))).left ≫ p.left = X.ηU τ ≫ (AddMonObj.zero (X := X.A_U)).left := by
    have h := hbc.pullSection_comp 0; rw [map_zero] at h
    simpa [p, RMConcreteFamily.toFamily, Hom.zero_def] using h
  have zero_mem : LandsIn (X.ηU τ ≫ (AddMonObj.zero (X := X.A_U)).left) V := by
    simpa [Hom.zero_def] using hlie.zero_landsIn (φ := 𝟙 (CommRingCat.of ℂ)) (by rw [Spec.map_id, Category.id_comp])
  have h_inf (v : RMComplexSpace F) : IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (hbc.pointEquiv (τv v)) := by
    refine OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    have h_sec : specMap (fstHom ℂ ℂ ℂ).toRingHom ≫ specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) = 𝟙 _ := by
      rw [specMap, specMap, ← Spec.map_comp, ← ofHom_comp]
      exact (congrArg (fun f ↦ Spec.map (ofHom f)) (RingHom.ext fun _ ↦ rfl)).trans (Spec.map_id _)
    rw [Hom.zero_def]; change (u.expMap 0).left ≫ p.left = (specMap (fstHom ℂ ℂ ℂ).toRingHom ≫
      specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ X.ηU τ) ≫ (AddMonObj.zero (X := X.A_U)).left
    rw [map_zero, Hom.zero_def]; change (𝟙 _ ≫ (AddMonObj.zero (X := X.fiber (X.ηU τ))).left) ≫ p.left = _
    rw [Category.id_comp, zero_p, ← Category.assoc, h_sec, Category.id_comp]
  let D₀ : RMComplexSpace F →ₗ[ℂ] Fin (Module.finrank ℚ F) → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : RMComplexSpace F) : tangentCoords z (hbc.pointEquiv (τv v)) = inr ∘ D₀ v := by
    have h0 : LandsIn (atGeneric u.expMap 0 ≫ p.left) V := by
      change LandsIn ((u.expMap 0).left ≫ p.left) V
      rw [show (u.expMap 0).left = (AddMonObj.zero (X := X.fiber (X.ηU τ))).left from
        congrArg CommaMorphism.left (map_zero u.expMap), zero_p]
      exact zero_mem
    have h_eq : (hbc.pointEquiv (τv v)).left = τ₀ v ≫ p.left := rfl
    have hz0 : (0 : Over.mk (Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫ X.ηU τ) ⟶ X.A_U).left =
        Spec.map (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫ X.ηU τ ≫ (AddMonObj.zero (X := X.A_U)).left := by
      simp [Hom.zero_def]
    have h_base : atGeneric u.expMap 0 ≫ p.left = X.ηU τ ≫ (AddMonObj.zero (X := X.A_U)).left := by
      change (u.expMap 0).left ≫ p.left = _; rw [map_zero]; exact zero_p
    funext x
    have hp_jet := ((jet v).comp_hom p.left).ofSection_eq h0 (z x)
    have h_reg := PointFn.isRegularOn_ofSection (z x) (ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)))
      (X.ηU τ ≫ (AddMonObj.zero (X := X.A_U)).left) zero_mem
    simp only [tangentCoords, Function.comp_apply, D₀, LinearMap.pi_apply, ContinuousLinearMap.coe_coe,
      h_eq, hp_jet, hz0, h_reg, h_base]
    exact add_sub_cancel_left _ _
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback hbc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : tangentCoords z (hbc.pointEquiv (τv v)) = 0 := by rw [dv_eq, hv]; rfl
    have τ_zero : hbc.pointEquiv (τv v) = 0 :=
      hlie.1.eq_zero_of_tangentCoords_eq_zero (hlie.2 rfl).1 (h_inf v) h_coords_zero
    have const : τ₀ v ≫ p.left = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left :=
      (congrArg CommaMorphism.left τ_zero).trans (by simp [zero_p, Hom.zero_def])
    have h_jet_p := (jet v).comp_hom p.left; rwa [const] at h_jet_p
  let D := D₀.linearEquivOfInjective D₀_inj (by simpa using rmComplexSpace_finrank (F := F))
  have τ_F (a : 𝓞 F) (v : RMComplexSpace F) : τv (rmIntAction a v) = a • τv v := by
    have chain : IsJet (fun w ↦ atGeneric u.expMap (rmIntAction a w)) 0 (.applyₗ v) (τ₀ (rmIntAction a v)) :=
      (isJet_comp_iff (rmIntAction a).hasFDerivAt (u.immersive _).1).mpr (by simpa using jet _)
    refine OverMorphism.ext (chain.unique ?_)
    have h_jet_smul := (jet v).comp_hom (τ := (τv v).left) (Over.Hom.left (a • 𝟙 (X.fiber (X.ηU τ))))
    have h_fn : (fun w ↦ atGeneric u.expMap w ≫ (Over.Hom.left (a • 𝟙 _))) =
        fun w ↦ atGeneric u.expMap (rmIntAction a w) := funext fun w ↦ by
      change (u.expMap w).left ≫ (Over.Hom.left (a • 𝟙 _)) = (u.expMap (rmIntAction a w)).left
      rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id, ← X.u_smul τ]
    rwa [h_fn, ← Over.comp_left, ModuleObj.comp_smul, Category.comp_id] at h_jet_smul
  refine ⟨D, fun a v ↦ ?_⟩
  obtain ⟨h_act, -⟩ := (hlie.2 rfl).right (h_inf v)
  have h_snd := congrArg (fun c ↦ snd ∘ c) (h_act a)
  rw [← map_smul hbc.pointEquiv, ← τ_F, dv_eq, dv_eq] at h_snd
  simpa [mulVec_eq_sum, snd_sum, funext_iff, show ∀ w, D w = D₀ w from fun _ ↦ rfl, algebraMap_eq_inl] using h_snd

noncomputable def rmBasisEquiv (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F)) :
    { E : (Fin (Module.finrank ℚ F) → ℂ) ≃ₗ[ℂ] RMComplexSpace F //
      (∀ j x, rmIntAction (b j) (E x) = E ((Algebra.leftMulMatrix b (b j)).map (Int.castRingHom ℂ) *ᵥ x)) ∧
      (∀ x w, E x w = ∑ k, x k * (realEmb w (b k : F) : ℂ)) } := by
  let g := Module.finrank ℚ F
  let E₀ : (Fin g → ℂ) →ₗ[ℂ] RMComplexSpace F :=
    { toFun c w := ∑ k, c k * (realEmb w (b k : F) : ℂ)
      map_add' x y := by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' r x := by ext w; simp [Finset.mul_sum, mul_assoc] }
  let bQ := b.localizationLocalization ℚ ℤ⁰ F
  have heqv : Fin g ≃ (F →ₐ[ℚ] ℂ) := (Fintype.equivFinOfCardEq (AlgHom.card ℚ F ℂ)).symm
  have hM_det : (Algebra.embeddingsMatrixReindex ℚ ℂ bQ heqv)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact fun h0 ↦ Algebra.discr_not_zero_of_basis ℚ bQ
      (RingHom.injective (algebraMap ℚ ℂ) (by simp [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ heqv, h0]))
  have hE₀_inj : Function.Injective E₀ := (injective_iff_map_eq_zero E₀).mpr fun c hc ↦
    Matrix.eq_zero_of_mulVec_eq_zero hM_det (by
      ext i; simpa [E₀, mulVec, dotProduct, Algebra.embeddingsMatrixReindex, realEmb,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _),
        bQ, Module.Basis.localizationLocalization_apply, mul_comm] using congrFun hc (InfinitePlace.mk (heqv i).toRingHom))
  refine ⟨E₀.linearEquivOfInjective hE₀_inj (by rw [rmComplexSpace_finrank, Module.finrank_fin_fun]), ⟨fun j x ↦ ?_, fun _ _ ↦ rfl⟩⟩
  ext w; dsimp [E₀, rmIntAction]
  have h1 (k : Fin g) : b j * b k = ∑ i, Algebra.leftMulMatrix b (b j) i k • b i := by
    conv_lhs => rw [← b.sum_repr (b j * b k)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.leftMulMatrix_eq_repr_mul]
  have hmul (k : Fin g) : (realEmb w ((b j * b k : 𝓞 F) : F) : ℂ) =
      ∑ i, ((Algebra.leftMulMatrix b (b j) i k : ℤ) : ℂ) * (realEmb w (b i : F) : ℂ) := by
    simpa [map_sum, map_zsmul] using congrArg (fun y : 𝓞 F ↦ (realEmb w (y : F) : ℂ)) (h1 k)
  calc (realEmb w (b j : F) : ℂ) * ∑ k, x k * (realEmb w (b k : F) : ℂ)
      = ∑ k, x k * ((realEmb w (b j : F) : ℂ) * (realEmb w (b k : F) : ℂ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k, x k * ∑ i, ((Algebra.leftMulMatrix b (b j) i k : ℤ) : ℂ) * (realEmb w (b i : F) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        rw [← Complex.ofReal_mul, ← map_mul, NumberField.RingOfIntegers.coe_eq_algebraMap,
          NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← NumberField.RingOfIntegers.coe_eq_algebraMap, hmul k]
    _ = ∑ i, (∑ k, ((Algebra.leftMulMatrix b (b j) i k : ℤ) : ℂ) * x k) * (realEmb w (b i : F) : ℂ) := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

omit [NumberField.IsTotallyReal F] in
lemma isLieChart_basicOpen {S : Scheme} {A : Over S} [AddObj A] [ModuleObj (𝓞 F) A]
    {W : S.Opens} (hW : IsAffineOpen W) {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(S, W)}
    (hlie : IsLieChart A hW.fromSpec V z m) (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
    (v : Fin (Module.finrank ℚ F) → Γ(S, W)) :
    let f := (Matrix.of fun k j ↦ (m (b j) *ᵥ v) k).det
    let res := S.presheaf.map (homOfLE (S.basicOpen_le f)).op
    IsLieChart A (hW.basicOpen f).fromSpec V z (fun a ↦ (m a).map res.hom) ∧
    IsUnit (Matrix.of fun k j ↦ ((m (b j)).map res.hom *ᵥ (res.hom ∘ v)) k).det := by
  intro f res
  have hres : Spec.map res ≫ hW.fromSpec = (hW.basicOpen f).fromSpec :=
    (hW.SpecMap_appLE_fromSpec (𝟙 _) (hW.basicOpen f) (Scheme.basicOpen_le _ f)).trans (Category.comp_id _)
  refine ⟨isLieChart_map hres hlie, ?_⟩
  have hmeq : (Matrix.of fun k j ↦ ((m (b j)).map res.hom *ᵥ (res.hom ∘ v)) k).det = res.hom f := by
    rw [RingHom.map_det]; congr 1; ext k j; simp [mulVec, dotProduct]
  rw [hmeq]; exact RingedSpace.isUnit_res_basicOpen S.toRingedSpace f

omit [NumberField.IsTotallyReal F] in
lemma landsIn_basicOpen_of_fromSpec {S : Scheme} {W : S.Opens} (hW : IsAffineOpen W)
    {K : Type} [Field K] {t : Spec (.of K) ⟶ S} {φ : Γ(S, W) ⟶ .of K}
    (ht : Spec.map φ ≫ hW.fromSpec = t) (f : Γ(S, W)) (hdet : φ.hom f ≠ 0) :
    LandsIn t (S.basicOpen f) := by
  have h1 : LandsIn (Spec.map φ ≫ hW.fromSpec) W := by
    have h := (landsIn_fromSpec hW (𝟙 _)).comp (Spec.map φ)
    simpa using h
  have h2 : PointFn.ofSection f (CommRingCat.of K) (Spec.map φ ≫ hW.fromSpec) = φ.hom f :=
    PointFn.ofSection_map_fromSpec hW f φ
  have h3 : LandsIn (Spec.map φ ≫ hW.fromSpec) (S.basicOpen f) :=
    (PointFn.landsIn_basicOpen h1 f).mpr (h2 ▸ hdet.isUnit)
  exact ht ▸ h3

end Helpers

end Lib.HilbertModularForms.Geometry.Engine
