module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolThetaFamily
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Shimura.Uniformisation.LieExponential
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsLocalRing MonoidalCategory CartesianMonoidalCategory
open scoped NumberField Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [Algebra F New.Ω] in
lemma carayol_finrank_tangentSpace :
    Module.finrank ℂ (carayolTangentSpace F) = carayolAbelianDim F := by
  have hcard_inf : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
  simp only [carayolTangentSpace, carayolAbelianDim, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Module.finrank_self, Fintype.card_fin,
    hcard_inf]
  ring

lemma carayol_exists_uniformisation {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    (X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ)
    (η : CarayolThetaObject X (Spec (CommRingCat.of ℂ)))
    {L : Submodule ℤ (carayolTangentSpace F)} [New.IsFullRankLattice L]
    (e : carayolTangentSpace F →+ (Over.mk η ⟶ X.total))
    (he_ker : ∀ u, e u = 0 ↔ u ∈ L)
    (he_hol : New.HolomorphicAt (fun w ↦ (e w).left) 0) :
    ∃ u : New.Uniformisation η.groupScheme (carayolTangentSpace F),
      u.expMap = (η.isGroupBaseChange.pointEquiv (T := 𝟙_ _)).symm.toAddEquiv.toAddMonoidHom.comp e ∧
      u.lattice = L := by
  let ptEq := η.isGroupBaseChange.pointEquiv (T := 𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  let e_fib : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ η.groupScheme) :=
    ptEq.symm.toAddEquiv.toAddMonoidHom.comp e
  have he_fib_left (w : carayolTangentSpace F) : (e_fib w).left ≫ η.toFamily.left = (e w).left := by
    have h := congrArg CommaMorphism.left (ptEq.apply_symm_apply (e w))
    rw [New.IsGroupBaseChange.pointEquiv_apply] at h
    exact h
  have hN : η.lineBundle.IsProjEmbedding η.groupScheme.hom :=
    X.embeds.of_isPullback η.isGroupBaseChange.isPullback
  have he_fib_hol : New.HolomorphicAt (New.atGeneric e_fib) 0 := by
    obtain ⟨p, hp, hcoords⟩ := he_hol.exists_isHomogeneousCoords X.embeds.isLinearSystem
    refine New.HasGermAt.of_isHomogeneousCoords hN hp (hcoords.mono fun w hw ↦ ?_)
      (fun w ↦ (e_fib w).w)
    change (X.lineBundle.pull η.toFamily.left).IsHomogeneousCoords (e_fib w).left (p w)
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, he_fib_left w]
    exact hw
  have hsmooth : SmoothOfRelativeDimension (carayolAbelianDim F) η.groupScheme.hom := by
    simp only [CarayolThetaObject.groupScheme, Over.pullback_obj_left, Over.pullback_obj_hom]
    infer_instance
  obtain ⟨u₀⟩ := hN.nonempty_uniformisation hsmooth
  obtain ⟨F_lin, hF⟩ := u₀.universal e_fib he_fib_hol
  have he_fib_ker (w : carayolTangentSpace F) : e_fib w = 0 ↔ w ∈ L := by
    have h0 : e_fib w = 0 ↔ (e w : (Over.map η).obj (𝟙_ _) ⟶ X.total) = 0 :=
      ptEq.symm.map_eq_zero_iff
    exact h0.trans (he_ker w)
  have hF_inj : Function.Injective F_lin.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv0 : F_lin v = 0 := LinearMap.mem_ker.mp hv
    have h_mem (t : ℂ) : t • v ∈ L := by
      rw [← he_fib_ker, ← hF, map_smul, hv0, smul_zero, map_zero]
    have h_const : (⟨(1 : ℂ) • v, h_mem 1⟩ : L) = ⟨(0 : ℂ) • v, h_mem 0⟩ :=
      TotallyDisconnectedSpace.eq_of_continuous (f := fun t : ℂ ↦ (⟨t • v, h_mem t⟩ : L))
        ((continuous_id.smul continuous_const).subtype_mk h_mem) 1 0
    simpa using congrArg Subtype.val h_const
  let F_equiv : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ) :=
    F_lin.toLinearMap.linearEquivOfInjective hF_inj (by
      rw [carayol_finrank_tangentSpace, Module.finrank_fin_fun])
  have he_eq : (e_fib : carayolTangentSpace F → _) = u₀.expMap ∘ F_equiv := (funext hF).symm
  have h_imm (z : carayolTangentSpace F) : New.IsHolomorphicImmersionAt (New.atGeneric e_fib) z := by
    obtain ⟨h_hol_u, h_imm_u⟩ := u₀.immersive (F_lin z)
    have h_at : New.atGeneric e_fib = New.atGeneric u₀.expMap ∘ F_lin :=
      funext fun w ↦ by simp [New.atGeneric_eq, ← hF w]
    refine ⟨h_at ▸ h_hol_u.comp (F_lin.analyticAt z), fun v hv ↦ ?_⟩
    rw [h_at] at hv
    have hFv : New.IsFirstOrderConst (New.atGeneric u₀.expMap) (F_lin z) (F_lin v) :=
      (New.isJet_comp_iff F_lin.hasFDerivAt h_hol_u).mp hv
    exact hF_inj ((h_imm_u (F_lin v) hFv).trans (map_zero F_lin).symm)
  refine ⟨{ expMap := e_fib
            lattice := L
            surjective := by simpa only [he_eq] using u₀.surjective.comp F_equiv.surjective
            eq_zero_iff := fun z ↦ (he_fib_ker z).symm
            immersive := h_imm
            universal := fun γ hγ ↦ by
              obtain ⟨G, hG⟩ := u₀.universal γ hγ
              exact ⟨F_equiv.symm.toContinuousLinearEquiv ∘L G, fun w ↦ by
                simpa [he_eq] using hG w⟩ }, rfl, rfl⟩

lemma carayol_chartLinearEquiv {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {η : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (u : New.Uniformisation η.groupScheme (carayolTangentSpace F))
    {Fcm : 𝓞 (cmCompositum F d) → (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)}
    (hF : ∀ (a : 𝓞 (cmCompositum F d)) (w : carayolTangentSpace F),
      u.expMap (Fcm a w) = a • u.expMap w)
    {U : X.total.left.Opens} {z : Fin (carayolAbelianDim F) → Γ(X.total.left, U)}
    {m : 𝓞 (cmCompositum F d) → Matrix (Fin (carayolAbelianDim F)) (Fin (carayolAbelianDim F)) ℂ}
    (h_lieChart : New.IsLieChart (ι := Fin (carayolAbelianDim F)) X.total η U z m) :
    ∃ D : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ),
      ∀ (a : 𝓞 (cmCompositum F d)) (v : carayolTangentSpace F), D (Fcm a v) = m a *ᵥ D v := by
  let p := η.toFamily
  have h_bc := η.isGroupBaseChange
  obtain ⟨h_hol₀, -⟩ := u.immersive 0
  obtain ⟨h_etale, h_chart⟩ := h_lieChart
  choose τ₀ jet using fun v : carayolTangentSpace F ↦
    h_hol₀.exists_isJet (M := ℂ) (LinearMap.applyₗ v)
  have τ₀_over (v : carayolTangentSpace F) :
      τ₀ v ≫ η.groupScheme.hom = (New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := by
    simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w
  let τv (v : carayolTangentSpace F) : New.specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ η.groupScheme :=
    Over.homMk (τ₀ v) (τ₀_over v)
  have zero_p : (AddMonObj.zero (X := η.groupScheme)).left ≫ p.left =
      η ≫ (AddMonObj.zero (X := X.total)).left := by
    have h_comp_zero := h_bc.pullSection_comp 0
    rw [map_zero] at h_comp_zero
    simpa [Hom.zero_def] using h_comp_zero
  have zero_mem : New.LandsIn (η ≫ (AddMonObj.zero (X := X.total)).left) U := by
    simpa [Hom.zero_def] using (h_chart (Spec.map_id _ =≫ η)).left
  have h_inf (v : carayolTangentSpace F) :
      New.IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)
        (h_bc.pointEquiv (τv v)) := by
    refine Over.OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    have h_sec : New.specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
        New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      rw [New.specMap, New.specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg (fun φ ↦ Spec.map (CommRingCat.ofHom φ)) (RingHom.ext fun _ ↦ rfl)).trans
        (Spec.map_id _)
    rw [Hom.zero_def]
    change (u.expMap 0).left ≫ p.left =
      (New.specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
        New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ η) ≫ (AddMonObj.zero (X := X.total)).left
    rw [map_zero, Hom.zero_def]
    change (𝟙 _ ≫ (AddMonObj.zero (X := η.groupScheme)).left) ≫ p.left = _
    rw [Category.id_comp, zero_p, ← Category.assoc, h_sec, Category.id_comp]
  let D₀ : carayolTangentSpace F →ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ) := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ New.PointFn.ofSection (z j) _ (New.atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : carayolTangentSpace F) :
      New.tangentCoords z (h_bc.pointEquiv (τv v)) = TrivSqZeroExt.inr ∘ D₀ v := by
    refine funext fun j ↦ ?_
    have hzero_at : New.atGeneric u.expMap 0 ≫ p.left = η ≫ (AddMonObj.zero (X := X.total)).left := by
      dsimp only [New.atGeneric]
      rw [map_zero, Hom.zero_def]
      change (𝟙 _ ≫ (AddMonObj.zero (X := η.groupScheme)).left) ≫ p.left = _
      rw [Category.id_comp, zero_p]
    have hjet := ((jet v).comp_hom p.left U (z j) (by
      change New.LandsIn (New.atGeneric u.expMap 0 ≫ p.left) U
      rw [hzero_at]; exact zero_mem)).2
    have h0_eq : (0 : Over.mk ((New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom ≫ η) ⟶ X.total).left =
        New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (η ≫ (AddMonObj.zero (X := X.total)).left) := by
      rw [Hom.zero_def]
      change ((New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom ≫ η) ≫ (AddMonObj.zero (X := X.total)).left = _
      rw [Category.assoc]
      rfl
    have h0_val : New.PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ))
        (0 : Over.mk ((New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom ≫ η) ⟶ X.total).left =
        TrivSqZeroExt.inl (New.PointFn.ofSection (z j) (CommRingCat.of ℂ)
          (η ≫ (AddMonObj.zero (X := X.total)).left)) := by
      rw [h0_eq, New.PointFn.isRegularOn_ofSection (z j)
        (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)))
        (η ≫ (AddMonObj.zero (X := X.total)).left) zero_mem]
      rfl
    change New.PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ))
        (τ₀ v ≫ p.left) -
      New.PointFn.ofSection (z j) (CommRingCat.of (TrivSqZeroExt ℂ ℂ))
        (0 : Over.mk ((New.specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom ≫ η) ⟶ X.total).left =
      TrivSqZeroExt.inr (D₀ v j)
    rw [hjet]
    dsimp only
    rw [hzero_at, h0_val, add_sub_cancel_left]
    rfl
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : New.tangentCoords z (h_bc.pointEquiv (τv v)) = 0 := by simp [dv_eq, hv]
    have τ_zero : h_bc.pointEquiv (τv v) = 0 :=
      h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_inf v) h_coords_zero
    have const : τ₀ v ≫ p.left =
        New.specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ New.atGeneric u.expMap 0 ≫ p.left := by
      refine (congrArg CommaMorphism.left τ_zero).trans ?_
      simp [zero_p, Hom.zero_def]
    have h_jet_p : New.IsJet (M := ℂ) (New.atGeneric u.expMap · ≫ p.left) 0
        (LinearMap.applyₗ v) (τ₀ v ≫ p.left) := (jet v).comp_hom p.left
    rwa [const] at h_jet_p
  let D : carayolTangentSpace F ≃ₗ[ℂ] (Fin (carayolAbelianDim F) → ℂ) :=
    D₀.linearEquivOfInjective D₀_inj (by
      rw [carayol_finrank_tangentSpace, Module.finrank_fin_fun])
  have τ_F (a : 𝓞 (cmCompositum F d)) (v : carayolTangentSpace F) : τv (Fcm a v) = a • τv v := by
    have h_jet_F : New.IsJet (M := ℂ) (New.atGeneric u.expMap) (Fcm a 0)
        (LinearMap.applyₗ (Fcm a v)) (τ₀ (Fcm a v)) := by simpa using jet (Fcm a v)
    have chain : New.IsJet (fun w ↦ New.atGeneric u.expMap (Fcm a w)) 0
        (LinearMap.applyₗ v) (τ₀ (Fcm a v)) :=
      (New.isJet_comp_iff (Fcm a).hasFDerivAt (u.immersive (Fcm a 0)).1).mpr h_jet_F
    refine Over.OverMorphism.ext (chain.unique ?_)
    have h_jet_smul := (jet v).comp_hom (τ := (τv v).left) (a • 𝟙 η.groupScheme).left
    have h_fn : (fun w ↦ New.atGeneric u.expMap w ≫ (a • 𝟙 η.groupScheme).left) =
        fun w ↦ New.atGeneric u.expMap (Fcm a w) := funext fun w ↦ by
      change (u.expMap w).left ≫ (a • 𝟙 η.groupScheme).left = (u.expMap (Fcm a w)).left
      rw [← Over.comp_left, New.ModuleObj.comp_smul, Category.comp_id, ← hF]
    have h_τ : (τv v).left ≫ (a • 𝟙 η.groupScheme).left = (a • τv v).left := by
      rw [← Over.comp_left, New.ModuleObj.comp_smul, Category.comp_id]
    rw [h_fn, h_τ] at h_jet_smul
    exact h_jet_smul
  refine ⟨D, fun a v ↦ ?_⟩
  obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_inf v)
  have hD_apply (w : carayolTangentSpace F) : D w = D₀ w := rfl
  simpa [dv_eq, Matrix.mulVec_eq_sum, TrivSqZeroExt.snd_sum, ← map_smul, ← τ_F, funext_iff,
    hD_apply, TrivSqZeroExt.algebraMap_eq_inl] using congrArg (fun c ↦ TrivSqZeroExt.snd ∘ c) (h_act a)


end Lib.HilbertGalois.Carayol
