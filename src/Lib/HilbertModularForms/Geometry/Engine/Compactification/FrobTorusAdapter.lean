module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleTorsion
public import Lib.NumberTheory.SemistableReduction.RMDichotomy
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.EllDivisible
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.MaximalTorusRM
import Lib.HilbertModularForms.Geometry.Engine.Compactification.EllDivisibleHelpers
import Lib.HilbertModularForms.Geometry.Engine.Compactification.FrobTorusAux
import Lib.NumberTheory.SemistableReduction.NeronHensel
import Mathlib.RingTheory.PicardGroup
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Adapter Discharging `FrobScalarTorusProp`

Discharges `RMDichotomy.FrobScalarTorusProp (𝓞 F)` from `ChevalleyLite`, `FrobScalarTorus`
(via `FrobTorusAux`), `MaximalTorusRM`, and `EllDivisible`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  MonObj Opposite NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.AlgebraicGeometry.AlgebraicGroup.Commutative
open Lib.HilbertModularForms.Geometry.Engine
open Lib.NumberTheory.SemistableReduction
open scoped NumberField

namespace Lib.HilbertModularForms.Geometry.Engine.Compactification

attribute [local instance] CategoryTheory.Functor.grpObjObj

private def actRingHom {F k : Type} [Field F] [NumberField F] [Field k]
    (G : Over (Spec (.of k))) [GrpObj G] [IsCommMonObj G]
    (actG : 𝓞 F → (G ⟶ G))
    (hmon : ∀ d, IsMonHom (actG d)) (hone : actG 1 = 𝟙 G)
    (hmul : ∀ x y, actG (x * y) = actG x ≫ actG y)
    (hadd : ∀ x y, actG (x + y) = lift (actG x) (actG y) ≫ MonObj.mul) :
    𝓞 F →+* End (CommGrp.mk G) where
  toFun d := End.of (InducedCategory.homMk (Grp.homMk (actG d)))
  map_one' := End.ext (CommGrp.hom_ext _ _ hone)
  map_mul' x y := by
    apply End.ext; apply CommGrp.hom_ext
    change actG (x * y) = actG y ≫ actG x
    rw [mul_comm x y, hmul y x]
  map_zero' := by
    apply End.ext; apply CommGrp.hom_ext
    have hz : actG 0 = actG 0 * actG 0 := by rw [Hom.mul_def]; simpa using hadd 0 0
    have h1 : actG 0 = 1 := (mul_left_cancel (a := actG 0) (by rw [_root_.mul_one]; exact hz)).symm
    change actG 0 = (0 : CommGrp.mk G ⟶ CommGrp.mk G).hom.hom.hom
    rw [CommGrp.zero_hom_hom_hom, h1]
  map_add' x y := by
    apply End.ext; apply CommGrp.hom_ext
    change actG (x + y) = actG x * actG y
    rw [Hom.mul_def]; exact hadd x y

/-- Discharges `FrobScalarTorusProp (𝓞 F)` from `ChevalleyLite`, `FrobScalarTorus`,
`MaximalTorusRM`, and `EllDivisible`. -/
theorem frobScalarTorusProp_rm (F : Type) [Field F] [NumberField F] :
    FrobScalarTorusProp (𝓞 F) := by
  intro k _ _ _ p _ _ a ha G _ _ g _ _ _ _ _ _ actG hmon hone hmul hadd hChev hMul
    Kbar _ _ _ ℓ _ hℓ ⟨w, hw0, hw_frob⟩
  obtain ⟨B, q, T, U, hflat, hq_surj, hT, hU, ⟨e⟩⟩ := hChev
  have : IsCommMonObj T.obj.obj.X := isCommMonObj_of_torus T hT
  have : IsCommMonObj (Limits.kernel q).X := TauCeti.GroupScheme.isCommMonObj_kernel q
  have : IsCommMonObj (T.obj.obj.X ⊗ U.obj.obj.X) := isCommMonObj_of_grpIso e
  have : IsCommMonObj U.obj.obj.X := by
    rw [isCommMonObj_iff_isMulCommutative]
    refine fun Z ↦ ⟨⟨fun x y ↦ ?_⟩⟩
    simpa using congrArg (· ≫ snd T.obj.obj.X U.obj.obj.X)
      (mul_comm (lift (1 : Z ⟶ T.obj.obj.X) x) (lift (1 : Z ⟶ T.obj.obj.X) y))
  let sK := Spec.algebraMap k Kbar
  let qComm : CommGrp.mk G ⟶ CommGrp.mk B.toOver := InducedCategory.homMk q
  let qPts := postcompAddHom (Over.mk sK) qComm
  let v := TauCeti.TateModule.mapLinearMap (p := ℓ) qPts w
  have hv_frob :
      let FrobB := TauCeti.TateModule.mapLinearMap (p := ℓ)
        (postcompAddHom (Over.mk sK) (qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk B.toOver)))
      FrobB (FrobB v) = ((Nat.card k : ℤ_[ℓ]) ^ 2) • v := by
    intro FrobB
    have hcomm : ∀ z, FrobB (TauCeti.TateModule.mapLinearMap (p := ℓ) qPts z) =
        TauCeti.TateModule.mapLinearMap (p := ℓ) qPts
          (TauCeti.TateModule.mapLinearMap (p := ℓ)
            (postcompAddHom (Over.mk sK) (qPowerFrobeniusCommGrpHom k a ha (CommGrp.mk G))) z) := fun z ↦ by
      refine TauCeti.TateModule.ext fun n ↦ Subtype.ext (Additive.toMul.injective ?_)
      simp only [FrobB, TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map,
        TauCeti.TateModule.levelMap_apply]
      change (Additive.toMul _ ≫ q.hom.hom) ≫ _ = (Additive.toMul _ ≫ _) ≫ q.hom.hom
      rw [Category.assoc, Category.assoc, qPowerFrobeniusCommGrpHom_hom_hom_hom,
        qPowerFrobeniusCommGrpHom_hom_hom_hom]
      exact congrArg (Additive.toMul _ ≫ ·)
        (comp_qPowerFrobeniusOver (T := (CommGrp.mk G).X) (X := (CommGrp.mk B.toOver).X)
          k a ha q.hom.hom)
    change FrobB (FrobB (TauCeti.TateModule.mapLinearMap (p := ℓ) qPts w)) = _
    rw [hcomm w, hcomm _, hw_frob, map_smul]
  have hv0 : v = 0 := frob_pow_two_abelianVariety_tate_eq_zero a ha B hMul Kbar ℓ v hv_frob
  have hwn0 : ∃ n₀ : ℕ, (TauCeti.TateModule.proj n₀ w : Additive (Over.mk sK ⟶ G)) ≠ 0 := by
    by_contra! h_all
    exact hw0 (TauCeti.TateModule.ext fun n ↦ Subtype.ext (by rw [h_all n, map_zero, AddSubgroup.coe_zero]))
  obtain ⟨n₀, hw_ne⟩ := hwn0
  let wn : Additive (Over.mk sK ⟶ G) := TauCeti.TateModule.proj n₀ w
  have hwn_q : overPointMap q.hom.hom wn = 0 := by
    have h0 := congrArg (fun z ↦ (TauCeti.TateModule.proj n₀ z : Additive (Over.mk sK ⟶ B.toOver))) hv0
    dsimp only [v] at h0
    rw [TauCeti.TateModule.mapLinearMap_apply, TauCeti.TateModule.proj_map,
      TauCeti.TateModule.levelMap_apply, map_zero, AddSubgroup.coe_zero] at h0
    exact h0
  have hwn_tor : ℓ ^ n₀ • wn = 0 := (AddSubgroup.torsionBy.nsmul_iff).mp (TauCeti.TateModule.proj n₀ w).2
  obtain ⟨wd, hwd⟩ := ((chevalley_kbar_exact q hq_surj e Kbar).1 wn).mp hwn_q
  let inc : T.obj.obj.X ⊗ U.obj.obj.X ⟶ G := e.inv.hom.hom ≫ (Limits.kernel.ι q).hom.hom
  have hinj_inc : Function.Injective (overPointMap (Kbar := Kbar) inc) := fun a₁ a₂ ha ↦
    Additive.toMul.injective ((cancel_mono inc).mp (congrArg Additive.toMul ha))
  have hwd_tor : ℓ ^ n₀ • wd = 0 := hinj_inc (by rw [map_nsmul, hwd, hwn_tor, map_zero])
  have hwd_ne : wd ≠ 0 := fun h0 ↦ hw_ne (by change wn = 0; rw [← hwd, h0, map_zero])
  let pKb : Additive (Over.mk sK ⟶ T.obj.obj.X ⊗ U.obj.obj.X) ≃+
      Additive (Over.mk sK ⟶ T.obj.obj.X) × Additive (Over.mk sK ⟶ U.obj.obj.X) :=
    { toFun := fun x ↦ (overPointMap (fst _ _) x, overPointMap (snd _ _) x)
      invFun := fun p ↦ Additive.ofMul (lift (Additive.toMul p.1) (Additive.toMul p.2))
      left_inv := fun x ↦ Additive.toMul.injective (CartesianMonoidalCategory.hom_ext _ _
        (by simp [overPointMap]) (by simp [overPointMap]))
      right_inv := fun p ↦ Prod.ext (Additive.toMul.injective (by simp [overPointMap]))
        (Additive.toMul.injective (by simp [overPointMap]))
      map_add' := fun x y ↦ Prod.ext (map_add _ x y) (map_add _ x y) }
  have hud0 : (pKb wd).2 = 0 := by
    have hud_tor : ℓ ^ n₀ • (pKb wd).2 = 0 := by
      have h1 := congrArg (fun z ↦ (pKb z).2) hwd_tor; rwa [map_nsmul, map_zero] at h1
    exact unipotent_kbar_pow_ell_eq_one U hU Kbar hℓ n₀ _ hud_tor
  have htd_ne : (pKb wd).1 ≠ 0 := fun h0 ↦ hwd_ne (pKb.injective (Prod.ext h0 hud0 |>.trans (map_zero pKb).symm))
  have htd_tor : ℓ ^ n₀ • (pKb wd).1 = 0 := by
    have h1 := congrArg (fun z ↦ (pKb z).1) hwd_tor; rwa [map_nsmul, map_zero] at h1
  obtain ⟨td₀, htd₀⟩ := torus_kbar_torsion_lifts T hT Kbar n₀ (pKb wd).1 htd_tor
  have htd₀_ne : td₀ ≠ 0 := fun h0 ↦ htd_ne (by
    rw [← htd₀, h0]; exact Additive.toMul.injective (by simp [Hom.one_def]))
  have htd₀_tor : ℓ ^ n₀ • td₀ = 0 := by
    have h1 : Additive.ofMul (algClosureLiftOver k Kbar ≫ Additive.toMul (ℓ ^ n₀ • td₀)) = 0 := by
      change Additive.ofMul (algClosureLiftOver k Kbar ≫ (Additive.toMul td₀) ^ (ℓ ^ n₀)) = 0
      rw [MonObj.comp_pow]; change ℓ ^ n₀ • Additive.ofMul (algClosureLiftOver k Kbar ≫ Additive.toMul td₀) = 0
      rw [htd₀, htd_tor]
    have := epi_algClosureLiftOver k Kbar
    exact Additive.toMul.injective ((cancel_epi (algClosureLiftOver k Kbar)).mp
      (by simpa [Hom.one_def] using congrArg Additive.toMul h1))
  have hcard_gt : 1 < Nat.card (TauCeti.TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n₀) := by
    let p0 : TauCeti.TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n₀ := 0
    let p1 : TauCeti.TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n₀ :=
      ⟨td₀, (AddSubgroup.torsionBy.nsmul_iff).mpr htd₀_tor⟩
    have hne : p0 ≠ p1 := fun heq ↦ htd₀_ne (congrArg Subtype.val heq).symm
    have : Nontrivial (TauCeti.TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n₀) := ⟨⟨p0, p1, hne⟩⟩
    obtain ⟨t, ⟨et⟩⟩ := exists_torus_split_algClosure k T hT
    have hfin_lev : Finite (TauCeti.TateModuleLevel ℓ (GeomPoints k T.obj.obj.X) n₀) := by
      have hcard := natCard_tateModuleLevel_torus k T ⟨et⟩ hℓ n₀
      exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero))
    exact Finite.one_lt_card
  have hT_pos : 1 ≤ torusDim k T := by
    obtain ⟨t, ⟨et⟩⟩ := exists_torus_split_algClosure k T hT
    have hcard := natCard_tateModuleLevel_torus k T ⟨et⟩ hℓ n₀
    rw [← torusDim_eq_of_algClosure_iso T hT et] at hcard
    by_contra! h0
    have ht0 : torusDim k T = 0 := by omega
    rw [ht0, pow_zero] at hcard; omega
  let HT := torusCoordinateHopfAlg k T
  have hHT : torusCommHopfAlgProperty k HT := (torusAffineGroupSchemeProperty_iff k T).mp hT
  let act_ring := actRingHom G actG hmon hone hmul hadd
  let act_T := (chevalleyTorusEndRingHom q e hT hU).comp act_ring
  let X_tor := CommHopfAlgCat.additiveCharacterGroup HT.obj
  let : Module (𝓞 F) X_tor := rmCharacterLatticeModule F k T hT act_T
  let : Module.Finite ℤ X_tor := characterLattice_module_finite_of_torus k HT hHT
  let : Module.Free ℤ X_tor := characterLattice_module_free_of_torus k HT hHT
  have hXg : torusDim k T ≤ g := by
    let cp : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
    have : T1Space (𝟙_ (Over (Spec (.of k)))).left := inferInstanceAs (T1Space (Spec (.of k)))
    have hcl : IsClosed ({η[G].left cp} : Set G.left) := by
      have : IsClosedImmersion η[G].left :=
        η[G].left.isClosedImmersion_of_comp_eq_id (by rw [← Over.tensorUnit_hom]; exact Over.w η[G])
      rw [← Set.image_singleton]; exact this.isClosedEmbedding.isClosedMap _ isClosed_singleton
    have : GeometricallyIntegral G.hom := Smooth.geometricallyIntegral G.hom
    have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
    have hgG : (Order.coheight (η[G].left cp) : WithBot ℕ∞) = (g : WithBot ℕ∞) := by
      rw [← ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_topologicalKrullDim_of_isClosed G.hom hcl,
        topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := g) G.hom]
    have hsum := coheight_zeroPoint_chevalley_add G q hflat hT hU e
    rw [hgG, coheight_zeroPoint_abelianVariety B, coheight_zeroPoint_torus T hT] at hsum
    have hsum' : (g : ℕ∞) = (Module.finrank k B.TangentSpace : ℕ∞) + (torusDim k T : ℕ∞) +
        Order.coheight (η[U.obj.obj.X].left cp) := WithBot.coe_inj.mp hsum
    have hle : (torusDim k T : ℕ∞) ≤ (g : ℕ∞) := by
      rw [hsum']; exact le_trans le_add_self le_self_add
    exact Nat.cast_le.mp hle
  refine ⟨X_tor, inferInstance, inferInstance, inferInstance, inferInstance, hT_pos, hXg, fun hEq ↦ ?_⟩
  have hTdim : torusDim k T = g := hEq
  obtain ⟨k', _, _, _, _, ⟨e1⟩⟩ := exists_splitTorus_iso_of_torusDim_eq T hT hTdim
  have hfin_k' : Finite k' := Finite.of_equiv _ (Module.finBasis k k').equivFun.toEquiv.symm
  have : Nonempty G.left := ⟨η[G].left (IsLocalRing.closedPoint k)⟩
  have hdimG : topologicalKrullDim G.left ≤ (g : WithBot ℕ∞) := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := g) G.hom]
  have : IsIso (chevalleyTorusInclusion q e) :=
    isIso_chevalleyTorusInclusion_of_krullDim_le G q hT e hTdim hdimG
  let sK' := Spec.algebraMap k k'
  let e2 : (Over.pullback sK').mapGrp.obj T.obj.obj ≅ (Over.pullback sK').mapGrp.obj (Grp.mk G) :=
    (Over.pullback sK').mapGrp.mapIso (asIso (chevalleyTorusInclusion q e))
  let eGrp := e1.symm ≪≫ e2
  let eT : (TauCeti.SplitTorus.groupScheme k' (Fin g)).X ≅ (Over.pullback sK').obj G :=
    (Grp.forget _).mapIso eGrp
  have : IsMonHom eT.hom := by change IsMonHom eGrp.hom.hom.hom; infer_instance
  exact ⟨k', inferInstance, inferInstance, hfin_k', eT, inferInstance⟩

end Lib.HilbertModularForms.Geometry.Engine.Compactification
