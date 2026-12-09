module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.CategoryTheory.Monoidal.Mod.Algebra

/-!
# Auxiliary Lemmas for Global Quotient Group (`GroupQuotientAux`)

Provides open-preimage, kernel-pair restriction, fpqc descent of separatedness and group
operations, and fppf torsor packaging lemmas used by `GroupQuotient.lean`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

@[reassoc (attr := simp)] lemma liftToOpen_comp_openι {S : Scheme} {X Y : Over S} (W : Y.left.Opens)
    (f : X ⟶ Y) (hf : ∀ x, f.left x ∈ W) : liftToOpen W f hf ≫ openι W = f := by
  ext1; simp [liftToOpen, openι, IsOpenImmersion.lift_fac]

lemma inv_leftTranslation_eq {S : Scheme} {G : Over S} [GrpObj G] (a : 𝟙_ (Over S) ⟶ G) :
    (leftTranslation a⁻¹).hom = inv (leftTranslation a).hom := by
  rw [← leftTranslation_inv, ← cancel_epi (leftTranslation a).hom, IsIso.hom_inv_id, (leftTranslation a).hom_inv_id]

lemma liftToOpen_inv_eq {S : Scheme} {Y : Over S} {U V : Y.left.Opens} (h : U = V) :
    (liftToOpen V (openι U) (fun x ↦ h ▸ x.2)) ≫ (liftToOpen U (openι V) (fun x ↦ h.symm ▸ x.2)) = 𝟙 _ := by
  rw [← cancel_mono (openι U), Category.assoc, liftToOpen_comp_openι, liftToOpen_comp_openι, Category.id_comp]

lemma open_preimage_eq_of_torsor {K : Type} [Field K]
    {H X Y : Over (Spec (.of K))} (π : X ⟶ Y) (smul : H ⊗ X ⟶ X) (hinv : smul ≫ π = snd H X ≫ π)
    (hiso : IsIso (pullback.lift smul.left (snd H X).left (congrArg CommaMorphism.left hinv)))
    (U : X.left.Opens) (smulU : H ⊗ Over.mk (U.ι ≫ X.hom) ⟶ Over.mk (U.ι ≫ X.hom))
    (hsmulU : smulU ≫ openι U = (𝟙 H ⊗ₘ openι U) ≫ smul) (hopen : IsOpenMap π.left) :
    π.left ⁻¹ᵁ ⟨π.left '' U, hopen U U.isOpen⟩ = U := by
  ext x; refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hyU, hyx⟩
  let φ := pullback.lift smul.left (snd H X).left (congrArg CommaMorphism.left hinv)
  obtain ⟨z₀, hz₀1, hz₀2⟩ := Scheme.Pullback.exists_preimage_pullback x y hyx.symm
  let z : (H ⊗ X).left := inv φ z₀
  have hφ1 : inv φ ≫ smul.left = pullback.fst π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have hφ2 : inv φ ≫ (snd H X).left = pullback.snd π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  have hz1 : smul.left z = x := by rw [← hz₀1, ← hφ1, Scheme.Hom.comp_apply]
  have hz2 : (snd H X).left z = y := by rw [← hz₀2, ← hφ2, Scheme.Hom.comp_apply]
  let s := (H ⊗ X).left.fromSpecResidueField z
  let S₀ := Over.mk (s ≫ (H ⊗ X).hom); let s₀ : S₀ ⟶ H ⊗ X := Over.homMk s rfl
  let q := liftToOpen U (s₀ ≫ snd H X) fun t ↦ by
    change (snd H X).left (s t) ∈ U; rw [Scheme.fromSpecResidueField_apply, hz2]; exact hyU
  let p : S₀ ⟶ H ⊗ Over.mk (U.ι ≫ X.hom) := lift (s₀ ≫ fst H X) q
  have hp_ι : p ≫ (𝟙 H ⊗ₘ openι U) = s₀ := by apply CartesianMonoidalCategory.hom_ext <;> simp [p, q]
  obtain ⟨pt⟩ : Nonempty S₀.left := PrimeSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  have heq : U.ι ((p ≫ smulU).left pt) = x := by
    change (p ≫ smulU ≫ openι U).left pt = x; rw [hsmulU, ← Category.assoc, hp_ι, Over.comp_left, Scheme.Hom.comp_apply]
    change smul.left (s pt) = x; rw [Scheme.fromSpecResidueField_apply, hz1]
  rw [← heq]; exact ((p ≫ smulU).left pt).2

lemma isKernelPair_restrict_open {K : Type} [Field K]
    {H X Y : Over (Spec (.of K))} (π : X ⟶ Y) (smul : H ⊗ X ⟶ X) (hinv : smul ≫ π = snd H X ≫ π)
    (hiso : IsIso (pullback.lift smul.left (snd H X).left (congrArg CommaMorphism.left hinv)))
    (U : X.left.Opens) (smulU : H ⊗ Over.mk (U.ι ≫ X.hom) ⟶ Over.mk (U.ι ≫ X.hom))
    (hsmulU : smulU ≫ openι U = (𝟙 H ⊗ₘ openι U) ≫ smul)
    (V : Y.left.Opens) (πU : Over.mk (U.ι ≫ X.hom) ⟶ Over.mk (V.ι ≫ Y.hom)) (hπU : πU ≫ openι V = openι U ≫ π) :
    IsKernelPair πU.left smulU.left (snd H (Over.mk (U.ι ≫ X.hom))).left := by
  let U₀ := Over.mk (U.ι ≫ X.hom); let φ := pullback.lift smul.left (snd H X).left (congrArg CommaMorphism.left hinv)
  have hcond : smulU.left ≫ πU.left = (snd H U₀).left ≫ πU.left := by
    rw [← cancel_mono V.ι]; change (smulU ≫ πU ≫ openι V).left = (snd H U₀ ≫ πU ≫ openι V).left
    rw [hπU, ← Category.assoc, hsmulU, Category.assoc, hinv, ← Category.assoc, tensorHom_snd, Category.assoc]
  have hπU_l : πU.left ≫ V.ι = U.ι ≫ π.left := congrArg CommaMorphism.left hπU
  have hφ1 : inv φ ≫ smul.left = pullback.fst π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have hφ2 : inv φ ≫ (snd H X).left = pullback.snd π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  refine IsPullback.of_isLimit' ⟨hcond⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ (isPullback_id_tensor H (openι U)).lift
      (pullback.lift (c.fst ≫ U.ι) (c.snd ≫ U.ι) (by
        have h := congrArg (· ≫ V.ι) c.condition; rw [Category.assoc, Category.assoc, hπU_l] at h
        simpa only [Category.assoc] using h) ≫ inv φ)
      c.snd (by rw [Category.assoc, hφ2, pullback.lift_snd]; rfl))
    (fun c ↦ by
      rw [← cancel_mono U.ι, Category.assoc]; change _ ≫ (smulU ≫ openι U).left = _
      rw [hsmulU, Over.comp_left, IsPullback.lift_fst_assoc, Category.assoc, hφ1, pullback.lift_fst])
    (fun _ ↦ IsPullback.lift_snd _ _ _ _)
    (fun c m hm1 hm2 ↦ (isPullback_id_tensor H (openι U)).hom_ext (by
      rw [IsPullback.lift_fst, ← cancel_mono φ, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      apply pullback.hom_ext
      · simp only [Category.assoc, φ, pullback.lift_fst]; change m ≫ ((𝟙 H ⊗ₘ openι U) ≫ smul).left = _
        rw [← hsmulU, Over.comp_left, ← Category.assoc, hm1]; rfl
      · simp only [Category.assoc, φ, pullback.lift_snd]; change m ≫ ((𝟙 H ⊗ₘ openι U) ≫ snd H X).left = _
        rw [tensorHom_snd, Over.comp_left, ← Category.assoc, hm2]; rfl)
      (hm2.trans (IsPullback.lift_snd _ _ _ _).symm))

lemma quotient_properties {K : Type} [Field K]
    {G H Q : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [GrpObj H] (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left]
    (π : G ⟶ Q) (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π)
    [Flat π.left] [Surjective π.left] [QuasiCompact π.left] [Smooth Q.hom] [LocallyOfFiniteType Q.hom]
    (hiso : IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv))) :
    QuasiCompact Q.hom ∧ GeometricallyConnected Q.hom ∧ IsSeparated Q.hom ∧
      ∃ (_ : GrpObj Q) (_ : IsCommMonObj Q), IsMonHom π := by
  have : QuasiCompact (π.left ≫ Q.hom) := by rw [Over.w π]; infer_instance
  have hQ_qc : QuasiCompact Q.hom := QuasiCompact.of_comp_surjective π.left Q.hom
  have : ConnectedSpace G.left := GeometricallyConnected.connectedSpace_of_subsingleton (f := G.hom)
  have : ConnectedSpace Q.left := π.left.surjective.connectedSpace π.left.continuous
  have hQ_gc : GeometricallyConnected Q.hom := TauCeti.geometricallyConnected_of_section
    (s := η[G].left ≫ π.left) (by rw [Category.assoc, Over.w π, Over.w η[G], Over.tensorUnit_hom])
  have : MorphismProperty.IsStableUnderComposition @Surjective := MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : MorphismProperty.IsStableUnderComposition @QuasiCompact := MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : Flat (π ⊗ₘ π).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance (Over.w π).symm (Over.w π).symm
  have : Surjective (π ⊗ₘ π).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance (Over.w π).symm (Over.w π).symm
  have : QuasiCompact (π ⊗ₘ π).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance (Over.w π).symm (Over.w π).symm
  have : Flat (π ⊗ₘ π ⊗ₘ π).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance (Over.w π).symm (Over.w (π ⊗ₘ π)).symm
  have : Surjective (π ⊗ₘ π ⊗ₘ π).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance (Over.w π).symm (Over.w (π ⊗ₘ π)).symm
  have : Epi π.left := Flat.epi_of_flat_of_surjective _; have : Epi π := Over.epi_of_epi_left π
  have : Epi (π ⊗ₘ π).left := Flat.epi_of_flat_of_surjective _; have : Epi (π ⊗ₘ π) := Over.epi_of_epi_left _
  have : Epi (π ⊗ₘ π ⊗ₘ π).left := Flat.epi_of_flat_of_surjective _; have : Epi (π ⊗ₘ π ⊗ₘ π) := Over.epi_of_epi_left _
  let φ := pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv)
  have hφ1 : inv φ ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left = pullback.fst π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have hφ2 : inv φ ≫ (snd H G).left = pullback.snd π.left π.left := by rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  have hkp : IsKernelPair π.left (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left :=
    IsPullback.of_isLimit' ⟨congrArg CommaMorphism.left hinv⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.fst c.snd c.condition ≫ inv φ) (fun _ ↦ by rw [Category.assoc, hφ1, pullback.lift_fst])
      (fun _ ↦ by rw [Category.assoc, hφ2, pullback.lift_snd]) fun c m hm1 hm2 ↦ by
        rw [← cancel_mono φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        exact pullback.hom_ext (by simpa [φ] using hm1) (by simpa [φ] using hm2)
  let ψ : H ⊗ G ⟶ G ⊗ G := (i ⊗ₘ 𝟙 G) ≫ lift μ[G] (snd G G)
  have hψf : ψ.left ≫ (fst G G).left = ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left := by rw [← Over.comp_left]; simp [ψ]
  have hψs : ψ.left ≫ (snd G G).left = (snd H G).left := by rw [← Over.comp_left]; simp [ψ]
  have hdiag1 : pullback.diagonal Q.hom ≫ (fst Q Q).left = 𝟙 Q.left := by rw [Over.fst_left, pullback.diagonal_fst]
  have hdiag2 : pullback.diagonal Q.hom ≫ (snd Q Q).left = 𝟙 Q.left := by rw [Over.snd_left, pullback.diagonal_snd]
  have hψ_w : ψ.left ≫ (π ⊗ₘ π).left = (snd H G ≫ π).left ≫ pullback.diagonal Q.hom := pullback.hom_ext
    (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, ← Over.comp_left, tensorHom_fst, ← Category.assoc,
      show ψ ≫ fst G G = (i ⊗ₘ 𝟙 G) ≫ μ[G] by simp [ψ], hinv, Category.assoc, hdiag1, Category.comp_id])
    (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, ← Over.comp_left, tensorHom_snd, ← Category.assoc,
      show ψ ≫ snd G G = snd H G by simp [ψ], Category.assoc, hdiag2, Category.comp_id])
  have hpb_diag : IsPullback ψ.left (snd H G ≫ π).left (π ⊗ₘ π).left (pullback.diagonal Q.hom) :=
    IsPullback.of_isLimit' ⟨hψ_w⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ hkp.lift (c.fst ≫ (fst G G).left) (c.fst ≫ (snd G G).left) (by
        have h1 := congrArg (· ≫ (fst Q Q).left) c.condition; have h2 := congrArg (· ≫ (snd Q Q).left) c.condition
        rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_fst, Over.comp_left, Category.assoc c.snd, hdiag1, Category.comp_id] at h1
        rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_snd, Over.comp_left, Category.assoc c.snd, hdiag2, Category.comp_id] at h2
        rw [← Category.assoc] at h1 h2; exact h1.trans h2.symm))
      (fun c ↦ Over.tensorObj_ext _ _ (by rw [← Over.fst_left, Category.assoc, hψf]; exact hkp.lift_fst _ _ _)
        (by rw [← Over.snd_left, Category.assoc, hψs]; exact hkp.lift_snd _ _ _))
      (fun c ↦ by
        rw [show (snd H G ≫ π).left = (snd H G).left ≫ π.left from rfl, hkp.lift_snd_assoc]
        have h2 := congrArg (· ≫ (snd Q Q).left) c.condition
        rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_snd, Over.comp_left, Category.assoc c.snd, hdiag2, Category.comp_id] at h2
        rw [← Category.assoc] at h2; exact h2)
      (fun c m hm1 _ ↦ hkp.hom_ext
        (by have h := congrArg (· ≫ (fst G G).left) hm1; rw [Category.assoc, hψf] at h; exact h.trans (hkp.lift_fst _ _ _).symm)
        (by have h := congrArg (· ≫ (snd G G).left) hm1; rw [Category.assoc, hψs] at h; exact h.trans (hkp.lift_snd _ _ _).symm))
  have hshear_iso : IsIso (lift μ[G] (snd G G)).left := by
    let invShear : G ⊗ G ⟶ G ⊗ G := lift ((fst G G) * (snd G G)⁻¹) (snd G G)
    have hμ_eq : μ[G] = fst G G * snd G G := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    refine ⟨⟨invShear.left, ?_, ?_⟩⟩
    · rw [← Over.comp_left, show lift μ[G] (snd G G) ≫ invShear = 𝟙 _ from by
        apply CartesianMonoidalCategory.hom_ext <;> simp [invShear, MonObj.comp_mul, GrpObj.comp_inv, hμ_eq]]; rfl
    · rw [← Over.comp_left, show invShear ≫ lift μ[G] (snd G G) = 𝟙 _ from by
        apply CartesianMonoidalCategory.hom_ext <;> simp [invShear, hμ_eq, MonObj.comp_mul]]; rfl
  have : MorphismProperty.IsStableUnderComposition @IsClosedImmersion := MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsClosedImmersion (i ⊗ₘ 𝟙 G).left := by rw [Over.tensorHom_left]; exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance (Over.w i).symm (Over.w (𝟙 G)).symm
  have : IsClosedImmersion ψ.left := by change IsClosedImmersion ((i ⊗ₘ 𝟙 G).left ≫ (lift μ[G] (snd G G)).left); infer_instance
  have hQ_sep : IsSeparated Q.hom := ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb_diag ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ‹_›⟩
  let p₁ : (H ⊗ G) ⊗ (H ⊗ G) ⟶ G ⊗ G := snd H G ⊗ₘ snd H G
  let p₂ : (H ⊗ G) ⊗ (H ⊗ G) ⟶ G ⊗ G := ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ⊗ₘ ((i ⊗ₘ 𝟙 G) ≫ μ[G])
  let mkL (c : PullbackCone (π ⊗ₘ π).left (π ⊗ₘ π).left) : Over.mk (c.fst ≫ (G ⊗ G).hom) ⟶ (H ⊗ G) ⊗ (H ⊗ G) := lift
    (Over.homMk (hkp.lift (c.snd ≫ (fst G G).left) (c.fst ≫ (fst G G).left) (by
      simpa [Category.assoc, ← Over.comp_left, tensorHom_fst] using (congrArg (· ≫ (fst Q Q).left) c.condition).symm))
      (by rw [← Over.w (snd H G), ← Category.assoc, hkp.lift_snd, Category.assoc, Over.w (fst G G)]; rfl))
    (Over.homMk (hkp.lift (c.snd ≫ (snd G G).left) (c.fst ≫ (snd G G).left) (by
      simpa [Category.assoc, ← Over.comp_left, tensorHom_snd] using (congrArg (· ≫ (snd Q Q).left) c.condition).symm))
      (by rw [← Over.w (snd H G), ← Category.assoc, hkp.lift_snd, Category.assoc, Over.w (snd G G)]; rfl))
  have hkp2 : IsKernelPair (π ⊗ₘ π).left p₁.left p₂.left := IsPullback.of_isLimit' ⟨congrArg Over.Hom.left (show p₁ ≫ (π ⊗ₘ π) = p₂ ≫ (π ⊗ₘ π) by
      have hinv' : i ▷ G ≫ μ[G] ≫ π = snd H G ≫ π := by rw [← Category.assoc, ← tensorHom_id]; exact hinv
      simp [p₁, p₂, tensorHom_comp_tensorHom, hinv'])⟩ <| PullbackCone.IsLimit.mk _ (fun c ↦ (mkL c).left)
    (fun c ↦ congrArg Over.Hom.left (show mkL c ≫ p₁ = Over.homMk c.fst rfl from by
      apply CartesianMonoidalCategory.hom_ext <;> [simp only [mkL, p₁, Category.assoc, tensorHom_fst, lift_fst_assoc];
        simp only [mkL, p₁, Category.assoc, tensorHom_snd, lift_snd_assoc]] <;> exact Over.OverMorphism.ext (hkp.lift_snd _ _ _)))
    (fun c ↦ congrArg Over.Hom.left (show mkL c ≫ p₂ = Over.homMk c.snd (by
        rw [← Over.w (π ⊗ₘ π), ← Category.assoc, ← Category.assoc, c.condition]; rfl) from by
      apply CartesianMonoidalCategory.hom_ext <;> [simp only [mkL, p₂, Category.assoc, tensorHom_fst, lift_fst_assoc];
        simp only [mkL, p₂, Category.assoc, tensorHom_snd, lift_snd_assoc]] <;> exact Over.OverMorphism.ext (hkp.lift_fst _ _ _)))
    (fun c m hm1 hm2 ↦ Over.tensorObj_ext _ _
      (hkp.hom_ext (by simpa [p₂, mkL, Category.assoc, ← Over.comp_left] using congrArg (· ≫ (fst G G).left) hm2)
        (by simpa [p₁, mkL, Category.assoc, ← Over.comp_left] using congrArg (· ≫ (fst G G).left) hm1))
      (hkp.hom_ext (by simpa [p₂, mkL, Category.assoc, ← Over.comp_left] using congrArg (· ≫ (snd G G).left) hm2)
        (by simpa [p₁, mkL, Category.assoc, ← Over.comp_left] using congrArg (· ≫ (snd G G).left) hm1)))
  have hmul_cond : p₁.left ≫ (μ[G] ≫ π).left = p₂.left ≫ (μ[G] ≫ π).left :=
    congrArg Over.Hom.left (show p₁ ≫ μ[G] ≫ π = p₂ ≫ μ[G] ≫ π from by
      let φa : (H ⊗ G) ⊗ (H ⊗ G) ⟶ H ⊗ (G ⊗ G) := lift ((fst (H ⊗ G) (H ⊗ G) ≫ fst H G) * (snd (H ⊗ G) (H ⊗ G) ≫ fst H G)) p₁
      have hp2 : p₂ ≫ μ[G] = φa ≫ (𝟙 H ⊗ₘ μ[G]) ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] := by
        have h_act : (i ⊗ₘ 𝟙 G) ≫ μ[G] = (fst H G ≫ i) * snd H G := by rw [tensorHom_mul, Category.comp_id]
        rw [← Category.assoc (𝟙 H ⊗ₘ μ[G]), tensorHom_comp_tensorHom, Category.comp_id]
        dsimp only [p₂, φa, p₁]; rw [tensorHom_mul, h_act]; simp [tensorHom_mul, MonObj.comp_mul, hom_mul_comp]; ac_rfl
      have hp1 : p₁ = φa ≫ snd H (G ⊗ G) := by simp [φa]
      rw [hp1, Category.assoc φa, ← Category.assoc _ _ π, ← Category.assoc p₂ μ[G] π, hp2,
        Category.assoc φa, Category.assoc (𝟙 H ⊗ₘ μ[G]), hinv, ← Category.assoc (𝟙 H ⊗ₘ μ[G]), tensorHom_snd, Category.assoc])
  let colim2 := (EffectiveEpi.getStruct (π ⊗ₘ π).left).isColimitCoforkOfIsPullback hkp2
  let μQ_left := colim2.desc (Cofork.ofπ (μ[G] ≫ π).left hmul_cond)
  have hμQ_fac : (π ⊗ₘ π).left ≫ μQ_left = (μ[G] ≫ π).left := colim2.fac _ WalkingParallelPair.one
  let μQ : Q ⊗ Q ⟶ Q := Over.homMk μQ_left ((cancel_epi (π ⊗ₘ π).left).1 (by
    rw [← Category.assoc, hμQ_fac, Over.comp_left, Category.assoc, Over.w π, Over.w μ[G], Over.w (π ⊗ₘ π)]))
  have hμQ_eq : (π ⊗ₘ π) ≫ μQ = μ[G] ≫ π := Over.OverMorphism.ext hμQ_fac
  have hinv_cond : ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left ≫ (ι[G] ≫ π).left = (snd H G).left ≫ (ι[G] ≫ π).left :=
    congrArg Over.Hom.left (show ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ ι[G] ≫ π = snd H G ≫ ι[G] ≫ π from by
      have hmi : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ ι[G] = (ι[H] ⊗ₘ ι[G]) ≫ (i ⊗ₘ 𝟙 G) ≫ μ[G] := by
        change ((i ⊗ₘ 𝟙 G) ≫ μ[G])⁻¹ = _
        rw [← Category.assoc (ι[H] ⊗ₘ ι[G]), tensorHom_comp_tensorHom, Category.comp_id, tensorHom_mul,
          Category.comp_id, mul_inv_rev, mul_comm, ← hom_inv_comp, tensorHom_mul, ← Category.assoc (fst H G)]; rfl
      rw [← Category.assoc, hmi, Category.assoc, hinv, ← Category.assoc, tensorHom_snd, Category.assoc])
  let colim1 := (EffectiveEpi.getStruct π.left).isColimitCoforkOfIsPullback hkp
  let ιQ_left := colim1.desc (Cofork.ofπ (ι[G] ≫ π).left hinv_cond)
  have hιQ_fac : π.left ≫ ιQ_left = (ι[G] ≫ π).left := colim1.fac _ WalkingParallelPair.one
  let ιQ : Q ⟶ Q := Over.homMk ιQ_left ((cancel_epi π.left).1 (by
    rw [← Category.assoc, hιQ_fac, Over.comp_left, Category.assoc, Over.w π, Over.w ι[G]]))
  have hιQ_eq : π ≫ ιQ = ι[G] ≫ π := Over.OverMorphism.ext hιQ_fac
  have : Epi (𝟙_ (Over (Spec (.of K))) ◁ π) := by have h := leftUnitor_naturality π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Epi (π ▷ 𝟙_ (Over (Spec (.of K)))) := by have h := rightUnitor_naturality π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Epi ((π ⊗ₘ π) ⊗ₘ π) := by have h := associator_naturality π π π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  let grpQ : GrpObj Q :=
    { one := η[G] ≫ π, mul := μQ, inv := ιQ
      one_mul := (cancel_epi (𝟙_ _ ◁ π)).1 (by
        rw [← Category.assoc, show (𝟙_ _ ◁ π) ≫ (η[G] ≫ π) ▷ Q = η[G] ▷ G ≫ (π ⊗ₘ π) by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμQ_eq, ← Category.assoc, MonObj.one_mul, leftUnitor_naturality])
      mul_one := (cancel_epi (π ▷ 𝟙_ _)).1 (by
        rw [← Category.assoc, show (π ▷ 𝟙_ _) ≫ Q ◁ (η[G] ≫ π) = G ◁ η[G] ≫ (π ⊗ₘ π) by
          rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμQ_eq, ← Category.assoc, MonObj.mul_one, rightUnitor_naturality])
      mul_assoc := (cancel_epi ((π ⊗ₘ π) ⊗ₘ π)).1 (by
        have h1 : ((π ⊗ₘ π) ⊗ₘ π) ≫ (μQ ▷ Q) ≫ μQ = ((μ[G] ▷ G) ≫ μ[G]) ≫ π := by
          rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hμQ_eq,
            show (μ[G] ≫ π) ⊗ₘ π = (μ[G] ▷ G) ≫ (π ⊗ₘ π) by rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
            Category.assoc, hμQ_eq]; simp only [Category.assoc]
        have h2 : ((π ⊗ₘ π) ⊗ₘ π) ≫ (α_ Q Q Q).hom ≫ (Q ◁ μQ) ≫ μQ = ((α_ G G G).hom ≫ (G ◁ μ[G]) ≫ μ[G]) ≫ π := by
          rw [associator_naturality_assoc, ← Category.assoc (π ⊗ₘ π ⊗ₘ π), ← id_tensorHom, tensorHom_comp_tensorHom,
            Category.comp_id, hμQ_eq, show π ⊗ₘ (μ[G] ≫ π) = (G ◁ μ[G]) ≫ (π ⊗ₘ π) by
              rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp], Category.assoc, hμQ_eq]; simp only [Category.assoc]
        rw [h1, h2, MonObj.mul_assoc])
      left_inv := (cancel_epi π).1 (by
        rw [← Category.assoc, comp_lift, hιQ_eq, Category.comp_id, show lift (ι[G] ≫ π) π = lift ι[G] (𝟙 G) ≫ (π ⊗ₘ π) by
          apply CartesianMonoidalCategory.hom_ext <;> simp, Category.assoc, hμQ_eq, GrpObj.left_inv_assoc, ← toUnit_unique (π ≫ toUnit Q) (toUnit G), Category.assoc])
      right_inv := (cancel_epi π).1 (by
        rw [← Category.assoc, comp_lift, hιQ_eq, Category.comp_id, show lift π (ι[G] ≫ π) = lift (𝟙 G) ι[G] ≫ (π ⊗ₘ π) by
          apply CartesianMonoidalCategory.hom_ext <;> simp, Category.assoc, hμQ_eq, GrpObj.right_inv_assoc, ← toUnit_unique (π ≫ toUnit Q) (toUnit G), Category.assoc]) }
  let _ := grpQ
  have hcommQ : IsCommMonObj Q := { mul_comm := (cancel_epi (π ⊗ₘ π)).1 (by
    change (π ⊗ₘ π) ≫ (β_ Q Q).hom ≫ μQ = (π ⊗ₘ π) ≫ μQ
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hμQ_eq,
      ← Category.assoc (β_ G G).hom μ[G] π, IsCommMonObj.mul_comm]) }
  exact ⟨hQ_qc, hQ_gc, hQ_sep, ⟨grpQ, hcommQ, ⟨rfl, hμQ_eq.symm⟩⟩⟩

private noncomputable def quotientTensorIso {K : Type} [Field K]
    {G H Q : Over (Spec (.of K))} [GrpObj H] (π : G ⟶ Q) :
    pullback (pullback.snd H.hom Q.hom) π.left ≅ (H ⊗ G).left :=
  pullbackLeftPullbackSndIso H.hom Q.hom π.left ≪≫ pullback.congrHom rfl (Over.w π)

/-- Every pseudo-torsor `π : G ⟶ Q` that is flat, surjective, and locally of finite presentation
gives an fppf `H`-torsor `(Over.mk π.left)` over `Q.left`. -/
theorem isTorsor_quotient_of_isIso_pullbackLift {K : Type} [Field K]
    {G H Q : Over (Spec (.of K))} [GrpObj G] [GrpObj H] (i : H ⟶ G) [IsMonHom i] (π : G ⟶ Q)
    (hinv : ((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π = snd H G ≫ π)
    (hiso : IsIso (pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left) (snd H G).left (congrArg CommaMorphism.left hinv)))
    [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left] :
    ∃ (_ : ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)).X (Over.mk π.left)),
      (Scheme.fppfTopology.over Q.left).IsTorsor ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)) (Over.mk π.left) := by
  let _ : ModObj H G := (Mod.comapRegular i).mod
  let G' := ((Over.pullback Q.hom).mapGrp.obj (Grp.mk H)).X; let fstG' : G'.left ⟶ H.left := pullback.fst H.hom Q.hom
  have hfstG' : fstG' ≫ H.hom = G'.hom ≫ Q.hom := pullback.condition
  let XQ := Over.mk π.left; let e : (G' ⊗ XQ).left ≅ (H ⊗ G).left := quotientTensorIso (H := H) π
  have he_fst : e.hom ≫ pullback.fst H.hom G.hom = pullback.fst G'.hom XQ.hom ≫ fstG' := by
    change (pullbackLeftPullbackSndIso H.hom Q.hom π.left ≪≫ pullback.congrHom rfl (Over.w π)).hom ≫ _ = _; simp; rfl
  have he_snd : e.hom ≫ pullback.snd H.hom G.hom = pullback.snd G'.hom XQ.hom := by
    change (pullbackLeftPullbackSndIso H.hom Q.hom π.left ≪≫ pullback.congrHom rfl (Over.w π)).hom ≫ _ = _; simp; rfl
  let smulQ_l : (G' ⊗ XQ).left ⟶ XQ.left := e.hom ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left
  let smulQ : G' ⊗ XQ ⟶ XQ := Over.homMk smulQ_l (by
    change e.hom ≫ (((i ⊗ₘ 𝟙 G) ≫ μ[G]) ≫ π).left = (G' ⊗ XQ).hom
    rw [hinv, Over.comp_left, ← Category.assoc, Over.snd_left, he_snd]; exact Over.w (snd G' XQ))
  have hη : η[G'].left ≫ fstG' = Q.hom ≫ η[H].left := by
    change (Functor.LaxMonoidal.ε (Over.pullback Q.hom) ≫ (Over.pullback Q.hom).map η[H]).left ≫ _ = _
    rw [Over.comp_left, Category.assoc, show ((Over.pullback Q.hom).map η[H]).left ≫ fstG' =
      pullback.fst (𝟙 _) Q.hom ≫ η[H].left from pullback.lift_fst _ _ _, Over.ε_pullback_left]
    have hε : inv (pullback.snd (𝟙 (Spec (.of K))) Q.hom) ≫ pullback.fst (𝟙 _) Q.hom = Q.hom := by
      rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
    rw [reassoc_of% hε]
  let modQ : ModObj G' XQ :=
    { smul := smulQ
      one_smul := Over.OverMorphism.ext <| by
        have hone : (η[H] ▷ G).left ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left = (λ_ G).hom.left := congrArg CommaMorphism.left (ModObj.one_smul (M := H) G)
        have hl : (η[G'] ▷ XQ).left ≫ e.hom = (λ_ XQ).hom.left ≫ (λ_ G).inv.left ≫ (η[H] ▷ G).left := pullback.hom_ext
          (by simp only [Category.assoc, Over.leftUnitor_hom_left, Over.tensorUnit_hom, Over.leftUnitor_inv_left_fst_assoc, Over.whiskerRight_left_fst]
              rw [he_fst, Over.whiskerRight_left_fst_assoc, hη]
              have hc : pullback.fst (𝟙 Q.left) XQ.hom ≫ Q.hom = pullback.snd (𝟙 Q.left) XQ.hom ≫ G.hom := by
                rw [← Over.w π, ← Category.assoc]; change (pullback.fst (𝟙 Q.left) π.left ≫ 𝟙 Q.left) ≫ Q.hom = _; rw [pullback.condition]; rfl
              rw [← Category.assoc _ Q.hom]; change (pullback.fst (𝟙 Q.left) XQ.hom ≫ Q.hom) ≫ _ = _; rw [hc, Category.assoc])
          (by simp only [Category.assoc, Over.whiskerRight_left_snd, Over.leftUnitor_hom_left, Over.tensorUnit_hom, Over.leftUnitor_inv_left_snd]
              rw [he_snd, Over.whiskerRight_left_snd]; rfl)
        change (η[G'] ▷ XQ).left ≫ smulQ_l = (λ_ XQ).hom.left
        dsimp only [smulQ_l]; rw [← Category.assoc, hl, Category.assoc, Category.assoc, hone, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]; rfl
      mul_smul := Over.OverMorphism.ext <| by
        let φ1 : ((G' ⊗ G') ⊗ XQ).left ⟶ (H ⊗ H).left := pullback.lift
          (pullback.fst (G' ⊗ G').hom XQ.hom ≫ pullback.fst G'.hom G'.hom ≫ fstG')
          (pullback.fst (G' ⊗ G').hom XQ.hom ≫ pullback.snd G'.hom G'.hom ≫ fstG')
          (by simp only [Category.assoc, hfstG']; rw [← Category.assoc (pullback.fst G'.hom G'.hom), pullback.condition, Category.assoc])
        have hφ_w : φ1 ≫ (H ⊗ H).hom = pullback.snd (G' ⊗ G').hom XQ.hom ≫ G.hom := by
          have hc := pullback.condition (f := (G' ⊗ G').hom) (g := XQ.hom); change _ = pullback.snd (G' ⊗ G').hom XQ.hom ≫ π.left at hc
          rw [show (H ⊗ H).hom = pullback.fst H.hom H.hom ≫ H.hom from rfl, ← Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc,
            hfstG', ← Category.assoc (pullback.fst G'.hom G'.hom), show pullback.fst G'.hom G'.hom ≫ G'.hom = (G' ⊗ G').hom from rfl,
            ← Category.assoc (pullback.fst (G' ⊗ G').hom XQ.hom), hc, Category.assoc, Over.w π]
        let φ : ((G' ⊗ G') ⊗ XQ).left ⟶ ((H ⊗ H) ⊗ G).left := pullback.lift φ1 (pullback.snd (G' ⊗ G').hom XQ.hom) hφ_w
        have hμ : μ[G'].left ≫ fstG' = pullback.lift (pullback.fst G'.hom G'.hom ≫ fstG') (pullback.snd G'.hom G'.hom ≫ fstG')
            (by simp only [Category.assoc, hfstG']; rw [← Category.assoc, pullback.condition, Category.assoc]) ≫ μ[H].left := by
          change (Functor.LaxMonoidal.μ (Over.pullback Q.hom) H H ≫ (Over.pullback Q.hom).map μ[H]).left ≫ fstG' = _
          rw [Over.comp_left, Category.assoc, show ((Over.pullback Q.hom).map μ[H]).left ≫ fstG' =
            pullback.fst (H ⊗ H).hom Q.hom ≫ μ[H].left from pullback.lift_fst _ _ _, ← Category.assoc]
          exact congrArg (· ≫ μ[H].left) <| pullback.hom_ext
            (by rw [Category.assoc, Over.μ_pullback_left_fst_fst]; exact (pullback.lift_fst _ _ _).symm)
            (by rw [Category.assoc, Over.μ_pullback_left_fst_snd]; exact (pullback.lift_snd _ _ _).symm)
        have hmul_l : (μ[G'] ▷ XQ).left ≫ e.hom = φ ≫ (μ[H] ▷ G).left := pullback.hom_ext
          (by simp only [Category.assoc, Over.whiskerRight_left_fst, φ]; rw [he_fst, Over.whiskerRight_left_fst_assoc, hμ]
              simp only [← Category.assoc]; congr 1; apply pullback.hom_ext <;> simp [φ1])
          (by simp only [Category.assoc, Over.whiskerRight_left_snd, φ, pullback.lift_snd]; rw [he_snd, Over.whiskerRight_left_snd])
        have hmul_r : ((α_ G' G' XQ).hom ≫ G' ◁ smulQ).left ≫ e.hom = φ ≫ ((α_ H H G).hom ≫ H ◁ ((i ⊗ₘ 𝟙 G) ≫ μ[G])).left := pullback.hom_ext
          (by rw [Over.comp_left, Category.assoc, Category.assoc, he_fst, Over.whiskerLeft_left_fst_assoc,
                Over.comp_left, Category.assoc φ, Category.assoc (α_ H H G).hom.left, Over.whiskerLeft_left_fst]
              change (α_ G' G' XQ).hom.left ≫ pullback.fst G'.hom (pullback.fst G'.hom XQ.hom ≫ G'.hom) ≫ fstG' =
                φ ≫ (α_ H H G).hom.left ≫ pullback.fst H.hom (pullback.fst H.hom G.hom ≫ H.hom)
              rw [Over.associator_hom_left_fst_assoc, Over.associator_hom_left_fst]; simp [φ, φ1])
          (by rw [Over.comp_left, Category.assoc, Category.assoc, he_snd, Over.whiskerLeft_left_snd, Category.assoc, Over.comp_left, Category.assoc, Over.whiskerLeft_left_snd]
              change _ ≫ _ ≫ smulQ_l = _; dsimp only [smulQ_l]; simp only [← Category.assoc]; congr 1; apply pullback.hom_ext
              · simp only [Category.assoc, he_fst, Over.tensorObj_hom, Over.associator_hom_left_snd_fst_assoc, φ, pullback.lift_fst_assoc, φ1, pullback.lift_snd, Over.associator_hom_left_snd_fst]
              · simp only [Category.assoc, he_snd, Over.tensorObj_hom, Over.associator_hom_left_snd_snd, φ, pullback.lift_snd])
        have hmul := congrArg CommaMorphism.left (ModObj.mul_smul (M := H) G)
        change (μ[H] ▷ G).left ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left = ((α_ H H G).hom ≫ H ◁ ((i ⊗ₘ 𝟙 G) ≫ μ[G])).left ≫ ((i ⊗ₘ 𝟙 G) ≫ μ[G]).left at hmul
        change (μ[G'] ▷ XQ).left ≫ smulQ_l = ((α_ G' G' XQ).hom ≫ G' ◁ smulQ).left ≫ smulQ_l
        dsimp only [smulQ_l]; rw [← Category.assoc, hmul_l, Category.assoc, hmul, ← Category.assoc, ← Category.assoc, ← hmul_r, Category.assoc] }
  let _ := modQ
  have hleftSMul : (ModObj.leftSMul G' XQ).left = e.hom ≫ pullback.lift (((i ⊗ₘ 𝟙 G) ≫ μ[G]).left)
      (snd H G).left (congrArg CommaMorphism.left hinv) := by
    apply pullback.hom_ext
    · conv_lhs => rw [← Over.fst_left, ← Over.comp_left, ModObj.leftSMul_fst]
      change smulQ_l = _; dsimp only [smulQ_l]; rw [Category.assoc]; erw [pullback.lift_fst]
    · conv_lhs => rw [← Over.snd_left, ← Over.comp_left, ModObj.leftSMul_snd, Over.snd_left]
      rw [Category.assoc]; erw [pullback.lift_snd, he_snd]
  have : IsIso (ModObj.leftSMul G' XQ).left := by rw [hleftSMul]; infer_instance
  have : IsIso (ModObj.leftSMul G' XQ) := Over.isIso_of_isIso_left _
  have : Flat XQ.hom := ‹Flat π.left›; have : Surjective XQ.hom := ‹Surjective π.left›; have : LocallyOfFinitePresentation XQ.hom := ‹LocallyOfFinitePresentation π.left›
  exact ⟨modQ, TauCeti.GroupScheme.isTorsor_of_isIso_leftSMul ‹_›⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
