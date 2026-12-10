module

public import Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover.EtaleAbelianQuotientCover
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Descent
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Mathlib.Tactic.Lemma
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.CategoryTheory.Comma.Over

/-!
# Auxiliary Group-Scheme Descent for Étale Quotients of Abelian Schemes

Provides base-independent descent of separatedness, commutative group-scheme structure, and
kernel pullback identification for a finite flat surjective LFP quotient `π : A ⟶ Q` with
kernel pair `(G ×_S A ⇉ A)` over an arbitrary base scheme `S : Scheme.{0}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
open scoped MonObj

namespace Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover

section GrpDescentAux

/-- Descend separatedness and the commutative group-scheme law from `A` to `Q` along a finite
flat surjective LFP quotient `π : A ⟶ Q` whose kernel pair is translation by `G ⊆ A`. -/
def quotientSeparatedAndGrp {S : Scheme.{0}}
    (G : FiniteFlatCommGroupScheme S) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (i : G.toOver ⟶ A.toOver) [IsMonHom i] [IsClosedImmersion i.left]
    (Q : Over S) (π : A.toOver ⟶ Q)
    [IsFinite π.left] [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    (hkp : let _ := subgroupModObj i
      IsKernelPair π.left (snd G.toOver A.toOver).left
        (ModObj.smul (M := G.toOver) (X := A.toOver)).left) :
    Σ' (_grpQ : GrpObj Q), IsSeparated Q.hom ∧ IsCommMonObj Q ∧ IsMonHom π := by
  let _ := subgroupModObj i
  have hinv : ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) ≫ π = snd G.toOver A.toOver ≫ π := by
    apply Over.OverMorphism.ext
    rw [← subgroupModObj_smul i]
    exact hkp.w.symm
  have hst_surj : MorphismProperty.IsStableUnderComposition @Surjective :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : Flat (π ⊗ₘ π).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance
      (Over.w π).symm (Over.w π).symm
  have : Surjective (π ⊗ₘ π).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
      (Over.w π).symm (Over.w π).symm
  have : QuasiCompact (π ⊗ₘ π).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @QuasiCompact) inferInstance inferInstance
      (Over.w π).symm (Over.w π).symm
  have : Flat (π ⊗ₘ π ⊗ₘ π).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Flat) inferInstance inferInstance
      (Over.w π).symm (Over.w (π ⊗ₘ π)).symm
  have : Surjective (π ⊗ₘ π ⊗ₘ π).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective) inferInstance inferInstance
      (Over.w π).symm (Over.w (π ⊗ₘ π)).symm
  have : Epi π.left := Flat.epi_of_flat_of_surjective _
  have : Epi π := Over.epi_of_epi_left π
  have : Epi (π ⊗ₘ π).left := Flat.epi_of_flat_of_surjective _
  have : Epi (π ⊗ₘ π) := Over.epi_of_epi_left _
  have : Epi (π ⊗ₘ π ⊗ₘ π).left := Flat.epi_of_flat_of_surjective _
  have : Epi (π ⊗ₘ π ⊗ₘ π) := Over.epi_of_epi_left _
  have hkp' : IsKernelPair π.left (((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]).left)
      (snd G.toOver A.toOver).left := by
    rw [← subgroupModObj_smul i]
    exact hkp.flip
  let ψ : G.toOver ⊗ A.toOver ⟶ A.toOver ⊗ A.toOver :=
    (i ⊗ₘ 𝟙 A.toOver) ≫ lift μ[A.toOver] (snd A.toOver A.toOver)
  have hψf : ψ.left ≫ (fst A.toOver A.toOver).left =
      ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]).left := by rw [← Over.comp_left]; simp [ψ]
  have hψs : ψ.left ≫ (snd A.toOver A.toOver).left =
      (snd G.toOver A.toOver).left := by rw [← Over.comp_left]; simp [ψ]
  have hdiag1 : pullback.diagonal Q.hom ≫ (fst Q Q).left = 𝟙 Q.left := by
    rw [Over.fst_left, pullback.diagonal_fst]
  have hdiag2 : pullback.diagonal Q.hom ≫ (snd Q Q).left = 𝟙 Q.left := by
    rw [Over.snd_left, pullback.diagonal_snd]
  have hψ_w : ψ.left ≫ (π ⊗ₘ π).left = (snd G.toOver A.toOver ≫ π).left ≫
      pullback.diagonal Q.hom := pullback.hom_ext
    (by rw [Category.assoc, ← Over.fst_left, ← Over.comp_left, ← Over.comp_left, tensorHom_fst,
      ← Category.assoc, show ψ ≫ fst A.toOver A.toOver = (i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver] by
        simp [ψ], hinv, Category.assoc, hdiag1, Category.comp_id])
    (by rw [Category.assoc, ← Over.snd_left, ← Over.comp_left, ← Over.comp_left, tensorHom_snd,
      ← Category.assoc, show ψ ≫ snd A.toOver A.toOver = snd G.toOver A.toOver by simp [ψ],
      Category.assoc, hdiag2, Category.comp_id])
  have hpb_diag : IsPullback ψ.left (snd G.toOver A.toOver ≫ π).left (π ⊗ₘ π).left
      (pullback.diagonal Q.hom) :=
    IsPullback.of_isLimit' ⟨hψ_w⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ hkp'.lift (c.fst ≫ (fst A.toOver A.toOver).left)
        (c.fst ≫ (snd A.toOver A.toOver).left) (by
          have h1 := congrArg (· ≫ (fst Q Q).left) c.condition
          have h2 := congrArg (· ≫ (snd Q Q).left) c.condition
          rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_fst, Over.comp_left,
            Category.assoc c.snd, hdiag1, Category.comp_id] at h1
          rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_snd, Over.comp_left,
            Category.assoc c.snd, hdiag2, Category.comp_id] at h2
          rw [← Category.assoc] at h1 h2
          exact h1.trans h2.symm))
      (fun c ↦ Over.tensorObj_ext _ _
        (by rw [← Over.fst_left, Category.assoc, hψf]; exact hkp'.lift_fst _ _ _)
        (by rw [← Over.snd_left, Category.assoc, hψs]; exact hkp'.lift_snd _ _ _))
      (fun c ↦ by
        rw [show (snd G.toOver A.toOver ≫ π).left = (snd G.toOver A.toOver).left ≫ π.left from rfl,
          hkp'.lift_snd_assoc]
        have h2 := congrArg (· ≫ (snd Q Q).left) c.condition
        rw [Category.assoc c.fst, ← Over.comp_left, tensorHom_snd, Over.comp_left,
          Category.assoc c.snd, hdiag2, Category.comp_id] at h2
        rw [← Category.assoc] at h2
        exact h2)
      (fun c m hm1 _ ↦ hkp'.hom_ext
        (by have h := congrArg (· ≫ (fst A.toOver A.toOver).left) hm1
            rw [Category.assoc, hψf] at h
            exact h.trans (hkp'.lift_fst _ _ _).symm)
        (by have h := congrArg (· ≫ (snd A.toOver A.toOver).left) hm1
            rw [Category.assoc, hψs] at h
            exact h.trans (hkp'.lift_snd _ _ _).symm))
  have hshear_iso : IsIso (lift μ[A.toOver] (snd A.toOver A.toOver)).left := by
    let invShear : A.toOver ⊗ A.toOver ⟶ A.toOver ⊗ A.toOver :=
      lift ((fst A.toOver A.toOver) * (snd A.toOver A.toOver)⁻¹) (snd A.toOver A.toOver)
    have hμ_eq : μ[A.toOver] = fst A.toOver A.toOver * snd A.toOver A.toOver := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    refine ⟨⟨invShear.left, ?_, ?_⟩⟩
    · rw [← Over.comp_left, show lift μ[A.toOver] (snd A.toOver A.toOver) ≫ invShear = 𝟙 _ from by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [invShear, MonObj.comp_mul, GrpObj.comp_inv, hμ_eq]]; rfl
    · rw [← Over.comp_left, show invShear ≫ lift μ[A.toOver] (snd A.toOver A.toOver) = 𝟙 _ from by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [invShear, hμ_eq, MonObj.comp_mul]]; rfl
  have hst : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : IsClosedImmersion (i ⊗ₘ 𝟙 A.toOver).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance
      (Over.w i).symm (Over.w (𝟙 A.toOver)).symm
  have : IsClosedImmersion ψ.left := by
    change IsClosedImmersion
      ((i ⊗ₘ 𝟙 A.toOver).left ≫ (lift μ[A.toOver] (snd A.toOver A.toOver)).left)
    infer_instance
  have hQ_sep : IsSeparated Q.hom := ⟨MorphismProperty.of_isPullback_of_descendsAlong
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb_diag ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ ‹_›⟩
  let p₁ : (G.toOver ⊗ A.toOver) ⊗ (G.toOver ⊗ A.toOver) ⟶ A.toOver ⊗ A.toOver :=
    snd G.toOver A.toOver ⊗ₘ snd G.toOver A.toOver
  let p₂ : (G.toOver ⊗ A.toOver) ⊗ (G.toOver ⊗ A.toOver) ⟶ A.toOver ⊗ A.toOver :=
    ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) ⊗ₘ ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver])
  let mkL (c : PullbackCone (π ⊗ₘ π).left (π ⊗ₘ π).left) :
      Over.mk (c.fst ≫ (A.toOver ⊗ A.toOver).hom) ⟶ (G.toOver ⊗ A.toOver) ⊗ (G.toOver ⊗ A.toOver) :=
    lift
      (Over.homMk (hkp'.lift (c.snd ≫ (fst A.toOver A.toOver).left)
          (c.fst ≫ (fst A.toOver A.toOver).left) (by
        simpa [Category.assoc, ← Over.comp_left, tensorHom_fst] using
          (congrArg (· ≫ (fst Q Q).left) c.condition).symm))
        (by rw [← Over.w (snd G.toOver A.toOver), ← Category.assoc, hkp'.lift_snd, Category.assoc,
          Over.w (fst A.toOver A.toOver)]; rfl))
      (Over.homMk (hkp'.lift (c.snd ≫ (snd A.toOver A.toOver).left)
          (c.fst ≫ (snd A.toOver A.toOver).left) (by
        simpa [Category.assoc, ← Over.comp_left, tensorHom_snd] using
          (congrArg (· ≫ (snd Q Q).left) c.condition).symm))
        (by rw [← Over.w (snd G.toOver A.toOver), ← Category.assoc, hkp'.lift_snd, Category.assoc,
          Over.w (snd A.toOver A.toOver)]; rfl))
  have hkp2 : IsKernelPair (π ⊗ₘ π).left p₁.left p₂.left := IsPullback.of_isLimit'
    ⟨congrArg Over.Hom.left (show p₁ ≫ (π ⊗ₘ π) = p₂ ≫ (π ⊗ₘ π) by
      have hinv' : i ▷ A.toOver ≫ μ[A.toOver] ≫ π = snd G.toOver A.toOver ≫ π := by
        rw [← Category.assoc, ← tensorHom_id]; exact hinv
      simp [p₁, p₂, tensorHom_comp_tensorHom, hinv'])⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ (mkL c).left)
    (fun c ↦ congrArg Over.Hom.left (show mkL c ≫ p₁ = Over.homMk c.fst rfl from by
      apply CartesianMonoidalCategory.hom_ext <;>
        [simp only [mkL, p₁, Category.assoc, tensorHom_fst, lift_fst_assoc];
         simp only [mkL, p₁, Category.assoc, tensorHom_snd, lift_snd_assoc]] <;>
        exact Over.OverMorphism.ext (hkp'.lift_snd _ _ _)))
    (fun c ↦ congrArg Over.Hom.left (show mkL c ≫ p₂ = Over.homMk c.snd (by
        rw [← Over.w (π ⊗ₘ π), ← Category.assoc, ← Category.assoc, c.condition]; rfl) from by
      apply CartesianMonoidalCategory.hom_ext <;>
        [simp only [mkL, p₂, Category.assoc, tensorHom_fst, lift_fst_assoc];
         simp only [mkL, p₂, Category.assoc, tensorHom_snd, lift_snd_assoc]] <;>
        exact Over.OverMorphism.ext (hkp'.lift_fst _ _ _)))
    (fun c m hm1 hm2 ↦ Over.tensorObj_ext _ _
      (hkp'.hom_ext
        (by simpa [p₂, mkL, Category.assoc, ← Over.comp_left] using
          congrArg (· ≫ (fst A.toOver A.toOver).left) hm2)
        (by simpa [p₁, mkL, Category.assoc, ← Over.comp_left] using
          congrArg (· ≫ (fst A.toOver A.toOver).left) hm1))
      (hkp'.hom_ext
        (by simpa [p₂, mkL, Category.assoc, ← Over.comp_left] using
          congrArg (· ≫ (snd A.toOver A.toOver).left) hm2)
        (by simpa [p₁, mkL, Category.assoc, ← Over.comp_left] using
          congrArg (· ≫ (snd A.toOver A.toOver).left) hm1)))
  have hmul_cond : p₁.left ≫ (μ[A.toOver] ≫ π).left = p₂.left ≫ (μ[A.toOver] ≫ π).left :=
    congrArg Over.Hom.left (show p₁ ≫ μ[A.toOver] ≫ π = p₂ ≫ μ[A.toOver] ≫ π from by
      let φa : (G.toOver ⊗ A.toOver) ⊗ (G.toOver ⊗ A.toOver) ⟶
          G.toOver ⊗ (A.toOver ⊗ A.toOver) :=
        lift ((fst (G.toOver ⊗ A.toOver) (G.toOver ⊗ A.toOver) ≫ fst G.toOver A.toOver) *
          (snd (G.toOver ⊗ A.toOver) (G.toOver ⊗ A.toOver) ≫ fst G.toOver A.toOver)) p₁
      have hp2 : p₂ ≫ μ[A.toOver] =
          φa ≫ (𝟙 G.toOver ⊗ₘ μ[A.toOver]) ≫ (i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver] := by
        have h_act : (i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver] =
            (fst G.toOver A.toOver ≫ i) * snd G.toOver A.toOver := by
          rw [tensorHom_mul, Category.comp_id]
        rw [← Category.assoc (𝟙 G.toOver ⊗ₘ μ[A.toOver]), tensorHom_comp_tensorHom, Category.comp_id]
        dsimp only [p₂, φa, p₁]; rw [tensorHom_mul, h_act]
        simp [tensorHom_mul, MonObj.comp_mul, hom_mul_comp]; ac_rfl
      have hp1 : p₁ = φa ≫ snd G.toOver (A.toOver ⊗ A.toOver) := by simp [φa]
      rw [hp1, Category.assoc φa, ← Category.assoc _ _ π, ← Category.assoc p₂ μ[A.toOver] π, hp2,
        Category.assoc φa, Category.assoc (𝟙 G.toOver ⊗ₘ μ[A.toOver]), hinv,
        ← Category.assoc (𝟙 G.toOver ⊗ₘ μ[A.toOver]), tensorHom_snd, Category.assoc])
  let colim2 := (EffectiveEpi.getStruct (π ⊗ₘ π).left).isColimitCoforkOfIsPullback hkp2
  let μQ_left := colim2.desc (Cofork.ofπ (μ[A.toOver] ≫ π).left hmul_cond)
  have hμQ_fac : (π ⊗ₘ π).left ≫ μQ_left = (μ[A.toOver] ≫ π).left :=
    colim2.fac _ WalkingParallelPair.one
  let μQ : Q ⊗ Q ⟶ Q := Over.homMk μQ_left ((cancel_epi (π ⊗ₘ π).left).1 (by
    rw [← Category.assoc, hμQ_fac, Over.comp_left, Category.assoc, Over.w π, Over.w μ[A.toOver],
      Over.w (π ⊗ₘ π)]))
  have hμQ_eq : (π ⊗ₘ π) ≫ μQ = μ[A.toOver] ≫ π := Over.OverMorphism.ext hμQ_fac
  have hinv_cond : ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]).left ≫ (ι[A.toOver] ≫ π).left =
      (snd G.toOver A.toOver).left ≫ (ι[A.toOver] ≫ π).left :=
    congrArg Over.Hom.left (show ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) ≫ ι[A.toOver] ≫ π =
        snd G.toOver A.toOver ≫ ι[A.toOver] ≫ π from by
      have hmi : ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) ≫ ι[A.toOver] =
          (ι[G.toOver] ⊗ₘ ι[A.toOver]) ≫ (i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver] := by
        change ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver])⁻¹ = _
        rw [← Category.assoc (ι[G.toOver] ⊗ₘ ι[A.toOver]), tensorHom_comp_tensorHom,
          Category.comp_id, tensorHom_mul, Category.comp_id, mul_inv_rev, _root_.mul_comm,
          ← hom_inv_comp, tensorHom_mul, ← Category.assoc (fst G.toOver A.toOver)]; rfl
      rw [← Category.assoc, hmi, Category.assoc, hinv, ← Category.assoc, tensorHom_snd,
        Category.assoc])
  let colim1 := (EffectiveEpi.getStruct π.left).isColimitCoforkOfIsPullback hkp'
  let ιQ_left := colim1.desc (Cofork.ofπ (ι[A.toOver] ≫ π).left hinv_cond)
  have hιQ_fac : π.left ≫ ιQ_left = (ι[A.toOver] ≫ π).left :=
    colim1.fac _ WalkingParallelPair.one
  let ιQ : Q ⟶ Q := Over.homMk ιQ_left ((cancel_epi π.left).1 (by
    rw [← Category.assoc, hιQ_fac, Over.comp_left, Category.assoc, Over.w π, Over.w ι[A.toOver]]))
  have hιQ_eq : π ≫ ιQ = ι[A.toOver] ≫ π := Over.OverMorphism.ext hιQ_fac
  have : Epi (𝟙_ (Over S) ◁ π) := by
    have h := leftUnitor_naturality π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Epi (π ▷ 𝟙_ (Over S)) := by
    have h := rightUnitor_naturality π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  have : Epi ((π ⊗ₘ π) ⊗ₘ π) := by
    have h := associator_naturality π π π; rw [← Iso.eq_comp_inv] at h; rw [h]; infer_instance
  let grpQ : GrpObj Q :=
    { one := η[A.toOver] ≫ π, mul := μQ, inv := ιQ
      one_mul := (cancel_epi (𝟙_ _ ◁ π)).1 (by
        rw [← Category.assoc, show (𝟙_ _ ◁ π) ≫ (η[A.toOver] ≫ π) ▷ Q =
          η[A.toOver] ▷ A.toOver ≫ (π ⊗ₘ π) by
          rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp,
            Category.comp_id, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμQ_eq, ← Category.assoc, MonObj.one_mul, leftUnitor_naturality])
      mul_one := (cancel_epi (π ▷ 𝟙_ _)).1 (by
        rw [← Category.assoc, show (π ▷ 𝟙_ _) ≫ Q ◁ (η[A.toOver] ≫ π) =
          A.toOver ◁ η[A.toOver] ≫ (π ⊗ₘ π) by
          rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
            Category.comp_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
          Category.assoc, hμQ_eq, ← Category.assoc, MonObj.mul_one, rightUnitor_naturality])
      mul_assoc := (cancel_epi ((π ⊗ₘ π) ⊗ₘ π)).1 (by
        have h1 : ((π ⊗ₘ π) ⊗ₘ π) ≫ (μQ ▷ Q) ≫ μQ =
            ((μ[A.toOver] ▷ A.toOver) ≫ μ[A.toOver]) ≫ π := by
          rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, hμQ_eq,
            show (μ[A.toOver] ≫ π) ⊗ₘ π = (μ[A.toOver] ▷ A.toOver) ≫ (π ⊗ₘ π) by
              rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp],
            Category.assoc, hμQ_eq]; simp only [Category.assoc]
        have h2 : ((π ⊗ₘ π) ⊗ₘ π) ≫ (α_ Q Q Q).hom ≫ (Q ◁ μQ) ≫ μQ =
            ((α_ A.toOver A.toOver A.toOver).hom ≫ (A.toOver ◁ μ[A.toOver]) ≫ μ[A.toOver]) ≫
              π := by
          rw [associator_naturality_assoc, ← Category.assoc (π ⊗ₘ π ⊗ₘ π), ← id_tensorHom,
            tensorHom_comp_tensorHom, Category.comp_id, hμQ_eq,
            show π ⊗ₘ (μ[A.toOver] ≫ π) = (A.toOver ◁ μ[A.toOver]) ≫ (π ⊗ₘ π) by
              rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp],
            Category.assoc, hμQ_eq]; simp only [Category.assoc]
        rw [h1, h2, MonObj.mul_assoc])
      left_inv := (cancel_epi π).1 (by
        rw [← Category.assoc, comp_lift, hιQ_eq, Category.comp_id,
          show lift (ι[A.toOver] ≫ π) π = lift ι[A.toOver] (𝟙 A.toOver) ≫ (π ⊗ₘ π) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, hμQ_eq, GrpObj.left_inv_assoc,
          ← toUnit_unique (π ≫ toUnit Q) (toUnit A.toOver), Category.assoc])
      right_inv := (cancel_epi π).1 (by
        rw [← Category.assoc, comp_lift, hιQ_eq, Category.comp_id,
          show lift π (ι[A.toOver] ≫ π) = lift (𝟙 A.toOver) ι[A.toOver] ≫ (π ⊗ₘ π) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, hμQ_eq, GrpObj.right_inv_assoc,
          ← toUnit_unique (π ≫ toUnit Q) (toUnit A.toOver), Category.assoc]) }
  let _ := grpQ
  have hcommQ : IsCommMonObj Q := { mul_comm := (cancel_epi (π ⊗ₘ π)).1 (by
    change (π ⊗ₘ π) ≫ (β_ Q Q).hom ≫ μQ = (π ⊗ₘ π) ≫ μQ
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, hμQ_eq,
      ← Category.assoc (β_ A.toOver A.toOver).hom μ[A.toOver] π, IsCommMonObj.mul_comm]) }
  exact ⟨grpQ, hQ_sep, hcommQ, ⟨rfl, hμQ_eq.symm⟩⟩

/-- Identify `G` as the scheme-theoretic kernel of `π : A ⟶ Q` via `IsPullback`. -/
lemma isPullback_kernel_quotientπ {S : Scheme.{0}}
    (G : FiniteFlatCommGroupScheme S) (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (i : G.toOver ⟶ A.toOver) [IsMonHom i] [Mono i]
    (Q : Over S) [GrpObj Q] (π : A.toOver ⟶ Q) [IsMonHom π]
    (hkp : let _ := subgroupModObj i
      IsKernelPair π.left (snd G.toOver A.toOver).left
        (ModObj.smul (M := G.toOver) (X := A.toOver)).left) :
    IsPullback i (toUnit G.toOver) π η[Q] := by
  let _ := subgroupModObj i
  have hinv : ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) ≫ π = snd G.toOver A.toOver ≫ π := by
    apply Over.OverMorphism.ext
    rw [← subgroupModObj_smul i]
    exact hkp.w.symm
  have hw_over : i ≫ π = toUnit G.toOver ≫ η[Q] := by
    let sec : G.toOver ⟶ G.toOver ⊗ A.toOver := lift (𝟙 G.toOver) (toUnit G.toOver ≫ η[A.toOver])
    have h1 := congrArg (sec ≫ ·) hinv
    have hL : sec ≫ ((i ⊗ₘ 𝟙 A.toOver) ≫ μ[A.toOver]) = i := by
      have : sec ≫ (i ⊗ₘ 𝟙 A.toOver) = lift i (toUnit G.toOver ≫ η[A.toOver]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [sec]
      rw [← Category.assoc, this, ← Hom.mul_def, ← Hom.one_def, _root_.mul_one]
    have hR : sec ≫ snd G.toOver A.toOver = toUnit G.toOver ≫ η[A.toOver] := by simp [sec]
    rw [← Category.assoc, hL, ← Category.assoc, hR, Category.assoc, IsMonHom.one_hom π] at h1
    exact h1
  let liftFun (c : PullbackCone π η[Q]) : c.pt ⟶ G.toOver :=
    let hc : (toUnit c.pt ≫ η[A.toOver]).left ≫ π.left = c.fst.left ≫ π.left := by
      rw [← Over.comp_left, Category.assoc, IsMonHom.one_hom π,
        toUnit_unique (toUnit c.pt) c.snd, ← Over.comp_left, c.condition]
    let ℓ := hkp.lift (toUnit c.pt ≫ η[A.toOver]).left c.fst.left hc
    have hℓ₁ : ℓ ≫ (snd G.toOver A.toOver).left = (toUnit c.pt ≫ η[A.toOver]).left :=
      hkp.lift_fst _ _ _
    Over.homMk ℓ (by
      rw [← Over.w (snd G.toOver A.toOver), ← Category.assoc, hℓ₁,
        Over.w (toUnit c.pt ≫ η[A.toOver])]) ≫ fst G.toOver A.toOver
  have h_fst (c : PullbackCone π η[Q]) : liftFun c ≫ i = c.fst := by
    have hc : (toUnit c.pt ≫ η[A.toOver]).left ≫ π.left = c.fst.left ≫ π.left := by
      rw [← Over.comp_left, Category.assoc, IsMonHom.one_hom π,
        toUnit_unique (toUnit c.pt) c.snd, ← Over.comp_left, c.condition]
    let ℓ := hkp.lift (toUnit c.pt ≫ η[A.toOver]).left c.fst.left hc
    have hℓ₁ : ℓ ≫ (snd G.toOver A.toOver).left = (toUnit c.pt ≫ η[A.toOver]).left :=
      hkp.lift_fst _ _ _
    have hℓ₂ : ℓ ≫ (ModObj.smul (M := G.toOver) (X := A.toOver)).left = c.fst.left :=
      hkp.lift_snd _ _ _
    let ℓ₀ : c.pt ⟶ G.toOver ⊗ A.toOver := Over.homMk ℓ (by
      rw [← Over.w (snd G.toOver A.toOver), ← Category.assoc, hℓ₁,
        Over.w (toUnit c.pt ≫ η[A.toOver])])
    have hcomm : ℓ₀ ≫ ModObj.smul (M := G.toOver) (X := A.toOver) =
        (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * (toUnit c.pt ≫ η[A.toOver]) := by
      rw [subgroupModObj_smul, Hom.mul_def]
      have : ℓ₀ ≫ (i ⊗ₘ 𝟙 A.toOver) = lift (ℓ₀ ≫ fst G.toOver A.toOver ≫ i)
          (toUnit c.pt ≫ η[A.toOver]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [lift_snd]; simp only [Category.assoc, tensorHom_snd, Category.comp_id]
          exact Over.OverMorphism.ext hℓ₁
      rw [← Category.assoc, this]
    calc liftFun c ≫ i
        = (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * 1 := by simp [liftFun, ℓ₀, ℓ]
      _ = (ℓ₀ ≫ fst G.toOver A.toOver ≫ i) * (toUnit c.pt ≫ η[A.toOver]) := by
          rw [← Hom.one_def]
      _ = ℓ₀ ≫ ModObj.smul (M := G.toOver) (X := A.toOver) := hcomm.symm
      _ = c.fst := Over.OverMorphism.ext hℓ₂
  refine IsPullback.of_isLimit' ⟨hw_over⟩ (PullbackCone.IsLimit.mk _ liftFun h_fst
    (fun c ↦ toUnit_unique _ _)
    (fun c m hm1 _ ↦ (cancel_mono i).mp (hm1.trans (h_fst c).symm)))

end GrpDescentAux

end Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
