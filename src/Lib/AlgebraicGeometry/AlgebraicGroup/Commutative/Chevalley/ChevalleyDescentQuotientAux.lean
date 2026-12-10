module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.EffectiveEpi.Descent

/-!
# Quotient Descent Datum Helpers (`ChevalleyDescentQuotientAux`)

Provides fpqc morphism-descent helpers (`isPullback_pullbackMap_over_fst`,
`exists_descend_of_comp_epi`) and `exists_quotient_descentDatum`, constructing a descent datum
on a flat surjective quasi-compact torsor quotient `q_K : G_K ⟶ B_K` over `AlgebraicClosure k / k`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory MonObj TauCeti

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

attribute [local instance] Functor.grpObjObj

section Helpers

lemma isPullback_pullbackMap_over_fst {S S' : Scheme} (p : S' ⟶ S) {X Y : Over S'}
    (f : X ⟶ Y) :
    IsPullback (pullback.map p (X.hom ≫ p) p (Y.hom ≫ p) (𝟙 S') f.left (𝟙 S) (by simp)
        (by rw [Category.comp_id, ← Category.assoc, Over.w f]))
      (pullback.snd p (X.hom ≫ p)) (pullback.snd p (Y.hom ≫ p)) f.left := by
  refine IsPullback.of_right ?_ (by simp) (IsPullback.of_hasPullback p (Y.hom ≫ p))
  simpa using IsPullback.of_hasPullback p (X.hom ≫ p)

lemma exists_descend_of_comp_epi {S S' : Scheme} (p : S' ⟶ S)
    [Surjective p] [Flat p] [QuasiCompact p]
    {X Y W : Over S} (π : W ⟶ X)
    [Flat ((Over.pullback p).map π).left] [Surjective ((Over.pullback p).map π).left]
    [QuasiCompact ((Over.pullback p).map π).left]
    (φ : (Over.pullback p).obj X ⟶ (Over.pullback p).obj Y) (ψ : W ⟶ Y)
    (hcomp : (Over.pullback p).map π ≫ φ = (Over.pullback p).map ψ) :
    ∃ f : X ⟶ Y, (Over.pullback p).map f = φ := by
  let S'' := pullback p p
  let s₁ := pullback.fst p p
  let s₂ := pullback.snd p p
  let M : pullback W.hom (s₁ ≫ p) ⟶ pullback X.hom (s₁ ≫ p) :=
    pullback.map W.hom (s₁ ≫ p) X.hom (s₁ ≫ p) π.left (𝟙 S'') (𝟙 S) (by simp)
      (Category.id_comp _).symm
  have hpbM : IsPullback M (pullback.mapSnd W.hom p _ s₁ rfl)
      (pullback.mapSnd X.hom p _ s₁ rfl) ((Over.pullback p).map π).left := by
    refine IsPullback.of_isLimit' ⟨pullback.hom_ext (by simp [M])
        (by simp [M, S'', Category.assoc])⟩ <|
      PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift (c.snd ≫ pullback.fst _ _)
        (c.fst ≫ pullback.snd _ _) (by
          have h2 := congrArg (· ≫ pullback.snd X.hom p) c.condition
          simp only [Category.assoc, pullback.mapSnd_snd, Over.pullback_map_left,
            pullback.lift_snd] at h2
          have h2p := congrArg (· ≫ p) h2
          simp only [Category.assoc]
          rw [pullback.condition (f := W.hom) (g := p), ← Category.assoc _ _ p, ← h2p]
          simp [Category.assoc]))
      (fun c ↦ pullback.hom_ext (by
        have h1 := congrArg (· ≫ pullback.fst X.hom p) c.condition
        simp only [Category.assoc, pullback.mapSnd_fst, Over.pullback_map_left,
          pullback.lift_fst] at h1
        simpa [M] using h1.symm) (by simp [M, S'', Category.comp_id]))
      (fun c ↦ pullback.hom_ext (by simp) (by
        have h2 := congrArg (· ≫ pullback.snd X.hom p) c.condition
        simp only [Category.assoc, pullback.mapSnd_snd, Over.pullback_map_left,
          pullback.lift_snd] at h2
        simpa [M] using h2))
      (fun c m hm1 hm2 ↦ pullback.hom_ext
        (by simpa [Category.assoc] using congrArg (· ≫ pullback.fst W.hom p) hm2)
        (by simpa [M, S'', Category.assoc, Category.comp_id] using
          congrArg (· ≫ pullback.snd X.hom (s₁ ≫ p)) hm1))
  have : Flat M := MorphismProperty.of_isPullback hpbM.flip ‹_›
  have : Surjective M := MorphismProperty.of_isPullback hpbM.flip ‹_›
  have : Epi M := Flat.epi_of_flat_of_surjective M
  have hmap₁ : M ≫ pullback.mapSnd X.hom p _ s₁ rfl =
      pullback.mapSnd W.hom p _ s₁ rfl ≫ ((Over.pullback p).map π).left := hpbM.w
  have hmap₂ : M ≫ pullback.mapSnd X.hom p _ s₂ pullback.condition.symm =
      pullback.mapSnd W.hom p _ s₂ pullback.condition.symm ≫ ((Over.pullback p).map π).left :=
    pullback.hom_ext (by simp [M, s₁]) (by simp [M, S'', s₁, Category.assoc])
  have hdesc : pullback.mapSnd X.hom p _ s₁ rfl ≫ φ.left ≫ pullback.fst Y.hom p =
      pullback.mapSnd X.hom p _ s₂ pullback.condition.symm ≫ φ.left ≫ pullback.fst Y.hom p := by
    rw [← cancel_epi M]
    simp only [← Category.assoc]
    rw [hmap₁, hmap₂]
    simp only [Category.assoc, ← Over.comp_left, hcomp]
    have hψ : pullback.mapSnd W.hom p _ s₁ rfl ≫ ((Over.pullback p).map ψ).left ≫
          pullback.fst Y.hom p =
        pullback.mapSnd W.hom p _ s₂ pullback.condition.symm ≫ ((Over.pullback p).map ψ).left ≫
          pullback.fst Y.hom p := by
      simp [s₁]
    exact hψ
  exact ⟨TauCeti.descendHom p φ hdesc, TauCeti.pullback_map_descendHom p φ hdesc⟩

end Helpers

theorem exists_quotient_descentDatum
    (k : Type) [Field k]
    (G L : Over (Spec (CommRingCat.of k))) [GrpObj G] [IsCommMonObj G] [GrpObj L]
    (j : L ⟶ G) [IsMonHom j]
    (B_K : Over (Spec (CommRingCat.of (AlgebraicClosure k))))
    (q_K : (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).obj G ⟶ B_K)
    [Flat q_K.left] [Surjective q_K.left] [QuasiCompact q_K.left]
    (hinv : let p := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
      let G_K := (Over.pullback p).obj G
      let L_K := (Over.pullback p).obj L
      let j_K : L_K ⟶ G_K := (Over.pullback p).map j
      ((j_K ⊗ₘ 𝟙 G_K) ≫ μ[G_K]) ≫ q_K = snd L_K G_K ≫ q_K)
    (hiso : let p := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
      let G_K := (Over.pullback p).obj G
      let L_K := (Over.pullback p).obj L
      let j_K : L_K ⟶ G_K := (Over.pullback p).map j
      IsIso (pullback.lift (((j_K ⊗ₘ 𝟙 G_K) ≫ μ[G_K]).left) (snd L_K G_K).left
        (congrArg CommaMorphism.left hinv))) :
    let p := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    ∃ (DB : TauCeti.DescentDatum p B_K)
      (qHom : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p G) DB),
      qHom.hom = q_K := by
  intro p
  let K := AlgebraicClosure k; let S := Spec (CommRingCat.of k); let S' := Spec (CommRingCat.of K)
  let G_K := (Over.pullback p).obj G; let L_K := (Over.pullback p).obj L
  let j_K : L_K ⟶ G_K := (Over.pullback p).map j
  let DG := TauCeti.DescentDatum.baseChange p G
  let a : L_K ⊗ G_K ⟶ G_K := (j_K ⊗ₘ 𝟙 G_K) ≫ μ[G_K]
  let b : L_K ⊗ G_K ⟶ G_K := snd L_K G_K
  let φ := pullback.lift a.left b.left (congrArg CommaMorphism.left hinv)
  have : IsIso φ := hiso
  have hφ1 : inv φ ≫ a.left = pullback.fst q_K.left q_K.left := by
    rw [IsIso.inv_comp_eq]; exact (pullback.lift_fst _ _ _).symm
  have hφ2 : inv φ ≫ b.left = pullback.snd q_K.left q_K.left := by
    rw [IsIso.inv_comp_eq]; exact (pullback.lift_snd _ _ _).symm
  have hkp_q : IsKernelPair q_K.left a.left b.left :=
    IsPullback.of_isLimit' ⟨congrArg CommaMorphism.left hinv⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift c.fst c.snd c.condition ≫ inv φ)
      (fun _ ↦ by rw [Category.assoc, hφ1, pullback.lift_fst])
      (fun _ ↦ by rw [Category.assoc, hφ2, pullback.lift_snd])
      (fun c m hm1 hm2 ↦ by
        rw [← cancel_mono φ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        exact pullback.hom_ext (by simpa [φ] using hm1) (by simpa [φ] using hm2))
  let mq : pullback p (G_K.hom ≫ p) ⟶ pullback p (B_K.hom ≫ p) :=
    pullback.map p (G_K.hom ≫ p) p (B_K.hom ≫ p) (𝟙 S') q_K.left (𝟙 S)
      (by rw [Category.id_comp, Category.comp_id])
      (by rw [Category.comp_id, ← Category.assoc, Over.w q_K])
  have hpb_mq := isPullback_pullbackMap_over_fst p q_K
  have : Flat mq := MorphismProperty.of_isPullback hpb_mq.flip ‹_›
  have : Surjective mq := MorphismProperty.of_isPullback hpb_mq.flip ‹_›
  have : QuasiCompact mq := MorphismProperty.of_isPullback hpb_mq.flip ‹_›
  have : EffectiveEpi mq := inferInstance
  have : Epi q_K.left := Flat.epi_of_flat_of_surjective q_K.left
  let Z := pullback p ((L_K ⊗ G_K).hom ≫ p)
  let a' : Z ⟶ pullback p (G_K.hom ≫ p) :=
    pullback.map p ((L_K ⊗ G_K).hom ≫ p) p (G_K.hom ≫ p) (𝟙 S') a.left (𝟙 S)
      (by rw [Category.id_comp, Category.comp_id])
      (by rw [Category.comp_id, ← Category.assoc, Over.w a])
  let b' : Z ⟶ pullback p (G_K.hom ≫ p) :=
    pullback.map p ((L_K ⊗ G_K).hom ≫ p) p (G_K.hom ≫ p) (𝟙 S') b.left (𝟙 S)
      (by rw [Category.id_comp, Category.comp_id])
      (by rw [Category.comp_id, ← Category.assoc, Over.w b])
  have hcond_m : a' ≫ mq = b' ≫ mq := by
    apply pullback.hom_ext
    · simp [a', b', mq]
    · simp only [Category.assoc, a', b', mq, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [← Over.comp_left, hinv, Over.comp_left]
  have hkp_m : IsKernelPair mq a' b' := by
    refine IsPullback.of_isLimit' ⟨hcond_m⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ pullback.lift (c.fst ≫ pullback.fst _ _)
        (hkp_q.lift (c.fst ≫ pullback.snd _ _) (c.snd ≫ pullback.snd _ _) (by
          have h := congrArg (· ≫ pullback.snd p (B_K.hom ≫ p)) c.condition
          simpa [mq, Category.assoc] using h))
        (by
          have hf : c.fst ≫ pullback.fst _ _ = c.snd ≫ pullback.fst _ _ := by
            have h := congrArg (· ≫ pullback.fst p (B_K.hom ≫ p)) c.condition
            simpa [mq, Category.assoc, Category.comp_id, S', K] using h
          rw [hf, Category.assoc, pullback.condition, ← Over.w b, Category.assoc b.left,
            ← Category.assoc (hkp_q.lift _ _ _), hkp_q.lift_snd, Category.assoc]))
      (fun c ↦ pullback.hom_ext (by simp [a', S', K]) (by simp [a', hkp_q.lift_fst]))
      (fun c ↦ pullback.hom_ext
        (by have h := congrArg (· ≫ pullback.fst p (B_K.hom ≫ p)) c.condition
            simpa [mq, b', Category.assoc, Category.comp_id, S', K] using h)
        (by simp [b', hkp_q.lift_snd]))
      (fun c m hm1 hm2 ↦ pullback.hom_ext
        (by simpa [a', Category.assoc, Category.comp_id, S', K] using
              congrArg (· ≫ pullback.fst p (G_K.hom ≫ p)) hm1)
        (hkp_q.hom_ext
          (by simpa [a', Category.assoc] using congrArg (· ≫ pullback.snd _ _) hm1)
          (by simpa [b', Category.assoc] using congrArg (· ≫ pullback.snd _ _) hm2)))
  let eLG : L_K ⊗ G_K ≅ (Over.pullback p).obj (L ⊗ G) :=
    Functor.Monoidal.μIso (Over.pullback p) L G
  let D_LG₀ := TauCeti.DescentDatum.baseChange p (L ⊗ G)
  let D_LG := TauCeti.DescentDatum.transport eLG D_LG₀
  have ha_eq : a = (TauCeti.DescentDatum.transportHom eLG D_LG₀).hom ≫
      (TauCeti.DescentDatum.baseChangeHom p ((j ⊗ₘ 𝟙 G) ≫ μ[G])).hom := by
    rw [TauCeti.DescentDatum.transportHom_hom, TauCeti.DescentDatum.baseChangeHom_hom]
    dsimp only [a, eLG, j_K, G_K]
    have hμG : μ[(Over.pullback p).obj G] =
        Functor.LaxMonoidal.μ (Over.pullback p) G G ≫ (Over.pullback p).map μ[G] := rfl
    rw [hμG, ← CategoryTheory.Functor.map_id (Over.pullback p) G,
      Functor.LaxMonoidal.μ_natural_assoc (Over.pullback p) j (𝟙 G), ← Functor.map_comp]
    rfl
  have hb_eq : b = (TauCeti.DescentDatum.transportHom eLG D_LG₀).hom ≫
      (TauCeti.DescentDatum.baseChangeHom p (snd L G)).hom := by
    rw [TauCeti.DescentDatum.transportHom_hom, TauCeti.DescentDatum.baseChangeHom_hom]
    dsimp only [b, eLG, L_K, G_K]; simp
  let aHom : TauCeti.DescentDatum.Hom D_LG DG :=
    (TauCeti.DescentDatum.baseChangeHom p ((j ⊗ₘ 𝟙 G) ≫ μ[G])).comp
      (TauCeti.DescentDatum.transportHom eLG D_LG₀)
  let bHom : TauCeti.DescentDatum.Hom D_LG DG :=
    (TauCeti.DescentDatum.baseChangeHom p (snd L G)).comp
      (TauCeti.DescentDatum.transportHom eLG D_LG₀)
  have ha_act : a' ≫ DG.act = D_LG.act ≫ a.left := by
    have h := aHom.map_act
    rw [TauCeti.DescentDatum.Hom.comp_hom, ← ha_eq] at h
    exact h
  have hb_act : b' ≫ DG.act = D_LG.act ≫ b.left := by
    have h := bHom.map_act
    rw [TauCeti.DescentDatum.Hom.comp_hom, ← hb_eq] at h
    exact h
  have hcoeq : a' ≫ DG.act ≫ q_K.left = b' ≫ DG.act ≫ q_K.left := by
    rw [← Category.assoc, ha_act, ← Category.assoc, hb_act, Category.assoc, Category.assoc,
      ← Over.comp_left, ← Over.comp_left, hinv]
  let colim := (EffectiveEpi.getStruct mq).isColimitCoforkOfIsPullback hkp_m
  let actB : pullback p (B_K.hom ≫ p) ⟶ B_K.left :=
    colim.desc (Cofork.ofπ (DG.act ≫ q_K.left) hcoeq)
  have hactB : mq ≫ actB = DG.act ≫ q_K.left := colim.fac _ WalkingParallelPair.one
  have hactB_hom : actB ≫ B_K.hom = pullback.fst p (B_K.hom ≫ p) := (cancel_epi mq).1 (by
    rw [← Category.assoc, hactB, Category.assoc, Over.w q_K, DG.act_hom]; simp [mq, S', K, G_K])
  let DB : TauCeti.DescentDatum p B_K :=
    { act := actB
      act_hom := hactB_hom
      lift_act := (cancel_epi q_K.left).1 (by
        have hl : q_K.left ≫ pullback.lift B_K.hom (𝟙 B_K.left) (Category.id_comp _).symm =
            pullback.lift G_K.hom (𝟙 G_K.left) (Category.id_comp _).symm ≫ mq := by
          apply pullback.hom_ext <;> simp [mq, Over.w q_K, S', K, G_K, p]
        rw [← Category.assoc, hl, Category.assoc, hactB, ← Category.assoc, DG.lift_act,
          Category.id_comp, Category.comp_id])
      act_assoc := by
        have hmq_fst : mq ≫ pullback.fst p (B_K.hom ≫ p) = pullback.fst p (G_K.hom ≫ p) := by
          simp [mq, S', K]
        let mq₂ : pullback p (pullback.fst p (G_K.hom ≫ p) ≫ p) ⟶
            pullback p (pullback.fst p (B_K.hom ≫ p) ≫ p) :=
          pullback.map p (pullback.fst p (G_K.hom ≫ p) ≫ p) p
            (pullback.fst p (B_K.hom ≫ p) ≫ p) (𝟙 S') mq (𝟙 S) (by simp [S, S', K])
            (by rw [← Category.assoc, hmq_fst, Category.comp_id])
        have hpb₂ : IsPullback mq₂ (pullback.snd _ _) (pullback.snd _ _) mq := by
          refine IsPullback.of_right ?_ (by simp [mq₂, S', K]) (IsPullback.of_hasPullback p _)
          rw [show mq₂ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ 𝟙 S' from pullback.lift_fst _ _ _,
            Category.comp_id, ← Category.assoc mq, hmq_fst]
          exact IsPullback.of_hasPullback p (pullback.fst p (G_K.hom ≫ p) ≫ p)
        have : Flat mq₂ := MorphismProperty.of_isPullback hpb₂.flip ‹_›
        have : Surjective mq₂ := MorphismProperty.of_isPullback hpb₂.flip ‹_›
        have : Epi mq₂ := Flat.epi_of_flat_of_surjective mq₂
        apply (cancel_epi mq₂).1
        have h1 : mq₂ ≫ pullback.lift (pullback.fst p (pullback.fst p (B_K.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (B_K.hom ≫ p) ≫ p) ≫ actB)
              (by refine (pullback.condition (f := p) (g := pullback.fst p (B_K.hom ≫ p) ≫ p)).trans ?_
                  rw [Category.assoc, ← Category.assoc actB, hactB_hom]) =
            pullback.lift (pullback.fst p (pullback.fst p (G_K.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (G_K.hom ≫ p) ≫ p) ≫ DG.act)
              (by rw [Category.assoc, ← Category.assoc DG.act, DG.act_hom]; exact pullback.condition) ≫ mq := by
          apply pullback.hom_ext <;> simp [mq₂, mq, hactB, S', K]
        have h2 : mq₂ ≫ pullback.lift (pullback.fst p (pullback.fst p (B_K.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (B_K.hom ≫ p) ≫ p) ≫ pullback.snd p (B_K.hom ≫ p))
              (by refine (pullback.condition (f := p) (g := pullback.fst p (B_K.hom ≫ p) ≫ p)).trans ?_
                  rw [pullback.condition (f := p) (g := B_K.hom ≫ p), Category.assoc]) =
            pullback.lift (pullback.fst p (pullback.fst p (G_K.hom ≫ p) ≫ p))
              (pullback.snd p (pullback.fst p (G_K.hom ≫ p) ≫ p) ≫ pullback.snd p (G_K.hom ≫ p))
              (by refine (pullback.condition (f := p) (g := pullback.fst p (G_K.hom ≫ p) ≫ p)).trans ?_
                  rw [pullback.condition (f := p) (g := G_K.hom ≫ p), Category.assoc]) ≫ mq := by
          apply pullback.hom_ext <;> simp [mq₂, mq, S', K]
        rw [← Category.assoc, h1, Category.assoc, hactB, ← Category.assoc, DG.act_assoc,
          Category.assoc, ← hactB, ← Category.assoc, ← h2, Category.assoc] }
  exact ⟨DB, ⟨q_K, hactB⟩, rfl⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
