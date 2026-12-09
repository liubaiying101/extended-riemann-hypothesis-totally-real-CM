module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientInvariantOpen
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.GroupQuotientLocalAux
import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientUniversal
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.QuasiAffine
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Local `H`-Torsor Quotient Existence (`GroupQuotientLocal`)

Proves `exists_open_quotient_torsor`: for a closed smooth connected subgroup `i : H ↪ G` of a
smooth connected separated finite-type commutative algebraic group over an algebraically closed
field `K`, there exists a nonempty `H`-invariant open `W ⊆ G` and a faithfully flat quasi-compact
`H`-torsor `π₀ : W ⟶ Q₀` onto a separated finite-type `K`-scheme `Q₀`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open scoped MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

/-- **Local `H`-Torsor Quotient Existence Theorem.**
Given a closed smooth connected subgroup `i : H ↪ G` of a smooth connected separated finite-type
commutative algebraic group over an algebraically closed field `K`, there exist a nonempty
`H`-invariant open `W ⊆ G` and a faithfully flat quasi-compact `H`-invariant morphism
`π₀ : W ⟶ Q₀` onto a separated finite-type `K`-scheme `Q₀` such that
`(h, w) ↦ (h · w, w) : H × W ⟶ W ×_{Q₀} W` is an isomorphism. -/
theorem exists_open_quotient_torsor {K : Type} [Field K] [IsAlgClosed K]
    (G H : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    [GeometricallyConnected G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [GrpObj H] [IsCommMonObj H] [Smooth H.hom] [GeometricallyConnected H.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [IsSeparated H.hom]
    (i : H ⟶ G) [IsMonHom i] [IsClosedImmersion i.left] :
    ∃ (W : G.left.Opens) (_ : Nonempty W)
      (smulW : H ⊗ Over.mk (W.ι ≫ G.hom) ⟶ Over.mk (W.ι ≫ G.hom))
      (Q₀ : Over (Spec (.of K)))
      (π₀ : Over.mk (W.ι ≫ G.hom) ⟶ Q₀),
      smulW ≫ openι W = (i ⊗ₘ openι W) ≫ μ[G] ∧
      ∃ (hinv : smulW ≫ π₀ = snd H _ ≫ π₀),
      Flat π₀.left ∧ Surjective π₀.left ∧ QuasiCompact π₀.left ∧
      LocallyOfFiniteType Q₀.hom ∧ QuasiCompact Q₀.hom ∧ IsSeparated Q₀.hom ∧
      IsIso (Limits.pullback.lift smulW.left (snd H (Over.mk (W.ι ≫ G.hom))).left
        (congrArg CommaMorphism.left hinv)) := by
  obtain ⟨W, hW_ne, smulW, S', U_S, _, hS'_aff, hS'_sm, _, j'', hsmulW_ι,
    hμ''_fin, hμ''_et, hμ''_surj⟩ := exists_finite_etale_invariant_slice G H i
  let W_over : Over (Spec (.of K)) := Over.mk (W.ι ≫ G.hom)
  let S'' : Over (Spec (.of K)) := Over.mk (U_S.ι ≫ S'.hom)
  let μ'' : H ⊗ S'' ⟶ W_over := (𝟙 H ⊗ₘ j'') ≫ smulW
  have : IsFinite μ''.left := hμ''_fin; have : Etale μ''.left := hμ''_et
  have : Surjective μ''.left := hμ''_surj; have : Flat μ''.left := inferInstance
  have : LocallyOfFinitePresentation μ''.left := inferInstance
  let j : S'' ⟶ G := j'' ≫ openι W
  let diffS : S'' ⊗ S'' ⟶ G := (fst S'' S'' ≫ j) * (snd S'' S'' ≫ j)⁻¹
  let R'' : Scheme := pullback diffS.left i.left
  let πR : R'' ⟶ (S'' ⊗ S'').left := pullback.fst diffS.left i.left
  let iR : R'' ⟶ H.left := pullback.snd diffS.left i.left
  let R''_over : Over (Spec (.of K)) := Over.mk (πR ≫ (S'' ⊗ S'').hom)
  let πR_over : R''_over ⟶ S'' ⊗ S'' := Over.homMk πR rfl
  let iR_over : R''_over ⟶ H := Over.homMk iR (by
    dsimp [iR, πR, R''_over]
    rw [← Over.w i, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w diffS]; rfl)
  let p₁_over : R''_over ⟶ S'' := πR_over ≫ fst S'' S''
  let p₂_over : R''_over ⟶ S'' := πR_over ≫ snd S'' S''
  let liftR {T : Over (Spec (.of K))} (a b : T ⟶ S'') (h : T ⟶ H)
      (hab : (a ≫ j) * (b ≫ j)⁻¹ = h ≫ i) : T ⟶ R''_over :=
    Over.homMk (pullback.lift (lift a b).left h.left (congrArg Over.Hom.left (show lift a b ≫ diffS = h ≫ i by
      dsimp [diffS]; rw [MonObj.comp_mul, lift_fst_assoc, GrpObj.comp_inv, lift_snd_assoc, hab])))
      (by change pullback.lift _ _ _ ≫ πR ≫ (S'' ⊗ S'').hom = T.hom; rw [pullback.lift_fst_assoc, Over.w (lift a b)])
  have hliftR_p₁ {T : Over (Spec (.of K))} (a b : T ⟶ S'') (h : T ⟶ H) (hab) : liftR a b h hab ≫ p₁_over = a := by
    ext1; exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fst S'' S'').left)
      (pullback.lift_fst _ _ _))).trans (congrArg Over.Hom.left (lift_fst a b))
  have hliftR_p₂ {T : Over (Spec (.of K))} (a b : T ⟶ S'') (h : T ⟶ H) (hab) : liftR a b h hab ≫ p₂_over = b := by
    ext1; exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (snd S'' S'').left)
      (pullback.lift_fst _ _ _))).trans (congrArg Over.Hom.left (lift_snd a b))
  have hliftR_iR {T : Over (Spec (.of K))} (a b : T ⟶ S'') (h : T ⟶ H) (hab) : liftR a b h hab ≫ iR_over = h := by
    ext1; simp [liftR, iR_over, iR]
  have hp_diff : (p₁_over ≫ j) * (p₂_over ≫ j)⁻¹ = iR_over ≫ i := by
    dsimp [p₁_over, p₂_over]; rw [Category.assoc, Category.assoc, ← GrpObj.comp_inv, ← MonObj.comp_mul]
    ext1; exact pullback.condition
  have hμ''_mul : μ'' ≫ openι W = (fst H S'' ≫ i) * (snd H S'' ≫ j) := by
    dsimp [μ'', j]; rw [Category.assoc, hsmulW_ι, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp]; rfl
  let φ₂ : H ⊗ R''_over ⟶ H ⊗ S'' := lift (fst H R''_over * (snd H R''_over ≫ iR_over)) (snd H R''_over ≫ p₂_over)
  have hkp_μ'' : IsKernelPair μ''.left (𝟙 H ⊗ₘ p₁_over).left φ₂.left := by
    let c₁ (c : PullbackCone μ''.left μ''.left) : Over.mk (c.fst ≫ (H ⊗ S'').hom) ⟶ H ⊗ S'' := Over.homMk c.fst rfl
    let c₂ (c : PullbackCone μ''.left μ''.left) : Over.mk (c.fst ≫ (H ⊗ S'').hom) ⟶ H ⊗ S'' := Over.homMk c.snd (by
      change c.snd ≫ (H ⊗ S'').hom = c.fst ≫ (H ⊗ S'').hom
      rw [← Over.w μ'', ← Category.assoc c.snd, ← Category.assoc c.fst, c.condition])
    have hc_rel (c : PullbackCone μ''.left μ''.left) :
        ((c₁ c ≫ snd H S'') ≫ j) * ((c₂ c ≫ snd H S'') ≫ j)⁻¹ = ((c₁ c ≫ fst H S'')⁻¹ * (c₂ c ≫ fst H S'')) ≫ i := by
      have hc_eq : (c₁ c ≫ fst H S'' ≫ i) * (c₁ c ≫ snd H S'' ≫ j) = (c₂ c ≫ fst H S'' ≫ i) * (c₂ c ≫ snd H S'' ≫ j) := by
        have h := congrArg (fun f : Over.mk (c.fst ≫ (H ⊗ S'').hom) ⟶ W_over ↦ f ≫ openι W)
          (Over.OverMorphism.ext c.condition : c₁ c ≫ μ'' = c₂ c ≫ μ'')
        simpa [hμ''_mul, MonObj.comp_mul, Category.assoc] using h
      rw [hom_mul_comp, hom_inv_comp]; simp only [Category.assoc]
      calc (c₁ c ≫ snd H S'' ≫ j) * (c₂ c ≫ snd H S'' ≫ j)⁻¹
          = (c₁ c ≫ fst H S'' ≫ i)⁻¹ * ((c₁ c ≫ fst H S'' ≫ i) * (c₁ c ≫ snd H S'' ≫ j)) * (c₂ c ≫ snd H S'' ≫ j)⁻¹ := by
              rw [inv_mul_cancel_left]
        _ = (c₁ c ≫ fst H S'' ≫ i)⁻¹ * ((c₂ c ≫ fst H S'' ≫ i) * (c₂ c ≫ snd H S'' ≫ j)) * (c₂ c ≫ snd H S'' ≫ j)⁻¹ := by rw [hc_eq]
        _ = (c₁ c ≫ fst H S'' ≫ i)⁻¹ * (c₂ c ≫ fst H S'' ≫ i) := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    refine IsPullback.of_isLimit' ⟨congrArg Over.Hom.left (show (𝟙 H ⊗ₘ p₁_over) ≫ μ'' = φ₂ ≫ μ'' from
        (cancel_mono (openι W)).1 (by
          rw [Category.assoc _ μ'' (openι W), Category.assoc φ₂ μ'' (openι W), hμ''_mul, MonObj.comp_mul, MonObj.comp_mul]
          simp only [← Category.assoc, tensorHom_fst, Category.comp_id, tensorHom_snd, φ₂, lift_fst, lift_snd]
          rw [hom_mul_comp, Category.assoc (snd H R''_over) iR_over i, ← hp_diff, MonObj.comp_mul, GrpObj.comp_inv,
            Category.assoc (snd H R''_over) p₁_over j, Category.assoc (snd H R''_over) p₂_over j, mul_assoc, inv_mul_cancel_right]))⟩ <|
      PullbackCone.IsLimit.mk _
      (fun c ↦ (lift (c₁ c ≫ fst H S'') (liftR (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'') _ (hc_rel c))).left)
      (fun c ↦ congrArg Over.Hom.left (show lift _ _ ≫ (𝟙 H ⊗ₘ p₁_over) = c₁ c by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, hliftR_p₁ _ _ _ (hc_rel c)]))
      (fun c ↦ congrArg Over.Hom.left (show lift _ _ ≫ φ₂ = c₂ c by
        apply CartesianMonoidalCategory.hom_ext
        · dsimp [φ₂]; rw [Category.assoc, lift_fst, MonObj.comp_mul, lift_fst, lift_snd_assoc, hliftR_iR _ _ _ (hc_rel c), mul_inv_cancel_left]
        · dsimp [φ₂]; rw [Category.assoc, lift_snd, lift_snd_assoc, hliftR_p₂ _ _ _ (hc_rel c)]))
      (fun c m hm₁ hm₂ ↦ by
        apply Over.tensorObj_ext
        · have hl : (𝟙 H ⊗ₘ p₁_over).left ≫ (fst H S'').left = (fst H R''_over).left := by
            rw [← Over.comp_left, tensorHom_fst, Over.comp_left, Over.id_left, Category.comp_id]
          rw [← Over.fst_left, ← Over.comp_left, lift_fst, ← hl, ← Category.assoc, hm₁]; rfl
        · have hl1 : (𝟙 H ⊗ₘ p₁_over).left ≫ (snd H S'').left = (snd H R''_over).left ≫ p₁_over.left :=
            congrArg Over.Hom.left (tensorHom_snd (𝟙 H) p₁_over)
          have hl2 : φ₂.left ≫ (snd H S'').left = (snd H R''_over).left ≫ p₂_over.left :=
            congrArg Over.Hom.left (lift_snd _ _)
          have hp1 : (m ≫ (snd H R''_over).left ≫ πR) ≫ (fst S'' S'').left =
              (lift (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'')).left ≫ (fst S'' S'').left := by
            calc (m ≫ (snd H R''_over).left ≫ πR) ≫ (fst S'' S'').left
                = m ≫ (snd H R''_over).left ≫ p₁_over.left := by simp only [Category.assoc]; rfl
              _ = (m ≫ (𝟙 H ⊗ₘ p₁_over).left) ≫ (snd H S'').left := by rw [← hl1, Category.assoc]
              _ = (c₁ c ≫ snd H S'').left := by rw [hm₁]; rfl
              _ = (lift (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'')).left ≫ (fst S'' S'').left :=
                    (congrArg Over.Hom.left (lift_fst (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S''))).symm
          have hp2 : (m ≫ (snd H R''_over).left ≫ πR) ≫ (snd S'' S'').left =
              (lift (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'')).left ≫ (snd S'' S'').left := by
            calc (m ≫ (snd H R''_over).left ≫ πR) ≫ (snd S'' S'').left
                = m ≫ (snd H R''_over).left ≫ p₂_over.left := by simp only [Category.assoc]; rfl
              _ = (m ≫ φ₂.left) ≫ (snd H S'').left := by rw [← hl2, Category.assoc]
              _ = (c₂ c ≫ snd H S'').left := by rw [hm₂]; rfl
              _ = (lift (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'')).left ≫ (snd S'' S'').left :=
                    (congrArg Over.Hom.left (lift_snd (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S''))).symm
          have hmπ : m ≫ (snd H R''_over).left ≫ πR = (lift (c₁ c ≫ snd H S'') (c₂ c ≫ snd H S'')).left := by
            apply Over.tensorObj_ext
            · rw [← Over.fst_left]; exact hp1
            · rw [← Over.snd_left]; exact hp2
          have : IsClosedImmersion πR := inferInstanceAs (IsClosedImmersion (pullback.fst diffS.left i.left))
          refine (cancel_mono πR).1 ?_
          rw [Category.assoc, ← Over.snd_left, hmπ, ← Over.comp_left, lift_snd]
          dsimp [liftR]; exact (pullback.lift_fst _ _ _).symm)
  have hfin_id_p₁ : IsFinite (𝟙 H ⊗ₘ p₁_over).left := MorphismProperty.of_isPullback hkp_μ''.flip inferInstance
  have hflat_id_p₁ : Flat (𝟙 H ⊗ₘ p₁_over).left := MorphismProperty.of_isPullback hkp_μ''.flip inferInstance
  have hlfp_id_p₁ : LocallyOfFinitePresentation (𝟙 H ⊗ₘ p₁_over).left :=
    MorphismProperty.of_isPullback hkp_μ''.flip inferInstance
  have : IsFinite p₁_over.left := MorphismProperty.of_isPullback (isPullback_zero_slice H p₁_over) hfin_id_p₁
  have : Flat p₁_over.left := MorphismProperty.of_isPullback (isPullback_zero_slice H p₁_over) hflat_id_p₁
  have : LocallyOfFinitePresentation p₁_over.left :=
    MorphismProperty.of_isPullback (isPullback_zero_slice H p₁_over) hlfp_id_p₁
  have : IsClosedImmersion πR := inferInstanceAs (IsClosedImmersion (pullback.fst diffS.left i.left))
  have : JointlyMono₂ p₁_over.left p₂_over.left := ⟨fun {T} f g h₁ h₂ ↦ by
    rw [← cancel_mono πR]; apply Over.tensorObj_ext <;> simpa [Category.assoc, p₁_over, p₂_over]⟩
  have : IsEquivalenceRelation p₁_over.left p₂_over.left :=
    TauCeti.CategoryTheory.isEquivalenceRelation_iff.2 ⟨inferInstance, fun T ↦ ⟨fun a ↦ by
      rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      let T₀ := Over.mk (a ≫ S''.hom); let a₀ : T₀ ⟶ S'' := Over.homMk a rfl
      have hrefl : ((a₀ ≫ j) * (a₀ ≫ j)⁻¹) = (toUnit T₀ ≫ η[H]) ≫ i := by
        rw [mul_inv_cancel, Hom.one_def, Category.assoc, IsMonHom.one_hom]
      refine ⟨(liftR a₀ a₀ (toUnit T₀ ≫ η[H]) hrefl).left,
        by rw [← Over.comp_left, hliftR_p₁ a₀ a₀ _ hrefl]; rfl,
        by rw [← Over.comp_left, hliftR_p₂ a₀ a₀ _ hrefl]; rfl⟩,
      fun {a b} h ↦ by
        obtain ⟨r, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h
        rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
        let T₀ := Over.mk (r ≫ R''_over.hom); let r₀ : T₀ ⟶ R''_over := Over.homMk r rfl
        have hsym : ((r₀ ≫ p₂_over) ≫ j) * ((r₀ ≫ p₁_over) ≫ j)⁻¹ = (r₀ ≫ iR_over)⁻¹ ≫ i := by
          rw [hom_inv_comp, Category.assoc _ iR_over i, ← hp_diff, MonObj.comp_mul, GrpObj.comp_inv,
            mul_inv_rev, inv_inv, ← Category.assoc r₀ p₂_over j, ← Category.assoc r₀ p₁_over j]
        refine ⟨(liftR (r₀ ≫ p₂_over) (r₀ ≫ p₁_over) (r₀ ≫ iR_over)⁻¹ hsym).left,
          by rw [← Over.comp_left, hliftR_p₁ _ _ _ hsym]; exact h₂,
          by rw [← Over.comp_left, hliftR_p₂ _ _ _ hsym]; exact h₁⟩,
      fun {a b c} h₁₂ h₂₃ ↦ by
        obtain ⟨r₁, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h₁₂
        obtain ⟨r₂, h₁', h₂'⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h₂₃
        rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
        let T₀ := Over.mk (r₁ ≫ R''_over.hom); let r₁₀ : T₀ ⟶ R''_over := Over.homMk r₁ rfl
        let r₂₀ : T₀ ⟶ R''_over := Over.homMk r₂ (by
          rw [← Over.w p₁_over, ← Category.assoc, h₁', ← h₂, Category.assoc, Over.w p₂_over]; rfl)
        have htrans : ((r₁₀ ≫ p₁_over) ≫ j) * ((r₂₀ ≫ p₂_over) ≫ j)⁻¹ =
            ((r₁₀ ≫ iR_over) * (r₂₀ ≫ iR_over)) ≫ i := by
          have hb : (r₁₀ ≫ p₂_over) ≫ j = (r₂₀ ≫ p₁_over) ≫ j := by congr 1; ext1; exact h₂.trans h₁'.symm
          rw [hom_mul_comp, Category.assoc _ iR_over i, Category.assoc _ iR_over i, ← hp_diff, MonObj.comp_mul, MonObj.comp_mul]
          simp only [GrpObj.comp_inv, ← Category.assoc r₁₀ p₁_over j, ← Category.assoc r₁₀ p₂_over j,
            ← Category.assoc r₂₀ p₁_over j, ← Category.assoc r₂₀ p₂_over j]
          rw [hb, mul_assoc, inv_mul_cancel_left]
        refine ⟨(liftR (r₁₀ ≫ p₁_over) (r₂₀ ≫ p₂_over) _ htrans).left,
          by rw [← Over.comp_left, hliftR_p₁ _ _ _ htrans]; exact h₁,
          by rw [← Over.comp_left, hliftR_p₂ _ _ _ htrans]; exact h₂'⟩⟩⟩
  have : LocallyOfFiniteType S'.hom := inferInstance
  have : IsLocallyNoetherian S'.left := LocallyOfFiniteType.isLocallyNoetherian S'.hom
  have hcov := hasRelStableAffineCover_of_open_isAffine U_S (p₁ := p₁_over.left) (p₂ := p₂_over.left)
  obtain ⟨Q₀_hom, hQ₀_hom, -⟩ := Lib.HilbertModularForms.Geometry.Engine.existsUnique_relQuotient_desc
    hcov S''.hom ((Over.w p₁_over).trans (Over.w p₂_over).symm)
  let Q₀ : Over (Spec (.of K)) := Over.mk Q₀_hom
  let q_S : S'' ⟶ Q₀ := Over.homMk (Lib.HilbertModularForms.Geometry.Engine.relQuotientπ hcov) hQ₀_hom
  have : IsFinite q_S.left := Lib.HilbertModularForms.Geometry.Engine.isFinite_relQuotientπ hcov
  have : Flat q_S.left := Lib.HilbertModularForms.Geometry.Engine.flat_relQuotientπ hcov
  have : Surjective q_S.left := Lib.HilbertModularForms.Geometry.Engine.surjective_relQuotientπ hcov
  have : LocallyOfFinitePresentation q_S.left :=
    Lib.HilbertModularForms.Geometry.Engine.locallyOfFinitePresentation_relQuotientπ hcov
  have : LocallyOfFiniteType S''.hom := by change LocallyOfFiniteType (U_S.ι ≫ S'.hom); infer_instance
  have hQ₀_lft : LocallyOfFiniteType Q₀.hom := locallyOfFiniteType_relQuotient_hom S'' hcov Q₀_hom hQ₀_hom
  have : IsNoetherian S'.left := ⟨⟩; have : NoetherianSpace S'.left := inferInstance
  have : CompactSpace S''.left := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (U_S : Set S'.left))
  have : QuasiCompact S''.hom := HasAffineProperty.iff_of_isAffine.mpr ‹_›
  have : QuasiCompact (q_S.left ≫ Q₀.hom) := by rw [Over.w q_S]; infer_instance
  have hQ₀_qc : QuasiCompact Q₀.hom := QuasiCompact.of_comp_surjective q_S.left Q₀.hom
  have : IsSeparated S'.hom := IsSeparated.of_isAffineHom S'.hom
  have : IsSeparated S''.hom := by change IsSeparated (U_S.ι ≫ S'.hom); infer_instance
  have : IsSeparated (q_S.left ≫ Q₀.hom) := by rw [Over.w q_S]; infer_instance
  have hQ₀_sep : IsSeparated Q₀.hom := IsSeparated.of_comp_surjective q_S.left Q₀.hom
  have hf_cond : (𝟙 H ⊗ₘ p₁_over).left ≫ ((snd H S'').left ≫ q_S.left) =
      φ₂.left ≫ ((snd H S'').left ≫ q_S.left) := by
    have h1 : (𝟙 H ⊗ₘ p₁_over).left ≫ (snd H S'').left = (snd H R''_over).left ≫ p₁_over.left :=
      congrArg Over.Hom.left (tensorHom_snd (𝟙 H) p₁_over)
    have h2 : φ₂.left ≫ (snd H S'').left = (snd H R''_over).left ≫ p₂_over.left :=
      congrArg Over.Hom.left (lift_snd _ _)
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc φ₂.left, h2, Category.assoc]
    exact congrArg ((snd H R''_over).left ≫ ·) (Lib.HilbertModularForms.Geometry.Engine.relQuotientπ_condition hcov)
  let colim_μ'' := (EffectiveEpi.getStruct μ''.left).isColimitCoforkOfIsPullback hkp_μ''
  let π₀_left : W_over.left ⟶ Q₀.left := colim_μ''.desc (Cofork.ofπ ((snd H S'').left ≫ q_S.left) hf_cond)
  have hπ₀_fac : μ''.left ≫ π₀_left = (snd H S'').left ≫ q_S.left :=
    colim_μ''.fac (Cofork.ofπ _ hf_cond) WalkingParallelPair.one
  have : Epi μ''.left := inferInstance
  let π₀ : W_over ⟶ Q₀ := Over.homMk π₀_left ((cancel_epi μ''.left).1 (by
    rw [← Category.assoc, hπ₀_fac, Category.assoc, Over.w q_S, Over.w (snd H S''), Over.w μ'']))
  have hμ''_π₀ : μ'' ≫ π₀ = snd H S'' ≫ q_S := Over.OverMorphism.ext hπ₀_fac
  have : Flat (𝟙 H ⊗ₘ μ'').left := MorphismProperty.of_isPullback (isPullback_id_tensor H μ'').flip inferInstance
  have : Surjective (𝟙 H ⊗ₘ μ'').left := MorphismProperty.of_isPullback (isPullback_id_tensor H μ'').flip inferInstance
  have : LocallyOfFinitePresentation (𝟙 H ⊗ₘ μ'').left :=
    MorphismProperty.of_isPullback (isPullback_id_tensor H μ'').flip inferInstance
  have : Epi (𝟙 H ⊗ₘ μ'').left := inferInstance
  have hinv : smulW ≫ π₀ = snd H W_over ≫ π₀ := Over.OverMorphism.ext <| (cancel_epi (𝟙 H ⊗ₘ μ'').left).1 <| by
    have hsm := smulW_action_assoc i W smulW hsmulW_ι S'' j μ'' hμ''_mul
    have hα3 : (α_ H H S'').inv ≫ snd (H ⊗ H) S'' = snd H (H ⊗ S'') ≫ snd H S'' :=
      Over.OverMorphism.ext (Over.associator_inv_left_snd H H S'')
    exact congrArg Over.Hom.left (show (𝟙 H ⊗ₘ μ'') ≫ smulW ≫ π₀ = (𝟙 H ⊗ₘ μ'') ≫ snd H W_over ≫ π₀ by
      rw [← Category.assoc, hsm, Category.assoc, Category.assoc, hμ''_π₀,
        ← Category.assoc (μ[H] ⊗ₘ 𝟙 S''), tensorHom_snd, Category.comp_id,
        ← Category.assoc (α_ H H S'').inv, hα3, Category.assoc,
        ← Category.assoc (𝟙 H ⊗ₘ μ''), tensorHom_snd, Category.assoc, hμ''_π₀])
  have : Flat (snd H S'').left := MorphismProperty.of_isPullback (isPullback_tensor_left H S'') inferInstance
  have : Surjective (snd H S'').left := ⟨fun s ↦ ⟨(lift (toUnit S'' ≫ η[H]) (𝟙 S'')).left s, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_snd]; rfl⟩⟩
  have hπ₀_flat : Flat π₀.left := by
    have : Flat (μ''.left ≫ π₀.left) := by change Flat (μ''.left ≫ π₀_left); rw [hπ₀_fac]; infer_instance
    exact Flat.of_comp_surjective μ''.left π₀.left
  have hπ₀_surj : Surjective π₀.left := by
    have : Surjective (μ''.left ≫ π₀.left) := by change Surjective (μ''.left ≫ π₀_left); rw [hπ₀_fac]; infer_instance
    exact Surjective.of_comp μ''.left π₀.left
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have : IsNoetherian G.left := ⟨⟩; have : NoetherianSpace G.left := inferInstance
  have : CompactSpace W_over.left := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact (W : Set G.left))
  have : QuasiCompact W_over.hom := HasAffineProperty.iff_of_isAffine.mpr ‹_›
  have hπ₀_qc : QuasiCompact π₀.left := quasiCompact_left_of_quasiCompact_hom π₀
  let φ : (H ⊗ W_over).left ⟶ pullback π₀.left π₀.left :=
    pullback.lift smulW.left (snd H W_over).left (congrArg CommaMorphism.left hinv)
  let p_cover := pullback.map (μ''.left ≫ π₀.left) (μ''.left ≫ π₀.left) π₀.left π₀.left
    μ''.left μ''.left (𝟙 Q₀.left) (by simp) (by simp)
  obtain ⟨_, _, _⟩ := flat_surjective_quasiCompact_pullback_map μ''.left π₀.left
  let P_over : Over (Spec (.of K)) := Over.mk (pullback.fst (μ''.left ≫ π₀.left) (μ''.left ≫ π₀.left) ≫ (H ⊗ S'').hom)
  let f₁_over : P_over ⟶ H ⊗ S'' := Over.homMk (pullback.fst _ _) rfl
  let f₂_over : P_over ⟶ H ⊗ S'' := Over.homMk (pullback.snd _ _) (by
    rw [show P_over.hom = pullback.fst _ _ ≫ (H ⊗ S'').hom from rfl, ← Over.w μ'', ← Over.w π₀]
    simpa only [Category.assoc] using
      congrArg (· ≫ Q₀.hom) (pullback.condition (f := μ''.left ≫ π₀.left) (g := μ''.left ≫ π₀.left)).symm)
  have hkp_qS := Lib.HilbertModularForms.Geometry.Engine.isKernelPair_relQuotientπ hcov
  have hqS_eq : (f₁_over ≫ snd H S'').left ≫ Lib.HilbertModularForms.Geometry.Engine.relQuotientπ hcov =
      (f₂_over ≫ snd H S'').left ≫ Lib.HilbertModularForms.Geometry.Engine.relQuotientπ hcov := by
    change (f₁_over ≫ snd H S'').left ≫ q_S.left = (f₂_over ≫ snd H S'').left ≫ q_S.left
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, ← hπ₀_fac]; exact pullback.condition
  let r_P_left := hkp_qS.lift (f₁_over ≫ snd H S'').left (f₂_over ≫ snd H S'').left hqS_eq
  let r_P : P_over ⟶ R''_over := Over.homMk r_P_left (by
    calc r_P_left ≫ p₁_over.left ≫ S''.hom = (r_P_left ≫ p₁_over.left) ≫ S''.hom := (Category.assoc _ _ _).symm
      _ = (f₁_over ≫ snd H S'').left ≫ S''.hom := congrArg (· ≫ S''.hom) (hkp_qS.lift_fst _ _ _)
      _ = P_over.hom := by rw [Over.comp_left, Category.assoc, Over.w (snd H S'')]; rfl)
  have hr_p₁ : r_P ≫ p₁_over = f₁_over ≫ snd H S'' := Over.OverMorphism.ext (hkp_qS.lift_fst _ _ _)
  have hr_p₂ : r_P ≫ p₂_over = f₂_over ≫ snd H S'' := Over.OverMorphism.ext (hkp_qS.lift_snd _ _ _)
  let ψ_over : P_over ⟶ H ⊗ W_over :=
    lift ((f₁_over ≫ fst H S'') * (r_P ≫ iR_over) * (f₂_over ≫ fst H S'')⁻¹) (f₂_over ≫ μ'')
  have hψ_w : ψ_over.left ≫ φ = p_cover := pullback.hom_ext
    (by
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      refine congrArg Over.Hom.left (show ψ_over ≫ smulW = f₁_over ≫ μ'' from (cancel_mono (openι W)).1 ?_)
      rw [Category.assoc _ smulW (openι W), hsmulW_ι, tensorHom_mul,
        MonObj.comp_mul, ← Category.assoc ψ_over (fst H W_over) i, lift_fst,
        ← Category.assoc ψ_over (snd H W_over) (openι W), lift_snd,
        Category.assoc f₂_over μ'' (openι W), hμ''_mul, MonObj.comp_mul,
        hom_mul_comp, hom_mul_comp, hom_inv_comp, Category.assoc r_P iR_over i, ← hp_diff,
        MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc r_P p₁_over j,
        ← Category.assoc r_P p₂_over j, hr_p₁, hr_p₂]
      simp only [Category.assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]
      rw [hμ''_mul, MonObj.comp_mul])
    (by
      calc (ψ_over.left ≫ φ) ≫ pullback.snd π₀.left π₀.left
          = ψ_over.left ≫ φ ≫ pullback.snd π₀.left π₀.left := Category.assoc _ _ _
        _ = ψ_over.left ≫ (snd H W_over).left := by rw [pullback.lift_snd]
        _ = (f₂_over ≫ μ'').left := congrArg Over.Hom.left (lift_snd _ _)
        _ = p_cover ≫ pullback.snd π₀.left π₀.left := by dsimp [p_cover, f₂_over]; rw [pullback.lift_snd]; rfl)
  have hψ_pb : IsPullback ψ_over.left (𝟙 _) φ p_cover :=
    IsPullback.of_isLimit' ⟨hψ_w.trans (Category.id_comp _).symm⟩ <| PullbackCone.IsLimit.mk _
      (fun c ↦ c.snd)
      (fun c ↦ by
        have hc₁ : c.fst ≫ smulW.left = c.snd ≫ pullback.fst _ _ ≫ μ''.left := by
          simpa [φ, p_cover] using congrArg (· ≫ pullback.fst π₀.left π₀.left) c.condition
        have hc₂ : c.fst ≫ (snd H W_over).left = c.snd ≫ pullback.snd _ _ ≫ μ''.left := by
          simpa [φ, p_cover] using congrArg (· ≫ pullback.snd π₀.left π₀.left) c.condition
        apply Over.tensorObj_ext
        · have hc_hom : c.fst ≫ (H ⊗ W_over).hom = c.snd ≫ P_over.hom := by
            rw [← Over.w (snd H W_over), ← Category.assoc, hc₂, Category.assoc, Category.assoc, Over.w μ'']
            simpa [f₂_over] using congrArg (c.snd ≫ ·) (Over.w f₂_over)
          let T₀ := Over.mk (c.snd ≫ P_over.hom); let cf : T₀ ⟶ H ⊗ W_over := Over.homMk c.fst hc_hom
          let cs : T₀ ⟶ P_over := Over.homMk c.snd rfl
          have : Mono i := Over.mono_of_mono_left i
          change (cs ≫ ψ_over).left ≫ (fst H W_over).left = cf.left ≫ (fst H W_over).left
          rw [← Over.comp_left, ← Over.comp_left]
          refine congrArg Over.Hom.left (show (cs ≫ ψ_over) ≫ fst H W_over = cf ≫ fst H W_over from (cancel_mono i).1 ?_)
          have h1 : (cs ≫ r_P ≫ iR_over) ≫ i =
              (cs ≫ f₁_over ≫ snd H S'' ≫ j) * (cs ≫ f₂_over ≫ snd H S'' ≫ j)⁻¹ := by
            rw [Category.assoc, Category.assoc, ← hp_diff, MonObj.comp_mul, GrpObj.comp_inv,
              ← Category.assoc r_P p₁_over j, ← Category.assoc r_P p₂_over j, hr_p₁, hr_p₂,
              MonObj.comp_mul, GrpObj.comp_inv]; simp only [Category.assoc]
          have h2 : (cf ≫ fst H W_over ≫ i) * (cf ≫ snd H W_over ≫ openι W) =
              (cs ≫ f₁_over ≫ fst H S'' ≫ i) * (cs ≫ f₁_over ≫ snd H S'' ≫ j) := by
            have := congrArg (· ≫ openι W) (Over.OverMorphism.ext hc₁ : cf ≫ smulW = cs ≫ f₁_over ≫ μ'')
            simpa [hsmulW_ι, hμ''_mul, tensorHom_mul, MonObj.comp_mul, Category.assoc] using this
          have h3 : cf ≫ snd H W_over ≫ openι W =
              (cs ≫ f₂_over ≫ fst H S'' ≫ i) * (cs ≫ f₂_over ≫ snd H S'' ≫ j) := by
            have := congrArg (· ≫ openι W) (Over.OverMorphism.ext hc₂ : cf ≫ snd H W_over = cs ≫ f₂_over ≫ μ'')
            simpa [hμ''_mul, MonObj.comp_mul, Category.assoc] using this
          simp only [Category.assoc] at h1 h2 h3
          apply mul_right_cancel (b := cf ≫ snd H W_over ≫ openι W)
          calc ((cs ≫ ψ_over) ≫ fst H W_over) ≫ i * (cf ≫ snd H W_over ≫ openι W)
              = (cs ≫ f₁_over ≫ fst H S'' ≫ i * (cs ≫ f₁_over ≫ snd H S'' ≫ j *
                  (cs ≫ f₂_over ≫ snd H S'' ≫ j)⁻¹) * (cs ≫ f₂_over ≫ fst H S'' ≫ i)⁻¹) *
                  (cs ≫ f₂_over ≫ fst H S'' ≫ i * cs ≫ f₂_over ≫ snd H S'' ≫ j) := by
                  simp only [Category.assoc, ψ_over, lift_fst_assoc, hom_mul_comp, hom_inv_comp,
                    MonObj.comp_mul, GrpObj.comp_inv, h1, h3]
            _ = cf ≫ fst H W_over ≫ i * cf ≫ snd H W_over ≫ openι W := by
                  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one, ← h2]
        · rw [Category.assoc, ← Over.snd_left]
          exact (congrArg (c.snd ≫ ·) (congrArg Over.Hom.left (lift_snd _ _))).trans hc₂.symm)
      (fun _ ↦ Category.comp_id _)
      (fun c m _ hm₂ ↦ (Category.comp_id m).symm.trans hm₂)
  have hφ_iso : IsIso φ :=
    MorphismProperty.of_isPullback_of_surjective_of_flat_of_quasiCompact hψ_pb.flip
      (show (MorphismProperty.isomorphisms Scheme) (𝟙 _) from (inferInstance : IsIso (𝟙 _)))
  exact ⟨W, hW_ne, smulW, Q₀, π₀, hsmulW_ι, ⟨hinv, hπ₀_flat, hπ₀_surj, hπ₀_qc,
    hQ₀_lft, hQ₀_qc, hQ₀_sep, hφ_iso⟩⟩

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
