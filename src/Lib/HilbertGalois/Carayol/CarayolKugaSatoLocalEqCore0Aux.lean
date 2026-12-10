module

public import Lib.HilbertGalois.Carayol.CarayolLevelCoverTheta
public import Lib.HilbertGalois.Carayol.CarayolSimilCongruenceAux
import Lib.HilbertGalois.Carayol.CarayolKugaSatoLocalEqAux0

/-!
# Carayol LocalEq Core Part 0 Aux: Split Submodule & Base/Point Compatibility Helpers

Helper lemmas factored out of `CarayolKugaSatoLocalEqCore0.lean` to keep every file `≤ 400` LOC:
1. `carayolSplitSubmoduleEquiv_symm_bot`, `_finrank_symm`, `_symm_sup`
2. `carayolLevelCover_arc_base_compat`
3. `carayolLevelCover_arc_QA_compat` & `carayolLevelCover_arc_pointOf_twist`
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Matrix Submodule IsLocalRing UpperHalfPlane
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField Classical

namespace Lib.HilbertGalois.Carayol

section SubmoduleEquivHelpers

lemma carayolSplitSubmoduleEquiv_symm_bot {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_q : w.q = (w.below F).q) :
    (carayolSplitSubmoduleEquiv w hw_q).symm ⊥ = ⊥ := by
  ext x; simp only [Submodule.mem_bot]
  change (fun k : Fin 2 ↦ carayolSplitResEquiv w hw_q (x k)) = 0 ↔ x = 0
  exact ⟨fun h ↦ funext fun k ↦ (carayolSplitResEquiv w hw_q).map_eq_zero_iff.mp (congrFun h k),
    fun h ↦ by subst h; ext; simp⟩

lemma carayolSplitSubmoduleEquiv_finrank_symm {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_q : w.q = (w.below F).q)
    (A : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
    Module.finrank (New.ResField (w.below F)) ((carayolSplitSubmoduleEquiv w hw_q).symm A) =
      Module.finrank (New.ResField w) A := by
  have h := carayolSplitSubmoduleEquiv_finrank w hw_q ((carayolSplitSubmoduleEquiv w hw_q).symm A)
  rw [(carayolSplitSubmoduleEquiv w hw_q).apply_symm_apply A] at h
  exact h.symm

lemma carayolSplitSubmoduleEquiv_symm_sup {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (w : New.FinPlace (cmCompositum F d)) (hw_q : w.q = (w.below F).q)
    (A₁ A₂ : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
    (carayolSplitSubmoduleEquiv w hw_q).symm (A₁ ⊔ A₂) =
      (carayolSplitSubmoduleEquiv w hw_q).symm A₁ ⊔ (carayolSplitSubmoduleEquiv w hw_q).symm A₂ := by
  apply (carayolSplitSubmoduleEquiv w hw_q).injective
  rw [(carayolSplitSubmoduleEquiv w hw_q).apply_symm_apply, OrderIso.map_sup,
    (carayolSplitSubmoduleEquiv w hw_q).apply_symm_apply,
    (carayolSplitSubmoduleEquiv w hw_q).apply_symm_apply]

end SubmoduleEquivHelpers

section Core0CompatHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

lemma carayolLevelCover_arc_base_compat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev)
    {v : Valuation ℂ NNReal} (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (w : New.FinPlace (cmCompositum F d)) {p f : ℕ} [Fact p.Prime]
    [CharP (ResidueField v.valuationSubring) p]
    (hw_q_pf : w.q = p ^ f)
    (ρ₀_k : 𝓞 (cmCompositum F d) →+* ResidueField v.valuationSubring)
    (hker_ρk : RingHom.ker ρ₀_k = w.asIdeal)
    (h_el : Submodule (New.ResField w) (Fin 2 → New.ResField w) → carayolSimilAdelic D d)
    (yA : letI := pkg.hfinJ; letI := pkg.hModI
      Submodule (New.ResField w) (Fin 2 → New.ResField w) →
        CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of v.valuationSubring)))
    (hyA_gen : letI := pkg.hfinJ; letI := pkg.hModI
      ∀ A, New.ValuativeArc.genericPt (O := v.valuationSubring) ≫ yA A =
        L.G_Y.complexPts (L.hκ_Y.symm.mp
          (g * h_el A, carayolCanonZ hindef d (e₀ := Classical.choice hindef.1) (g * h_el A) z)))
    (hx₀_spec : letI := pkg.hfinJ; letI := pkg.hModI
      (Spec.preimage ((New.specMap (IsLocalRing.residue v.valuationSubring) ≫ yA ⊥) ≫
        L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _))).hom = ρ₀_k) :
    letI := pkg.hfinJ; letI := pkg.hModI
    let k := ResidueField v.valuationSubring
    let π := IsLocalRing.residue v.valuationSubring
    let fA : Submodule (New.ResField w) (Fin 2 → New.ResField w) → ℕ :=
      fun A ↦ (2 - Module.finrank (New.ResField w) A) * f
    ∀ A : Submodule (New.ResField w) (Fin 2 → New.ResField w),
      (New.specMap ((iterateFrobenius k p (fA A)).comp π) ≫ yA A) ≫
          L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _) =
        New.specMap ρ₀_k := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let V := v.valuationSubring; let k := ResidueField V; let π := IsLocalRing.residue V
  let e₀ := Classical.choice hindef.1
  have hy_hom (B : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
      yA B ≫ L.G_Y.base.hom = yA ⊥ ≫ L.G_Y.base.hom := by
    have hpre : Spec.preimage (yA B ≫ L.G_Y.base.hom) = Spec.preimage (yA ⊥ ≫ L.G_Y.base.hom) := by
      apply CommRingCat.hom_ext; ext r
      have hgen (C : Submodule (New.ResField w) (Fin 2 → New.ResField w)) :
          (V.subtype.comp (Spec.preimage (yA C ≫ L.G_Y.base.hom)).hom) r =
            ((cmEmbAt F d τ₀).comp (carayolLevelLocRing D d S_bad pkg.r
              (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀)))
              α_lev hw_lev).val.toRingHom) r := by
        have h1 : CommRingCat.ofHom (V.subtype.comp (Spec.preimage (yA C ≫ L.G_Y.base.hom)).hom) =
            Spec.preimage (New.ValuativeArc.genericPt (O := V) ≫ yA C ≫ L.G_Y.base.hom) := by
          rw [New.ValuativeArc.genericPt_eq, Spec.preimage_comp]
          apply CommRingCat.hom_ext; ext x; simp [New.specMap, Spec.preimage_map]
        have h2 : New.ValuativeArc.genericPt (O := V) ≫ yA C ≫ L.G_Y.base.hom =
            L.G_Y.complexPts (L.hκ_Y.symm.mp
              (g * h_el C, carayolCanonZ hindef d (e₀ := e₀) (g * h_el C) z)) ≫ L.G_Y.base.hom := by
          rw [← Category.assoc, hyA_gen C]
        have h3 := L.h_over (L.hκ_Y.symm.mp
          (g * h_el C, carayolCanonZ hindef d (e₀ := e₀) (g * h_el C) z))
        rw [h2, h3, Spec.preimage_map] at h1
        exact congrArg (fun f : CommRingCat.of _ ⟶ CommRingCat.of ℂ ↦ f.hom r) h1
      exact (hgen B).trans (hgen ⊥).symm
    rw [← Spec.map_preimage (yA B ≫ L.G_Y.base.hom), ← Spec.map_preimage (yA ⊥ ≫ L.G_Y.base.hom), hpre]
  have hfrob_ρk (n : ℕ) : (iterateFrobenius k p (n * f)).comp ρ₀_k = ρ₀_k := by
    ext a
    let _ : Fintype (New.ResField w) := Fintype.ofFinite (New.ResField w)
    have ha_pow : a ^ (p ^ f) - a ∈ w.asIdeal := by
      rw [← New.algebraMap_ResField_eq_zero, map_sub, map_pow, ← hw_q_pf,
        ← New.card_ResField w, Nat.card_eq_fintype_card]
      exact sub_eq_zero.mpr (FiniteField.pow_card _)
    have ha_fix : iterateFrobenius k p f (ρ₀_k a) = ρ₀_k a := by
      have h0 : ρ₀_k (a ^ (p ^ f) - a) = 0 := RingHom.mem_ker.mp (hker_ρk.symm ▸ ha_pow)
      rw [map_sub, map_pow, sub_eq_zero] at h0
      change (ρ₀_k a) ^ (p ^ f) = ρ₀_k a
      exact h0
    induction n with
    | zero => simp
    | succ m ih =>
      change iterateFrobenius k p ((m + 1) * f) (ρ₀_k a) = ρ₀_k a
      rw [add_mul, one_mul, iterateFrobenius_add, RingHom.comp_apply, ha_fix]; exact ih
  intro k π fA A
  rw [Category.assoc, ← Category.assoc (yA A) L.G_Y.base.hom, hy_hom A,
    Category.assoc (yA ⊥), ← Category.assoc (New.specMap _)]
  rw [show (New.specMap ((iterateFrobenius k p ((2 - Module.finrank (New.ResField w) A) * f)).comp π) ≫
      yA ⊥) ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 (cmCompositum F d)) _) =
      New.specMap (iterateFrobenius k p ((2 - Module.finrank (New.ResField w) A) * f)) ≫
        ((New.specMap π ≫ yA ⊥) ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 _) _)) by
    simp [New.specMap, Spec.map_comp, Category.assoc]]
  have hx₀' : Spec.preimage ((New.specMap π ≫ yA ⊥) ≫ L.G_Y.base.hom ≫
      New.specMap (algebraMap (𝓞 (cmCompositum F d)) _)) = CommRingCat.ofHom ρ₀_k :=
    CommRingCat.hom_ext hx₀_spec
  rw [← Spec.map_preimage ((New.specMap π ≫ yA ⊥) ≫ L.G_Y.base.hom ≫ New.specMap (algebraMap (𝓞 _) _)),
    hx₀', ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((iterateFrobenius k p ((2 - Module.finrank _ A) * f)).comp ρ₀_k)) = _
  rw [hfrob_ρk]

lemma carayolLevelCover_arc_pointOf_twist {D : QuatAlg F} {τ₀ : InfinitePlace F}
    {hindef : D.IsIndefiniteCurveQuat τ₀} {𝒪 : D.QuatOrder} {d : ℕ}
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {Q : Finset ℕ} {S_bad : Finset (New.FinPlace F)}
    {pkg : CarayolConcreteBasePkg hindef 𝒪 d Q S_bad}
    {α_lev : 𝓞 (cmCompositum F d)} {s : ℕ}
    {a : Fin s → carayolAdelicAlg D (cmCompositum F d)}
    {hw_lev : ∃ w, CarayolGoodPlace D d S_bad pkg.r
      (Nat.card (carayolBaseDualQuot 𝒪 d pkg.P_pel.α Q pkg.b (pkg.r ^ 2 * pkg.N₀))) w ∧
      carayolLieDet (F := F) α_lev ∉ w.asIdeal}
    (L : CarayolLevelCoverDatum pkg α_lev s a hw_lev) (ν : ℕ)
    {V : Type} [CommRing V] {k : Type} [CommRing k] (π : V →+* k) (m : ℕ) (p : ℕ) [ExpChar k p]
    (y_A : letI := pkg.hfinJ; letI := pkg.hModI; CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of V)))
    (x_A : letI := pkg.hfinJ; letI := pkg.hModI; CarayolThetaObject L.toThetaFamily (Spec (CommRingCat.of k)))
    (hx_A : letI := pkg.hfinJ; letI := pkg.hModI; New.specMap ((iterateFrobenius k p m).comp π) ≫ y_A = x_A)
    (qx_A : letI := pkg.hfinJ; letI := pkg.hModI
      New.IsGroupBaseChange (New.specMap ((iterateFrobenius k p m).comp π)) (y_A.pullbackMap hx_A))
    (QA_V : letI := pkg.hfinJ; letI := pkg.hModI
      Fin ν → (𝟙_ (Over (Spec (CommRingCat.of V))) ⟶ y_A.groupScheme)) :
    letI := pkg.hfinJ; letI := pkg.hModI
    New.specMap ((iterateFrobenius k p m).comp π) ≫ y_A.pointOf QA_V =
      x_A.pointOf (fun i ↦ qx_A.pullSection (QA_V i)) := by
  let _ := pkg.hfinJ; let _ := pkg.hModI
  let p₁ : Over.mk x_A ⟶ L.toThetaFamily.fibrePower (Fin ν) :=
    Over.homMk (New.specMap ((iterateFrobenius k p m).comp π) ≫ y_A.pointOf QA_V)
      (by rw [Category.assoc, y_A.pointOf_hom]; exact hx_A)
  let p₂ : Over.mk x_A ⟶ L.toThetaFamily.fibrePower (Fin ν) :=
    Over.homMk (x_A.pointOf (fun i ↦ qx_A.pullSection (QA_V i))) (x_A.pointOf_hom _)
  have h_comp : (y_A.pullbackMap hx_A).left ≫ y_A.toFamily.left = x_A.toFamily.left :=
    y_A.isGroupBaseChange.isPullback.lift_fst _ _ _
  have hp : p₁ = p₂ := Limits.Pi.hom_ext _ _ fun i ↦ Over.OverMorphism.ext <| by
    change New.specMap ((iterateFrobenius k p m).comp π) ≫ y_A.pointOf QA_V ≫
        L.toThetaFamily.fibreProj i =
      x_A.pointOf (fun i ↦ qx_A.pullSection (QA_V i)) ≫ L.toThetaFamily.fibreProj i
    rw [CarayolThetaObject.pointOf_proj, CarayolThetaObject.pointOf_proj, ← h_comp,
      ← Category.assoc (qx_A.pullSection (QA_V i)).left, qx_A.pullSection_comp, Category.assoc]
  exact congrArg Over.Hom.left hp

end Core0CompatHelpers

end Lib.HilbertGalois.Carayol
