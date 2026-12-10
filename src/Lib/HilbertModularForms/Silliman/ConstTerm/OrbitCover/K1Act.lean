module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Closure

/-!
# Base Map and `OrbitG0`-Action on `U'_{c₀, T}`

1. `orbitK1ToBase : U'_{c₀, T} ⟶ Z_{c₀}` over `Spec M.OGlob`, dominant, sending the point `τ` to
   `orbitBaseClosure.point τ` (`orbitK1ToBase_point`).
2. `orbitK1ActOver h` / `orbitK1Act : OrbitG0 M 𝔫 c₀ →* Aut U'_{c₀, T}`: the factor permutation
   `j ↦ (j.1 * h, j.2)` keeping torsion labels, sending `point τ ↦ point (orbitG0Rep h • τ)`, and
   commuting with `orbitBaseActOver` (`orbitK1ActOver_toBase`). The point identities are read off
   from the full-torsion action `orbitTorsionActOver` (`orbitTorsionPts_shift_inl/inr`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitK1Act

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem exists_orbitK1ToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    ∃ π : (orbitK1Closure M 𝔫 c₀ T).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        (π ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left =
          ((orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j)).left ≫
            rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2))) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitK1Closure M 𝔫 c₀ T).point τ ≫ π = (orbitBaseClosure M 𝔫 c₀).point τ := by
  let f (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      (orbitK1Closure M 𝔫 c₀ T).scheme ⟶ orbitBaseTarget M 𝔫 c₀ j :=
    (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j) ≫
      Over.homMk (rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2))) (by
        let c_q := orbitClass 𝔫 c₀ j.2
        have h1 : rmAugNullMapToC0 (M.X c_q) (M.C0_aug c_q) ≫ (M.C0_aug c_q).scheme.hom =
            rmAugNullMap (M.X c_q) ≫ Limits.prod.snd := by
          rw [← ((M.C0_aug c_q).proj ()).w, ← Category.assoc, rmAugNullMapToC0_comp_proj]; rfl
        exact h1.trans (rmAugNullMap_snd (M.X c_q)))
  obtain ⟨π, hπ_proj, hπ_pt⟩ := (orbitBaseClosure M 𝔫 c₀).exists_lift id f fun τ j ↦ by
    apply Over.OverMorphism.ext
    dsimp only [f]
    rw [Over.comp_left, Over.comp_left, ← Category.assoc, ← Over.comp_left,
      ReducedClosure.point_comp_proj]
    exact rmAugNullMapToC0_comp_ηU (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2)) _
  exact ⟨π, fun j ↦ congrArg Over.Hom.left (hπ_proj j), hπ_pt⟩

/-- Dominant `Over (Spec M.OGlob)` morphism `U'_{c₀, T} ⟶ Z_{c₀}`. -/
def orbitK1ToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    (orbitK1Closure M 𝔫 c₀ T).scheme ⟶ (orbitBaseClosure M 𝔫 c₀).scheme :=
  (exists_orbitK1ToBase M 𝔫 c₀ T).choose

theorem orbitK1ToBase_proj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    (orbitK1ToBase M 𝔫 c₀ T ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left =
      ((orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j)).left ≫
        rmAugNullMapToC0 (M.X (orbitClass 𝔫 c₀ j.2)) (M.C0_aug (orbitClass 𝔫 c₀ j.2)) :=
  (exists_orbitK1ToBase M 𝔫 c₀ T).choose_spec.1 j

theorem orbitK1ToBase_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (τ : HilbertHalfSpace F) :
    (orbitK1Closure M 𝔫 c₀ T).point τ ≫ orbitK1ToBase M 𝔫 c₀ T =
      (orbitBaseClosure M 𝔫 c₀).point τ :=
  (exists_orbitK1ToBase M 𝔫 c₀ T).choose_spec.2 τ

theorem isDominant_orbitK1ToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (orbitBaseClosure M 𝔫 c₀).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨((orbitK1Closure M 𝔫 c₀ T).point τ).left pt, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1ToBase_point]⟩

theorem orbitTorsionActOver_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    (orbitTorsionClosure M 𝔫 c₀).point τ ≫ orbitTorsionActOver M 𝔫 c₀ h =
      (orbitTorsionClosure M 𝔫 c₀).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
  (exists_orbitTorsionActOver M 𝔫 c₀ h).choose_spec.2.2 τ

theorem orbitTorsionPts_shift_inl (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (τ : HilbertHalfSpace F) :
    orbitTorsionPts M 𝔫 c₀ (Sum.inl (j.1 * h, j.2)) τ =
      orbitTorsionPts M 𝔫 c₀ (Sum.inl j) ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  rw [← ReducedClosure.point_comp_proj (orbitTorsionClosure M 𝔫 c₀),
    ← ReducedClosure.point_comp_proj (orbitTorsionClosure M 𝔫 c₀),
    ← orbitTorsionActOver_point, Category.assoc, orbitTorsionActOver_proj_inl]

theorem orbitTorsionPts_shift_inr (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : TorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) (τ : HilbertHalfSpace F) :
    orbitTorsionPts M 𝔫 c₀ (Sum.inr ⟨(j.1 * h, j.2), t⟩) τ =
      orbitTorsionPts M 𝔫 c₀ (Sum.inr ⟨j, t⟩) ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  rw [← ReducedClosure.point_comp_proj (orbitTorsionClosure M 𝔫 c₀),
    ← ReducedClosure.point_comp_proj (orbitTorsionClosure M 𝔫 c₀),
    ← orbitTorsionActOver_point, Category.assoc, orbitTorsionActOver_proj_inr]

theorem exists_orbitK1ActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀) :
    ∃ g : (orbitK1Closure M 𝔫 c₀ T).scheme ⟶ (orbitK1Closure M 𝔫 c₀ T).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        g ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j) =
          (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl (j.1 * h, j.2))) ∧
      (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : ↥(T (orbitClass 𝔫 c₀ j.2))),
        g ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨j, t⟩) =
          (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩)) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitK1Closure M 𝔫 c₀ T).point τ ≫ g =
          (orbitK1Closure M 𝔫 c₀ T).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) := by
  let f : (k : OrbitK1Idx M 𝔫 c₀ T) →
      ((orbitK1Closure M 𝔫 c₀ T).scheme ⟶ orbitK1Target M 𝔫 c₀ T k)
    | Sum.inl j => (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl (j.1 * h, j.2))
    | Sum.inr ⟨j, t⟩ => (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩)
  obtain ⟨g, hg_proj, hg_pt⟩ := (orbitK1Closure M 𝔫 c₀ T).exists_lift
    (fun τ ↦ (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) f fun τ k ↦ by
      rcases k with j | ⟨j, t⟩
      · change (orbitK1Closure M 𝔫 c₀ T).point τ ≫
          (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl (j.1 * h, j.2)) = _
        rw [ReducedClosure.point_comp_proj]
        exact orbitTorsionPts_shift_inl M 𝔫 c₀ h j τ
      · change (orbitK1Closure M 𝔫 c₀ T).point τ ≫
          (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩) = _
        rw [ReducedClosure.point_comp_proj]
        exact orbitTorsionPts_shift_inr M 𝔫 c₀ h j t.1 τ
  exact ⟨g, fun j ↦ hg_proj (Sum.inl j), fun j t ↦ hg_proj (Sum.inr ⟨j, t⟩), hg_pt⟩

/-- Equivariant `Over (Spec M.OGlob)` endomorphism of `U'_{c₀, T}` induced by `h`. -/
def orbitK1ActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀) :
    (orbitK1Closure M 𝔫 c₀ T).scheme ⟶ (orbitK1Closure M 𝔫 c₀ T).scheme :=
  (exists_orbitK1ActOver M 𝔫 c₀ T h).choose

theorem orbitK1ActOver_proj_inl (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitK1ActOver M 𝔫 c₀ T h ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j) =
      (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl (j.1 * h, j.2)) :=
  (exists_orbitK1ActOver M 𝔫 c₀ T h).choose_spec.1 j

theorem orbitK1ActOver_proj_inr (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : ↥(T (orbitClass 𝔫 c₀ j.2))) :
    orbitK1ActOver M 𝔫 c₀ T h ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨j, t⟩) =
      (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨(j.1 * h, j.2), t⟩) :=
  (exists_orbitK1ActOver M 𝔫 c₀ T h).choose_spec.2.1 j t

theorem orbitK1ActOver_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀) (τ : HilbertHalfSpace F) :
    (orbitK1Closure M 𝔫 c₀ T).point τ ≫ orbitK1ActOver M 𝔫 c₀ T h =
      (orbitK1Closure M 𝔫 c₀ T).point ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
  (exists_orbitK1ActOver M 𝔫 c₀ T h).choose_spec.2.2 τ

theorem orbitK1ActOver_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h : OrbitG0 M 𝔫 c₀) :
    orbitK1ActOver M 𝔫 c₀ T h ≫ orbitK1ToBase M 𝔫 c₀ T =
      orbitK1ToBase M 𝔫 c₀ T ≫ orbitBaseActOver M 𝔫 c₀ h := by
  refine (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ Over.OverMorphism.ext ?_
  rw [Category.assoc, Category.assoc, orbitBaseActOver_proj]
  change (orbitK1ActOver M 𝔫 c₀ T h).left ≫ (orbitK1ToBase M 𝔫 c₀ T ≫
      (orbitBaseClosure M 𝔫 c₀).proj j).left =
    (orbitK1ToBase M 𝔫 c₀ T ≫ (orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2)).left
  rw [orbitK1ToBase_proj M 𝔫 c₀ T j, orbitK1ToBase_proj M 𝔫 c₀ T (j.1 * h, j.2),
    ← Category.assoc, ← Over.comp_left, orbitK1ActOver_proj_inl]

theorem orbitK1ActOver_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : orbitK1ActOver M 𝔫 c₀ T 1 = 𝟙 _ :=
  (orbitK1Closure M 𝔫 c₀ T).hom_ext fun k ↦ by
    rcases k with j | ⟨j, t⟩
    · rw [orbitK1ActOver_proj_inl, mul_one, Category.id_comp]
    · rw [orbitK1ActOver_proj_inr, mul_one, Category.id_comp]

theorem orbitK1ActOver_mul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    orbitK1ActOver M 𝔫 c₀ T (h₁ * h₂) =
      orbitK1ActOver M 𝔫 c₀ T h₂ ≫ orbitK1ActOver M 𝔫 c₀ T h₁ :=
  (orbitK1Closure M 𝔫 c₀ T).hom_ext fun k ↦ by
    rcases k with j | ⟨j, t⟩
    · rw [orbitK1ActOver_proj_inl, Category.assoc, orbitK1ActOver_proj_inl,
        orbitK1ActOver_proj_inl, mul_assoc]
    · rw [orbitK1ActOver_proj_inr, Category.assoc, orbitK1ActOver_proj_inr,
        orbitK1ActOver_proj_inr, mul_assoc]

/-- Automorphism action `OrbitG0 M 𝔫 c₀ →* Aut U'_{c₀, T}` over `Spec M.OGlob`. -/
def orbitK1Act (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) : OrbitG0 M 𝔫 c₀ →* Aut (orbitK1Scheme M 𝔫 c₀ T) where
  toFun h :=
    ⟨{ hom := (orbitK1ActOver M 𝔫 c₀ T h).left
       inv := (orbitK1ActOver M 𝔫 c₀ T h⁻¹).left
       hom_inv_id := by
         rw [← Over.comp_left, ← orbitK1ActOver_mul, inv_mul_cancel, orbitK1ActOver_one]; rfl
       inv_hom_id := by
         rw [← Over.comp_left, ← orbitK1ActOver_mul, mul_inv_cancel, orbitK1ActOver_one]; rfl }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left (orbitK1ActOver_one M 𝔫 c₀ T)
  map_mul' h₁ h₂ := by
    apply Aut.ext; apply Iso.ext; exact congrArg Over.Hom.left (orbitK1ActOver_mul M 𝔫 c₀ T h₁ h₂)

end OrbitK1Act

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
