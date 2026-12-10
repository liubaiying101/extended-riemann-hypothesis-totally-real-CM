module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Act
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleApprox
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.MuLine
import Mathlib.Tactic.Group

/-!
# Scaling Action `orbitK1ScaleAct` on `U'_{c₀, muLine}`

Constructs the algebraic `(ZMod (pPartNorm p 𝔫))ˣ`-scaling action
`orbitK1ScaleAct M 𝔫 c₀ : (ZMod (pPartNorm p 𝔫))ˣ →* Aut (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫))`
over `orbitBaseScheme M 𝔫 c₀`:
1. `scaleMuLine p 𝔫 c a`: scales `muLine P 𝔫 c` by `crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)` (acting as
   `a` on the `p`-part and `1` on the prime-to-`p` part, matching `NormModel.MuTorsionAction`
   and `MuTorsionQExpEquiv.sigma_qExp_U1`).
2. `orbitK1ScaleActOver` / `orbitK1ScaleAct`: fixes abelian factors `Sum.inl j`, scales torsion
   factors `Sum.inr ⟨j, t⟩ ↦ Sum.inr ⟨j, scaleMuLine a t⟩`, acts on complex points by
   `point τ ↦ point ((orbitScaleGamma0 M 𝔫 c₀ a)⁻¹ • τ)`, fixes `orbitK1ToBase`, and commutes
   identically with `orbitK1Act`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section OrbitK1ScaleAct

variable {F : Type} [Field F] [NumberField F]

/-- Scaling map `t ↦ a • t` (via `crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)`) on `muLine P 𝔫 c`. -/
def scaleMuLine (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) (t : ↥(muLine P 𝔫 c)) :
    ↥(muLine P 𝔫 c) :=
  ⟨muTorsToTorsIdx P 𝔫 c (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) t.2.choose),
    ⟨_, rfl⟩⟩

lemma scaleMuLine_mk (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) (u : MuTorsIdx P 𝔫 c) :
    (scaleMuLine P p 𝔫 c a ⟨muTorsToTorsIdx P 𝔫 c u, ⟨u, rfl⟩⟩).1 =
      muTorsToTorsIdx P 𝔫 c (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a)) u) := by
  dsimp only [scaleMuLine]
  have hch : (⟨u, rfl⟩ : muTorsToTorsIdx P 𝔫 c u ∈ muLine P 𝔫 c).choose = u :=
    muTorsToTorsIdx_injective P 𝔫 c (⟨u, rfl⟩ : muTorsToTorsIdx P 𝔫 c u ∈ muLine P 𝔫 c).choose_spec
  rw [hch]

lemma scaleMuLine_one (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (t : ↥(muLine P 𝔫 c)) :
    scaleMuLine P p 𝔫 c 1 t = t := by
  rcases t with ⟨_, ⟨u, rfl⟩⟩
  apply Subtype.ext
  rw [scaleMuLine_mk, map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) u, muTorsAct_one]

lemma scaleMuLine_mul (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (a b : (ZMod (pPartNorm p 𝔫))ˣ) (t : ↥(muLine P 𝔫 c)) :
    scaleMuLine P p 𝔫 c (a * b) t = scaleMuLine P p 𝔫 c a (scaleMuLine P p 𝔫 c b t) := by
  rcases t with ⟨_, ⟨u, rfl⟩⟩
  apply Subtype.ext
  rw [scaleMuLine_mk]
  have h1 : scaleMuLine P p 𝔫 c b ⟨muTorsToTorsIdx P 𝔫 c u, ⟨u, rfl⟩⟩ =
      ⟨muTorsToTorsIdx P 𝔫 c (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 b)) u), ⟨_, rfl⟩⟩ :=
    Subtype.ext (scaleMuLine_mk P p 𝔫 c b u)
  rw [h1, scaleMuLine_mk, ← muTorsAct_mul, map_mul]
  exact congrArg (muTorsToTorsIdx P 𝔫 c)
    (muTorsAct_eq_of_sub_mem (crtRep_mul_sub_mem p 𝔫 _ _) u).symm

variable [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem exists_orbitK1ScaleActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    ∃ g : (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).scheme ⟶
        (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        g ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j) =
          (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)) ∧
      (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : ↥(muLine P 𝔫 (orbitClass 𝔫 c₀ j.2))),
        g ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩) =
          (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj
            (Sum.inr ⟨j, scaleMuLine P p 𝔫 (orbitClass 𝔫 c₀ j.2) a t⟩)) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ ≫ g =
          (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((orbitScaleGamma0 M 𝔫 c₀ a)⁻¹ • τ) := by
  let C := orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)
  let γ₀ := orbitScaleGamma0 M 𝔫 c₀ a
  let f : (k : OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)) →
      (C.scheme ⟶ orbitK1Target M 𝔫 c₀ (muLine P 𝔫) k)
    | Sum.inl j => C.proj (Sum.inl j)
    | Sum.inr ⟨j, t⟩ => C.proj (Sum.inr ⟨j, scaleMuLine P p 𝔫 (orbitClass 𝔫 c₀ j.2) a t⟩)
  have hpt : ∀ (τ : HilbertHalfSpace F) (k : OrbitK1Idx M 𝔫 c₀ (muLine P 𝔫)),
      C.point τ ≫ f k = orbitK1Pts M 𝔫 c₀ (muLine P 𝔫) k (γ₀⁻¹ • τ) := by
    intro τ k
    have hconj_smul (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
        (orbitElem M 𝔫 c₀ j.1 j.2 * (exists_orbitScaleGamma0 M 𝔫 c₀ a).choose *
            (orbitElem M 𝔫 c₀ j.1 j.2)⁻¹) • (orbitElem M 𝔫 c₀ j.1 j.2 • (γ₀⁻¹ • τ)) =
          orbitElem M 𝔫 c₀ j.1 j.2 • τ := by
      dsimp only [γ₀, orbitScaleGamma0]
      rw [← gl2_mul_smul, ← gl2_mul_smul]
      congr 1; group
    rcases k with j | ⟨j, t⟩
    · change C.point τ ≫ C.proj (Sum.inl j) = _
      rw [ReducedClosure.point_comp_proj]
      obtain ⟨α', ε', hdet', h00, h11, h01_b, h10_b, h01_2, h10_2, hαM, hεM, h01_M, h10_M, h10_n, hα_n⟩ :=
        (exists_orbitScaleGamma0 M 𝔫 c₀ a).choose_spec.2 j
      obtain ⟨hη, -⟩ := rm_fiber_invariance_of_orbitScaleGamma M 𝔫 (orbitClass 𝔫 c₀ j.2) a
        hdet' h00 h11 h01_b h10_b h01_2 h10_2 hαM hεM h01_M h10_M h10_n hα_n
        (orbitElem M 𝔫 c₀ j.1 j.2 • (γ₀⁻¹ • τ))
      rw [hconj_smul j] at hη
      apply Over.OverMorphism.ext
      exact hη
    · rcases t with ⟨_, ⟨u, rfl⟩⟩
      change C.point τ ≫ C.proj (Sum.inr ⟨j, scaleMuLine P p 𝔫 (orbitClass 𝔫 c₀ j.2) a
        ⟨muTorsToTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2) u, ⟨u, rfl⟩⟩⟩) = _
      rw [ReducedClosure.point_comp_proj]
      obtain ⟨α', ε', hdet', h00, h11, h01_b, h10_b, h01_2, h10_2, hαM, hεM, h01_M, h10_M, h10_n, hα_n⟩ :=
        (exists_orbitScaleGamma0 M 𝔫 c₀ a).choose_spec.2 j
      obtain ⟨-, htors⟩ := rm_fiber_invariance_of_orbitScaleGamma M 𝔫 (orbitClass 𝔫 c₀ j.2) a
        hdet' h00 h11 h01_b h10_b h01_2 h10_2 hαM hεM h01_M h10_M h10_n hα_n
        (orbitElem M 𝔫 c₀ j.1 j.2 • (γ₀⁻¹ • τ))
      have ht := (htors u).symm
      rw [hconj_smul j] at ht
      change rmTorsionComplexPt M 𝔫 (orbitClass 𝔫 c₀ j.2)
          (scaleMuLine P p 𝔫 (orbitClass 𝔫 c₀ j.2) a ⟨_, ⟨u, rfl⟩⟩).1 _ = _
      rw [scaleMuLine_mk]
      exact ht
  obtain ⟨g, hg_proj, hg_pt⟩ := C.exists_lift (fun τ ↦ γ₀⁻¹ • τ) f hpt
  exact ⟨g, fun j ↦ hg_proj (Sum.inl j), fun j t ↦ hg_proj (Sum.inr ⟨j, t⟩), hg_pt⟩

/-- Scaling `Over (Spec M.OGlob)` endomorphism of `U'_{c₀, muLine}` for `a : (ZMod (pPartNorm p 𝔫))ˣ`. -/
def orbitK1ScaleActOver (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).scheme ⟶ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).scheme :=
  (exists_orbitK1ScaleActOver M 𝔫 c₀ a).choose

theorem orbitK1ScaleActOver_proj_inl (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitK1ScaleActOver M 𝔫 c₀ a ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j) =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j) :=
  (exists_orbitK1ScaleActOver M 𝔫 c₀ a).choose_spec.1 j

theorem orbitK1ScaleActOver_proj_inr (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : ↥(muLine P 𝔫 (orbitClass 𝔫 c₀ j.2))) :
    orbitK1ScaleActOver M 𝔫 c₀ a ≫ (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inr ⟨j, t⟩) =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj
        (Sum.inr ⟨j, scaleMuLine P p 𝔫 (orbitClass 𝔫 c₀ j.2) a t⟩) :=
  (exists_orbitK1ScaleActOver M 𝔫 c₀ a).choose_spec.2.1 j t

theorem orbitK1ScaleActOver_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) (τ : HilbertHalfSpace F) :
    (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ ≫ orbitK1ScaleActOver M 𝔫 c₀ a =
      (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point ((orbitScaleGamma0 M 𝔫 c₀ a)⁻¹ • τ) :=
  (exists_orbitK1ScaleActOver M 𝔫 c₀ a).choose_spec.2.2 τ

theorem orbitK1ScaleActOver_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    orbitK1ScaleActOver M 𝔫 c₀ a ≫ orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫) =
      orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫) := by
  refine (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ Over.OverMorphism.ext ?_
  rw [Category.assoc]
  change (orbitK1ScaleActOver M 𝔫 c₀ a).left ≫
      (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫) ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left =
    (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫) ≫ (orbitBaseClosure M 𝔫 c₀).proj j).left
  rw [orbitK1ToBase_proj, ← Category.assoc, ← Over.comp_left, orbitK1ScaleActOver_proj_inl]

theorem orbitK1ScaleActOver_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitK1ScaleActOver M 𝔫 c₀ 1 = 𝟙 _ :=
  (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ by
    rcases k with j | ⟨j, t⟩
    · rw [orbitK1ScaleActOver_proj_inl, Category.id_comp]
    · rw [orbitK1ScaleActOver_proj_inr, scaleMuLine_one, Category.id_comp]

theorem orbitK1ScaleActOver_mul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a b : (ZMod (pPartNorm p 𝔫))ˣ) :
    orbitK1ScaleActOver M 𝔫 c₀ (a * b) =
      orbitK1ScaleActOver M 𝔫 c₀ b ≫ orbitK1ScaleActOver M 𝔫 c₀ a :=
  (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ by
    rcases k with j | ⟨j, t⟩
    · rw [orbitK1ScaleActOver_proj_inl, Category.assoc, orbitK1ScaleActOver_proj_inl,
        orbitK1ScaleActOver_proj_inl]
    · rw [orbitK1ScaleActOver_proj_inr, Category.assoc, orbitK1ScaleActOver_proj_inr,
        orbitK1ScaleActOver_proj_inr, ← scaleMuLine_mul, mul_comm b a]

/-- Exact commutativity of `orbitK1ScaleActOver` with `orbitK1ActOver`. -/
theorem orbitK1ScaleActOver_comm_orbitK1ActOver (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ)
    (h : OrbitG0 M 𝔫 c₀) :
    orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h ≫ orbitK1ScaleActOver M 𝔫 c₀ a =
      orbitK1ScaleActOver M 𝔫 c₀ a ≫ orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) h :=
  (orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).hom_ext fun k ↦ by
    rcases k with j | ⟨j, t⟩
    · rw [Category.assoc, orbitK1ScaleActOver_proj_inl, orbitK1ActOver_proj_inl,
        Category.assoc, orbitK1ActOver_proj_inl, orbitK1ScaleActOver_proj_inl]
    · rw [Category.assoc, orbitK1ScaleActOver_proj_inr, orbitK1ActOver_proj_inr,
        Category.assoc, orbitK1ActOver_proj_inr, orbitK1ScaleActOver_proj_inr]

/-- Automorphism action `(ZMod (pPartNorm p 𝔫))ˣ →* Aut U'_{c₀, muLine}` over `Z_{c₀}`. -/
def orbitK1ScaleAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    (ZMod (pPartNorm p 𝔫))ˣ →* Aut (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) where
  toFun a :=
    ⟨{ hom := (orbitK1ScaleActOver M 𝔫 c₀ a).left
       inv := (orbitK1ScaleActOver M 𝔫 c₀ a⁻¹).left
       hom_inv_id := by
         rw [← Over.comp_left, ← orbitK1ScaleActOver_mul, inv_mul_cancel, orbitK1ScaleActOver_one]; rfl
       inv_hom_id := by
         rw [← Over.comp_left, ← orbitK1ScaleActOver_mul, mul_inv_cancel, orbitK1ScaleActOver_one]; rfl }⟩
  map_one' := Aut.ext <| Iso.ext <| congrArg Over.Hom.left (orbitK1ScaleActOver_one M 𝔫 c₀)
  map_mul' a b := Aut.ext <| Iso.ext <| congrArg Over.Hom.left (orbitK1ScaleActOver_mul M 𝔫 c₀ a b)

theorem orbitK1ScaleAct_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ) :
    (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom ≫ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left =
      (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
  congrArg Over.Hom.left (orbitK1ScaleActOver_toBase M 𝔫 c₀ a)

theorem orbitK1ScaleAct_comm_orbitK1Act (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (a : (ZMod (pPartNorm p 𝔫))ˣ)
    (h : OrbitG0 M 𝔫 c₀) :
    (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom ≫ (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom =
      (orbitK1ScaleAct M 𝔫 c₀ a).asIso.hom ≫ (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom :=
  congrArg Over.Hom.left (orbitK1ScaleActOver_comm_orbitK1ActOver M 𝔫 c₀ a h)

end OrbitK1ScaleAct

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
