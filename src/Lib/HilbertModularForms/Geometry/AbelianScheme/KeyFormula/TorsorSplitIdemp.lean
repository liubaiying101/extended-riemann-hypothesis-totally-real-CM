module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.AbelianGlobalSections
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.EtaleSplitting
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorChar
public import Mathlib.Data.FunLike.Fintype
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import Mathlib.Tactic.Lemma

/-!
# Galois/Torsor Action and Orthogonal Idempotent Splitting of `[ℓ^s]_* 𝒪_{A'}`

Over a base `S'` with prime `ℓ` invertible, `eval ζ (cyclotomic (ℓ^s) _) = 0`, and split
`ℓ^s`-torsion `G = torsionSections A' (ℓ^s)` of cardinality `(ℓ^s)^(2g)`:
1. `torsorAction`: `G` acts on `ℰ := [m]_* 𝒪_{A'}` by translation pullbacks `τ_y : ℰ ⟶ ℰ`.
2. `torsorIdempotent`: orthogonal idempotents `e_χ` (`χ : G →* Subgroup.zpowers ζ`) summing to
   `𝟙 ℰ` with `e_χ ≫ τ_w = χ(w) • e_χ`.
3. `torsorEigenbundle` and `torsorDecompIso`: each `ℒ_χ := image (e_χ)` is a
   `FiniteLocallyFreeSheaf A'.toScheme` and `ℰ ≅ ⨁_χ ℒ_χ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite Polynomial
open CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma translateOver_one {S : Scheme.{0}} (A : AbelianScheme S) :
    translateOver A (1 : 𝟙_ (Over S) ⟶ A.toOver) = 𝟙 A.toOver := by
  simp [translateOver]

lemma translateOver_mul {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    (y₁ y₂ : 𝟙_ (Over S) ⟶ A.toOver) :
    translateOver A (y₁ * y₂) = translateOver A y₁ ≫ translateOver A y₂ := by
  rw [translateOver, translateOver, translateOver]
  conv_rhs => rw [MonObj.comp_mul, Category.comp_id]
  rw [MonObj.comp_mul, mul_assoc]
  congr 1
  rw [← Category.assoc, CartesianMonoidalCategory.toUnit_unique
    ((𝟙 A.toOver * (CartesianMonoidalCategory.toUnit A.toOver ≫ y₁)) ≫
      CartesianMonoidalCategory.toUnit A.toOver) (CartesianMonoidalCategory.toUnit A.toOver)]

lemma translate_comp_mulByOver {S : Scheme.{0}} (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {m : ℕ} (y : torsionSections A m) :
    (translateOver A y.1).left ≫ (mulByOver A m).left = (mulByOver A m).left := by
  have h : translateOver A y.1 ≫ mulByOver A m = mulByOver A m := by
    rw [mulByOver, MonObj.comp_pow, Category.comp_id, translateOver, mul_pow,
      ← MonObj.comp_pow, y.2, MonObj.comp_one, mul_one]
  exact (Over.comp_left (f := translateOver A y.1) (g := mulByOver A m)).symm.trans
    (congrArg Over.Hom.left h)

section TorsorAction

variable {S' : Scheme.{0}} (A' : AbelianScheme S') [IsCommMonObj A'.toOver]

/-- Translation action `τ_y : [m]_* 𝒪_{A'} ⟶ [m]_* 𝒪_{A'}` for `y ∈ A'[m](S')`. -/
def torsorAction (m : ℕ) (y : torsionSections A' m) :
    (Scheme.Modules.pushforward (mulByOver A' m).left).obj (𝟙_ A'.toScheme.Modules) ⟶
      (Scheme.Modules.pushforward (mulByOver A' m).left).obj (𝟙_ A'.toScheme.Modules) :=
  let f := (mulByOver A' m).left
  let ty := (translateOver A' y.1).left
  (Scheme.Modules.pushforward f).map
      (SheafOfModules.unitToPushforwardObjUnit ty.toRingCatSheafHom) ≫
    (Scheme.Modules.pushforwardComp ty f).hom.app (𝟙_ A'.toScheme.Modules) ≫
    (Scheme.Modules.pushforwardCongr (translate_comp_mulByOver A' y)).hom.app
      (𝟙_ A'.toScheme.Modules)

lemma torsorAction_app (m : ℕ) (y : torsionSections A' m) (U : A'.toScheme.Opens)
    (x : Γ((Scheme.Modules.pushforward (mulByOver A' m).left).obj
      (𝟙_ A'.toScheme.Modules), U)) :
    ((torsorAction A' m y).val.app (op U)) x =
      A'.toScheme.presheaf.map (eqToHom (by
        rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver A' y] :
        (translateOver A' y.1).left ⁻¹ᵁ ((mulByOver A' m).left ⁻¹ᵁ U) =
          (mulByOver A' m).left ⁻¹ᵁ U).symm).op
        ((translateOver A' y.1).left.app ((mulByOver A' m).left ⁻¹ᵁ U) x) := rfl

lemma torsorAction_one (m : ℕ) : torsorAction A' m 1 = 𝟙 _ := by
  ext U x
  change ((torsorAction A' m 1).val.app (op U)) x = x
  rw [torsorAction_app]
  have h1 : (translateOver A' (1 : torsionSections A' m).1).left = 𝟙 A'.toScheme := by
    change (translateOver A' (1 : 𝟙_ (Over S') ⟶ A'.toOver)).left = 𝟙 A'.toScheme
    rw [translateOver_one]; rfl
  have hpre : (translateOver A' (1 : torsionSections A' m).1).left ⁻¹ᵁ
      ((mulByOver A' m).left ⁻¹ᵁ U) = (mulByOver A' m).left ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver A' 1]
  have hc := Scheme.Hom.congr_app h1 ((mulByOver A' m).left ⁻¹ᵁ U)
  have hx := ConcreteCategory.congr_hom
    (congrArg (· ≫ A'.toScheme.presheaf.map (eqToHom hpre.symm).op) hc) x
  refine hx.trans ?_
  change (Scheme.Hom.app (𝟙 A'.toScheme) _ ≫ A'.toScheme.presheaf.map _ ≫
      A'.toScheme.presheaf.map (eqToHom hpre.symm).op) x = x
  simp only [Scheme.Hom.id_app, ← A'.toScheme.presheaf.map_comp, ← op_comp]
  have hid : (eqToHom hpre.symm ≫ eqToHom (by rw [h1]) ≫
      eqToHom (by simp : (𝟙 A'.toScheme : A'.toScheme ⟶ A'.toScheme) ⁻¹ᵁ
        ((mulByOver A' m).left ⁻¹ᵁ U) = (mulByOver A' m).left ⁻¹ᵁ U) :
      ((mulByOver A' m).left ⁻¹ᵁ U) ⟶ ((mulByOver A' m).left ⁻¹ᵁ U)) = 𝟙 _ :=
    Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom
    ((congrArg (fun φ ↦ A'.toScheme.presheaf.map φ.op) hid).trans (A'.toScheme.presheaf.map_id _)) x

lemma torsorAction_mul (m : ℕ) (y₁ y₂ : torsionSections A' m) :
    torsorAction A' m (y₁ * y₂) = torsorAction A' m y₁ ≫ torsorAction A' m y₂ := by
  let f := (mulByOver A' m).left
  let t₁ := (translateOver A' y₁.1).left
  let t₂ := (translateOver A' y₂.1).left
  let t₁₂ := (translateOver A' (y₁ * y₂).1).left
  have hm : t₁₂ = t₂ ≫ t₁ := by
    change (translateOver A' (y₁.1 * y₂.1)).left =
      (translateOver A' y₂.1).left ≫ (translateOver A' y₁.1).left
    rw [mul_comm y₁.1 y₂.1, translateOver_mul, Over.comp_left]
  ext U x
  have ha12 := torsorAction_app A' m (y₁ * y₂) U x
  have ha2 := torsorAction_app A' m y₂ U (((torsorAction A' m y₁).val.app (op U)) x)
  have ha1 := torsorAction_app A' m y₁ U x
  have hpre1 : t₁ ⁻¹ᵁ (f ⁻¹ᵁ U) = f ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver]
  have hpre2 : t₂ ⁻¹ᵁ (f ⁻¹ᵁ U) = f ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver]
  have hpre12 : t₁₂ ⁻¹ᵁ (f ⁻¹ᵁ U) = f ⁻¹ᵁ U := by rw [← Scheme.Hom.comp_preimage, translate_comp_mulByOver]
  have hnat2 := t₂.naturality (eqToHom hpre1.symm).op
  have hc := Scheme.Hom.congr_app hm (f ⁻¹ᵁ U)
  have hmU : t₁₂ ⁻¹ᵁ (f ⁻¹ᵁ U) = t₂ ⁻¹ᵁ (t₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) := by rw [hm, Scheme.Hom.comp_preimage]
  have heq : t₁₂.app (f ⁻¹ᵁ U) ≫ A'.toScheme.presheaf.map (eqToHom hpre12.symm).op =
      t₁.app (f ⁻¹ᵁ U) ≫ A'.toScheme.presheaf.map (eqToHom hpre1.symm).op ≫
      t₂.app (f ⁻¹ᵁ U) ≫ A'.toScheme.presheaf.map (eqToHom hpre2.symm).op := by
    have hc' := congrArg (· ≫ A'.toScheme.presheaf.map (eqToHom hpre12.symm).op) hc
    change t₁₂.app (f ⁻¹ᵁ U) ≫ A'.toScheme.presheaf.map (eqToHom hpre12.symm).op =
      ((t₁.app (f ⁻¹ᵁ U) ≫ t₂.app (t₁ ⁻¹ᵁ (f ⁻¹ᵁ U))) ≫
        A'.toScheme.presheaf.map (eqToHom hmU).op) ≫
        A'.toScheme.presheaf.map (eqToHom hpre12.symm).op at hc'
    refine hc'.trans ?_
    rw [Category.assoc, Category.assoc, ← A'.toScheme.presheaf.map_comp,
      ← Category.assoc (A'.toScheme.presheaf.map (eqToHom hpre1.symm).op), hnat2,
      Category.assoc, ← A'.toScheme.presheaf.map_comp]
    congr 2
  exact ha12.trans ((ConcreteCategory.congr_hom heq x).trans
    ((congrArg (fun z ↦ A'.toScheme.presheaf.map (eqToHom hpre2.symm).op (t₂.app (f ⁻¹ᵁ U) z))
      ha1.symm).trans ha2.symm))

/-- Orthogonal idempotent `e_χ` on `[ℓ^s]_* 𝒪_{A'}` for `χ : G →* Subgroup.zpowers ζ`. -/
def torsorIdempotent (ℓ s : ℕ) {g : ℕ} (hℓu : IsUnit (ℓ : Γ(S', ⊤))) {ζ : Γ(S', ⊤)ˣ}
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    (χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ) :
    (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules) ⟶
      (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules) :=
  let ℰ := (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules)
  have hGu : IsUnit ((Fintype.card (torsionSections A' (ℓ ^ s)) : ℕ) : Γ(S', ⊤)) := by
    rw [hGcard]; push_cast; exact (hℓu.pow s).pow (2 * g)
  let invG : Γ(A'.toScheme, ⊤) := A'.toOver.hom.appTop ((hGu.unit⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))
  ℰ.globalSectionsSmul invG ≫
    ∑ y : torsionSections A' (ℓ ^ s),
      ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
        torsorAction A' (ℓ ^ s) y

lemma torsorIdempotent_comp_torsorAction (ℓ s : ℕ) {g : ℕ} (hℓu : IsUnit (ℓ : Γ(S', ⊤)))
    {ζ : Γ(S', ⊤)ˣ} [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    (χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ) (w : torsionSections A' (ℓ ^ s)) :
    torsorIdempotent A' ℓ s hℓu hGcard χ ≫ torsorAction A' (ℓ ^ s) w =
      ((Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj
        (𝟙_ A'.toScheme.Modules)).globalSectionsSmul
          (A'.toOver.hom.appTop ((χ w : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
        torsorIdempotent A' ℓ s hℓu hGcard χ := by
  let _ : CommGroup (torsionSections A' (ℓ ^ s)) :=
    { (torsionSections A' (ℓ ^ s)).toGroup with mul_comm := fun a b ↦ Subtype.ext (mul_comm a.1 b.1) }
  let ℰ := (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules)
  dsimp only [torsorIdempotent]
  rw [Category.assoc, Preadditive.sum_comp,
    ← Category.assoc _ (ℰ.globalSectionsSmul _), ← globalSectionsSmul_mul, mul_comm,
    globalSectionsSmul_mul, Category.assoc]
  congr 1
  rw [Preadditive.comp_sum]
  refine Fintype.sum_equiv (Equiv.mulRight w)
    (fun y ↦ (ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      torsorAction A' (ℓ ^ s) y) ≫ torsorAction A' (ℓ ^ s) w)
    (fun y ↦ ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ w : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      torsorAction A' (ℓ ^ s) y) fun y ↦ ?_
  change (ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      torsorAction A' (ℓ ^ s) y) ≫ torsorAction A' (ℓ ^ s) w =
    ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ w : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ (y * w)⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
      torsorAction A' (ℓ ^ s) (y * w)
  rw [Category.assoc, ← torsorAction_mul, ← Category.assoc, ← globalSectionsSmul_mul,
    ← map_mul A'.toOver.hom.appTop.hom]
  congr 2
  have hmul : (((χ (y * w)⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) * ((χ w : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) =
      ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, ← map_mul, mul_comm y w, mul_inv_rev,
      mul_assoc, inv_mul_cancel, mul_one]
  exact congrArg A'.toOver.hom.appTop.hom hmul.symm

open Classical in
lemma torsorIdempotent_comp_torsorIdempotent (ℓ s : ℕ) {g : ℕ} [Nontrivial Γ(S', ⊤)]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    (χ₁ χ₂ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ) :
    torsorIdempotent A' ℓ s hℓu hGcard χ₁ ≫ torsorIdempotent A' ℓ s hℓu hGcard χ₂ =
      if χ₁ = χ₂ then torsorIdempotent A' ℓ s hℓu hGcard χ₁ else 0 := by
  classical
  let G := torsionSections A' (ℓ ^ s)
  let _ : CommGroup G := { G.toGroup with mul_comm := fun a b ↦ Subtype.ext (mul_comm a.1 b.1) }
  let ℰ := (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules)
  have hGu : IsUnit ((Fintype.card G : ℕ) : Γ(S', ⊤)) := by
    rw [hGcard]; push_cast; exact (hℓu.pow s).pow (2 * g)
  let invG : Γ(S', ⊤) := (hGu.unit⁻¹ : Γ(S', ⊤)ˣ)
  have hstep : torsorIdempotent A' ℓ s hℓu hGcard χ₁ ≫ torsorIdempotent A' ℓ s hℓu hGcard χ₂ =
      ℰ.globalSectionsSmul (A'.toOver.hom.appTop
        (invG * ∑ y : G, (((χ₁ * χ₂⁻¹) y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)))) ≫
        torsorIdempotent A' ℓ s hℓu hGcard χ₁ := by
    conv_lhs => rhs; unfold torsorIdempotent
    rw [← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc, Preadditive.comp_sum]
    have hterm (y : G) :
        torsorIdempotent A' ℓ s hℓu hGcard χ₁ ≫
          ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ₂ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
            torsorAction A' (ℓ ^ s) y =
        ℰ.globalSectionsSmul (A'.toOver.hom.appTop (((χ₁ * χ₂⁻¹) y : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
          torsorIdempotent A' ℓ s hℓu hGcard χ₁ := by
      rw [← Category.assoc, ← globalSectionsSmul_naturality, Category.assoc,
        torsorIdempotent_comp_torsorAction, ← Category.assoc, ← globalSectionsSmul_mul,
        ← map_mul A'.toOver.hom.appTop.hom]
      congr 2
      have hmul : ((χ₁ y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) * ((χ₂ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) =
          (((χ₁ * χ₂⁻¹) y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) := by
        rw [← Units.val_mul, ← Subgroup.coe_mul, MonoidHom.mul_apply,
          MonoidHom.inv_apply, map_inv]
      exact congrArg A'.toOver.hom.appTop.hom hmul
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Preadditive.sum_comp, ← Category.assoc]
    congr 1
    have hsum_smul : ∀ (t : Finset G) (c : G → Γ(A'.toScheme, ⊤)),
        ∑ y ∈ t, ℰ.globalSectionsSmul (c y) = ℰ.globalSectionsSmul (∑ y ∈ t, c y) := fun t c ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, globalSectionsSmul_add]
    rw [hsum_smul, ← globalSectionsSmul_mul, ← map_sum A'.toOver.hom.appTop.hom,
      ← map_mul A'.toOver.hom.appTop.hom, mul_comm invG]
  rw [hstep]
  split_ifs with heq
  · subst heq
    rw [mul_inv_cancel]
    have h1 : invG * ∑ y : G, (((1 : G →* Subgroup.zpowers ζ) y : Γ(S', ⊤)ˣ) : Γ(S', ⊤)) = 1 := by
      simp only [MonoidHom.one_apply, OneMemClass.coe_one, Units.val_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, invG]
      exact (congrArg ((hGu.unit⁻¹ : Γ(S', ⊤)ˣ).val * ·) hGu.unit_spec.symm).trans hGu.unit.inv_val
    rw [h1, map_one, globalSectionsSmul_one, Category.id_comp]
  · have hne : χ₁ * χ₂⁻¹ ≠ 1 := fun h ↦ heq (mul_inv_eq_one.mp h)
    rw [sum_char_eval_eq_zero hℓ hℓu hs hζ hne, mul_zero, map_zero, globalSectionsSmul_zero, Limits.zero_comp]

lemma torsorIdempotent_sum (ℓ s : ℕ) {g : ℕ} [Nontrivial Γ(S', ⊤)]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    [Fintype (torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ)] :
    ∑ χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ,
        torsorIdempotent A' ℓ s hℓu hGcard χ = 𝟙 _ := by
  classical
  let G := torsionSections A' (ℓ ^ s)
  let _ : CommGroup G := { G.toGroup with mul_comm := fun a b ↦ Subtype.ext (mul_comm a.1 b.1) }
  let ℰ := (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules)
  have hGu : IsUnit ((Fintype.card G : ℕ) : Γ(S', ⊤)) := by
    rw [hGcard]; push_cast; exact (hℓu.pow s).pow (2 * g)
  let invG : Γ(S', ⊤) := (hGu.unit⁻¹ : Γ(S', ⊤)ˣ)
  have hexp : ∀ y : G, y ^ (ℓ ^ s) = 1 := fun y ↦ Subtype.ext y.2
  have hcard_dual : Fintype.card (G →* Subgroup.zpowers ζ) = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using
      (card_and_sep_monoidHom_zpowers hℓ hℓu hs hζ hexp).1
  unfold torsorIdempotent
  rw [← Preadditive.comp_sum, Finset.sum_comm]
  have hsum_smul : ∀ (t : Finset (G →* Subgroup.zpowers ζ))
      (c : (G →* Subgroup.zpowers ζ) → Γ(A'.toScheme, ⊤)),
      ∑ χ ∈ t, ℰ.globalSectionsSmul (c χ) = ℰ.globalSectionsSmul (∑ χ ∈ t, c χ) := fun t c ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, globalSectionsSmul_add]
  have hinner (y : G) :
      ∑ χ : G →* Subgroup.zpowers ζ,
        ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((χ y⁻¹ : Γ(S', ⊤)ˣ) : Γ(S', ⊤))) ≫
          torsorAction A' (ℓ ^ s) y =
      if y = 1 then ℰ.globalSectionsSmul (A'.toOver.hom.appTop ((Fintype.card G : ℕ) : Γ(S', ⊤)))
      else 0 := by
    rw [← Preadditive.sum_comp, hsum_smul, ← map_sum A'.toOver.hom.appTop.hom]
    split_ifs with hy
    · subst hy
      rw [torsorAction_one, Category.comp_id]
      simp only [inv_one, map_one, OneMemClass.coe_one, Units.val_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, hcard_dual]
    · have hyi : y⁻¹ ≠ 1 := inv_ne_one.mpr hy
      rw [sum_eval_char_eq_zero hℓ hℓu hs hζ hexp hyi, map_zero, globalSectionsSmul_zero, Limits.zero_comp]
  rw [Finset.sum_congr rfl fun y _ ↦ hinner y]
  rw [Finset.sum_ite_eq' Finset.univ (1 : G), ite_eq_left (Finset.mem_univ _),
    ← globalSectionsSmul_mul, ← map_mul A'.toOver.hom.appTop.hom]
  have h1 : ((Fintype.card G : ℕ) : Γ(S', ⊤)) * invG = 1 :=
    (congrArg (· * (hGu.unit⁻¹ : Γ(S', ⊤)ˣ).val) hGu.unit_spec.symm).trans hGu.unit.val_inv
  rw [h1, map_one, globalSectionsSmul_one]

/-- The `χ`-eigenbundle `ℒ_χ := image (e_χ)` as a `FiniteLocallyFreeSheaf A'.toScheme`. -/
def torsorEigenbundle (ℓ s : ℕ) {g : ℕ} [Nontrivial Γ(S', ⊤)]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    (χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ) :
    FiniteLocallyFreeSheaf A'.toScheme :=
  have hℓs : IsUnit ((ℓ ^ s : ℕ) : Γ(S', ⊤)) := by push_cast; exact hℓu.pow s
  have : IsFinite (mulByOver A' (ℓ ^ s)).left := isFinite_mulByOver A' hℓs
  have : Flat (mulByOver A' (ℓ ^ s)).left := flat_mulByOver A' hℓs
  have : LocallyOfFinitePresentation (mulByOver A' (ℓ ^ s)).left := by
    have := etale_mulByOver A' hℓs; infer_instance
  let E_flf : FiniteLocallyFreeSheaf A'.toScheme :=
    ⟨(Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules),
      FiniteLocallyFreeSheaf.pushforward_obj_obj (mulByOver A' (ℓ ^ s)).left
        (𝟙_ (FiniteLocallyFreeSheaf A'.toScheme)) ▸
        ((FiniteLocallyFreeSheaf.pushforward (mulByOver A' (ℓ ^ s)).left).obj
          (𝟙_ (FiniteLocallyFreeSheaf A'.toScheme))).property⟩
  have hidem : torsorIdempotent A' ℓ s hℓu hGcard χ ≫ torsorIdempotent A' ℓ s hℓu hGcard χ =
      torsorIdempotent A' ℓ s hℓu hGcard χ := by
    simpa using torsorIdempotent_comp_torsorIdempotent A' ℓ s hℓ hℓu hs hζ hGcard χ χ
  ⟨image (torsorIdempotent A' ℓ s hℓu hGcard χ),
    (isFiniteLocallyFree_image_idempotent E_flf (torsorIdempotent A' ℓ s hℓu hGcard χ) hidem).1⟩

/-- Direct-sum decomposition `[ℓ^s]_* 𝒪_{A'} ≅ ⨁_χ ℒ_χ`. -/
def torsorDecompIso (ℓ s : ℕ) {g : ℕ} [Nontrivial Γ(S', ⊤)]
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S', ⊤))) (hs : 1 ≤ s) {ζ : Γ(S', ⊤)ˣ}
    (hζ : eval (ζ : Γ(S', ⊤)) (cyclotomic (ℓ ^ s) Γ(S', ⊤)) = 0)
    [Fintype (torsionSections A' (ℓ ^ s))]
    (hGcard : Fintype.card (torsionSections A' (ℓ ^ s)) = (ℓ ^ s) ^ (2 * g))
    [Fintype (torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ)] :
    (Scheme.Modules.pushforward (mulByOver A' (ℓ ^ s)).left).obj (𝟙_ A'.toScheme.Modules) ≅
      ⨁ (fun χ : torsionSections A' (ℓ ^ s) →* Subgroup.zpowers ζ ↦
        (torsorEigenbundle A' ℓ s hℓ hℓu hs hζ hGcard χ).obj) :=
  biproductIso_of_orthogonalIdempotents _
    (torsorIdempotent A' ℓ s hℓu hGcard)
    (fun χ ↦ by simpa using torsorIdempotent_comp_torsorIdempotent A' ℓ s hℓ hℓu hs hζ hGcard χ χ)
    (fun χ₁ χ₂ hne ↦ by
      simpa [hne] using torsorIdempotent_comp_torsorIdempotent A' ℓ s hℓ hℓu hs hζ hGcard χ₁ χ₂)
    (torsorIdempotent_sum A' ℓ s hℓ hℓu hs hζ hGcard)

end TorsorAction

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
