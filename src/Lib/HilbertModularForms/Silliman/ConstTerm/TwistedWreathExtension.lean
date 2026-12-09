module

public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Tactic.Lemma

/-!
# Twisted Wreath Group Extensions and Induced Coproduct Scheme Actions

Given a finite group `D`, a subgroup `D₀ ≤ D`, and a surjective homomorphism `π : G₀ ↠ D₀` with
kernel `H`, constructs:
1. `TwistedWreathExt π`: the finite group extension `1 → (Q → H) → TwistedWreathExt π → D → 1`
   (where `Q := D ⧸ D₀`), with canonical quotient isomorphism `TwistedWreathExt π ⧸ ker ≃* D`
   (even when `π : G₀ ↠ D₀` does not split).
2. `OrbitFiberProd`: the fiber product of finitely many surjective extensions `p_i : G_i ↠ D`
   over `D` (combining all `Cl⁺(F)²`-orbits in `Cl⁺(F)` into a single finite group `G`
   with `H₁ ◁ G` and `G ⧸ H₁ ≃* NarrowRayClassGroup 𝔫`).
3. `twistedWreathCoprodAction` and `orbitFiberProdCoprodAction`: induced `S`-scheme automorphism
   group actions on finite coproducts `∐` of `S`-schemes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-! ### 1. Twisted Wreath Extension `1 → (Q → H) → G → D → 1` -/

section TwistedWreath

variable {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}

/-- Chosen coset representative `s : D ⧸ D₀ → D` via `Quotient.out`. -/
def cosetSec (D₀ : Subgroup D) (q : D ⧸ D₀) : D := Quotient.out q

@[simp]
lemma mk_cosetSec (D₀ : Subgroup D) (q : D ⧸ D₀) :
    (QuotientGroup.mk (s := D₀) (cosetSec D₀ q)) = q := Quotient.out_eq q

/-- Exact `D₀`-valued Schreier cocycle `c(d, q) := s(d • q)⁻¹ * d * s(q) ∈ D₀`. -/
def schreierCocycle (D₀ : Subgroup D) (d : D) (q : D ⧸ D₀) : D₀ :=
  ⟨(cosetSec D₀ (d • q))⁻¹ * d * cosetSec D₀ q, by
    rw [mul_assoc, ← QuotientGroup.eq]
    change QuotientGroup.mk (s := D₀) (cosetSec D₀ (d • q)) =
      QuotientGroup.mk (s := D₀) (d * cosetSec D₀ q)
    rw [mk_cosetSec]
    change d • q = d • QuotientGroup.mk (s := D₀) (cosetSec D₀ q)
    rw [mk_cosetSec]⟩

lemma schreierCocycle_one (D₀ : Subgroup D) (q : D ⧸ D₀) :
    schreierCocycle D₀ 1 q = 1 := by
  apply Subtype.ext
  change (cosetSec D₀ ((1 : D) • q))⁻¹ * 1 * cosetSec D₀ q = 1
  rw [one_smul, mul_one, inv_mul_cancel]

lemma schreierCocycle_mul (D₀ : Subgroup D) (d₁ d₂ : D) (q : D ⧸ D₀) :
    schreierCocycle D₀ (d₁ * d₂) q =
      schreierCocycle D₀ d₁ (d₂ • q) * schreierCocycle D₀ d₂ q := by
  apply Subtype.ext
  change (cosetSec D₀ ((d₁ * d₂) • q))⁻¹ * (d₁ * d₂) * cosetSec D₀ q =
    ((cosetSec D₀ (d₁ • (d₂ • q)))⁻¹ * d₁ * cosetSec D₀ (d₂ • q)) *
      ((cosetSec D₀ (d₂ • q))⁻¹ * d₂ * cosetSec D₀ q)
  rw [mul_smul]
  group

lemma schreierCocycle_inv (D₀ : Subgroup D) (d : D) (q : D ⧸ D₀) :
    schreierCocycle D₀ d⁻¹ q = (schreierCocycle D₀ d (d⁻¹ • q))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← schreierCocycle_mul, mul_inv_cancel, schreierCocycle_one]

/-- Twisted wreath extension `{(f, d) ∈ ((D ⧸ D₀) → G₀) × D | ∀ q, π (f q) = c(d, q)}`. -/
def TwistedWreathExt (π : G₀ →* D₀) : Type :=
  { p : ((D ⧸ D₀) → G₀) × D // ∀ q : D ⧸ D₀, π (p.1 q) = schreierCocycle D₀ p.2 q }

namespace TwistedWreathExt

variable {π : G₀ →* D₀}

instance : One (TwistedWreathExt π) where
  one := ⟨(fun _ ↦ 1, 1), fun q ↦ by rw [map_one, schreierCocycle_one]⟩

instance : Mul (TwistedWreathExt π) where
  mul x y :=
    ⟨(fun q ↦ x.1.1 (y.1.2 • q) * y.1.1 q, x.1.2 * y.1.2), fun q ↦ by
      rw [map_mul, x.2 (y.1.2 • q), y.2 q, schreierCocycle_mul]⟩

instance : Inv (TwistedWreathExt π) where
  inv x :=
    ⟨(fun q ↦ (x.1.1 (x.1.2⁻¹ • q))⁻¹, x.1.2⁻¹), fun q ↦ by
      rw [map_inv, x.2 (x.1.2⁻¹ • q), schreierCocycle_inv]⟩

instance : Group (TwistedWreathExt π) where
  mul_assoc x y z := Subtype.ext <| Prod.ext
    (funext fun q ↦ by
      change (x.1.1 (y.1.2 • (z.1.2 • q)) * y.1.1 (z.1.2 • q)) * z.1.1 q =
        x.1.1 ((y.1.2 * z.1.2) • q) * (y.1.1 (z.1.2 • q) * z.1.1 q)
      rw [mul_smul, mul_assoc])
    (mul_assoc x.1.2 y.1.2 z.1.2)
  one_mul x := Subtype.ext <| Prod.ext
    (funext fun q ↦ by change 1 * x.1.1 q = x.1.1 q; rw [one_mul])
    (one_mul x.1.2)
  mul_one x := Subtype.ext <| Prod.ext
    (funext fun q ↦ by change x.1.1 ((1 : D) • q) * 1 = x.1.1 q; rw [one_smul, mul_one])
    (mul_one x.1.2)
  inv_mul_cancel x := Subtype.ext <| Prod.ext
    (funext fun q ↦ by
      change (x.1.1 (x.1.2⁻¹ • (x.1.2 • q)))⁻¹ * x.1.1 q = 1
      rw [inv_smul_smul, inv_mul_cancel])
    (inv_mul_cancel x.1.2)

instance [Fintype D] [Fintype G₀] [DecidableEq D] [DecidableEq G₀]
    [DecidablePred (· ∈ D₀)] : Fintype (TwistedWreathExt π) := by
  classical exact Subtype.fintype _

instance [Fintype D] [DecidableEq D] [DecidableEq G₀] [DecidablePred (· ∈ D₀)] :
    DecidableEq (TwistedWreathExt π) := by
  classical exact inferInstance

/-- Canonical projection `TwistedWreathExt π →* D`. -/
def proj (π : G₀ →* D₀) : TwistedWreathExt π →* D where
  toFun x := x.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Surjectivity of `proj : TwistedWreathExt π →* D` whenever `π : G₀ →* D₀` is surjective. -/
theorem proj_surjective (hπ : Function.Surjective π) : Function.Surjective (proj π) := by
  intro d
  choose f hf using fun q : D ⧸ D₀ ↦ hπ (schreierCocycle D₀ d q)
  exact ⟨⟨(f, d), hf⟩, rfl⟩

/-- Quotient of `TwistedWreathExt π` by `ker (proj π)` is canonically isomorphic to `D`. -/
def quotKerEquiv (hπ : Function.Surjective π) :
    TwistedWreathExt π ⧸ (proj π).ker ≃* D :=
  QuotientGroup.quotientKerEquivOfSurjective (proj π) (proj_surjective hπ)

end TwistedWreathExt

end TwistedWreath

/-! ### 2. Finite Fiber Product of Surjective Extensions Over `D` -/

section OrbitFiberProd

variable {ι D : Type} [Group D] {G : ι → Type} [∀ i, Group (G i)]

/-- Fiber product of extensions `p_i : G i →* D` over `D`. -/
def OrbitFiberProd (p : ∀ i, G i →* D) : Type :=
  { g : ∀ i, G i // ∀ i j, p i (g i) = p j (g j) }

namespace OrbitFiberProd

variable {p : ∀ i, G i →* D}

instance : One (OrbitFiberProd p) where
  one := ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩

instance : Mul (OrbitFiberProd p) where
  mul x y := ⟨fun i ↦ x.1 i * y.1 i, fun i j ↦ by rw [map_mul, map_mul, x.2 i j, y.2 i j]⟩

instance : Inv (OrbitFiberProd p) where
  inv x := ⟨fun i ↦ (x.1 i)⁻¹, fun i j ↦ by rw [map_inv, map_inv, x.2 i j]⟩

instance : Group (OrbitFiberProd p) where
  mul_assoc _ _ _ := Subtype.ext <| funext fun _ ↦ mul_assoc _ _ _
  one_mul _ := Subtype.ext <| funext fun _ ↦ one_mul _
  mul_one _ := Subtype.ext <| funext fun _ ↦ mul_one _
  inv_mul_cancel _ := Subtype.ext <| funext fun _ ↦ inv_mul_cancel _

instance [Fintype ι] [∀ i, Fintype (G i)] [DecidableEq D] : Fintype (OrbitFiberProd p) := by
  classical exact Subtype.fintype _

instance [Fintype ι] [∀ i, DecidableEq (G i)] : DecidableEq (OrbitFiberProd p) := by
  classical exact inferInstance

/-- Projection to the `i`-th factor `OrbitFiberProd p →* G i`. -/
def factor (p : ∀ i, G i →* D) (i : ι) : OrbitFiberProd p →* G i where
  toFun x := x.1 i
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Common projection `OrbitFiberProd p →* D` (using any basepoint `i₀ : ι`). -/
def proj (p : ∀ i, G i →* D) (i₀ : ι) : OrbitFiberProd p →* D :=
  (p i₀).comp (factor p i₀)

lemma proj_eq (p : ∀ i, G i →* D) (i₀ i : ι) (x : OrbitFiberProd p) :
    proj p i₀ x = p i (x.1 i) := x.2 i₀ i

theorem proj_surjective (p : ∀ i, G i →* D) (i₀ : ι)
    (hp : ∀ i, Function.Surjective (p i)) : Function.Surjective (proj p i₀) := by
  intro d
  choose g hg using fun i ↦ hp i d
  exact ⟨⟨g, fun i j ↦ (hg i).trans (hg j).symm⟩, hg i₀⟩

/-- Canonical quotient isomorphism `OrbitFiberProd p ⧸ ker (proj p i₀) ≃* D`. -/
def quotKerEquiv (p : ∀ i, G i →* D) (i₀ : ι)
    (hp : ∀ i, Function.Surjective (p i)) :
    OrbitFiberProd p ⧸ (proj p i₀).ker ≃* D :=
  QuotientGroup.quotientKerEquivOfSurjective (proj p i₀) (proj_surjective p i₀ hp)

end OrbitFiberProd

end OrbitFiberProd

/-! ### 3. Induced Coproduct Scheme Automorphism Actions -/

section CoproductSchemeActions

/-- Induced `TwistedWreathExt π` morphism on `∐ fun _ : D ⧸ D₀ ↦ Y₀` over `S`. -/
def twistedWreathCoprodHom {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}
    {π : G₀ →* D₀} {Y₀ : Scheme.{0}} [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)]
    (σ₀ : G₀ →* Aut Y₀) (x : TwistedWreathExt π) :
    (∐ fun _ : D ⧸ D₀ ↦ Y₀) ⟶ (∐ fun _ : D ⧸ D₀ ↦ Y₀) :=
  Sigma.desc fun q ↦ (σ₀ (x.1.1 q)).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) (x.1.2 • q)

lemma twistedWreathCoprodHom_one {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}
    {π : G₀ →* D₀} {Y₀ : Scheme.{0}} [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)]
    (σ₀ : G₀ →* Aut Y₀) :
    twistedWreathCoprodHom (π := π) σ₀ 1 = 𝟙 _ := by
  apply Sigma.hom_ext; intro q
  dsimp [twistedWreathCoprodHom]
  rw [colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id]
  change (σ₀ 1).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) ((1 : D) • q) = _
  rw [map_one, one_smul]; exact Category.id_comp _

lemma twistedWreathCoprodHom_mul {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}
    {π : G₀ →* D₀} {Y₀ : Scheme.{0}} [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)]
    (σ₀ : G₀ →* Aut Y₀) (x y : TwistedWreathExt π) :
    twistedWreathCoprodHom (π := π) σ₀ (x * y) =
      twistedWreathCoprodHom (π := π) σ₀ y ≫ twistedWreathCoprodHom (π := π) σ₀ x := by
  apply Sigma.hom_ext; intro q
  dsimp [twistedWreathCoprodHom]
  rw [colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc,
    colimit.ι_desc, Cofan.mk_ι_app]
  change (σ₀ (x.1.1 (y.1.2 • q) * y.1.1 q)).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀)
      ((x.1.2 * y.1.2) • q) =
    (σ₀ (y.1.1 q)).asIso.hom ≫ (σ₀ (x.1.1 (y.1.2 • q))).asIso.hom ≫
      Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) (x.1.2 • (y.1.2 • q))
  rw [map_mul, mul_smul]
  change ((σ₀ (y.1.1 q)).asIso.hom ≫ (σ₀ (x.1.1 (y.1.2 • q))).asIso.hom) ≫ _ = _
  rw [Category.assoc]

/-- Left-action homomorphism `TwistedWreathExt π →* Aut (∐ fun _ : D ⧸ D₀ ↦ Y₀)` (note that
multiplication in `Aut Y` is reversed composition `(a * b).asIso.hom = b.asIso.hom ≫ a.asIso.hom`). -/
def twistedWreathCoprodAction {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}
    {π : G₀ →* D₀} {Y₀ : Scheme.{0}} [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)]
    (σ₀ : G₀ →* Aut Y₀) :
    TwistedWreathExt π →* Aut (∐ fun _ : D ⧸ D₀ ↦ Y₀) where
  toFun x :=
    ⟨{ hom := twistedWreathCoprodHom (π := π) σ₀ x
       inv := twistedWreathCoprodHom (π := π) σ₀ x⁻¹
       hom_inv_id := by
         rw [← twistedWreathCoprodHom_mul, inv_mul_cancel, twistedWreathCoprodHom_one]
       inv_hom_id := by
         rw [← twistedWreathCoprodHom_mul, mul_inv_cancel, twistedWreathCoprodHom_one] }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext
    exact twistedWreathCoprodHom_one (π := π) σ₀
  map_mul' x y := by
    apply Aut.ext; apply Iso.ext
    exact twistedWreathCoprodHom_mul (π := π) σ₀ x y

theorem twistedWreathCoprodAction_over {D G₀ : Type} [Group D] [Group G₀] {D₀ : Subgroup D}
    {π : G₀ →* D₀} {Y₀ S : Scheme.{0}} [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)]
    (s₀ : Y₀ ⟶ S) (σ₀ : G₀ →* Aut Y₀) (hσ₀ : ∀ g, (σ₀ g).asIso.hom ≫ s₀ = s₀)
    (x : TwistedWreathExt π) :
    (twistedWreathCoprodAction (π := π) σ₀ x).asIso.hom ≫ Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀) =
      Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀) := by
  apply Sigma.hom_ext; intro q
  change Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) q ≫
      Sigma.desc (fun q' ↦ (σ₀ (x.1.1 q')).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) (x.1.2 • q')) ≫
      Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀) =
    Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) q ≫ Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀)
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
    colimit.ι_desc, Cofan.mk_ι_app, hσ₀]

/-- Induced `OrbitFiberProd p` automorphism action on `∐ Y` over `S`. -/
def orbitFiberProdCoprodAction {ι D : Type} [Group D] {G : ι → Type} [∀ i, Group (G i)]
    {p : ∀ i, G i →* D} {Y : ι → Scheme.{0}} [HasCoproduct Y]
    (σ : ∀ i, G i →* Aut (Y i)) :
    OrbitFiberProd p →* Aut (∐ Y) where
  toFun x :=
    ⟨{ hom := Sigma.desc fun i ↦ (σ i (x.1 i)).asIso.hom ≫ Sigma.ι Y i
       inv := Sigma.desc fun i ↦ (σ i (x.1 i)).asIso.inv ≫ Sigma.ι Y i
       hom_inv_id := by
         apply Sigma.hom_ext; intro i
         rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
           Iso.hom_inv_id_assoc, Category.comp_id]
       inv_hom_id := by
         apply Sigma.hom_ext; intro i
         rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
           Iso.inv_hom_id_assoc, Category.comp_id] }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext
    apply Sigma.hom_ext; intro i
    change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j 1).asIso.hom ≫ Sigma.ι Y j) =
      Sigma.ι Y i ≫ 𝟙 _
    rw [colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id, map_one]
    exact Category.id_comp _
  map_mul' x y := by
    apply Aut.ext; apply Iso.ext
    apply Sigma.hom_ext; intro i
    change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j (x.1 j * y.1 j)).asIso.hom ≫ Sigma.ι Y j) =
      Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j (y.1 j)).asIso.hom ≫ Sigma.ι Y j) ≫
        Sigma.desc (fun j ↦ (σ j (x.1 j)).asIso.hom ≫ Sigma.ι Y j)
    rw [colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc,
      colimit.ι_desc, Cofan.mk_ι_app, map_mul]
    change ((σ i (y.1 i)).asIso.hom ≫ (σ i (x.1 i)).asIso.hom) ≫ Sigma.ι Y i = _
    rw [Category.assoc]

theorem orbitFiberProdCoprodAction_over {ι D : Type} [Group D] {G : ι → Type} [∀ i, Group (G i)]
    {p : ∀ i, G i →* D} {Y : ι → Scheme.{0}} {S : Scheme.{0}} [HasCoproduct Y]
    (s : ∀ i, Y i ⟶ S) (σ : ∀ i, G i →* Aut (Y i)) (hσ : ∀ i g, (σ i g).asIso.hom ≫ s i = s i)
    (x : OrbitFiberProd p) :
    (orbitFiberProdCoprodAction (p := p) σ x).asIso.hom ≫ Sigma.desc s = Sigma.desc s := by
  apply Sigma.hom_ext; intro i
  change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j (x.1 j)).asIso.hom ≫ Sigma.ι Y j) ≫ Sigma.desc s =
    Sigma.ι Y i ≫ Sigma.desc s
  rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app]
  exact hσ i (x.1 i)

end CoproductSchemeActions

end Lib.HilbertModularForms.Silliman.ConstTerm
