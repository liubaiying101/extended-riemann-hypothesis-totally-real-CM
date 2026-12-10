module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

/-!
# Stalk Helpers for Determinant Multiplicativity

1. `hom_eq_zero_of_stalkMapCommRing_eq_zero` and `epi_of_forall_surjective_stalkMapCommRing`:
   stalk criteria for zero morphisms and epimorphisms of sheaves of modules.
2. `exteriorPowerMul_stalk_ιMulti`: the stalk of `SheafOfModules.exteriorPowerMul M n r` sends
   `ιMulti n v ⊗ₜ ιMulti r w` to `ιMulti (n + r) (Fin.append v w)`.
3. `stalk_shortExact_of_shortExact`: a `ShortComplex.ShortExact` sequence of `𝒪_S`-modules
   induces a short exact sequence of `𝒪_{S, x}`-modules on every stalk `x : S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TopCat.Presheaf TauCeti

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma stalkMapCommRing_zero {X : TopCat.{0}} {R : TopCat.Sheaf CommRingCat.{0} X}
    {M N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)} (x : X) :
    PresheafOfModules.stalkMapCommRing (S := R.obj) x (0 : M ⟶ N).val = 0 := by
  ext t
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf t
  exact (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x (0 : M ⟶ N).val U hxU s).trans
    (map_zero (germ N.val.presheaf U x hxU).hom)

lemma hom_eq_zero_of_stalkMapCommRing_eq_zero {X : TopCat.{0}}
    {R : TopCat.Sheaf CommRingCat.{0} X}
    {M N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : M ⟶ N)
    (h : ∀ x : X, PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val = 0) :
    φ = 0 := by
  ext ⟨U⟩ m
  let Nsh : TopCat.Sheaf AddCommGrpCat.{0} X := ⟨N.val.presheaf, N.isSheaf⟩
  refine TopCat.Presheaf.section_ext Nsh U _ _ fun x hx ↦ ?_
  change germ N.val.presheaf U x hx ((φ.val.app (op U)) m) = germ N.val.presheaf U x hx 0
  have h1 := PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x φ.val U hx m
  rw [h x] at h1
  exact h1.symm.trans (map_zero (germ N.val.presheaf U x hx).hom).symm

lemma epi_of_forall_surjective_stalkMapCommRing {X : TopCat.{0}}
    {R : TopCat.Sheaf CommRingCat.{0} X}
    {M N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)} (φ : M ⟶ N)
    (h : ∀ x : X, Function.Surjective
      (PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val)) :
    Epi φ := by
  constructor
  intro Z g₁ g₂ heq
  rw [← sub_eq_zero]
  refine hom_eq_zero_of_stalkMapCommRing_eq_zero (g₁ - g₂) fun x ↦ ?_
  ext t
  obtain ⟨s, rfl⟩ := h x t
  change ((PresheafOfModules.stalkMapCommRing (S := R.obj) x (g₁ - g₂).val).comp
    (PresheafOfModules.stalkMapCommRing (S := R.obj) x φ.val)) s = 0
  rw [← PresheafOfModules.stalkMapCommRing_comp]
  have hsub : φ ≫ (g₁ - g₂) = 0 := by rw [Preadditive.comp_sub, heq, sub_self]
  change PresheafOfModules.stalkMapCommRing (S := R.obj) x (φ ≫ (g₁ - g₂)).val s = 0
  rw [hsub, stalkMapCommRing_zero]
  rfl

private lemma unit_tensor_comp_forget_μ_comp_map_μ {X : TopCat.{0}}
    {R : TopCat.Sheaf CommRingCat.{0} X}
    (P₁ P₂ : PresheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R).obj) :
    let R' := TauCeti.SheafOfModules.ringCatSheaf R
    let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
    let F := PresheafOfModules.sheafification.{0} (𝟙 R'.obj)
    let G := SheafOfModules.forget R'
    (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
      Functor.LaxMonoidal.μ G (F.obj P₁) (F.obj P₂) ≫
      G.map (Functor.LaxMonoidal.μ F P₁ P₂) =
      adj.unit.app (P₁ ⊗ P₂) := by
  intro R' adj F G
  have h1 := TauCeti.SheafOfModules.forget_μ_comp_map (R := R) (Functor.LaxMonoidal.μ F P₁ P₂)
  have h2 := adj.homEquiv_naturality_left (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂)
    (((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv ≫ Functor.LaxMonoidal.μ F P₁ P₂)
  have hinner : F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
      ((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv ≫
      Functor.LaxMonoidal.μ F P₁ P₂ = 𝟙 (F.obj (P₁ ⊗ P₂)) := by
    have hδ : F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
        Functor.OplaxMonoidal.δ F (F.obj P₁).val (F.obj P₂).val =
        Functor.OplaxMonoidal.δ F P₁ P₂ ≫
          (F.map (adj.unit.app P₁) ⊗ₘ F.map (adj.unit.app P₂)) :=
      (Functor.OplaxMonoidal.δ_natural F (adj.unit.app P₁) (adj.unit.app P₂)).symm
    have hl (P : PresheafOfModules.{0} R'.obj) :
        F.map (adj.unit.app P) ≫ (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P)).hom =
          𝟙 (F.obj P) :=
      (congrArg (F.map (adj.unit.app P) ≫ ·)
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app R (F.obj P)).symm).trans
        (adj.left_triangle_components P)
    have htri : (F.map (adj.unit.app P₁) ⊗ₘ F.map (adj.unit.app P₂)) ≫
        ((TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₁)).hom ⊗ₘ
          (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₂)).hom) =
        𝟙 (F.obj P₁ ⊗ F.obj P₂) :=
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans (by
        rw [hl P₁, hl P₂]; exact id_tensorHom_id (F.obj P₁) (F.obj P₂))
    have hstep1 : F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
        ((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv =
        Functor.OplaxMonoidal.δ F P₁ P₂ := by
      rw [SheafOfModules.tensorUnderlyingIso_inv]
      calc F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
            (Functor.OplaxMonoidal.δ F (F.obj P₁).val (F.obj P₂).val ≫
              ((TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₁)).hom ⊗ₘ
                (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₂)).hom))
          = (F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
              Functor.OplaxMonoidal.δ F (F.obj P₁).val (F.obj P₂).val) ≫
              ((TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₁)).hom ⊗ₘ
                (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₂)).hom) :=
              (Category.assoc _ _ _).symm
        _ = (Functor.OplaxMonoidal.δ F P₁ P₂ ≫
              (F.map (adj.unit.app P₁) ⊗ₘ F.map (adj.unit.app P₂))) ≫
              ((TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₁)).hom ⊗ₘ
                (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₂)).hom) :=
              congrArg (· ≫ _) hδ
        _ = Functor.OplaxMonoidal.δ F P₁ P₂ ≫
              ((F.map (adj.unit.app P₁) ⊗ₘ F.map (adj.unit.app P₂)) ≫
                ((TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₁)).hom ⊗ₘ
                  (TauCeti.SheafOfModules.sheafificationIso R' (F.obj P₂)).hom)) :=
              Category.assoc _ _ _
        _ = Functor.OplaxMonoidal.δ F P₁ P₂ := by rw [htri, Category.comp_id]
    calc F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          ((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv ≫ Functor.LaxMonoidal.μ F P₁ P₂
        = (F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
            ((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv) ≫ Functor.LaxMonoidal.μ F P₁ P₂ :=
            (Category.assoc _ _ _).symm
      _ = Functor.OplaxMonoidal.δ F P₁ P₂ ≫ Functor.LaxMonoidal.μ F P₁ P₂ := by rw [hstep1]
      _ = 𝟙 (F.obj (P₁ ⊗ P₂)) := Functor.Monoidal.δ_μ F P₁ P₂
  calc (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
        Functor.LaxMonoidal.μ G (F.obj P₁) (F.obj P₂) ≫
        G.map (Functor.LaxMonoidal.μ F P₁ P₂)
      = (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          adj.homEquiv _ _ (((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv ≫
            Functor.LaxMonoidal.μ F P₁ P₂) := congrArg (_ ≫ ·) h1
    _ = adj.homEquiv _ _ (F.map (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          ((F.obj P₁).tensorUnderlyingIso (F.obj P₂)).inv ≫
          Functor.LaxMonoidal.μ F P₁ P₂) := h2.symm
    _ = adj.homEquiv _ _ (𝟙 (F.obj (P₁ ⊗ P₂))) := congrArg (adj.homEquiv _ _) hinner
    _ = adj.unit.app (P₁ ⊗ P₂) := Adjunction.homEquiv_id _ _

private lemma exteriorPowerMul_app_mk {X : TopCat.{0}} {R : TopCat.Sheaf CommRingCat.{0} X}
    (M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)) (n r : ℕ)
    (U : Opens X) (v : Fin n → M.val.obj (op U)) (w : Fin r → M.val.obj (op U)) :
    (SheafOfModules.exteriorPowerMul M n r).val.app (op U)
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) _ _).app
        (op U) (M.exteriorPowerMk (R := R) (op U) v ⊗ₜ[R.obj.obj (op U)]
          M.exteriorPowerMk (R := R) (op U) w)) =
      M.exteriorPowerMk (R := R) (op U) (Fin.append v w) := by
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction R
  let F := PresheafOfModules.sheafification.{0} (𝟙 R'.obj)
  let G := SheafOfModules.forget R'
  let P₁ := (PresheafOfModulesOfCommRing.exteriorPower n).obj M.val
  let P₂ := (PresheafOfModulesOfCommRing.exteriorPower r).obj M.val
  let P₁₂ := (PresheafOfModulesOfCommRing.exteriorPower (n + r)).obj M.val
  let m : P₁ ⊗ P₂ ⟶ P₁₂ := PresheafOfModulesOfCommRing.exteriorPowerMul M.val n r
  let e₁ := SheafOfModules.exteriorPowerIso (R := R) n M
  let e₂ := SheafOfModules.exteriorPowerIso (R := R) r M
  let e₁₂ := SheafOfModules.exteriorPowerIso (R := R) (n + r) M
  have hmor : (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
      (G.map e₁.inv ⊗ₘ G.map e₂.inv) ≫ Functor.LaxMonoidal.μ G _ _ ≫
      G.map (SheafOfModules.exteriorPowerMul M n r) =
      m ≫ adj.unit.app P₁₂ ≫ G.map e₁₂.inv := by
    calc (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          (G.map e₁.inv ⊗ₘ G.map e₂.inv) ≫ Functor.LaxMonoidal.μ G _ _ ≫
          G.map (SheafOfModules.exteriorPowerMul M n r)
        = (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          Functor.LaxMonoidal.μ G (F.obj P₁) (F.obj P₂) ≫
          G.map ((e₁.inv ⊗ₘ e₂.inv) ≫ SheafOfModules.exteriorPowerMul M n r) := by
            rw [← Category.assoc, ← Category.assoc, Category.assoc (adj.unit.app P₁ ⊗ₘ _),
              Functor.LaxMonoidal.μ_natural G e₁.inv e₂.inv, Category.assoc, Category.assoc,
              ← G.map_comp]
      _ = (adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          Functor.LaxMonoidal.μ G (F.obj P₁) (F.obj P₂) ≫
          G.map (Functor.LaxMonoidal.μ F P₁ P₂ ≫ F.map m ≫ e₁₂.inv) := by
            congr 3
            rw [SheafOfModules.exteriorPowerMul_def]
            dsimp only [e₁, e₂, e₁₂, F, m]
            rw [← Category.assoc ((SheafOfModules.exteriorPowerIso n M).inv ⊗ₘ _),
              MonoidalCategory.tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
              tensorHom_id, id_whiskerRight, Category.id_comp]
      _ = ((adj.unit.app P₁ ⊗ₘ adj.unit.app P₂) ≫
          Functor.LaxMonoidal.μ G (F.obj P₁) (F.obj P₂) ≫
          G.map (Functor.LaxMonoidal.μ F P₁ P₂)) ≫ G.map (F.map m) ≫ G.map e₁₂.inv := by
            simp only [G.map_comp, Category.assoc]
      _ = adj.unit.app (P₁ ⊗ P₂) ≫ G.map (F.map m) ≫ G.map e₁₂.inv := by
            rw [unit_tensor_comp_forget_μ_comp_map_μ]
      _ = m ≫ adj.unit.app P₁₂ ≫ G.map e₁₂.inv := by
            rw [← Category.assoc]
            exact congrArg (· ≫ G.map e₁₂.inv) (adj.unit.naturality m).symm |>.trans
              (Category.assoc _ _ _)
  let mv : P₁.obj (op U) := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) v
  let mw : P₂.obj (op U) := ModuleCat.exteriorPower.mk
    (M := PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) w
  have happ := congrArg (fun k : P₁ ⊗ P₂ ⟶ ((SheafOfModules.exteriorPower R (n + r)).obj M).val ↦
    k.app (op U) (mv ⊗ₜ[R.obj.obj (op U)] mw)) hmor
  have hv : M.exteriorPowerMk (R := R) (op U) v =
      (G.map e₁.inv).app (op U) ((adj.unit.app P₁).app (op U) mv) := by
    rw [M.exteriorPowerMk_def (R := R) (op U) v,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl
  have hw : M.exteriorPowerMk (R := R) (op U) w =
      (G.map e₂.inv).app (op U) ((adj.unit.app P₂).app (op U) mw) := by
    rw [M.exteriorPowerMk_def (R := R) (op U) w,
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl
  have hvw : M.exteriorPowerMk (R := R) (op U) (Fin.append v w) =
      (G.map e₁₂.inv).app (op U) ((adj.unit.app P₁₂).app (op U) (m.app (op U)
        (mv ⊗ₜ[R.obj.obj (op U)] mw))) := by
    rw [M.exteriorPowerMk_def (R := R) (op U) (Fin.append v w),
      TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]
    congr 2
    dsimp only [m]
    rw [PresheafOfModulesOfCommRing.exteriorPowerMul_app]
    exact (ModuleCat.exteriorPower.mul_mk
      (PresheafOfModulesOfCommRing.obj (R := R.obj) M.val (op U)) v w).symm
  rw [hv, hw, hvw]
  exact happ

/-- The stalk of `SheafOfModules.exteriorPowerMul M n r` sends `ιMulti v ⊗ₜ ιMulti w` to
`ιMulti (Fin.append v w)`. -/
lemma exteriorPowerMul_stalk_ιMulti {X : TopCat.{0}} {R : TopCat.Sheaf CommRingCat.{0} X}
    (M : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)) (x : X) (n r : ℕ)
    (v : Fin n → ↑(stalk M.val.presheaf x)) (w : Fin r → ↑(stalk M.val.presheaf x)) :
    let R_x := ↑(stalk R.obj x)
    let e_n := M.exteriorPowerStalkEquiv (R := R) x n
    let e_r := M.exteriorPowerStalkEquiv (R := R) x r
    let e_nr := M.exteriorPowerStalkEquiv (R := R) x (n + r)
    let e_t := TauCeti.SheafOfModules.tensorStalkEquivMonoidal R
      ((SheafOfModules.exteriorPower R n).obj M)
      ((SheafOfModules.exteriorPower R r).obj M) x
    e_nr (PresheafOfModules.stalkMapCommRing (S := R.obj) x
      (SheafOfModules.exteriorPowerMul M n r).val
      (e_t.symm (e_n.symm (exteriorPower.ιMulti R_x n v) ⊗ₜ[R_x]
        e_r.symm (exteriorPower.ιMulti R_x r w)))) =
      exteriorPower.ιMulti R_x (n + r) (Fin.append v w) := by
  intro R_x e_n e_r e_nr e_t
  choose Uv hUv mv hmv using fun i : Fin n ↦ TopCat.Presheaf.exists_germ_eq M.val.presheaf (v i)
  choose Uw hUw mw hmw using fun j : Fin r ↦ TopCat.Presheaf.exists_germ_eq M.val.presheaf (w j)
  let U : Opens X := (Finset.univ.inf Uv) ⊓ (Finset.univ.inf Uw)
  have hx_inf {ι : Type} [Fintype ι] (F : ι → Opens X) (hF : ∀ i, x ∈ F i) :
      x ∈ Finset.univ.inf F := by
    classical
    suffices ∀ s : Finset ι, x ∈ s.inf F from this Finset.univ
    intro s
    refine Finset.induction_on s (by simp) fun a t _ ih ↦ ?_
    rw [Finset.inf_insert]; exact ⟨hF a, ih⟩
  have hxU : x ∈ U := ⟨hx_inf Uv hUv, hx_inf Uw hUw⟩
  let mvU (i : Fin n) : M.val.obj (op U) :=
    M.val.map (homOfLE ((inf_le_left).trans (Finset.inf_le (Finset.mem_univ i)))).op (mv i)
  let mwU (j : Fin r) : M.val.obj (op U) :=
    M.val.map (homOfLE ((inf_le_right).trans (Finset.inf_le (Finset.mem_univ j)))).op (mw j)
  have hvU : v = fun i ↦ germ M.val.presheaf U x hxU (mvU i) := by
    ext i; rw [← hmv i]; exact (germ_res_apply M.val.presheaf _ x hxU (mv i)).symm
  have hwU : w = fun j ↦ germ M.val.presheaf U x hxU (mwU j) := by
    ext j; rw [← hmw j]; exact (germ_res_apply M.val.presheaf _ x hxU (mw j)).symm
  rw [hvU, hwU]
  have h1 := M.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := R) x n U hxU mvU
  have h2 := M.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := R) x r U hxU mwU
  have h3 := TauCeti.SheafOfModules.tensorStalkEquivMonoidal_symm_tmul_germ R
    ((SheafOfModules.exteriorPower R n).obj M) ((SheafOfModules.exteriorPower R r).obj M) x U hxU
    (M.exteriorPowerMk (R := R) (op U) mvU) (M.exteriorPowerMk (R := R) (op U) mwU)
  have h4 := PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x
    (SheafOfModules.exteriorPowerMul M n r).val U hxU
    ((Functor.LaxMonoidal.μ (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) _ _).app
      (op U) (M.exteriorPowerMk (R := R) (op U) mvU ⊗ₜ[R.obj.obj (op U)]
        M.exteriorPowerMk (R := R) (op U) mwU))
  have h5 := M.exteriorPowerStalkEquiv_germ_mk (R := R) x (n + r) U hxU (Fin.append mvU mwU)
  have hstep : e_nr (PresheafOfModules.stalkMapCommRing (S := R.obj) x
      (SheafOfModules.exteriorPowerMul M n r).val
      (e_t.symm (e_n.symm (exteriorPower.ιMulti R_x n (fun i ↦ germ M.val.presheaf U x hxU (mvU i)))
        ⊗ₜ[R_x] e_r.symm (exteriorPower.ιMulti R_x r (fun j ↦ germ M.val.presheaf U x hxU (mwU j)))))) =
      exteriorPower.ιMulti R_x (n + r)
        (fun k ↦ germ M.val.presheaf U x hxU (Fin.append mvU mwU k)) := by
    have htm : e_n.symm (exteriorPower.ιMulti R_x n (fun i ↦ germ M.val.presheaf U x hxU (mvU i)))
        ⊗ₜ[R_x] e_r.symm (exteriorPower.ιMulti R_x r (fun j ↦ germ M.val.presheaf U x hxU (mwU j))) =
        germ ((SheafOfModules.exteriorPower R n).obj M).val.presheaf U x hxU
          (M.exteriorPowerMk (R := R) (op U) mvU) ⊗ₜ[R_x]
        germ ((SheafOfModules.exteriorPower R r).obj M).val.presheaf U x hxU
          (M.exteriorPowerMk (R := R) (op U) mwU) :=
      congrArg₂ (TensorProduct.tmul R_x) h1 h2
    exact (congrArg (fun t ↦ e_nr (PresheafOfModules.stalkMapCommRing (S := R.obj) x
      (SheafOfModules.exteriorPowerMul M n r).val (e_t.symm t))) htm).trans <|
    (congrArg (fun t ↦ e_nr (PresheafOfModules.stalkMapCommRing (S := R.obj) x
      (SheafOfModules.exteriorPowerMul M n r).val t)) h3).trans <|
    (congrArg e_nr h4).trans <|
    (congrArg (fun s ↦ e_nr (germ ((SheafOfModules.exteriorPower R (n + r)).obj M).val.presheaf
      U x hxU s)) (exteriorPowerMul_app_mk M n r U mvU mwU)).trans h5
  refine hstep.trans (congrArg (exteriorPower.ιMulti R_x (n + r)) ?_)
  ext k
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- An epimorphism of sheaves of modules is surjective on every stalk. -/
lemma surjective_stalkMapCommRing_of_epi {X : TopCat.{0}} {R : TopCat.Sheaf CommRingCat.{0} X}
    {M N : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)} (q : M ⟶ N) [Epi q]
    (x : X) :
    Function.Surjective (PresheafOfModules.stalkMapCommRing (S := R.obj) x q.val) := by
  let R' := TauCeti.SheafOfModules.ringCatSheaf R
  have : Epi ((SheafOfModules.toSheaf R').map q) := inferInstance
  have hloc : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf R').map q) :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := (SheafOfModules.toSheaf R').map q)).mpr ‹_›
  intro t
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf t
  have hmem := hloc.imageSieve_mem s
  obtain ⟨V, i, hi, hxV⟩ := hmem x hxU
  obtain ⟨e, he⟩ := hi
  refine ⟨germ M.val.presheaf V x hxV e, ?_⟩
  exact (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x q.val V hxV e).trans
    ((congrArg (germ N.val.presheaf V x hxV) he).trans
      (germ_res_apply N.val.presheaf i x hxV s))

/-- A short exact sequence of sheaves of modules induces a short exact sequence on every stalk. -/
lemma stalk_shortExact_of_shortExact {X : TopCat.{0}} {R : TopCat.Sheaf CommRingCat.{0} X}
    {K E Q : SheafOfModules.{0} (TauCeti.SheafOfModules.ringCatSheaf R)}
    {f : K ⟶ E} {q : E ⟶ Q} {w : f ≫ q = 0}
    (hS : (ShortComplex.mk f q w).ShortExact) (x : X) :
    let f_x := PresheafOfModules.stalkMapCommRing (S := R.obj) x f.val
    let q_x := PresheafOfModules.stalkMapCommRing (S := R.obj) x q.val
    Function.Injective f_x ∧ Function.Exact f_x q_x ∧ Function.Surjective q_x := by
  intro f_x q_x
  have : Mono f := hS.mono_f
  have : Epi q := hS.epi_g
  refine ⟨(SheafOfModules.mono_iff_forall_injective_stalkMapCommRing f).mp ‹_› x, ?_,
    surjective_stalkMapCommRing_of_epi q x⟩
  intro y
  constructor
  · intro hy
    obtain ⟨U, hxU, e, rfl⟩ := TopCat.Presheaf.exists_germ_eq E.val.presheaf y
    have hy' : germ Q.val.presheaf U x hxU ((q.val.app (op U)) e) =
        germ Q.val.presheaf U x hxU 0 :=
      (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x q.val U hxU e).symm.trans
        (hy.trans (map_zero (germ Q.val.presheaf U x hxU).hom).symm)
    obtain ⟨V, hxV, iVU, iVU', hqV⟩ := TopCat.Presheaf.germ_eq Q.val.presheaf x hxU hxU _ 0 hy'
    let eV : E.val.obj (op V) := E.val.map iVU.op e
    have hqV' : (q.val.app (op V)) eV = 0 := by
      have hnat := congrArg (fun k ↦ k e) (q.val.naturality iVU.op)
      have h0 : Q.val.presheaf.map iVU'.op 0 = 0 := map_zero (Q.val.presheaf.map iVU'.op).hom
      exact hnat.trans (hqV.trans h0)
    let R' := TauCeti.SheafOfModules.ringCatSheaf R
    let F : SheafOfModules.{0} R' ⥤ ModuleCat.{0} (R'.obj.obj (op V)) :=
      SheafOfModules.forget R' ⋙ PresheafOfModules.evaluation R'.obj (op V)
    have hlim : IsLimit (F.mapCone (KernelFork.ofι f w)) :=
      isLimitOfPreserves F hS.fIsKernel
    let A := R'.obj.obj (op V)
    let φV : ModuleCat.of A A ⟶ (parallelPair q 0 ⋙ F).obj WalkingParallelPair.zero :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton A (E.val.obj (op V)) eV)
    let cV : Cone (parallelPair q 0 ⋙ F) :=
      { pt := ModuleCat.of A A
        π :=
          { app := fun j ↦ match j with
              | WalkingParallelPair.zero => φV
              | WalkingParallelPair.one => 0
            naturality := fun j k g ↦ by
              cases g with
              | id _ => simp
              | left =>
                ext
                change (0 : Q.val.obj (op V)) = (q.val.app (op V)) ((1 : A) • eV)
                rw [one_smul]; exact hqV'.symm
              | right =>
                ext
                change (0 : Q.val.obj (op V)) = (0 : E.val.obj (op V) ⟶ Q.val.obj (op V)) ((1 : A) • eV)
                rfl } }
    let liftV : ModuleCat.of A A ⟶ K.val.obj (op V) := hlim.lift cV
    let aV : K.val.obj (op V) := liftV (1 : A)
    have haV : f.val.app (op V) aV = eV := by
      have hfacV := congrArg (fun g : ModuleCat.of A A ⟶ E.val.obj (op V) ↦ g (1 : A))
        (hlim.fac cV WalkingParallelPair.zero)
      exact hfacV.trans (one_smul (A : Type) eV)
    refine ⟨germ K.val.presheaf V x hxV aV, ?_⟩
    exact (PresheafOfModules.stalkMapCommRing_germ (S := R.obj) x f.val V hxV aV).trans
      ((congrArg (germ E.val.presheaf V x hxV) haV).trans
        (germ_res_apply E.val.presheaf iVU x hxV e))
  · rintro ⟨a, rfl⟩
    rw [← LinearMap.comp_apply, ← PresheafOfModules.stalkMapCommRing_comp]
    change PresheafOfModules.stalkMapCommRing (S := R.obj) x (f ≫ q).val a = 0
    rw [w, stalkMapCommRing_zero]
    rfl

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
