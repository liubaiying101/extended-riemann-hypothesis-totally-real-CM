module

public import Lib.HilbertModularForms.Geometry.Engine.RMZeroNormIso
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open CartesianMonoidalCategory Complex IsLocalRing New.ThetaTori New.Variety.ThetaNull
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_dualNumber_red_compat [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    {R₀ R₁ B k K_comp : Type} [CommRing R₀] [CommRing R₁] [CommRing B] [Field k] [Field K_comp]
    (ι_k : k →+* K_comp) (j₀ : R₀ →+* R₁)
    (qk : Spec (.of k) ⟶ Spec (.of R₀)) (qK : Spec (.of K_comp) ⟶ Spec (.of R₁))
    (q_B : Spec (.of K_comp) ⟶ Spec (.of B)) (b_B : Spec (.of B) ⟶ Spec (.of R₁))
    (x₀ : Spec (.of k) ⟶ rmModuli2 Xsh) (x₀' : Spec (.of K_comp) ⟶ rmModuli2 Xsh)
    (x₁' : Spec (.of K_comp) ⟶ Xsh.U_sh.toScheme)
    (hx₀' : specMap ι_k ≫ x₀ = x₀') (hx₁'_pi : x₁' ≫ rmModuli2π Xsh = x₀')
    {z₀ z : Spec (.of R₀) ⟶ rmModuli2 Xsh} (hq₀ : qk ≫ z₀ = x₀) (hq : qk ≫ z = x₀)
    {z₀' z' : Spec (.of R₁) ⟶ rmModuli2 Xsh}
    (hz₀' : specMap j₀ ≫ z₀ = z₀') (hz' : specMap j₀ ≫ z = z')
    (hq₀' : qK ≫ z₀' = x₀') (hq' : qK ≫ z' = x₀')
    (h_j0_sq : qK ≫ specMap j₀ = specMap ι_k ≫ qk)
    (hqb_B : q_B ≫ b_B = qK)
    {z0_B z1_B : Spec (.of B) ⟶ Xsh.U_sh.toScheme}
    (hq0_B : q_B ≫ z0_B = x₁') (hq1_B : q_B ≫ z1_B = x₁')
    (hz0_B_pi : z0_B ≫ rmModuli2π Xsh = b_B ≫ z₀')
    (hz1_B_pi : z1_B ≫ rmModuli2π Xsh = b_B ≫ z')
    (ν : (A₂.baseChange z₀).toOver ⟶ (A₂.baseChange z).toOver)
    (hν_red :
      (Over.pullback qk).map ν ≫
        (Over.pullbackComp qk z).inv.app A₂.toOver ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq) =
      (Over.pullbackComp qk z₀).inv.app A₂.toOver ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq₀)) :
    let ν' : (A₂.baseChange z₀').toOver ⟶ (A₂.baseChange z').toOver :=
      (overPbIso A₂.toOver hz₀').inv ≫
        (Over.pullback (specMap j₀)).map ν ≫ (overPbIso A₂.toOver hz').hom
    let ν'_B : (A₂.baseChange (z0_B ≫ rmModuli2π Xsh)).toOver ⟶
        (A₂.baseChange (z1_B ≫ rmModuli2π Xsh)).toOver :=
      (overPbIso A₂.toOver hz0_B_pi.symm).inv ≫
        (Over.pullback b_B).map ν' ≫ (overPbIso A₂.toOver hz1_B_pi.symm).hom
    let ν_X : xshFiber Xsh z0_B ⟶ xshFiber Xsh z1_B :=
      (xshZeroNormIso Xsh A₂ eA z0_B).inv ≫ ν'_B ≫ (xshZeroNormIso Xsh A₂ eA z1_B).hom
    (Over.pullback q_B).map ν_X ≫
        (Over.pullbackComp q_B z1_B).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq1_B) =
      (Over.pullbackComp q_B z0_B).inv.app Xsh.A_U ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj Xsh.A_U) hq0_B) := by
  intro ν' ν'_B ν_X
  have h_pbA0_eq : q_B ≫ (z0_B ≫ rmModuli2π Xsh) = x₀' := by
    rw [← Category.assoc, hq0_B, hx₁'_pi]
  have h_pbA1_eq : q_B ≫ (z1_B ≫ rmModuli2π Xsh) = x₀' := by
    rw [← Category.assoc, hq1_B, hx₁'_pi]
  let pb_A0 := overPbIso A₂.toOver h_pbA0_eq
  let pb_A1 := overPbIso A₂.toOver h_pbA1_eq
  have hν'_red : (Over.pullback qK).map ν' ≫ (overPbIso A₂.toOver hq').hom =
      (overPbIso A₂.toOver hq₀').hom :=
    overPbIso_baseChange_red_compat A₂.toOver hx₀' hq₀ hq hz₀' hz' hq₀' hq' h_j0_sq ν hν_red
  have hν'_B_red : (Over.pullback q_B).map ν'_B ≫ pb_A1.hom = pb_A0.hom :=
    overPbIso_baseChange_red_compat A₂.toOver (Category.id_comp x₀') hq₀' hq'
      hz0_B_pi.symm hz1_B_pi.symm h_pbA0_eq h_pbA1_eq (hqb_B.trans (Category.id_comp qK).symm)
      ν' hν'_red
  have he0_red := xshZeroNormIso_red_compat Xsh A₂ eA hq0_B
  have he1_red := xshZeroNormIso_red_compat Xsh A₂ eA hq1_B
  let pb_A0' := overPbIso A₂.toOver (by rw [← Category.assoc, hq0_B] :
    q_B ≫ (z0_B ≫ rmModuli2π Xsh) = x₁' ≫ rmModuli2π Xsh)
  let pb_A1' := overPbIso A₂.toOver (by rw [← Category.assoc, hq1_B] :
    q_B ≫ (z1_B ≫ rmModuli2π Xsh) = x₁' ≫ rmModuli2π Xsh)
  have h_pbA_eq : pb_A0'.hom = pb_A0.hom ≫
      eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hx₁'_pi.symm) ∧
      pb_A1'.hom = pb_A1.hom ≫
      eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hx₁'_pi.symm) := by
    constructor <;> apply over_pullback_hom_ext <;>
      · simp only [Over.comp_left, Category.assoc]
        rw [eqToHom_pullback_counit hx₁'_pi.symm, overPbIso_counit, overPbIso_counit]
  let ν'_B_p : (Over.pullback (z0_B ≫ rmModuli2π Xsh)).obj A₂.toOver ⟶
      (Over.pullback (z1_B ≫ rmModuli2π Xsh)).obj A₂.toOver := ν'_B
  have hν'_B_red_p : (Over.pullback q_B).map ν'_B_p ≫ pb_A1.hom = pb_A0.hom := hν'_B_red
  let e0n_hom : (Over.pullback (z0_B ≫ rmModuli2π Xsh)).obj A₂.toOver ⟶ xshFiber Xsh z0_B :=
    (xshZeroNormIso Xsh A₂ eA z0_B).hom
  let e0n_inv : xshFiber Xsh z0_B ⟶ (Over.pullback (z0_B ≫ rmModuli2π Xsh)).obj A₂.toOver :=
    (xshZeroNormIso Xsh A₂ eA z0_B).inv
  let e1n_hom : (Over.pullback (z1_B ≫ rmModuli2π Xsh)).obj A₂.toOver ⟶ xshFiber Xsh z1_B :=
    (xshZeroNormIso Xsh A₂ eA z1_B).hom
  let ex1_hom : (Over.pullback (x₁' ≫ rmModuli2π Xsh)).obj A₂.toOver ⟶ xshFiber Xsh x₁' :=
    (xshZeroNormIso Xsh A₂ eA x₁').hom
  have he0_red_p : (Over.pullback q_B).map e0n_hom ≫ (overPbIso Xsh.A_U hq0_B).hom =
      pb_A0'.hom ≫ ex1_hom := he0_red
  have he1_red_p : (Over.pullback q_B).map e1n_hom ≫ (overPbIso Xsh.A_U hq1_B).hom =
      pb_A1'.hom ≫ ex1_hom := he1_red
  have he0_inv_red : (Over.pullback q_B).map e0n_inv ≫ pb_A0'.hom ≫ ex1_hom =
      (overPbIso Xsh.A_U hq0_B).hom := by
    have hid : e0n_inv ≫ e0n_hom = 𝟙 _ := (xshZeroNormIso Xsh A₂ eA z0_B).inv_hom_id
    rw [← he0_red_p, ← Category.assoc, ← Functor.map_comp, hid, CategoryTheory.Functor.map_id,
      Category.id_comp]
  change (Over.pullback q_B).map (e0n_inv ≫ ν'_B_p ≫ e1n_hom) ≫ (overPbIso Xsh.A_U hq1_B).hom =
    (overPbIso Xsh.A_U hq0_B).hom
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, he1_red_p,
    h_pbA_eq.2, Category.assoc pb_A1.hom,
    ← Category.assoc ((Over.pullback q_B).map ν'_B_p) pb_A1.hom,
    hν'_B_red_p, ← Category.assoc pb_A0.hom, ← h_pbA_eq.1, he0_inv_red]


end Lib.HilbertModularForms.Geometry.Engine
