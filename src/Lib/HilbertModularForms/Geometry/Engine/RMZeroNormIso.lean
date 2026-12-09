module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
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

noncomputable def xshZeroNormIso [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    {T : Scheme.{0}} (z : T ⟶ Xsh.U_sh.toScheme) :
    (A₂.baseChange (z ≫ rmModuli2π Xsh)).toOver ≅ xshFiber Xsh z :=
  let e_z : (A₂.baseChange (z ≫ rmModuli2π Xsh)).toOver ≅ xshFiber Xsh z :=
    show (Over.pullback (z ≫ rmModuli2π Xsh)).obj A₂.toOver ≅
        (Over.pullback z).obj (rmShiftedAbelianScheme Xsh).toOver from
      (Over.pullbackComp z (rmModuli2π Xsh)).app A₂.toOver ≪≫ (Over.pullback z).mapIso eA
  let z_sec : 𝟙_ (Over T) ⟶ xshFiber Xsh z :=
    η[(A₂.baseChange (z ≫ rmModuli2π Xsh)).toOver] ≫ e_z.hom
  { hom := e_z.hom ≫ (translation (-z_sec) : xshFiber Xsh z ⟶ xshFiber Xsh z)
    inv := (translation z_sec : xshFiber Xsh z ⟶ xshFiber Xsh z) ≫ e_z.inv
    hom_inv_id := by
      rw [Category.assoc, ← Category.assoc (translation (-z_sec) : xshFiber Xsh z ⟶ _),
        translation_add, neg_add_cancel]
      simp [translation]
    inv_hom_id := by
      rw [Category.assoc, ← Category.assoc e_z.inv, e_z.inv_hom_id, Category.id_comp,
        translation_add, add_neg_cancel]
      simp [translation] }

lemma xshZeroNormIso_one_hom [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    {T : Scheme.{0}} (z : T ⟶ Xsh.U_sh.toScheme) :
    η[(A₂.baseChange (z ≫ rmModuli2π Xsh)).toOver] ≫ (xshZeroNormIso Xsh A₂ eA z).hom =
      η[((rmShiftedAbelianScheme Xsh).baseChange z).toOver] := by
  dsimp only [xshZeroNormIso]
  erw [← Category.assoc]
  rw [comp_translation, Subsingleton.elim (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _),
    Category.id_comp, add_neg_cancel]
  exact (xshFiber_one_eq_zero Xsh z).symm

lemma xshZeroNormIso_one_hom_inv [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    {T : Scheme.{0}} (z : T ⟶ Xsh.U_sh.toScheme) :
    η[((rmShiftedAbelianScheme Xsh).baseChange z).toOver] ≫ (xshZeroNormIso Xsh A₂ eA z).inv =
      η[(A₂.baseChange (z ≫ rmModuli2π Xsh)).toOver] := by
  erw [← xshZeroNormIso_one_hom Xsh A₂ eA z, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma xshZeroNormIso_red_compat [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    {T₀ T₁ : Scheme.{0}} {q : T₀ ⟶ T₁} {zB : T₁ ⟶ Xsh.U_sh.toScheme}
    {x₁ : T₀ ⟶ Xsh.U_sh.toScheme} (hqB : q ≫ zB = x₁) :
    (Over.pullback q).map (xshZeroNormIso Xsh A₂ eA zB).hom ≫ (overPbIso Xsh.A_U hqB).hom =
      (overPbIso A₂.toOver (by rw [← Category.assoc, hqB] :
          q ≫ (zB ≫ rmModuli2π Xsh) = x₁ ≫ rmModuli2π Xsh)).hom ≫
        (xshZeroNormIso Xsh A₂ eA x₁).hom := by
  let ez : (A₂.baseChange (zB ≫ rmModuli2π Xsh)).toOver ≅ xshFiber Xsh zB :=
    show (Over.pullback (zB ≫ rmModuli2π Xsh)).obj A₂.toOver ≅
        (Over.pullback zB).obj (rmShiftedAbelianScheme Xsh).toOver from
      (Over.pullbackComp zB (rmModuli2π Xsh)).app A₂.toOver ≪≫ (Over.pullback zB).mapIso eA
  let ex1 : (A₂.baseChange (x₁ ≫ rmModuli2π Xsh)).toOver ≅ xshFiber Xsh x₁ :=
    show (Over.pullback (x₁ ≫ rmModuli2π Xsh)).obj A₂.toOver ≅
        (Over.pullback x₁).obj (rmShiftedAbelianScheme Xsh).toOver from
      (Over.pullbackComp x₁ (rmModuli2π Xsh)).app A₂.toOver ≪≫ (Over.pullback x₁).mapIso eA
  let secB : 𝟙_ (Over T₁) ⟶ xshFiber Xsh zB :=
    η[(A₂.baseChange (zB ≫ rmModuli2π Xsh)).toOver] ≫ ez.hom
  let sec_x1 : 𝟙_ (Over T₀) ⟶ xshFiber Xsh x₁ :=
    η[(A₂.baseChange (x₁ ≫ rmModuli2π Xsh)).toOver] ≫ ex1.hom
  let pbU := overPbIso Xsh.A_U hqB
  let pbA := overPbIso A₂.toOver
    (by rw [← Category.assoc, hqB] : q ≫ (zB ≫ rmModuli2π Xsh) = x₁ ≫ rmModuli2π Xsh)
  have h_counit_nat : ∀ {X₁ X₂ : Scheme.{0}} (g : X₁ ⟶ X₂) {U V : Over X₂} (f : U ⟶ V),
      ((Over.pullback g).map f).left ≫ ((Over.mapPullbackAdj g).counit.app V).left =
        ((Over.mapPullbackAdj g).counit.app U).left ≫ f.left := by
    intro _ _ g _ _ f
    exact congrArg Over.Hom.left ((Over.mapPullbackAdj g).counit.naturality f)
  have hez_compat : (Over.pullback q).map ez.hom ≫ pbU.hom = pbA.hom ≫ ex1.hom := by
    let πA := (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver
    have h_pbA_eq_comp :
        pbA.hom ≫ (Over.pullbackComp x₁ (rmModuli2π Xsh)).hom.app A₂.toOver =
          (Over.pullback q).map ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver) ≫
            (overPbIso πA hqB).hom := by
      have h_pbComp_counit : ∀ {T_a : Scheme.{0}} (f : T_a ⟶ Xsh.U_sh.toScheme),
          ((Over.pullbackComp f (rmModuli2π Xsh)).hom.app A₂.toOver).left ≫
            ((Over.mapPullbackAdj f).counit.app πA).left ≫
            ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app A₂.toOver).left =
          ((Over.mapPullbackAdj (f ≫ rmModuli2π Xsh)).counit.app A₂.toOver).left := fun f ↦ by
        rw [← pullbackComp_inv_counit f (rmModuli2π Xsh) A₂.toOver, ← Category.assoc,
          ← Over.comp_left, (Over.pullbackComp f (rmModuli2π Xsh)).hom_inv_id_app,
          Over.id_left, Category.id_comp]
      refine over_pullback_hom_ext ((IsPullback.of_hasPullback A₂.toOver.hom (rmModuli2π Xsh)).hom_ext
        ?_ ?_)
      · simp only [Over.comp_left, Category.assoc]
        change pbA.hom.left ≫ ((Over.pullbackComp x₁ (rmModuli2π Xsh)).hom.app A₂.toOver).left ≫
            ((Over.mapPullbackAdj x₁).counit.app πA).left ≫
              ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app A₂.toOver).left =
          ((Over.pullback q).map ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver)).left ≫
            (overPbIso πA hqB).hom.left ≫ ((Over.mapPullbackAdj x₁).counit.app πA).left ≫
              ((Over.mapPullbackAdj (rmModuli2π Xsh)).counit.app A₂.toOver).left
        have hcn : ((Over.pullback q).map
              ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver)).left ≫
              ((Over.mapPullbackAdj q).counit.app ((Over.pullback zB).obj πA)).left =
            ((Over.mapPullbackAdj q).counit.app
              ((Over.pullback (zB ≫ rmModuli2π Xsh)).obj A₂.toOver)).left ≫
              ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver).left :=
          h_counit_nat q ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver)
        rw [h_pbComp_counit x₁, overPbIso_counit A₂.toOver _,
          ← Category.assoc _ ((Over.mapPullbackAdj x₁).counit.app πA).left,
          overPbIso_counit πA hqB]
        simp only [Category.assoc]
        rw [← Category.assoc _ ((Over.mapPullbackAdj q).counit.app ((Over.pullback zB).obj πA)).left,
          hcn]
        simp only [Category.assoc]
        rw [h_pbComp_counit zB]
      · simp only [Over.comp_left, Category.assoc]
        have hw1_a : ((Over.mapPullbackAdj x₁).counit.app πA).left ≫ πA.hom =
            ((Over.pullback x₁).obj πA).hom ≫ x₁ :=
          (Over.w ((Over.mapPullbackAdj x₁).counit.app πA)).trans rfl
        have hw1_b := Over.w (pbA.hom ≫ (Over.pullbackComp x₁ (rmModuli2π Xsh)).hom.app A₂.toOver)
        have hw2_b := Over.w ((Over.pullback q).map
          ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver) ≫ (overPbIso πA hqB).hom)
        have hw1 : (pbA.hom ≫ (Over.pullbackComp x₁ (rmModuli2π Xsh)).hom.app A₂.toOver).left ≫
            ((Over.mapPullbackAdj x₁).counit.app πA).left ≫ πA.hom =
            ((Over.pullback q).obj ((Over.pullback (zB ≫ rmModuli2π Xsh)).obj A₂.toOver)).hom ≫
              x₁ := by
          rw [hw1_a, ← Category.assoc]
          exact congrArg (· ≫ x₁) hw1_b
        have hw2 : ((Over.pullback q).map ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app
              A₂.toOver) ≫ (overPbIso πA hqB).hom).left ≫
            ((Over.mapPullbackAdj x₁).counit.app πA).left ≫ πA.hom =
            ((Over.pullback q).obj ((Over.pullback (zB ≫ rmModuli2π Xsh)).obj A₂.toOver)).hom ≫
              x₁ := by
          rw [hw1_a, ← Category.assoc]
          exact congrArg (· ≫ x₁) hw2_b
        exact hw1.trans hw2.symm
    let pbU_sh : (Over.pullback q).obj ((Over.pullback zB).obj (rmShiftedAbelianScheme Xsh).toOver) ≅
        (Over.pullback x₁).obj (rmShiftedAbelianScheme Xsh).toOver :=
      overPbIso (rmShiftedAbelianScheme Xsh).toOver hqB
    change (Over.pullback q).map ((Over.pullbackComp zB (rmModuli2π Xsh)).hom.app A₂.toOver ≫
        (Over.pullback zB).map eA.hom) ≫ pbU_sh.hom =
      pbA.hom ≫ (Over.pullbackComp x₁ (rmModuli2π Xsh)).hom.app A₂.toOver ≫
        (Over.pullback x₁).map eA.hom
    rw [Functor.map_comp, Category.assoc, overPbIso_naturality eA.hom hqB, ← Category.assoc,
      ← h_pbA_eq_comp, Category.assoc]
  have hsec_compat : (Over.pullback q).map secB ≫ pbU.hom =
      (Over.homMk (pullback.snd (𝟙 T₁) q) rfl :
        (Over.pullback q).obj (𝟙_ (Over T₁)) ⟶ 𝟙_ (Over T₀)) ≫ sec_x1 := by
    let pbA_bc : (Over.pullback q).obj (A₂.baseChange (zB ≫ rmModuli2π Xsh)).toOver ≅
        (A₂.baseChange (x₁ ≫ rmModuli2π Xsh)).toOver := pbA
    let ex1_bc : (A₂.baseChange (x₁ ≫ rmModuli2π Xsh)).toOver ⟶ xshFiber Xsh x₁ := ex1.hom
    have hez_bc : (Over.pullback q).map ez.hom ≫ pbU.hom = pbA_bc.hom ≫ ex1_bc := hez_compat
    have h_one_pb := over_pullback_one_pbIso A₂
      (by rw [← Category.assoc, hqB] : q ≫ (zB ≫ rmModuli2π Xsh) = x₁ ≫ rmModuli2π Xsh)
    change (Over.pullback q).map (η[(A₂.baseChange (zB ≫ rmModuli2π Xsh)).toOver] ≫ ez.hom) ≫
        pbU.hom =
      (Over.homMk (pullback.snd (𝟙 T₁) q) rfl :
        (Over.pullback q).obj (𝟙_ (Over T₁)) ⟶ 𝟙_ (Over T₀)) ≫
        (η[(A₂.baseChange (x₁ ≫ rmModuli2π Xsh)).toOver] ≫ ex1_bc)
    rw [Functor.map_comp, Category.assoc, hez_bc, ← Category.assoc _ pbA_bc.hom]
    erw [h_one_pb]
    rw [Category.assoc]
  let pbU_fib : (Over.pullback q).obj (xshFiber Xsh zB) ≅ xshFiber Xsh x₁ := pbU
  have : IsAddMonHom pbU_fib.hom := overPbIso_xsh_isAddMonHom Xsh hqB
  have htr_compat : (Over.pullback q).map (translation (-secB)) ≫ pbU_fib.hom =
      pbU_fib.hom ≫ translation (-sec_x1) := by
    dsimp [translation]
    rw [over_pullback_add, CategoryTheory.Functor.map_id, AddMonObj.add_comp _ _ pbU_fib.hom,
      AddMonObj.comp_add, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    congr 1
    have h_neg' : (Over.pullback q).map (-secB) ≫ pbU_fib.hom =
        -((Over.homMk (pullback.snd (𝟙 T₁) q) rfl :
          (Over.pullback q).obj (𝟙_ (Over T₁)) ⟶ 𝟙_ (Over T₀)) ≫ sec_x1) := by
      apply eq_neg_of_add_eq_zero_left
      have hsec_fib : (Over.pullback q).map secB ≫ pbU_fib.hom =
          (Over.homMk (pullback.snd (𝟙 T₁) q) rfl :
            (Over.pullback q).obj (𝟙_ (Over T₁)) ⟶ 𝟙_ (Over T₀)) ≫ sec_x1 := hsec_compat
      rw [← hsec_fib, ← AddMonObj.add_comp _ _ pbU_fib.hom, ← over_pullback_add, neg_add_cancel,
        over_pullback_zero, AddMonObj.zero_comp]
    have h_neg : (Over.pullback q).map (-secB) ≫ pbU_fib.hom =
        (Over.homMk (pullback.snd (𝟙 T₁) q) rfl :
          (Over.pullback q).obj (𝟙_ (Over T₁)) ⟶ 𝟙_ (Over T₀)) ≫ (-sec_x1) :=
      h_neg'.trans (AddGrpObj.comp_neg _ sec_x1).symm
    rw [h_neg, ← Category.assoc, ← Category.assoc pbU_fib.hom]
    congr 1
    exact Subsingleton.elim _ _
  have hez_fib : (Over.pullback q).map ez.hom ≫ pbU_fib.hom = pbA.hom ≫ ex1.hom := hez_compat
  change (Over.pullback q).map (ez.hom ≫ translation (-secB)) ≫ pbU_fib.hom =
    pbA.hom ≫ (ex1.hom ≫ translation (-sec_x1))
  rw [Functor.map_comp, Category.assoc, htr_compat]
  exact ((Category.assoc ((Over.pullback q).map ez.hom) pbU_fib.hom
    (translation (-sec_x1))).symm.trans (congrArg (· ≫ translation (-sec_x1)) hez_fib)).trans
    (Category.assoc _ _ _)

lemma overPbIso_baseChange_red_compat
    {S T₀ T₁ K₀ K₁ : Scheme.{0}} (A : Over S)
    {ι_m : K₁ ⟶ K₀} {j : T₁ ⟶ T₀} {qk : K₀ ⟶ T₀} {qK : K₁ ⟶ T₁}
    {x₀ : K₀ ⟶ S} {x₀' : K₁ ⟶ S} (hx₀' : ι_m ≫ x₀ = x₀')
    {z₀ z : T₀ ⟶ S} (hq₀ : qk ≫ z₀ = x₀) (hq : qk ≫ z = x₀)
    {z₀' z' : T₁ ⟶ S} (hz₀' : j ≫ z₀ = z₀') (hz' : j ≫ z = z')
    (hq₀' : qK ≫ z₀' = x₀') (hq' : qK ≫ z' = x₀')
    (hsq : qK ≫ j = ι_m ≫ qk)
    (ν : (Over.pullback z₀).obj A ⟶ (Over.pullback z).obj A)
    (hν_red : (Over.pullback qk).map ν ≫ (overPbIso A hq).hom = (overPbIso A hq₀).hom) :
    (Over.pullback qK).map
        ((overPbIso A hz₀').inv ≫ (Over.pullback j).map ν ≫ (overPbIso A hz').hom) ≫
      (overPbIso A hq').hom = (overPbIso A hq₀').hom := by
  have h_counit_nat : ∀ {X₁ X₂ : Scheme.{0}} (g : X₁ ⟶ X₂) {U V : Over X₂} (f : U ⟶ V),
      ((Over.pullback g).map f).left ≫ ((Over.mapPullbackAdj g).counit.app V).left =
        ((Over.mapPullbackAdj g).counit.app U).left ≫ f.left := fun g _ _ f ↦
    congrArg Over.Hom.left ((Over.mapPullbackAdj g).counit.naturality f)
  have h_qk_ν : (Over.pullback qk).map ν = (overPbIso A hq₀).hom ≫ (overPbIso A hq).inv :=
    (Iso.eq_comp_inv _).mpr hν_red
  have h_nat1 := overPbIso_naturality ν hsq
  have h_nat2 := overPbIso_naturality ν (rfl : ι_m ≫ qk = ι_m ≫ qk)
  have h_mid : (Over.pullback qK).map ((Over.pullback j).map ν) =
      (overPbIso ((Over.pullback z₀).obj A) hsq).hom ≫
      (overPbIso ((Over.pullback z₀).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).inv ≫
      (Over.pullback ι_m).map ((Over.pullback qk).map ν) ≫
      (overPbIso ((Over.pullback z).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).hom ≫
      (overPbIso ((Over.pullback z).obj A) hsq).inv := by
    calc (Over.pullback qK).map ((Over.pullback j).map ν)
        = ((overPbIso ((Over.pullback z₀).obj A) hsq).hom ≫
            (Over.pullback (ι_m ≫ qk)).map ν) ≫
            (overPbIso ((Over.pullback z).obj A) hsq).inv := by
          rw [← h_nat1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = (overPbIso ((Over.pullback z₀).obj A) hsq).hom ≫
            ((overPbIso ((Over.pullback z₀).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).inv ≫
            (Over.pullback ι_m).map ((Over.pullback qk).map ν) ≫
            (overPbIso ((Over.pullback z).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).hom) ≫
            (overPbIso ((Over.pullback z).obj A) hsq).inv := by
          rw [Category.assoc, ← Category.assoc _ ((Over.pullback _).map _), h_nat2,
            Category.assoc, Iso.inv_hom_id_assoc]
      _ = _ := by simp only [Category.assoc]
  rw [h_qk_ν, Functor.map_comp] at h_mid
  have h_iso_LR : ∀ {z_pt : T₀ ⟶ S} {z'_pt : T₁ ⟶ S}
      (hz_eq : j ≫ z_pt = z'_pt) (hq_pt : qk ≫ z_pt = x₀) (hq'_pt : qK ≫ z'_pt = x₀'),
      ((Over.pullback qK).map (overPbIso A hz_eq).inv ≫
        (overPbIso ((Over.pullback z_pt).obj A) hsq).hom ≫
        (overPbIso ((Over.pullback z_pt).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).inv ≫
        (Over.pullback ι_m).map (overPbIso A hq_pt).hom) ≫
        (overPbIso A hx₀').hom =
      (overPbIso A hq'_pt).hom := by
    intro z_pt z'_pt hz_eq hq_pt hq'_pt
    refine over_pullback_hom_ext ?_
    simp only [Over.comp_left, Category.assoc]
    rw [overPbIso_counit A hx₀',
      ← Category.assoc _ ((Over.mapPullbackAdj ι_m).counit.app _).left,
      h_counit_nat ι_m (overPbIso A hq_pt).hom]
    simp only [Category.assoc]
    rw [overPbIso_counit A hq_pt,
      reassoc_of% (overPbIso_inv_counit ((Over.pullback z_pt).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)),
      reassoc_of% (overPbIso_counit ((Over.pullback z_pt).obj A) hsq)]
    rw [← Category.assoc _ ((Over.mapPullbackAdj qK).counit.app _).left,
      h_counit_nat qK (overPbIso A hz_eq).inv]
    simp only [Category.assoc]
    rw [overPbIso_inv_counit A hz_eq, overPbIso_counit A hq'_pt]
  let X_L := ((Over.pullback qK).mapIso (overPbIso A hz₀')).symm ≪≫
    overPbIso ((Over.pullback z₀).obj A) hsq ≪≫
    (overPbIso ((Over.pullback z₀).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).symm ≪≫
    (Over.pullback ι_m).mapIso (overPbIso A hq₀)
  let X_R := ((Over.pullback qK).mapIso (overPbIso A hz')).symm ≪≫
    overPbIso ((Over.pullback z).obj A) hsq ≪≫
    (overPbIso ((Over.pullback z).obj A) (rfl : ι_m ≫ qk = ι_m ≫ qk)).symm ≪≫
    (Over.pullback ι_m).mapIso (overPbIso A hq)
  have hXL : X_L.hom = (overPbIso A hq₀').hom ≫ (overPbIso A hx₀').inv :=
    (Iso.eq_comp_inv _).mpr (by simpa [X_L, Category.assoc] using h_iso_LR hz₀' hq₀ hq₀')
  have hXR : X_R.inv ≫ (overPbIso A hq').hom = (overPbIso A hx₀').hom := by
    have h1 : X_R.hom ≫ (overPbIso A hx₀').hom = (overPbIso A hq').hom := by
      simpa [X_R, Category.assoc] using h_iso_LR hz' hq hq'
    rw [← h1, Iso.inv_hom_id_assoc]
  have h_mid_eq : (Over.pullback qK).map (overPbIso A hz₀').inv ≫
      (Over.pullback qK).map ((Over.pullback j).map ν) ≫
      (Over.pullback qK).map (overPbIso A hz').hom = X_L.hom ≫ X_R.inv := by
    rw [h_mid]
    simp only [X_L, X_R, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    ← Category.assoc _ ((Over.pullback qK).map (overPbIso A hz').hom),
    ← Category.assoc, h_mid_eq, Category.assoc, hXR, hXL, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]


end Lib.HilbertModularForms.Geometry.Engine
