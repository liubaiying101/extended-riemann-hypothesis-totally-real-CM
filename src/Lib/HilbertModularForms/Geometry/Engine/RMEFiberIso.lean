module

public import Lib.HilbertModularForms.Geometry.Engine.RMAddModuleObj
public import Lib.HilbertModularForms.Geometry.Engine.RMPTorsionHopf
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.General.Geometry.SerreTheorem
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Lib.HilbertModularForms.Geometry.Engine.RMPairingDiag
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Rigidity.GroupScheme

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat Limits Module MonoidalCategory NumberField Over
  TrivSqZeroExt TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField
open DualNumber Matrix Module New.ProjSpace New.Variety New.Variety.ThetaNull TauCeti.AlgebraicGeometry
open scoped Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

lemma rmModuli2_eFiber_iso [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    {K : Type} [Field K] {t₁ : Spec (.of K) ⟶ Xsh.U_sh.toScheme}
    {t₀ : Spec (.of K) ⟶ rmModuli2 Xsh} (ht : t₁ ≫ rmModuli2π Xsh = t₀) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    ∃ e : (Over.pullback t₀).obj A₂.toOver ≅ xshFiber Xsh t₁,
      IsAddMonHom e.hom ∧ IsAddMonHom e.inv ∧
      IsLinear (R := 𝓞 F) e.hom ∧ IsLinear (R := 𝓞 F) e.inv := by
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
  dsimp only [rmShiftedAbelianScheme] at eA h_act_eA ⊢
  let e : (Over.pullback t₀).obj A₂.toOver ≅ xshFiber Xsh t₁ :=
    (overPbIso A₂.toOver ht).symm ≪≫ (Over.pullback t₁).mapIso eA
  let grp₀ : GrpObj ((Over.pullback t₀).obj A₂.toOver) :=
    { one := AddMonObj.zero (X := (Over.pullback t₀).obj A₂.toOver)
      mul := AddMonObj.add (X := (Over.pullback t₀).obj A₂.toOver)
      inv := AddGrpObj.neg (X := (Over.pullback t₀).obj A₂.toOver)
      one_mul := AddMonObj.zero_add (X := (Over.pullback t₀).obj A₂.toOver)
      mul_one := AddMonObj.add_zero (X := (Over.pullback t₀).obj A₂.toOver)
      mul_assoc := AddMonObj.add_assoc (X := (Over.pullback t₀).obj A₂.toOver)
      left_inv := AddGrpObj.left_neg (X := (Over.pullback t₀).obj A₂.toOver)
      right_inv := AddGrpObj.right_neg (X := (Over.pullback t₀).obj A₂.toOver) }
  let grp₁ : GrpObj (xshFiber Xsh t₁) :=
    { one := AddMonObj.zero (X := xshFiber Xsh t₁)
      mul := AddMonObj.add (X := xshFiber Xsh t₁)
      inv := AddGrpObj.neg (X := xshFiber Xsh t₁)
      one_mul := AddMonObj.zero_add (X := xshFiber Xsh t₁)
      mul_one := AddMonObj.add_zero (X := xshFiber Xsh t₁)
      mul_assoc := AddMonObj.add_assoc (X := xshFiber Xsh t₁)
      left_inv := AddGrpObj.left_neg (X := xshFiber Xsh t₁)
      right_inv := AddGrpObj.right_neg (X := xshFiber Xsh t₁) }
  have hzero_counit {S' T' : Scheme.{0}} (B : Over S') [AddObj B] [ModuleObj (𝓞 F) B]
      (f : T' ⟶ S') :
      (AddMonObj.zero : 𝟙_ (Over T') ⟶ (Over.pullback f).obj B).left ≫
        ((Over.mapPullbackAdj f).counit.app B).left =
      f ≫ (AddMonObj.zero : 𝟙_ (Over S') ⟶ B).left := by
    let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := B) f
    have h0 : (AddMonObj.zero : 𝟙_ (Over T') ⟶ (Over.pullback f).obj B) = 0 := by
      rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
        (SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over T'))) (𝟙 _), Category.id_comp]
    have hpt : hbc.pointEquiv (AddMonObj.zero : 𝟙_ (Over T') ⟶ (Over.pullback f).obj B) = 0 := by
      rw [h0, LinearEquiv.map_zero]
    have hpt_l := congrArg Over.Hom.left hpt
    change (AddMonObj.zero : 𝟙_ (Over T') ⟶ (Over.pullback f).obj B).left ≫ _ =
      (0 : (Over.map f).obj (𝟙_ (Over T')) ⟶ B).left at hpt_l
    rw [hpt_l, Hom.zero_def]
    have htu : (SemiCartesianMonoidalCategory.toUnit ((Over.map f).obj (𝟙_ (Over T')))).left = f := by
      simp
    change (SemiCartesianMonoidalCategory.toUnit ((Over.map f).obj (𝟙_ (Over T'))) ≫
      (AddMonObj.zero : 𝟙_ (Over S') ⟶ B)).left = _
    rw [Over.comp_left, htu]
  have he_one : grp₀.one ≫ e.hom = grp₁.one := by
    change (AddMonObj.zero ≫ (overPbIso A₂.toOver ht).inv) ≫ (Over.pullback t₁).map eA.hom =
      AddMonObj.zero
    let s_unit : 𝟙_ (Over (Spec (.of K))) ⟶
        (Over.pullback t₁).obj (𝟙_ (Over Xsh.U_sh.toScheme)) :=
      Over.homMk (pullback.lift t₁ (𝟙 (Spec (.of K))) (by simp)) (pullback.lift_snd _ _ _)
    have hs_counit : s_unit.left ≫
        ((Over.mapPullbackAdj t₁).counit.app (𝟙_ (Over Xsh.U_sh.toScheme))).left = t₁ :=
      pullback.lift_fst _ _ _
    have hpb_zero : (AddMonObj.zero : 𝟙_ (Over (Spec (.of K))) ⟶ (Over.pullback t₀).obj A₂.toOver) ≫
        (overPbIso A₂.toOver ht).inv =
        s_unit ≫ (Over.pullback t₁).map (AddMonObj.zero :
          𝟙_ (Over Xsh.U_sh.toScheme) ⟶ (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) := by
      refine over_pullback_hom_ext ((IsPullback.of_hasPullback A₂.toOver.hom (rmModuli2π Xsh)).hom_ext ?_ ?_)
      · simp only [Over.comp_left, Category.assoc]
        erw [overPbIso_inv_counit A₂.toOver ht]
        rw [hzero_counit A₂.toOver t₀]
        have h_nat : ((Over.pullback t₁).map (AddMonObj.zero :
              𝟙_ (Over Xsh.U_sh.toScheme) ⟶ (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver)).left ≫
              ((Over.mapPullbackAdj t₁).counit.app ((Over.pullback (rmModuli2π Xsh)).obj A₂.toOver)).left =
            ((Over.mapPullbackAdj t₁).counit.app (𝟙_ (Over Xsh.U_sh.toScheme))).left ≫
              (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶
                (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver).left := by
          simp
        rw [← Category.assoc _ ((Over.mapPullbackAdj t₁).counit.app _).left, h_nat]
        simp only [← Category.assoc]
        rw [hs_counit]
        simp only [Category.assoc]
        erw [hzero_counit A₂.toOver (rmModuli2π Xsh)]
        rw [← Category.assoc t₁ (rmModuli2π Xsh), ht]
      · let B := (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver
        have hc : ((Over.mapPullbackAdj t₁).counit.app B).left ≫
              pullback.snd A₂.toOver.hom (rmModuli2π Xsh) =
            ((Over.pullback t₁).obj B).hom ≫ t₁ :=
          ((Over.mapPullbackAdj t₁).counit.app B).w
        change (AddMonObj.zero ≫ (overPbIso A₂.toOver ht).inv).left ≫
            ((Over.mapPullbackAdj t₁).counit.app B).left ≫
              pullback.snd A₂.toOver.hom (rmModuli2π Xsh) =
          (s_unit ≫ (Over.pullback t₁).map AddMonObj.zero).left ≫
            ((Over.mapPullbackAdj t₁).counit.app B).left ≫
              pullback.snd A₂.toOver.hom (rmModuli2π Xsh)
        rw [hc, ← Category.assoc _ ((Over.pullback t₁).obj B).hom,
          ← Category.assoc _ ((Over.pullback t₁).obj B).hom, Over.w, Over.w]
    rw [hpb_zero, Category.assoc, ← Functor.map_comp,
      show (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶
        (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver) ≫ eA.hom =
        AddMonObj.zero from rmModuli2_eA_zero Xsh A₂ eA act h_act_eA]
    refine over_pullback_hom_ext ?_
    have h_nat : ((Over.pullback t₁).map
          (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U)).left ≫
          ((Over.mapPullbackAdj t₁).counit.app Xsh.A_U).left =
        ((Over.mapPullbackAdj t₁).counit.app (𝟙_ (Over Xsh.U_sh.toScheme))).left ≫
          (AddMonObj.zero : 𝟙_ (Over Xsh.U_sh.toScheme) ⟶ Xsh.A_U).left := by
      simp
    rw [Over.comp_left, Category.assoc, h_nat, ← Category.assoc s_unit.left, hs_counit,
      hzero_counit Xsh.A_U t₁]
  let : GrpObj ((Over.pullback t₀).obj A₂.toOver) := grp₀
  let : GrpObj (xshFiber Xsh t₁) := grp₁
  have he_mon : IsMonHom e.hom := by
    have : IsProper ((Over.pullback t₀).obj A₂.toOver).hom := (A₂.baseChange t₀).isProper
    have : Smooth ((Over.pullback t₀).obj A₂.toOver).hom := (A₂.baseChange t₀).smooth
    have : GeometricallyConnected ((Over.pullback t₀).obj A₂.toOver).hom :=
      (A₂.baseChange t₀).geometricallyConnected
    exact isMonHom_of_one_hom e.hom he_one
  have he_inv_mon : IsMonHom e.inv := isMonHom_inv_of_iso e
  have he_add : IsAddMonHom e.hom := ⟨he_mon.one_hom, he_mon.mul_hom⟩
  have he_inv_add : IsAddMonHom e.inv := ⟨he_inv_mon.one_hom, he_inv_mon.mul_hom⟩
  have he_smul (d : 𝓞 F) : (d • 𝟙 ((Over.pullback t₀).obj A₂.toOver)) ≫ e.hom = d • e.hom := by
    have h_pb0 : d • 𝟙 ((Over.pullback t₀).obj A₂.toOver) =
        (Over.pullback t₀).map (act d).asHom.hom.hom.hom := by
      rw [pullback_smul_id_eq]
      rfl
    have h_nat_inv : (Over.pullback t₀).map (act d).asHom.hom.hom.hom ≫ (overPbIso A₂.toOver ht).inv =
        (overPbIso A₂.toOver ht).inv ≫
          (Over.pullback t₁).map ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) := by
      rw [Iso.comp_inv_eq, Category.assoc]
      erw [overPbIso_naturality (act d).asHom.hom.hom.hom ht]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h_pb1 : (Over.pullback t₁).map (d • 𝟙 Xsh.A_U) = d • 𝟙 (xshFiber Xsh t₁) :=
      (pullback_smul_id_eq t₁ Xsh.A_U d).symm
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [h_pb0, ← Category.assoc, h_nat_inv, Category.assoc, ← (Over.pullback t₁).map_comp,
      h_act_eA d, (Over.pullback t₁).map_comp, h_pb1, ← Category.assoc,
      ModuleObj.comp_smul, Category.comp_id]
  have he_lin : IsLinear (R := 𝓞 F) e.hom := ⟨he_smul⟩
  have he_inv_lin : IsLinear (R := 𝓞 F) e.inv := ⟨fun d ↦ by
    apply (cancel_mono e.hom).mp
    calc ((d • 𝟙 (xshFiber Xsh t₁)) ≫ e.inv) ≫ e.hom
        = (d • 𝟙 (xshFiber Xsh t₁)) ≫ (e.inv ≫ e.hom) := Category.assoc _ _ _
      _ = d • 𝟙 (xshFiber Xsh t₁) := by rw [e.inv_hom_id, Category.comp_id]
      _ = d • (e.inv ≫ e.hom) := by rw [e.inv_hom_id]
      _ = e.inv ≫ (d • e.hom) := (ModuleObj.comp_smul e.inv d e.hom).symm
      _ = e.inv ≫ ((d • 𝟙 ((Over.pullback t₀).obj A₂.toOver)) ≫ e.hom) := by rw [he_smul]
      _ = (e.inv ≫ (d • 𝟙 ((Over.pullback t₀).obj A₂.toOver))) ≫ e.hom := (Category.assoc _ _ _).symm
      _ = (d • e.inv) ≫ e.hom := by rw [ModuleObj.comp_smul, Category.comp_id]⟩
  exact ⟨e, he_add, he_inv_add, he_lin, he_inv_lin⟩

lemma xsh_nsmul_eq_zero_of_frobenius_eq_zero [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ Xsh.U_sh.toScheme} (hx : xshHasSpanningCoords Xsh x₀)
    {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra k B] [CharP B p]
    (y : specOver k B ⟶ xshFiber Xsh x₀)
    (hfrob : specMap (frobenius B p) ≫ y.left =
      specMap (frobenius B p) ≫ (0 : specOver k B ⟶ xshFiber Xsh x₀).left) :
    p • y = 0 := by
  let K := IsLocalRing.ResidueField B
  have : CharP K p := ⟨fun n ↦ by
    rw [← CharP.cast_eq_zero_iff k p n, ← ((IsLocalRing.residue B).comp
      (algebraMap k B)).injective.eq_iff (b := 0), map_natCast, map_zero]⟩
  let a : Spec (.of K) ⟶ Spec (.of B) := specMap (IsLocalRing.residue B)
  let i₀ : Over.mk (a ≫ (specOver k B).hom) ⟶ specOver k B := Over.homMk a rfl
  let y₀ : Over.mk (a ≫ (specOver k B).hom) ⟶ xshFiber Xsh x₀ := i₀ ≫ y
  have ha : specMap (frobenius K p) ≫ a = a ≫ specMap (frobenius B p) := by
    dsimp only [specMap]; rw [← Spec.map_comp, ← Spec.map_comp]
    exact Spec.map_inj.mpr (CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp [frobenius_def]))
  have hy₀_frob : specMap (frobenius K p) ≫ y₀.left =
      specMap (frobenius K p) ≫ (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ xshFiber Xsh x₀).left := by
    change specMap (frobenius K p) ≫ a ≫ y.left = _
    rw [← Category.assoc, ha, Category.assoc, hfrob, ← Category.assoc, ← ha, Category.assoc]
    exact congrArg (specMap (frobenius K p) ≫ Over.Hom.left ·)
      (show i₀ ≫ (0 : specOver k B ⟶ xshFiber Xsh x₀) = 0 from AddMonObj.comp_zero i₀).symm
  obtain ⟨V, hV, hy₀_V⟩ := exists_isAffineOpen_landsIn y₀.left
  have h_pt : (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ xshFiber Xsh x₀).left (IsLocalRing.closedPoint K) =
      y₀.left (IsLocalRing.closedPoint K) := by
    have h1 := congrArg (fun g : Spec (.of K) ⟶ (xshFiber Xsh x₀).left ↦
      g (IsLocalRing.closedPoint K)) hy₀_frob
    change y₀.left ((specMap (frobenius K p)) (IsLocalRing.closedPoint K)) =
      (0 : Over.mk (a ≫ (specOver k B).hom) ⟶ xshFiber Xsh x₀).left
        ((specMap (frobenius K p)) (IsLocalRing.closedPoint K)) at h1
    rw [Subsingleton.elim (specMap (frobenius K p) (IsLocalRing.closedPoint K))
      (IsLocalRing.closedPoint K)] at h1
    exact h1.symm
  obtain ⟨r₁, hr₁⟩ := landsIn_opensRange.mp (hV.opensRange_fromSpec ▸ hy₀_V)
  obtain ⟨r₂, hr₂⟩ := landsIn_opensRange.mp
    (hV.opensRange_fromSpec ▸ landsIn_iff_mem.mpr (h_pt ▸ landsIn_iff_mem.mp hy₀_V))
  have h_eq : r₁ ≫ ofHom (frobenius K p) = r₂ ≫ ofHom (frobenius K p) := Spec.map_inj.mp
    ((cancel_mono hV.fromSpec).mp (by simp only [Spec.map_comp, Category.assoc, hr₁, hr₂]; exact hy₀_frob))
  have hy₀_zero : y₀ = 0 := OverMorphism.ext (by
    rw [← hr₁, ← hr₂, CommRingCat.hom_ext
      (RingHom.ext fun x ↦ frobenius_inj K p (ConcreteCategory.congr_hom h_eq x))])
  have h_main : ∀ {x₁ : Spec (.of k) ⟶ Xsh.U_sh.toScheme}, x₁ = 𝟙 _ ≫ x₀ →
      ∀ (y₁ : specOver k B ⟶ xshFiber Xsh x₁),
        (specMap (frobenius B p) ≫ y₁.left =
          specMap (frobenius B p) ≫ (0 : specOver k B ⟶ xshFiber Xsh x₁).left) →
        i₀ ≫ y₁ = 0 → p • y₁ = 0 := by
    rintro _ rfl y₁ hy₁_frob hy₁_zero
    refine xsh_eq_zero_of_pairing_eq_zero hT Xsh hx (b := 𝟙 (Spec (.of k))) (p • y₁) 0 a
      (by simpa [i₀, comp_nsmul] using congrArg (p • ·) hy₁_zero) fun T u w ↦ ?_
    rw [comp_nsmul, (xshFiberBundle_parallelogram Xsh (𝟙 _ ≫ x₀)).pairing_nsmul_left]
    let S_k : Over (Spec (.of k)) := Over.mk (𝟙 (Spec (.of k)))
    let Fr : Over.mk (T.hom ≫ absFrobenius 1 S_k) ⟶ T :=
      Over.homMk (absFrobenius 1 T) (absFrobenius_comm 1 T S_k T.hom)
    have h_frob (v : T ⟶ xshFiber Xsh (𝟙 (Spec (.of k)) ≫ x₀)) :
        p • (xshFiberBundle Xsh (𝟙 _ ≫ x₀)).picClass.atPoint v =
          (xshFiberBundle Xsh (𝟙 _ ≫ x₀)).picClass.atPoint (Fr ≫ v) := by
      have h := picClass_pull_absFrobenius (l := p) 1 T
        ((Xsh.embeds.isLinearSystem.pull (xshToFamily Xsh (𝟙 _ ≫ x₀)).left).pull v.left)
      rwa [pow_one, ← LineBundle.pull_comp] at h
    have h_Fr_y : Fr ≫ u ≫ y₁ = 0 := OverMorphism.ext (by
      dsimp only [Fr]; simp only [Over.comp_left, Over.homMk_left]
      have h_abs_spec : absFrobenius (l := p) 1 (specOver k B) = specMap (frobenius B p) := by
        have h1 := comp_absFrobenius (l := p) 1 (specOver k B) (𝟙 (Spec (.of B)))
        rw [Category.id_comp, Category.comp_id] at h1
        rw [h1]; congr 1; ext x; simp [frobPow_apply, frobenius_def]
      rw [← Category.assoc, absFrobenius_comm 1 T (specOver k B) u.left, Category.assoc, h_abs_spec,
        hy₁_frob, ← h_abs_spec, ← Category.assoc, ← absFrobenius_comm 1 T (specOver k B) u.left,
        Category.assoc]
      exact congrArg Over.Hom.left (show Fr ≫ u ≫ (0 : specOver k B ⟶ _) = 0 by simp))
    simp only [Pic.pairing, smul_add, smul_sub, h_frob, AddMonObj.comp_add, h_Fr_y, zero_add,
      atPoint_zero, smul_zero, sub_zero, sub_self]
  exact h_main (Category.id_comp x₀).symm y hfrob hy₀_zero

structure RMModuli2PTorsionHopfData {S : Scheme.{0}} (A₂ : Over S)
    [AddObj A₂] [ModuleObj (𝓞 F) A₂] (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (x₀ : Spec (.of k) ⟶ S) where
  S_alg : CommAlgCat k
  ι : specOver k S_alg ⟶ (Over.pullback x₀).obj A₂
  isKer : IsFiniteKernelRing (p • 𝟙 ((Over.pullback x₀).obj A₂)) S_alg ι
  H : FiniteCommHopfAlg k S_alg
  H_inv : FiniteCommHopfAlg k (frobeniusInvariantSubalg H p)
  α_act : 𝓞 F → S_alg →ₐ[k] S_alg
  comul_spec : specOver.map H.comul ≫ ι =
    specOver.map Algebra.TensorProduct.includeLeft ≫ ι +
    specOver.map Algebra.TensorProduct.includeRight ≫ ι
  counit_spec : specOver.map H.counit ≫ ι = 0
  α_act_spec : ∀ a : 𝓞 F, specOver.map (α_act a) ≫ ι = a • ι
  H_inv_comul : ∀ x : frobeniusInvariantSubalg H p,
    (Algebra.TensorProduct.map (frobeniusInvariantSubalg H p).val
      (frobeniusInvariantSubalg H p).val) (H_inv.comul x) = H.comul x.1
  quotEquiv : frobeniusQuotient H p ≃ₐ[k] RMTruncPoly k (Module.finrank ℚ F) p
  quotEquiv_counit : ∀ s : S_alg,
    rmTruncPolyEvalZero k (Module.finrank ℚ F) p (quotEquiv (frobeniusQuotMap H p s)) = H.counit s
  prim_le : Module.finrank k (primSubmodule H_inv) ≤ Module.finrank ℚ F


end Lib.HilbertModularForms.Geometry.Engine
