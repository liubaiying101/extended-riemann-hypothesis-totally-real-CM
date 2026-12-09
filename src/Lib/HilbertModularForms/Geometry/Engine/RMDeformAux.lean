module

public import Lib.HilbertModularForms.Geometry.Engine.RMDualGenFiber
public import Lib.HilbertModularForms.Geometry.Engine.RMEFiberIso
public import Lib.Shimura.Deformation.TangentBound
import Lib.HilbertModularForms.Geometry.Engine.RMArtinianDeform
import Lib.HilbertModularForms.Geometry.Engine.RMDeformInjFib
import Lib.HilbertModularForms.Geometry.Engine.RMDerivKill
import Lib.HilbertModularForms.Geometry.Engine.RMDualNumberEq
import Lib.Shimura.AbelianScheme.IsogenyFlatness
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.DualNumber
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.RingTheory.TrivSqZeroExt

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

omit [NumberField.IsTotallyReal F] in
lemma rmModuli2_deform_inj_nu
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {S : Scheme.{0}} (A : Over S) [AddGrpObj A] [IsCommAddMonObj A] [ModuleObj (𝓞 F) A]
    (hA_sm_hom : Smooth A.hom) (hA_pr_hom : IsProper A.hom)
    (hA_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) A.hom)
    (hA_nsmul : ∀ m' : ℕ, m' ≠ 0 → Surjective (m' • 𝟙 A).left)
    {x₀ : Spec (.of k) ⟶ S} (D : RMModuli2PTorsionHopfData A p x₀)
    {W : S.Opens} (hW : IsAffineOpen W)
    {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(S, W)}
    (hlie : IsLieChart A hW.fromSpec V z m)
    {M : Type} [AddCommGroup M] [Module k M]
    {φ_τ : Γ(S, W) ⟶ .of (TrivSqZeroExt k (Module.Dual k M))}
    (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ S)
    (hφ_τ : Spec.map φ_τ ≫ hW.fromSpec = τ)
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀)
    (l : M)
    {z₀ z_l : Spec (.of (TrivSqZeroExt k k)) ⟶ S}
    (hm_l : specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ = z_l)
    (hz₀ : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z_l = x₀)
    (h_isog_z₀ : IsIsogeny (p • 𝟙 ((Over.pullback z₀).obj A)))
    (h_coord_0 : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A},
      TangentBound.toSqZeroSpec C ≫ Z =
        (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv (specOver.map f ≫ D.ι) →
      ∀ j : Fin (Module.finrank ℚ F),
        (tangentCoords z
          ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ).pointEquiv (p • Z)) j).snd l = 0) :
    ∃ (G ν : (Over.pullback z₀).obj A ⟶ (Over.pullback z_l).obj A),
      IsAdditive ν ∧
      rmModuli2FiberMap A hq₀ ≫ G = p • rmModuli2FiberMap A hq ∧
      (p • 𝟙 ((Over.pullback z₀).obj A)) ≫ ν = G := by
  classical
  let _ := hA_sm_hom
  let _ := hA_pr_hom
  let hA_ab : New.IsAbelianScheme A :=
    { toAddObj := inferInstance
      nsmul_surjective := hA_nsmul }
  obtain ⟨G, hG_add, hG_red, hG_agree⟩ := rmModuli2_drinfeld_lift_ringChar A hA_sm hA_ab hq₀ hq
  have : IsArtinianRing (TrivSqZeroExt k k) := IsArtinianRing.of_finite k _
  have : Fact (p ≠ 0) := ⟨Nat.Prime.ne_zero Fact.out⟩
  have h_nsmul_surj (m' : ℕ) (hm : m' ≠ 0) : Surjective (m' • 𝟙 A).left := hA_nsmul m' hm
  let h_ab_pull (u : Spec (.of (TrivSqZeroExt k k)) ⟶ S) :
      New.IsAbelianScheme ((Over.pullback u).obj A) :=
    let _ : Smooth ((Over.pullback u).obj A).hom := MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) u).isPullback hA_sm_hom
    let _ : IsProper ((Over.pullback u).obj A).hom := MorphismProperty.of_isPullback
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) u).isPullback hA_pr_hom
    { toAddObj := inferInstance
      nsmul_surjective := fun m' hm ↦ by
        let Au := (Over.pullback u).obj A
        let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := A) u
        have h_outer : IsPullback ((Over.mapPullbackAdj u).counit.app A).left
            ((m' • 𝟙 Au).left ≫ Au.hom) ((m' • 𝟙 A).left ≫ A.hom) u := by
          simpa only [Over.w] using gbc.isPullback
        have h_pb_sq : IsPullback ((Over.mapPullbackAdj u).counit.app A).left
            (m' • 𝟙 Au).left (m' • 𝟙 A).left
            ((Over.mapPullbackAdj u).counit.app A).left :=
          IsPullback.of_bot h_outer (gbc.nsmul_id_comp m').symm gbc.isPullback
        exact MorphismProperty.of_isPullback h_pb_sq (h_nsmul_surj m' hm) }
  obtain ⟨ν, hν_add, hν⟩ :=
    @exists_isAdditive_comp_eq_of_isIsogeny (TrivSqZeroExt k k) _ _
      ((Over.pullback z₀).obj A) ((Over.pullback z₀).obj A)
      ((Over.pullback z_l).obj A)
      inferInstance (h_ab_pull z₀) (h_ab_pull z_l)
      (p • 𝟙 ((Over.pullback z₀).obj A)) h_isog_z₀ G hG_add
      (fun {C} _ _ _ _ _ y hy ↦
        rmModuli2_deform_inj_fib A hA_sm D hW hlie τ hφ_τ hred l hm_l hz₀ hq₀ hq
          h_coord_0 G hG_agree y hy)
  exact ⟨G, ν, hν_add, hG_red, hν⟩

open scoped MonObj in
lemma rmModuli2_dualNumber_of_add [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (toBase : rmModuli2 Xsh ⟶ Spec (.of O))
    (htoBase : rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {x₀ : Spec (.of k) ⟶ rmModuli2 Xsh}
    {z₀ z_l : Spec (.of (TrivSqZeroExt k k)) ⟶ rmModuli2 Xsh}
    (hz₀ : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z_l = x₀)
    (h_base : z_l ≫ toBase = z₀ ≫ toBase) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    IsIsogeny (p • 𝟙 ((Over.pullback x₀).obj A₂.toOver)) →
    ∀ (G : (Over.pullback z₀).obj A₂.toOver ⟶ (Over.pullback z_l).obj A₂.toOver),
      rmModuli2FiberMap A₂.toOver hq₀ ≫ G = p • rmModuli2FiberMap A₂.toOver hq →
      ∀ (ν : (Over.pullback z₀).obj A₂.toOver ⟶ (Over.pullback z_l).obj A₂.toOver),
        (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)) ≫ ν = G →
        IsAddMonHom ν → z_l = z₀ := by
  intro _ _ _ h_isog_x₀ G hG_red ν hν hν_add
  have hν_red :
      (Over.pullback (sqZeroReduction k k)).map ν ≫
          (Over.pullbackComp (sqZeroReduction k k) z_l).inv.app A₂.toOver ≫
          eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq) =
        (Over.pullbackComp (sqZeroReduction k k) z₀).inv.app A₂.toOver ≫
          eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A₂.toOver) hq₀) :=
    rmModuli2_deform_inj_red A₂.toOver h_isog_x₀ hq₀ hq G hG_red ν hν
  let ν_ab : (A₂.baseChange z₀).toOver ⟶ (A₂.baseChange z_l).toOver := ν
  let _ : IsMonHom ν_ab :=
    isMonHom_of_isAddMonHom_baseChange (TrivSqZeroExt.fstHom k k k) z₀ z_l A₂ ν hν_add
  exact (rmModuli2_eq_of_dualNumber_hom hT Xsh hpic A₂ eA toBase htoBase hz₀ hq₀ hq h_base ν_ab hν_red).symm

lemma rmModuli2_deform_inj_aux [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (hpic : RMPicSqZeroBound Xsh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    (h_relDim : PureRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom)
    (toBase : rmModuli2 Xsh ⟶ Spec (.of O))
    (htoBase : rmModuli2π Xsh ≫ toBase = Xsh.U_sh.ι ≫ Csh.scheme.hom)
    {V_arc : Type} [CommRing V_arc] [ValuativeArc V_arc]
    {arc_U : Spec (.of V_arc) ⟶ Xsh.U_sh.toScheme}
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (χ : V_arc →+* k) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    let x₁ := specMap χ ≫ arc_U
    let x₀ := x₁ ≫ rmModuli2π Xsh
    ∀ (D : RMModuli2PTorsionHopfData A₂.toOver p x₀)
      {W : (rmModuli2 Xsh).Opens} (hW : IsAffineOpen W)
      {V : A₂.toOver.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A₂.toOver.left, V)}
      {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(rmModuli2 Xsh, W)},
      IsLieChart A₂.toOver hW.fromSpec V z m →
      ∀ {M : Type} [AddCommGroup M] [Module k M]
        {φ_τ : Γ(rmModuli2 Xsh, W) ⟶ .of (TrivSqZeroExt k (Module.Dual k M))}
        (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ rmModuli2 Xsh),
        Spec.map φ_τ ≫ hW.fromSpec = τ →
        ∀ (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀),
        τ ≫ toBase =
          specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫ x₀ ≫ toBase →
        ∀ (l : M),
        (∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
          {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
            (Over.pullback τ).obj A₂.toOver},
          TangentBound.toSqZeroSpec C ≫ Z =
            (rmModuli2FiberMap_isGroupBaseChange A₂.toOver hred).pointEquiv
              (specOver.map f ≫ D.ι) →
          ∀ j : Fin (Module.finrank ℚ F),
          (tangentCoords z
            ((isGroupBaseChange_counit (O := 𝓞 F) (A := A₂.toOver) τ).pointEquiv (p • Z)) j).snd l =
            0) →
        specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
          specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ := by
  classical
  intro _ _ _ x₁ x₀ D W hW V z m hlie M _ _ φ_τ τ hφ_τ hred hbase l h_coord_0
  have hA_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr ⟨A₂.smooth, h_relDim⟩
  let m_l := specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom
  let z_l := m_l ≫ τ
  let z₀ := specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀
  have hq₀ : sqZeroReduction k k ≫ z₀ = x₀ := by
    dsimp only [z₀, sqZeroReduction, specMap]; rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have h_id : CommRingCat.ofHom ((TrivSqZeroExt.fstHom k k k).toRingHom.comp
        (algebraMap k (TrivSqZeroExt k k))) = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun c ↦ by simp)
    rw [h_id, Spec.map_id, Category.id_comp]
  have hq : sqZeroReduction k k ≫ z_l = x₀ := by
    rw [← hred]; dsimp only [z_l, m_l, sqZeroReduction, specMap]
    rw [← Category.assoc, ← Spec.map_comp]
    exact congrArg (Spec.map · ≫ τ) (CommRingCat.hom_ext (by ext; simp))
  have h_base : z_l ≫ toBase = z₀ ≫ toBase := by
    rw [Category.assoc, hbase]; dsimp only [z_l, z₀, m_l, specMap]
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp]
    exact congrArg (Spec.map · ≫ x₀ ≫ toBase) (CommRingCat.hom_ext (by ext <;> simp))
  have h_isog_z₀ : IsIsogeny (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)) :=
    rmModuli2_deform_inj_isog Xsh A₂ eA act h_act_eA χ
  obtain ⟨G, ν, hν_add, hG_red, hν⟩ :=
    rmModuli2_deform_inj_nu A₂.toOver A₂.smooth A₂.isProper hA_sm
      (fun m' hm ↦ by
        have hs := (rmModuli2_isAbelianScheme Xsh A₂ eA act h_act_eA).nsmul_surjective m' hm
        rw [← Nat.cast_smul_eq_nsmul (𝓞 F) m'] at hs ⊢
        exact hs)
      D hW hlie τ hφ_τ hred l rfl rfl hq₀ hq h_isog_z₀ h_coord_0
  have h_isog_x₀ : IsIsogeny (p • 𝟙 ((Over.pullback x₀).obj A₂.toOver)) :=
    rmModuli2_deform_inj_isog_x₀ (p := p) Xsh A₂ eA act h_act_eA χ
  exact rmModuli2_dualNumber_of_add hT Xsh hpic A₂ eA act toBase htoBase rfl hq₀ hq h_base
    h_isog_x₀ G hG_red ν hν hν_add

omit [NumberField.IsTotallyReal F] in
lemma rmModuli2_deform_prim
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {S : Scheme.{0}} (A : Over S) [AddGrpObj A] [IsCommAddMonObj A] [ModuleObj (𝓞 F) A]
    (hA_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) A.hom)
    {x₀ : Spec (.of k) ⟶ S} (D : RMModuli2PTorsionHopfData A p x₀)
    {W : S.Opens} (hW : IsAffineOpen W)
    {V : A.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A.left, V)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(S, W)}
    (hlie : IsLieChart A hW.fromSpec V z m)
    {M : Type} [AddCommGroup M] [Module k M]
    {φ_τ : Γ(S, W) ⟶ .of (TrivSqZeroExt k (Module.Dual k M))}
    (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ S)
    (hφ_τ : Spec.map φ_τ ≫ hW.fromSpec = τ)
    (hred : sqZeroReduction k (Module.Dual k M) ≫ τ = x₀)
    (l : M) (j : Fin (Module.finrank ℚ F)) (κ_val : D.S_alg)
    (h_coord_val : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A},
      TangentBound.toSqZeroSpec C ≫ Z =
        (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv (specOver.map f ≫ D.ι) →
      (tangentCoords z ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ).pointEquiv (p • Z)) j).snd l =
        f κ_val) :
    κ_val ∈ primSubmodule D.H := by
  classical
  let hbc_red := rmModuli2FiberMap_isGroupBaseChange A hred
  let hbc_τ := isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ
  have h_spec_comp {A' B C' : Type} [CommRing A'] [Algebra k A'] [CommRing B] [Algebra k B]
      [CommRing C'] [Algebra k C'] (f : A' →ₐ[k] B) (h : B →ₐ[k] C') :
      specOver.map (h.comp f) = specOver.map h ≫ specOver.map f :=
    Over.OverMorphism.ext (by simp [specOver.map, ← Spec.map_comp]; rfl)
  have h_lie_spec (C : Type) [CommRing C] [Algebra k C] :
      Spec.map (φ_τ ≫ CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ≫
          hW.fromSpec =
        specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C)) ≫ τ := by
    rw [Spec.map_comp_assoc, hφ_τ]
  have h_p_fac {C : Type} [CommRing C] [Algebra k C] (f : D.S_alg →ₐ[k] C) : p • (specOver.map f ≫ D.ι) = 0 := by
    rw [← AddMonObj.comp_nsmul, (by simpa [comp_nsmul] using D.isKer.comp_eq_zero : p • D.ι = 0),
      AddMonObj.comp_zero]
  have h_inf_τ {C : Type} [CommRing C] [Algebra k C]
      {Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A}
      {y : specOver k C ⟶ (Over.pullback x₀).obj A}
      (hY : TangentBound.toSqZeroSpec C ≫ Y = hbc_red.pointEquiv y) (hy : p • y = 0) :
      IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom)
        (hbc_τ.pointEquiv (p • Y)) := by
    rw [hbc_τ.pointEquiv_apply]
    exact rmModuli2_deform_inf_abs A p ((Over.pullback τ).obj A)
      ((Over.mapPullbackAdj τ).counit.app A)
      (by have hz := (hbc_τ.pointEquiv
            (T := (Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C))).map_zero
          rwa [hbc_τ.pointEquiv_apply] at hz)
      hY (by rw [← map_nsmul, hy, map_zero])
  have : Nontrivial (TensorProduct k D.S_alg D.S_alg) := RingHom.domain_nontrivial
    ((Algebra.TensorProduct.lid k k).toAlgHom.comp (Algebra.TensorProduct.map D.H.counit D.H.counit)).toRingHom
  have : FiniteDimensional k D.S_alg := D.isKer.finite
  have : FiniteDimensional k (TensorProduct k D.S_alg D.S_alg) := inferInstance
  obtain ⟨γ, _, R_loc, _, _, _, _, e₂, _⟩ :=
    rmModuli2_artinian_local_factors k (TensorProduct k D.S_alg D.S_alg)
  apply e₂.injective; ext c
  let q : TensorProduct k D.S_alg D.S_alg →ₐ[k] R_loc c := (Pi.evalAlgHom k R_loc c).comp e₂.toAlgHom
  let f₀ := q.comp D.H.comul
  let f₁ := q.comp Algebra.TensorProduct.includeLeft
  let f₂ := q.comp Algebra.TensorProduct.includeRight
  obtain ⟨Z₁, hZ₁⟩ := rmModuli2_deform_point_lift A hA_sm hred (specOver.map f₁ ≫ D.ι)
  obtain ⟨Z₂, hZ₂⟩ := rmModuli2_deform_point_lift A hA_sm hred (specOver.map f₂ ≫ D.ι)
  have hZ₀ : TangentBound.toSqZeroSpec (R_loc c) ≫ (Z₁ + Z₂) =
      hbc_red.pointEquiv (specOver.map f₀ ≫ D.ι) := by
    rw [comp_add, hZ₁, hZ₂, ← map_add, h_spec_comp D.H.comul q, h_spec_comp _ q,
      h_spec_comp _ q, Category.assoc, Category.assoc, Category.assoc, ← comp_add, ← D.comul_spec]
  have h_add := hlie.tangentCoords_add (h_lie_spec (R_loc c))
    (h_inf_τ hZ₁ (h_p_fac _)) (h_inf_τ hZ₂ (h_p_fac _))
  rw [← map_add, ← smul_add] at h_add
  change q (D.H.comul κ_val) = q (κ_val ⊗ₜ[k] 1 + 1 ⊗ₜ[k] κ_val)
  rw [map_add]
  change f₀ κ_val = f₁ κ_val + f₂ κ_val
  rw [← h_coord_val f₀ hZ₀, ← h_coord_val f₁ hZ₁, ← h_coord_val f₂ hZ₂]
  exact congrArg (fun x : M →ₗ[k] R_loc c ↦ x l) (congrArg TrivSqZeroExt.snd (congrFun h_add j))


end Lib.HilbertModularForms.Geometry.Engine
