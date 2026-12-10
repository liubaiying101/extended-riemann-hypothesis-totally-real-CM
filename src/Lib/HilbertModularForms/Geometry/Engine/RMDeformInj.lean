module

public import Lib.HilbertModularForms.Geometry.Engine.RMEFiberIso
public import Lib.Shimura.Deformation.TangentBound
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import Lib.HilbertModularForms.Geometry.Engine.RMArtinianDeform
import Lib.HilbertModularForms.Geometry.Engine.RMDeformAux
import Lib.HilbertModularForms.Geometry.Engine.RMDerivKill
import Lib.HilbertModularForms.Geometry.Engine.RMPowerTorsionHopf
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.RingTheory.CohenMacaulay.Ring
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

lemma exists_rmModuli2_deformation_injection [IsNoetherianRing O]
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
    (_ : ValuativeArc.genericPt (O := V_arc) ≫ arc_U = Xsh.ηU (Xsh.τ₀, 0))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (χ : V_arc →+* k) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    let x₁ := specMap χ ≫ arc_U
    let x₀ := x₁ ≫ rmModuli2π Xsh
    ∀ (D : RMModuli2PTorsionHopfData A₂.toOver p x₀)
      {W : (rmModuli2 Xsh).Opens} (hW : IsAffineOpen W)
      {φ₀ : Γ(rmModuli2 Xsh, W) ⟶ .of k}, Spec.map φ₀ ≫ hW.fromSpec = x₀ →
      ∀ {V : A₂.toOver.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A₂.toOver.left, V)}
      {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(rmModuli2 Xsh, W)},
      IsLieChart A₂.toOver hW.fromSpec V z m →
      ∀ {M : Type} [AddCommGroup M] [Module k M]
        (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ rmModuli2 Xsh),
        sqZeroReduction k (Module.Dual k M) ≫ τ = x₀ →
        τ ≫ toBase =
          specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫ x₀ ≫ toBase →
        (∀ l : M,
          specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
            specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ → l = 0) →
        ∃ κ : M →ₗ[k] (Fin (Module.finrank ℚ F) → primSubmodule D.H_inv),
          Function.Injective κ ∧
          ∀ (l : M) (a : 𝓞 F) (j : Fin (Module.finrank ℚ F)),
            D.α_act a (κ l j).val.val =
              ∑ t : Fin (Module.finrank ℚ F), φ₀.hom (m a j t) • (κ l t).val.val := by
  classical
  intro _ _ _ x₁ x₀ D W hW φ₀ hφ₀ V z m hlie M _ _ τ hred hbase hconst
  have hA_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) A₂.toOver.hom :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr ⟨A₂.smooth, h_relDim⟩
  let g := Module.finrank ℚ F
  let Rτ := TrivSqZeroExt k (Module.Dual k M)
  have : IsLocalRing Rτ := TrivSqZeroExt.isLocalRing
  have h_τ_W : LandsIn τ W := isSqZeroExt_fstHom.landsIn_of_comp <| by
    rw [hred, ← hW.opensRange_fromSpec, ← hφ₀]; exact landsIn_opensRange.mpr ⟨φ₀, rfl⟩
  obtain ⟨φ_τ, hφ_τ⟩ := landsIn_opensRange.mp (by rwa [hW.opensRange_fromSpec])
  have hφ_fst : φ_τ ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom k k (Module.Dual k M)).toRingHom = φ₀ := by
    apply Spec.map_inj.mp; apply (cancel_mono hW.fromSpec).mp; rw [Spec.map_comp_assoc, hφ_τ, hred, hφ₀]
  let hbc_red := rmModuli2FiberMap_isGroupBaseChange A₂.toOver hred
  let hbc_τ := isGroupBaseChange_counit (O := 𝓞 F) (A := A₂.toOver) τ
  have h_spec_comp {A B C' : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
      [CommRing C'] [Algebra k C'] (f : A →ₐ[k] B) (h : B →ₐ[k] C') :
      specOver.map (h.comp f) = specOver.map h ≫ specOver.map f :=
    Over.OverMorphism.ext (by simp [specOver.map, ← Spec.map_comp]; rfl)
  have h_lie_spec (C : Type) [CommRing C] [Algebra k C] :
      Spec.map (φ_τ ≫ CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ≫
          hW.fromSpec =
        specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C)) ≫ τ := by
    rw [Spec.map_comp_assoc, hφ_τ]
  have : Nontrivial D.S_alg := D.H.counit.toRingHom.domain_nontrivial
  have : FiniteDimensional k D.S_alg := D.isKer.finite
  obtain ⟨ι, _, S_loc, _, _, _, _, e, h_fac⟩ := rmModuli2_artinian_local_factors k D.S_alg
  let π (α : ι) : D.S_alg →ₐ[k] S_loc α := (Pi.evalAlgHom k S_loc α).comp e.toAlgHom
  have h_inf_τ {C : Type} [CommRing C] [Algebra k C]
      {Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A₂.toOver}
      {y : specOver k C ⟶ (Over.pullback x₀).obj A₂.toOver}
      (hY : TangentBound.toSqZeroSpec C ≫ Y = hbc_red.pointEquiv y) (hy : p • y = 0) :
      IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom)
        (hbc_τ.pointEquiv (p • Y)) := by
    rw [hbc_τ.pointEquiv_apply]
    exact rmModuli2_deform_inf_abs A₂.toOver p ((Over.pullback τ).obj A₂.toOver)
      ((Over.mapPullbackAdj τ).counit.app A₂.toOver)
      (by have hz := (hbc_τ.pointEquiv
            (T := (Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C))).map_zero
          rwa [hbc_τ.pointEquiv_apply] at hz)
      hY (by rw [← map_nsmul, hy, map_zero])
  have h_p_fac {C : Type} [CommRing C] [Algebra k C] (f : D.S_alg →ₐ[k] C) : p • (specOver.map f ≫ D.ι) = 0 := by
    rw [← AddMonObj.comp_nsmul, (by simpa [comp_nsmul] using D.isKer.comp_eq_zero : p • D.ι = 0),
      AddMonObj.comp_zero]
  choose Y_α hY_α using fun α : ι ↦
    rmModuli2_deform_point_lift A₂.toOver hA_sm hred (specOver.map (π α) ≫ D.ι)
  let κ₀ : M →ₗ[k] (Fin g → D.S_alg) :=
    { toFun l j := e.symm fun α ↦ (tangentCoords z (hbc_τ.pointEquiv (p • Y_α α)) j).snd l
      map_add' l₁ l₂ := by ext j; simp only [LinearMap.map_add, Pi.add_apply]; rw [← map_add]; rfl
      map_smul' c l := by ext j; simp only [LinearMap.map_smul, Pi.smul_apply]; rw [← map_smul]; rfl }
  have h_coord_lift {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A₂.toOver}
      (hZ : TangentBound.toSqZeroSpec C ≫ Z = hbc_red.pointEquiv (specOver.map f ≫ D.ι))
      (l : M) (j : Fin g) :
      (tangentCoords z (hbc_τ.pointEquiv (p • Z)) j).snd l = f (κ₀ l j) := by
    obtain ⟨α, h, rfl⟩ := h_fac C f
    let Z' := TangentBound.sqZeroSpecMap (M := M) h ≫ Y_α α
    have hZ' : TangentBound.toSqZeroSpec C ≫ Z' =
        hbc_red.pointEquiv (specOver.map (h.comp (π α)) ≫ D.ι) := by
      simpa [h_spec_comp, Category.assoc] using rmModuli2_deform_sq_nat A₂.toOver hred h (hY_α α)
    rw [rmModuli2_deform_p_unique ((Over.pullback τ).obj A₂.toOver)
      ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hbc_τ.isPullback hA_sm)
      Z Z' (hZ.trans hZ'.symm)]
    have h_comp : hbc_τ.pointEquiv (p • Z') =
        (Over.map τ).map (TangentBound.sqZeroSpecMap (M := M) h) ≫ hbc_τ.pointEquiv (p • Y_α α) := by
      dsimp only [Z']
      rw [map_nsmul, hbc_τ.pointEquiv_apply, Functor.map_comp, Category.assoc,
        ← hbc_τ.pointEquiv_apply, ← comp_nsmul, ← map_nsmul]
    rw [h_comp, IsEtaleChart.tangentCoords_comp (hlie.zero_landsIn (h_lie_spec (S_loc α)))
      (h_inf_τ (hY_α α) (h_p_fac _)) _ rfl]
    simp [κ₀]
  have h_equiv (l : M) (a : 𝓞 F) (j : Fin g) :
      D.α_act a (κ₀ l j) = ∑ t : Fin g, φ₀.hom (m a j t) • κ₀ l t := by
    apply e.injective; ext α
    have h_lift_a : TangentBound.toSqZeroSpec (S_loc α) ≫ (a • Y_α α) =
        hbc_red.pointEquiv (specOver.map ((π α).comp (D.α_act a)) ≫ D.ι) := by
      rw [ModuleObj.comp_smul, hY_α α, ← LinearEquiv.map_smul]; congr 1
      rw [h_spec_comp (D.α_act a) (π α), Category.assoc, D.α_act_spec, ModuleObj.comp_smul]
    have h_inf := h_inf_τ (hY_α α) (h_p_fac _)
    have h_fst (t : Fin g) : (tangentCoords z (hbc_τ.pointEquiv (p • Y_α α)) t).fst = 0 :=
      IsEtaleChart.map_tangentCoords_eq_zero (hlie.zero_landsIn (h_lie_spec (S_loc α))) h_inf t
    have h_lhs := h_coord_lift ((π α).comp (D.α_act a)) h_lift_a l j
    rw [smul_comm p a (Y_α α), hbc_τ.pointEquiv.map_smul,
      ((hlie.2 (h_lie_spec (S_loc α))).2 h_inf).1 a, Matrix.mulVec, dotProduct] at h_lhs
    simp only [TrivSqZeroExt.snd_sum, Matrix.map_apply, CommRingCat.hom_comp, RingHom.coe_comp,
      Function.comp_apply, CommRingCat.hom_ofHom, TangentBound.sqZeroMap_apply, Algebra.ofId_apply,
      TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
      add_zero, h_fst] at h_lhs
    have h_coeff (t : Fin g) : (φ_τ.hom (m a j t)).fst = φ₀.hom (m a j t) :=
      ConcreteCategory.congr_hom hφ_fst (m a j t)
    simpa [κ₀, π, h_coeff, Algebra.smul_def, map_sum, map_smul] using h_lhs.symm
  have h_prim (l : M) (j : Fin g) : κ₀ l j ∈ primSubmodule D.H :=
    rmModuli2_deform_prim A₂.toOver hA_sm D hW hlie τ hφ_τ hred l j (κ₀ l j)
      fun {C} _ _ _ f {Z} hZ ↦ h_coord_lift f hZ l j
  have h_inv (l : M) (j : Fin g) : κ₀ l j ∈ frobeniusInvariantSubalg D.H p :=
    mem_frobeniusInvariant_of_prim_of_quot_eq_zero D.H p (h_prim l j) <|
      rmModuli2_deform_quot_eq_zero D ((Over.pullback τ).obj A₂.toOver)
        ((smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback hbc_τ.isPullback hA_sm)
        (fun f ↦ hbc_red.pointEquiv (specOver.map f ≫ D.ι))
        (fun h f ↦ by
          simp only [h_spec_comp, Category.assoc, hbc_red.pointEquiv_apply, Functor.map_comp])
        (fun Z ↦ (tangentCoords z (hbc_τ.pointEquiv (p • Z)) j).snd l)
        (fun _ _ h ↦ by rw [h])
        (κ₀ l j) (h_prim l j)
        fun {C} _ _ _ f {Z} hZ ↦ h_coord_lift f hZ l j
  let κ : M →ₗ[k] (Fin g → primSubmodule D.H_inv) :=
    { toFun l j := ⟨⟨κ₀ l j, h_inv l j⟩, by
        obtain ⟨r, hr⟩ := (frobeniusInvariantSubalg D.H p).val.toLinearMap.exists_leftInverse_of_injective
          (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
        have hra (a) : r ((frobeniusInvariantSubalg D.H p).val a) = a := LinearMap.congr_fun hr a
        have hr_inv (x : TensorProduct k (frobeniusInvariantSubalg D.H p) (frobeniusInvariantSubalg D.H p)) :
            TensorProduct.map r r (Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val
              (frobeniusInvariantSubalg D.H p).val x) = x := by
          induction x using TensorProduct.inductionOn with
          | tmul a b => rw [Algebra.TensorProduct.map_tmul, TensorProduct.map_tmul, hra, hra]
          | add x y hx hy => rw [map_add, map_add, hx, hy]
        have h_eq : Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val
              (frobeniusInvariantSubalg D.H p).val (D.H_inv.comul ⟨κ₀ l j, h_inv l j⟩) =
            Algebra.TensorProduct.map (frobeniusInvariantSubalg D.H p).val
              (frobeniusInvariantSubalg D.H p).val
              (⟨κ₀ l j, h_inv l j⟩ ⊗ₜ[k] 1 + 1 ⊗ₜ[k] ⟨κ₀ l j, h_inv l j⟩) := by
          rw [D.H_inv_comul, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
            map_one]
          exact h_prim l j
        have h_l := congrArg (TensorProduct.map r r) h_eq
        rw [hr_inv, hr_inv] at h_l; exact h_l⟩
      map_add' l₁ l₂ := by ext j; simp
      map_smul' c l := by ext j; simp }
  refine ⟨κ, (injective_iff_map_eq_zero κ).mpr fun l hl ↦ hconst l ?_, h_equiv⟩
  have hκ0 : ∀ j, κ₀ l j = 0 := fun j ↦ congrArg (fun f ↦ (f j).val.val) hl
  exact rmModuli2_deform_inj_aux hT Xsh hpic A₂ eA act h_act_eA h_relDim toBase htoBase χ D hW hlie
    τ hφ_τ hred hbase l fun {C} _ _ _ f {Z} hZ j ↦ by rw [h_coord_lift f hZ l j, hκ0 j, map_zero]

lemma rmModuli2_finrank_tangent_le [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O))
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
    (hred : IsReduced (rmModuli2 Xsh))
    {V : Type} [CommRing V] [ValuativeArc V]
    {arc_U : Spec (.of V) ⟶ Xsh.U_sh.toScheme}
    (hy : ValuativeArc.genericPt (O := V) ≫ arc_U = Xsh.ηU (Xsh.τ₀, 0))
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] (χ : V →+* k)
    (M : ModuleCat k)
    (τ : Spec (.of (TrivSqZeroExt k (Module.Dual k M))) ⟶ rmModuli2 Xsh)
    (h_red_τ : sqZeroReduction k (Module.Dual k M) ≫ τ = (specMap χ ≫ arc_U) ≫ rmModuli2π Xsh)
    (hbase : τ ≫ toBase =
      specMap (algebraMap k (TrivSqZeroExt k (Module.Dual k M))) ≫
        ((specMap χ ≫ arc_U) ≫ rmModuli2π Xsh) ≫ toBase)
    (hconst : ∀ l : M,
      specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ =
        specMap (algebraMap k (TrivSqZeroExt k k)) ≫ ((specMap χ ≫ arc_U) ≫ rmModuli2π Xsh) →
      l = 0) :
    Module.finrank k M ≤ Module.finrank ℚ F := by
  let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
  let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
  let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
  obtain ⟨D⟩ := exists_rmModuli2_pTorsionHopfData hT Xsh A₂ eA act h_act_eA hy χ
  obtain ⟨W, hW, φ₀, hφ₀, V_u, z, m, l₀, hlie, hspan⟩ :=
    exists_dual_generator_of_rmModuli2 hdiscr Xsh A₂ eA act h_act_eA h_relDim toBase hred
      ((specMap χ ≫ arc_U) ≫ rmModuli2π Xsh)
  obtain ⟨κ, hκ_inj, hκ_act⟩ :=
    exists_rmModuli2_deformation_injection hT Xsh hpic A₂ eA act h_act_eA h_relDim toBase htoBase
      hy χ D hW hφ₀ hlie τ h_red_τ hbase hconst
  let Φ : M →ₗ[k] primSubmodule D.H_inv :=
    { toFun := fun l ↦ ∑ j : Fin (Module.finrank ℚ F), l₀ j • κ l j
      map_add' := fun l₁ l₂ ↦ by simp [smul_add, Finset.sum_add_distrib]
      map_smul' := fun c l ↦ by simp [smul_comm c, Finset.smul_sum] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    apply hκ_inj
    rw [map_zero]
    have hl_S : ∑ j : Fin (Module.finrank ℚ F), l₀ j • (κ l j).val.val = 0 := by
      have h0 := congrArg (fun x : primSubmodule D.H_inv ↦ x.val.val) hl
      simpa [Φ] using h0
    let E : (Fin (Module.finrank ℚ F) → k) →ₗ[k] D.S_alg :=
      Fintype.linearCombination k (fun t : Fin (Module.finrank ℚ F) ↦ (κ l t).val.val)
    have hker : ∀ a : 𝓞 F, ((m a).map φ₀.hom)ᵀ *ᵥ l₀ ∈ LinearMap.ker E := by
      intro a
      rw [LinearMap.mem_ker]
      have h0 := congrArg (D.α_act a) hl_S
      rw [map_zero, map_sum] at h0
      simp only [AlgHom.map_smul_of_tower, hκ_act, Finset.smul_sum, smul_smul] at h0
      rw [Finset.sum_comm] at h0
      simpa [E, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Finset.sum_smul,
        mul_comm] using h0
    have hker_top : LinearMap.ker E = ⊤ :=
      top_le_iff.mp (hspan ▸ Submodule.span_le.mpr (Set.range_subset_iff.mpr hker))
    ext i
    have hi : E (Pi.single i 1) = 0 := by
      rw [← LinearMap.mem_ker, hker_top]
      trivial
    have hi' : (κ l i).val.val = 0 := by
      simpa [E, Fintype.linearCombination_apply_single] using hi
    exact hi'
  have : FiniteDimensional k D.S_alg := D.isKer.finite
  have : Module.Finite k (frobeniusInvariantSubalg D.H p) :=
    Module.Finite.of_injective (frobeniusInvariantSubalg D.H p).val.toLinearMap
      Subtype.val_injective
  have : Module.Finite k (primSubmodule D.H_inv) :=
    Module.Finite.of_injective (primSubmodule D.H_inv).subtype Subtype.val_injective
  exact (LinearMap.finrank_le_finrank_of_injective hΦ_inj).trans D.prim_le


end Lib.HilbertModularForms.Geometry.Engine
