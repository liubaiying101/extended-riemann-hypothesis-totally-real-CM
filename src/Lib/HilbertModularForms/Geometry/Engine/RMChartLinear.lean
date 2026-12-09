module

public import Lib.HilbertModularForms.Geometry.Engine.RMAddModuleObj
import Lib.HilbertModularForms.Geometry.Engine.RMComplexDense
import Lib.HilbertModularForms.Geometry.Engine.RMEFiberIso
import Lib.HilbertModularForms.Geometry.Engine.RMLieChartHelpers
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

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

lemma rmModuli2ChartLinearEquiv [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    {V_op : A₂.toOver.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A₂.toOver.left, V_op)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ} :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    IsLieChart A₂.toOver (Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh) V_op z m →
    ∃ D : RMComplexSpace F ≃ₗ[ℂ] (Fin (Module.finrank ℚ F) → ℂ),
      ∀ a v, D (rmIntAction a v) = m a *ᵥ D v := by
  intro _ _ _ hlie
  let φ₂w₀ : Spec (.of ℂ) ⟶ rmModuli2 Xsh := Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh
  let hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := A₂.toOver) φ₂w₀
  let p := (Over.mapPullbackAdj φ₂w₀).counit.app A₂.toOver
  obtain ⟨e_ℂ_iso, he_ℂ_add, he_ℂ_inv_add, he_ℂ_lin, he_ℂ_inv_lin⟩ :=
    rmModuli2_eFiber_iso Xsh A₂ eA act h_act_eA (rfl : Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh = φ₂w₀)
  let _ : IsAddMonHom e_ℂ_iso.hom := he_ℂ_add
  let _ : IsAddMonHom e_ℂ_iso.inv := he_ℂ_inv_add
  let _ : IsLinear (R := 𝓞 F) e_ℂ_iso.hom := he_ℂ_lin
  let _ : IsLinear (R := 𝓞 F) e_ℂ_iso.inv := he_ℂ_inv_lin
  let u_raw := Xsh.u (Xsh.τ₀, 0)
  let exp₂ : RMComplexSpace F →+ (𝟙_ (Over (Spec (.of ℂ))) ⟶ (Over.pullback φ₂w₀).obj A₂.toOver) :=
    AddMonoidHom.mk' (fun w ↦ u_raw.expMap w ≫ e_ℂ_iso.inv)
      (fun w₁ w₂ ↦ by rw [map_add, add_comp])
  have hexp_hol (z₀ : RMComplexSpace F) : HolomorphicAt (atGeneric exp₂) z₀ := by
    change HolomorphicAt (fun w ↦ atGeneric u_raw.expMap w ≫ e_ℂ_iso.inv.left) z₀
    exact (u_raw.immersive z₀).1.comp_hom e_ℂ_iso.inv.left
  have hexp_imm : IsHolomorphicImmersionAt (atGeneric exp₂) 0 := by
    refine ⟨hexp_hol 0, fun v hv ↦ (u_raw.immersive 0).2 v ?_⟩
    have hv' := hv.comp_hom e_ℂ_iso.hom.left
    have hfn : (fun w ↦ atGeneric exp₂ w ≫ e_ℂ_iso.hom.left) = atGeneric u_raw.expMap := by
      ext w
      change (u_raw.expMap w ≫ e_ℂ_iso.inv).left ≫ e_ℂ_iso.hom.left = (u_raw.expMap w).left
      rw [← Over.comp_left, Category.assoc, e_ℂ_iso.inv_hom_id, Category.comp_id]
    have h0 : atGeneric exp₂ 0 ≫ e_ℂ_iso.hom.left = atGeneric u_raw.expMap 0 := congrFun hfn 0
    rw [hfn, Category.assoc, h0] at hv'
    exact hv'
  choose τ₀ jet using fun v : RMComplexSpace F ↦ hexp_imm.1.exists_isJet (M := ℂ) (.applyₗ v)
  let τv (v : RMComplexSpace F) :
      specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ (Over.pullback φ₂w₀).obj A₂.toOver :=
    Over.homMk (τ₀ v) (by
      simpa using (jet v).comp_base_eq fun w ↦ (exp₂ w).w)
  have zero_p :
      (AddMonObj.zero (X := (Over.pullback φ₂w₀).obj A₂.toOver)).left ≫ p.left =
        φ₂w₀ ≫ (AddMonObj.zero (X := A₂.toOver)).left := by
    have h := hbc.pullSection_comp (0 : 𝟙_ (Over (rmModuli2 Xsh)) ⟶ A₂.toOver)
    rw [map_zero] at h
    simpa [p, Hom.zero_def] using h
  have zero_mem : LandsIn (φ₂w₀ ≫ (AddMonObj.zero (X := A₂.toOver)).left) V_op := by
    simpa [Hom.zero_def] using hlie.zero_landsIn (φ := 𝟙 (CommRingCat.of ℂ))
      (by rw [Spec.map_id, Category.id_comp])
  have h_inf (v : RMComplexSpace F) :
      IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom) (hbc.pointEquiv (τv v)) := by
    refine Over.OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    have h_sec : specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) = 𝟙 _ := by
      rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact (congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext fun _ ↦ rfl)).trans
        (Spec.map_id _)
    rw [Hom.zero_def]
    change (exp₂ 0).left ≫ p.left =
      (specMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ φ₂w₀) ≫
        (AddMonObj.zero (X := A₂.toOver)).left
    rw [map_zero, Hom.zero_def]
    change (𝟙 _ ≫ (AddMonObj.zero (X := (Over.pullback φ₂w₀).obj A₂.toOver)).left) ≫ p.left = _
    rw [Category.id_comp, zero_p, ← Category.assoc, h_sec, Category.id_comp]
  let D₀ : RMComplexSpace F →ₗ[ℂ] Fin (Module.finrank ℚ F) → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric exp₂ w ≫ p.left)) 0).toLinearMap
  have dv_eq (v : RMComplexSpace F) : tangentCoords z (hbc.pointEquiv (τv v)) = TrivSqZeroExt.inr ∘ D₀ v := by
    have h0 : LandsIn (atGeneric exp₂ 0 ≫ p.left) V_op := by
      change LandsIn ((exp₂ 0).left ≫ p.left) V_op
      rw [show (exp₂ 0).left = (AddMonObj.zero (X := (Over.pullback φ₂w₀).obj A₂.toOver)).left from
        congrArg CommaMorphism.left (map_zero exp₂), zero_p]
      exact zero_mem
    have h_eq : (hbc.pointEquiv (τv v)).left = τ₀ v ≫ p.left := rfl
    have hz0 : (0 : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫ φ₂w₀) ⟶
          A₂.toOver).left =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ))) ≫ φ₂w₀ ≫
          (AddMonObj.zero (X := A₂.toOver)).left := by
      simp [Hom.zero_def]
    have h_base : atGeneric exp₂ 0 ≫ p.left = φ₂w₀ ≫ (AddMonObj.zero (X := A₂.toOver)).left := by
      change (exp₂ 0).left ≫ p.left = _; rw [map_zero]; exact zero_p
    funext x
    have hp_jet := ((jet v).comp_hom p.left).ofSection_eq h0 (z x)
    have h_reg := PointFn.isRegularOn_ofSection (z x)
      (CommRingCat.ofHom (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)))
      (φ₂w₀ ≫ (AddMonObj.zero (X := A₂.toOver)).left) zero_mem
    simp only [tangentCoords, Function.comp_apply, D₀, LinearMap.pi_apply,
      ContinuousLinearMap.coe_coe, h_eq, hp_jet, hz0, h_reg, h_base]
    exact add_sub_cancel_left _ _
  have D₀_inj : Function.Injective D₀ := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ hexp_imm.2 v ?_
    have h_coords_zero : tangentCoords z (hbc.pointEquiv (τv v)) = 0 := by rw [dv_eq, hv]; rfl
    have τ_zero : hbc.pointEquiv (τv v) = 0 :=
      hlie.1.eq_zero_of_tangentCoords_eq_zero (hlie.2 rfl).1 (h_inf v) h_coords_zero
    have τv_zero : τv v = 0 := hbc.pointEquiv.injective (τ_zero.trans (LinearEquiv.map_zero _).symm)
    have h0_left : (0 : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ (Over.pullback φ₂w₀).obj A₂.toOver).left =
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric exp₂ 0 := by
      change _ = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ (exp₂ 0).left
      rw [map_zero]
      have h_toUnit : (SemiCartesianMonoidalCategory.toUnit
          (specOver ℂ (TrivSqZeroExt ℂ ℂ))).left =
          specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) := by
        simp
      conv_lhs => rw [Hom.zero_def, Over.comp_left, h_toUnit]
      conv_rhs => rw [Hom.zero_def, SemiCartesianMonoidalCategory.toUnit_unique
        (SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), Category.id_comp]
    have const : τ₀ v = specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric exp₂ 0 :=
      (congrArg CommaMorphism.left τv_zero).trans h0_left
    have h_jet_v := jet v
    rwa [const] at h_jet_v
  let D := D₀.linearEquivOfInjective D₀_inj (by simpa using rmComplexSpace_finrank (F := F))
  have τ_F (a : 𝓞 F) (v : RMComplexSpace F) : τv (rmIntAction a v) = a • τv v := by
    have h_jet_F : IsJet (M := ℂ) (atGeneric exp₂) (rmIntAction a 0) (.applyₗ (rmIntAction a v))
        (τ₀ (rmIntAction a v)) := by
      rw [map_zero]
      exact jet (rmIntAction a v)
    have chain : IsJet (fun w ↦ atGeneric exp₂ (rmIntAction a w)) 0 (.applyₗ v) (τ₀ (rmIntAction a v)) :=
      (isJet_comp_iff (rmIntAction a).hasFDerivAt (hexp_hol (rmIntAction a 0))).mpr h_jet_F
    refine Over.OverMorphism.ext (chain.unique ?_)
    have h_jet_smul := (jet v).comp_hom (τ := (τv v).left)
      (Over.Hom.left (a • 𝟙 ((Over.pullback φ₂w₀).obj A₂.toOver)))
    have h_fn : (fun w ↦ atGeneric exp₂ w ≫
        (Over.Hom.left (a • 𝟙 ((Over.pullback φ₂w₀).obj A₂.toOver)))) =
        fun w ↦ atGeneric exp₂ (rmIntAction a w) := funext fun w ↦ by
      change (exp₂ w).left ≫ (Over.Hom.left (a • 𝟙 ((Over.pullback φ₂w₀).obj A₂.toOver))) =
        (exp₂ (rmIntAction a w)).left
      rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
      congr 1
      change a • (u_raw.expMap w ≫ e_ℂ_iso.inv) = u_raw.expMap (rmIntAction a w) ≫ e_ℂ_iso.inv
      rw [← IsLinear.smul_comp, Xsh.u_smul (Xsh.τ₀, 0)]
    have h_τ : (τv v).left ≫ (Over.Hom.left (a • 𝟙 ((Over.pullback φ₂w₀).obj A₂.toOver))) =
        (a • τv v).left := by
      rw [← Over.comp_left, ModuleObj.comp_smul, Category.comp_id]
    rw [h_fn, h_τ] at h_jet_smul
    exact h_jet_smul
  refine ⟨D, fun a v ↦ ?_⟩
  obtain ⟨h_act, -⟩ := (hlie.2 rfl).right (h_inf v)
  have h_snd := congrArg (fun c ↦ TrivSqZeroExt.snd ∘ c) (h_act a)
  rw [← map_smul hbc.pointEquiv, ← τ_F, dv_eq, dv_eq] at h_snd
  simpa [mulVec_eq_sum, TrivSqZeroExt.snd_sum, funext_iff,
    show ∀ w, D w = D₀ w from fun _ ↦ rfl, TrivSqZeroExt.algebraMap_eq_inl] using h_snd

lemma rmModuli2_lieChart_generic_charpoly [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    (hred : IsReduced (rmModuli2 Xsh))
    {W : (rmModuli2 Xsh).Opens} (hW : IsAffineOpen W) (hWne : (W : Set (rmModuli2 Xsh)).Nonempty)
    {V_op : A₂.toOver.left.Opens} {z : Fin (Module.finrank ℚ F) → Γ(A₂.toOver.left, V_op)}
    {m : 𝓞 F → Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) Γ(rmModuli2 Xsh, W)} :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    IsLieChart A₂.toOver hW.fromSpec V_op z m →
    ∀ (b : Module.Basis (Fin (Module.finrank ℚ F)) ℤ (𝓞 F))
      {R : Type} [CommRing R] (φ : Γ(rmModuli2 Xsh, W) →+* R)
      (c : Fin (Module.finrank ℚ F) → R),
      (∑ j, c j • (m (b j)).map φ).charpoly =
        (∑ j, c j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom R)).charpoly := by
  intro _ _ _ hlie b R _ φ c
  let g := Module.finrank ℚ F
  let φ₂w₀ : Spec (.of ℂ) ⟶ rmModuli2 Xsh := Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh
  have h_dense := (rmModuli2_complex_immersion_and_dense Xsh).2.1
  obtain ⟨_, hmem⟩ := h_dense.exists_mem_open W.isOpen hWne
  obtain ⟨ψ₀, hψ₀⟩ := landsIn_opensRange.mp (by rw [hW.opensRange_fromSpec]; exact landsIn_iff_mem.mpr hmem)
  have hψ₀_inj : Function.Injective ψ₀.hom := (injective_iff_map_eq_zero ψ₀.hom).mpr fun s hs ↦ by
    have h_eq := IsSeparatingFamily.pointFn_ext ⟨hred, h_dense⟩
      (PointFn.isRegularOn_ofSection s) (PointFn.isRegularOn_ofSection 0)
      (fun _ _ ↦ by
        rw [← hψ₀, PointFn.ofSection_map_fromSpec hW, PointFn.ofSection_map_fromSpec hW, map_zero, hs])
      _ hW.fromSpec (landsIn_fromSpec hW (𝟙 _))
    rw [← Category.id_comp hW.fromSpec, ← Spec.map_id, PointFn.ofSection_map_fromSpec hW,
      PointFn.ofSection_map_fromSpec hW, map_zero] at h_eq
    simpa using h_eq
  have h_w0 : rmHalfSpaceOfFin (rmFinOfHalfSpace Xsh.τ₀) = Xsh.τ₀ := by
    ext pl
    simp [rmHalfSpaceOfFin, rmFinOfHalfSpace,
      UpperHalfPlane.ofComplex_apply_of_im_pos (Xsh.τ₀ pl).im_pos]
  have hψ₀' : Spec.map ψ₀ ≫ hW.fromSpec = φ₂w₀ := by
    simpa [φ₂w₀, h_w0] using hψ₀
  obtain ⟨D, hD⟩ := rmModuli2ChartLinearEquiv Xsh A₂ eA act h_act_eA (isLieChart_map hψ₀' hlie)
  obtain ⟨E, hE, -⟩ := rmBasisEquiv b
  have hQ_conj (d : Fin g → ℂ) :
      (∑ j, d j • (m (b j)).map ψ₀.hom).charpoly =
        (∑ j, d j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom ℂ)).charpoly := by
    let T₁ : Module.End ℂ (Fin g → ℂ) := (∑ j, d j • (m (b j)).map ψ₀.hom).mulVecLin
    let T₂ : Module.End ℂ (Fin g → ℂ) :=
      (∑ j, d j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom ℂ)).mulVecLin
    have hT : T₁ = (E.trans D).conj T₂ := LinearMap.ext fun v ↦ by
      dsimp only [T₁, T₂]
      rw [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, Function.comp_apply, Function.comp_apply, LinearEquiv.trans_apply,
        LinearEquiv.trans_symm, LinearEquiv.trans_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.sum_mulVec, Matrix.sum_mulVec, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, map_smul, map_smul, ← hE, hD,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [← Matrix.charpoly_toLin' _, ← Matrix.charpoly_toLin' _]
    change T₁.charpoly = T₂.charpoly
    rw [hT, LinearEquiv.charpoly_conj]
  let PR := MvPolynomial (Fin g) Γ(rmModuli2 Xsh, W)
  let lhsP : Polynomial PR :=
    (∑ j, (MvPolynomial.X j : PR) • (m (b j)).map (MvPolynomial.C : _ →+* PR)).charpoly
  let rhsP : Polynomial PR :=
    (∑ j, (MvPolynomial.X j : PR) • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom PR)).charpoly
  have hev {S : Type} [CommRing S] (f : Γ(rmModuli2 Xsh, W) →+* S) (v : Fin g → S) :
      Polynomial.map (MvPolynomial.eval₂Hom f v) lhsP = (∑ j, v j • (m (b j)).map f).charpoly ∧
      Polynomial.map (MvPolynomial.eval₂Hom f v) rhsP =
        (∑ j, v j • (Algebra.leftMulMatrix b (b j)).map (Int.castRingHom S)).charpoly := by
    dsimp only [lhsP, rhsP]; rw [← Matrix.charpoly_map, ← Matrix.charpoly_map]
    refine ⟨congrArg Matrix.charpoly ?_, congrArg Matrix.charpoly ?_⟩
    · ext; simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C]
    · ext; simp only [Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
        map_sum, map_mul, MvPolynomial.eval₂Hom_X', eq_intCast, map_intCast]
  have hP_eq : lhsP = rhsP := AddMonoidAlgebra.ext (Finsupp.ext fun k ↦
    MvPolynomial.map_injective ψ₀.hom hψ₀_inj (MvPolynomial.funext fun d ↦ by
      have h_map (Q : Polynomial PR) :
          MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (Q.coeff k)) =
            (Q.map (MvPolynomial.eval₂Hom ψ₀.hom d)).coeff k := by
        rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_map]
        exact congrArg (fun f : PR →+* ℂ ↦ (Q.map f).coeff k)
          (RingHom.ext fun q ↦ MvPolynomial.eval_map ψ₀.hom d q)
      change MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (lhsP.coeff k)) =
        MvPolynomial.eval d (MvPolynomial.map ψ₀.hom (rhsP.coeff k))
      rw [h_map, h_map, (hev ψ₀.hom d).1, (hev ψ₀.hom d).2, hQ_conj d]))
  have hres := congrArg (Polynomial.map (MvPolynomial.eval₂Hom φ c)) hP_eq
  rwa [(hev φ c).1, (hev φ c).2] at hres


end Lib.HilbertModularForms.Geometry.Engine
