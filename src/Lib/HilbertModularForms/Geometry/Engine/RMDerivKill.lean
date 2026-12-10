module

public import Lib.HilbertModularForms.Geometry.Engine.RMEFiberIso
public import Lib.Shimura.Deformation.TangentBound
import Lib.HilbertModularForms.Geometry.Engine.RMArtinianDeform
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Lib.HilbertModularForms.Geometry.Engine.RMTruncPoly
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Algebra.Hom
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.RingTheory.Derivation.TrivSqZeroExt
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

omit [NumberField F] [IsTotallyReal F] in
lemma rmModuli2_derivation_kill {g : ℕ}
    {k : Type} [Field k] {p : ℕ} [CharP k p]
    {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M)))))
    [AddGrpObj B] [IsCommAddMonObj B]
    (hB_sm : SmoothOfRelativeDimension g B.hom)
    {Q : Type} [CommRing Q] [Algebra k Q] [IsLocalRing Q]
    (ptQ : ∀ {C : Type} [CommRing C] [Algebra k C], (Q →ₐ[k] C) →
      ((Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C) ⟶ B))
    (h_ptQ_nat : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
      (h : C →ₐ[k] C') (f : Q →ₐ[k] C),
      ptQ (h.comp f) = (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map h) ≫ ptQ f)
    (valQ : (Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q)))) ⟶ B) →
      DualNumber Q)
    (h_val_p : ∀ (Z₁ Z₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q)))) ⟶ B),
      p • Z₁ = p • Z₂ → valQ Z₁ = valQ Z₂)
    (x : Q)
    (h_val_eq : ∀ (f : Q →ₐ[k] DualNumber Q)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q)))) ⟶ B},
      TangentBound.toSqZeroSpec (DualNumber Q) ≫ Z = ptQ f → valQ Z = f x)
    (der : Derivation k Q Q) :
    der x = 0 := by
  classical
  have : IsLocalRing (DualNumber Q) := TrivSqZeroExt.isLocalRing
  let ψ : Q →ₐ[k] DualNumber Q :=
    der.liftTrivSqZeroExt (AlgHom.id k Q) (fun _ _ ↦ rfl) (fun _ _ ↦ mul_comm _ _)
  obtain ⟨Y_q, hY_q⟩ : ∃ Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k Q))) ⟶ B,
      TangentBound.toSqZeroSpec Q ≫ Y = ptQ (AlgHom.id k Q) := by
    let y' := ptQ (AlgHom.id k Q)
    obtain ⟨V', z', hmem, hchart⟩ := exists_isEtaleChart (y'.left (IsLocalRing.closedPoint Q)) hB_sm
    obtain ⟨Y, ⟨hY_red, -⟩, -⟩ :=
      hchart (t := specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k Q)))
        y'.left (TrivSqZeroExt.inl ∘ _) (landsIn_iff_mem.mpr hmem)
        ((Over.w y').trans (TangentBound.toSqZeroSpec Q).w.symm) rfl
    exact ⟨Y, Over.OverMorphism.ext hY_red⟩
  obtain ⟨V', z', hmem, hchart⟩ := exists_isEtaleChart
    (Y_q.left (IsLocalRing.closedPoint (TrivSqZeroExt Q (M →ₗ[k] Q)))) hB_sm
  have hY_q_in : LandsIn Y_q.left V' := landsIn_iff_mem.mpr hmem
  let fstQ := TrivSqZeroExt.fstHom k Q Q
  let π_δ := CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) fstQ)
  have : IsSqZeroExt (CommRingCat.ofHom fstQ.toRingHom) := isSqZeroExt_fstHom
  have : IsSqZeroExt π_δ := isSqZeroExt_sqZeroMap2
  let y₂_τ := ptQ ψ
  have hy₂_red : Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Q Q (M →ₗ[k] Q)).toRingHom) ≫ Y_q.left := by
    have h_eq : y₂_τ = (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map ψ) ≫
        (TangentBound.toSqZeroSpec Q ≫ Y_q) := by
      dsimp only [y₂_τ]; rw [hY_q]; simpa using h_ptQ_nat ψ (AlgHom.id k Q)
    have h_eq' := congrArg (Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ CommaMorphism.left ·) h_eq
    change _ = Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Q Q (M →ₗ[k] Q)).toRingHom) ≫ Y_q.left at h_eq'
    have h_id : CommRingCat.ofHom ψ.toRingHom ≫ CommRingCat.ofHom fstQ.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun x ↦ Derivation.liftTrivSqZeroExt_fst _ _ _ _ x)
    rw [← Category.assoc, ← Spec.map_comp, h_id, Spec.map_id, Category.id_comp] at h_eq'
    exact h_eq'
  have hy₂_in : LandsIn y₂_τ.left V' := isSqZeroExt_fstHom.landsIn_of_comp (hy₂_red ▸ hY_q_in.comp _)
  let z_Y (j' : Fin g) := PointFn.ofSection (z' j') _ Y_q.left
  let z_y (j' : Fin g) := PointFn.ofSection (z' j') _ y₂_τ.left
  have h_agree (j' : Fin g) : fstQ (z_y j') = (z_Y j').fst :=
    (PointFn.isRegularOn_ofSection (z' j') (CommRingCat.ofHom fstQ.toRingHom) _ hy₂_in).symm.trans <| by
      rw [hy₂_red]
      exact PointFn.isRegularOn_ofSection (z' j')
        (CommRingCat.ofHom (TrivSqZeroExt.fstHom Q Q (M →ₗ[k] Q)).toRingHom) _ hY_q_in
  let l_lift (j' : Fin g) := TrivSqZeroExt.inl (z_y j') +
    TrivSqZeroExt.inr ((TrivSqZeroExt.inlAlgHom k Q Q).toLinearMap ∘ₗ (z_Y j').snd)
  obtain ⟨Y₂', ⟨hY₂_δ, hY₂_coords⟩, -⟩ :=
    hchart (ψ := π_δ) (t := specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q))))
      Y_q.left l_lift hY_q_in
      (by rw [Y_q.w]; dsimp only [specMap]; rw [← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦ TrivSqZeroExt.ext
            (by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply])
            (LinearMap.ext fun m ↦ by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]))))
      (by ext j' <;> simp [π_δ, l_lift, h_agree, TangentBound.sqZeroMap_apply, z_Y, fstQ])
  let Y₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k (DualNumber Q)))) ⟶
      B := Over.homMk Y₂'.left Y₂'.w
  have hY₂ : TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂ = y₂_τ := by
    have h_uniq := hchart (ψ := CommRingCat.ofHom fstQ.toRingHom)
      (t := (Over.map (sqZeroReduction k (Module.Dual k M)) (specOver k (DualNumber Q))).hom)
      (Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left) z_y (hy₂_red ▸ hY_q_in.comp _)
      (by rw [Category.assoc, y₂_τ.w])
      (by ext j'; exact (PointFn.isRegularOn_ofSection (z' j') (CommRingCat.ofHom fstQ.toRingHom) _ hy₂_in).symm)
    have h1 : Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫
          (TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂).left =
        Spec.map (CommRingCat.ofHom fstQ.toRingHom) ≫ y₂_τ.left := by
      dsimp only [Y₂]
      simp only [TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left, hy₂_red, ← hY₂_δ,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun f ↦ Spec.map f ≫ Y₂'.left)
        (CommRingCat.hom_ext (RingHom.ext fun _ ↦ by simp [π_δ, TangentBound.sqZeroMap_apply]))
    have h2 : (fun s ↦ PointFn.ofSection s _ (TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₂).left) ∘
        z' = z_y := by
      funext j'
      have hY₂_in : LandsIn Y₂.left V' := IsSqZeroExt.landsIn_of_comp ‹_› (hY₂_δ.symm ▸ hY_q_in)
      simp only [Function.comp_apply, TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left,
        Y₂, sqZeroReduction, specMap]
      rw [PointFn.isRegularOn_ofSection (z' j') _ Y₂'.left hY₂_in]
      have hj := congrFun hY₂_coords j'; dsimp only [Function.comp_apply] at hj
      rw [hj]; dsimp only [l_lift]
      simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero]
    exact Over.OverMorphism.ext (congrArg CommaMorphism.left (h_uniq.unique ⟨h1, h2⟩ ⟨rfl, rfl⟩))
  let Y₁ := TangentBound.sqZeroSpecMap (M := M) (TrivSqZeroExt.inlAlgHom k Q Q) ≫ Y_q
  have hY₁ : TangentBound.toSqZeroSpec (DualNumber Q) ≫ Y₁ =
      ptQ (TrivSqZeroExt.inlAlgHom k Q Q) := by
    have h_nat := h_ptQ_nat (TrivSqZeroExt.inlAlgHom k Q Q) (AlgHom.id k Q)
    rw [AlgHom.comp_id] at h_nat
    have h_sq : TangentBound.toSqZeroSpec (DualNumber Q) ≫
          TangentBound.sqZeroSpecMap (M := M) (TrivSqZeroExt.inlAlgHom k Q Q) =
        (Over.map (sqZeroReduction k (Module.Dual k M))).map
          (specOver.map (TrivSqZeroExt.inlAlgHom k Q Q)) ≫ TangentBound.toSqZeroSpec Q := by
      apply Over.OverMorphism.ext
      simp only [TangentBound.toSqZeroSpec, TangentBound.sqZeroSpecMap, Over.comp_left,
        Over.homMk_left, Over.map_map_left, specOver.map, sqZeroReduction, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ TrivSqZeroExt.ext
        (by simp) (by simp [TangentBound.sqZeroMap_apply])))
    dsimp only [Y₁]
    rw [h_nat, ← hY_q, ← Category.assoc, h_sq, Category.assoc]
  have h_diff_δ : IsInfinitesimal π_δ (Y₂ - Y₁) := by
    have hY₁_δ : Spec.map π_δ ≫ Y₁.left = Y_q.left := by
      simp only [Y₁, Over.comp_left, TangentBound.sqZeroSpecMap, Over.homMk_left, ← Spec.map_comp_assoc]
      have : CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (TrivSqZeroExt.inlAlgHom k Q Q)) ≫
          π_δ = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext fun x ↦ TrivSqZeroExt.ext
        (by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply])
        (LinearMap.ext fun m ↦ by simp [π_δ, fstQ, TangentBound.sqZeroMap_apply]))
      rw [this, Spec.map_id, Category.id_comp]
    dsimp only [IsInfinitesimal]; rw [AddGrpObj.comp_sub, sub_eq_zero]
    exact Over.OverMorphism.ext (hY₂_δ.trans hY₁_δ.symm)
  have hp_eq : p • Y₂ = p • Y₁ :=
    rmModuli2_deform_smul_sub p B Y₂ Y₁ (rmModuli2_deform_p_kill B hB_sm π_δ h_diff_δ)
  have hc1 := h_val_eq ψ hY₂
  rw [h_val_p Y₂ Y₁ hp_eq] at hc1
  have h_snd := congrArg TrivSqZeroExt.snd (hc1.symm.trans (h_val_eq (TrivSqZeroExt.inlAlgHom k Q Q) hY₁))
  dsimp only [ψ] at h_snd
  erw [Derivation.liftTrivSqZeroExt_snd] at h_snd
  simpa [TrivSqZeroExt.inlAlgHom_apply, TrivSqZeroExt.snd_inl] using h_snd

omit [NumberField.IsTotallyReal F] in
lemma rmModuli2_deform_quot_eq_zero
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {S : Scheme.{0}} {A : Over S} [AddGrpObj A] [IsCommAddMonObj A] [ModuleObj (𝓞 F) A]
    {x₀ : Spec (.of k) ⟶ S} (D : RMModuli2PTorsionHopfData A p x₀)
    {M : Type} [AddCommGroup M] [Module k M]
    (B : Over (Spec (.of (TrivSqZeroExt k (Module.Dual k M)))))
    [AddGrpObj B] [IsCommAddMonObj B]
    (hB_sm : SmoothOfRelativeDimension (Module.finrank ℚ F) B.hom)
    (pt : ∀ {C : Type} [CommRing C] [Algebra k C], (D.S_alg →ₐ[k] C) →
      ((Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C) ⟶ B))
    (h_pt_nat : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C']
      (h : C →ₐ[k] C') (f : D.S_alg →ₐ[k] C),
      pt (h.comp f) = (Over.map (sqZeroReduction k (Module.Dual k M))).map (specOver.map h) ≫ pt f)
    (val : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C],
      (Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B) → C)
    (h_val_p : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C]
      (Z₁ Z₂ : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B),
      p • Z₁ = p • Z₂ → val Z₁ = val Z₂)
    (κ_val : D.S_alg) (h_prim_val : κ_val ∈ primSubmodule D.H)
    (h_val_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶ B},
      TangentBound.toSqZeroSpec C ≫ Z = pt f → val Z = f κ_val) :
    frobeniusQuotMap D.H p κ_val = 0 := by
  classical
  let g := Module.finrank ℚ F
  have : Nontrivial D.S_alg := D.H.counit.toRingHom.domain_nontrivial
  apply D.quotEquiv.injective; rw [map_zero]
  let Q := RMTruncPoly k g p
  have : IsLocalRing Q := rmTruncPoly2_isLocalRing g p
  have : IsLocalRing (DualNumber Q) := TrivSqZeroExt.isLocalRing
  let q : D.S_alg →ₐ[k] Q := D.quotEquiv.toAlgHom.comp (frobeniusQuotMap D.H p)
  refine rmTruncPoly_eq_zero_of_pderiv_eq_zero (q κ_val)
    (by dsimp only [q]; rw [AlgHom.comp_apply]
        change rmTruncPolyEvalZero k g p (D.quotEquiv _) = 0
        rw [D.quotEquiv_counit]
        exact counit_eq_zero_of_mem_primSubmodule D.H h_prim_val) fun t ↦ ?_
  obtain ⟨der, hder⟩ := exists_rmTruncPoly_pderiv_derivation (k := k) (g := g) (p := p) t
  rw [← hder, Ideal.Quotient.mk_out]
  exact rmModuli2_derivation_kill B hB_sm (fun f ↦ pt (f.comp q))
    (fun h f ↦ by simpa [AlgHom.comp_assoc] using h_pt_nat h (f.comp q))
    val (h_val_p (C := DualNumber Q)) (q κ_val) (fun f _ hZ ↦ h_val_eq (f.comp q) hZ) der

lemma rmModuli2_deform_inj_isog [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    {V_arc : Type} [CommRing V_arc] [ValuativeArc V_arc]
    {arc_U : Spec (.of V_arc) ⟶ Xsh.U_sh.toScheme}
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (χ : V_arc →+* k) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    let x₁ := specMap χ ≫ arc_U
    let x₀ := x₁ ≫ rmModuli2π Xsh
    let z₀ := specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀
    IsIsogeny (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)) := by
  intro _ _ _ x₁ x₀ z₀
  let z₁ := specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₁
  have hz₁_eq : z₁ ≫ rmModuli2π Xsh = z₀ := by dsimp only [z₁, z₀, x₀]; rw [Category.assoc]
  dsimp only [rmShiftedAbelianScheme] at eA h_act_eA
  let e_z1 : (Over.pullback z₀).obj A₂.toOver ≅ xshFiber Xsh z₁ :=
    (overPbIso A₂.toOver hz₁_eq).symm ≪≫ (Over.pullback z₁).mapIso eA
  have he_sm : (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)) ≫ e_z1.hom =
      e_z1.hom ≫ (p • 𝟙 (xshFiber Xsh z₁)) := by
    have h_pb0 : p • 𝟙 ((Over.pullback z₀).obj A₂.toOver) =
        (Over.pullback z₀).map (act (p : 𝓞 F)).asHom.hom.hom.hom := by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 F) p (𝟙 ((Over.pullback z₀).obj A₂.toOver)),
        pullback_smul_id_eq]
      exact congrArg ((Over.pullback z₀).map) (Category.id_comp _)
    have h_nat_inv : (Over.pullback z₀).map (act (p : 𝓞 F)).asHom.hom.hom.hom ≫
          (overPbIso A₂.toOver hz₁_eq).inv =
        (overPbIso A₂.toOver hz₁_eq).inv ≫
          (Over.pullback z₁).map ((Over.pullback (rmModuli2π Xsh)).map (act (p : 𝓞 F)).asHom.hom.hom.hom) := by
      have hn := congrArg ((overPbIso A₂.toOver hz₁_eq).inv ≫ · ≫ (overPbIso A₂.toOver hz₁_eq).inv)
        (overPbIso_naturality (act (p : 𝓞 F)).asHom.hom.hom.hom hz₁_eq)
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at hn
      exact hn.symm
    have h_pb1 : (Over.pullback z₁).map ((p : 𝓞 F) • 𝟙 Xsh.A_U) = p • 𝟙 (xshFiber Xsh z₁) := by
      rw [← pullback_smul_id_eq z₁ Xsh.A_U (p : 𝓞 F), Nat.cast_smul_eq_nsmul (𝓞 F)]
    dsimp only [e_z1, Iso.trans_hom, Iso.symm_hom]
    simp only [Functor.mapIso_hom]
    rw [h_pb0, ← Category.assoc, h_nat_inv, Category.assoc, ← (Over.pullback z₁).map_comp,
      h_act_eA (p : 𝓞 F), (Over.pullback z₁).map_comp, h_pb1, Category.assoc]
  have h_isog_xsh := xsh_isIsogeny_nsmul Xsh z₁ (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))
  have h_eq_left : (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)).left =
      e_z1.hom.left ≫ (p • 𝟙 (xshFiber Xsh z₁)).left ≫ e_z1.inv.left := by
    have := congrArg (· ≫ e_z1.inv) he_sm
    rw [Category.assoc, e_z1.hom_inv_id, Category.comp_id, Category.assoc] at this
    exact congrArg Over.Hom.left this
  have : IsAdditive (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)) :=
    (Nat.cast_smul_eq_nsmul (𝓞 F) p (𝟙 ((Over.pullback z₀).obj A₂.toOver))).symm ▸
      (inferInstance : IsAdditive ((p : 𝓞 F) • 𝟙 ((Over.pullback z₀).obj A₂.toOver)))
  have : IsFinite (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  have : Flat (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  have : Surjective (p • 𝟙 ((Over.pullback z₀).obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  exact ⟨⟩

lemma rmModuli2_deform_inj_isog_x₀ [IsNoetherianRing O]
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (A₂ : AbelianScheme (rmModuli2 Xsh)) [IsCommMonObj A₂.toOver]
    (eA : (Over.pullback (rmModuli2π Xsh)).obj A₂.toOver ≅ (rmShiftedAbelianScheme Xsh).toOver)
    (act : 𝓞 F →+* End (CommGrp.mk A₂.toOver))
    (h_act_eA : ∀ d : 𝓞 F,
      ((Over.pullback (rmModuli2π Xsh)).map (act d).asHom.hom.hom.hom) ≫ eA.hom =
        eA.hom ≫ (d • 𝟙 Xsh.A_U))
    {V_arc : Type} [CommRing V_arc] [ValuativeArc V_arc]
    {arc_U : Spec (.of V_arc) ⟶ Xsh.U_sh.toScheme}
    {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (χ : V_arc →+* k) :
    let _ : AddGrpObj A₂.toOver := rmModuli2AddGrpObj A₂
    let _ : IsCommAddMonObj A₂.toOver := rmModuli2IsCommAddMonObj A₂
    let _ : ModuleObj (𝓞 F) A₂.toOver := rmModuli2ModuleObj A₂ act
    IsIsogeny (p • 𝟙 ((Over.pullback ((specMap χ ≫ arc_U) ≫ rmModuli2π Xsh)).obj A₂.toOver)) := by
  intro _ _ _
  let x₁ := specMap χ ≫ arc_U
  let x₀' := x₁ ≫ rmModuli2π Xsh
  change IsIsogeny (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver))
  obtain ⟨e_x1, -, -, he_lin, -⟩ :=
    rmModuli2_eFiber_iso Xsh A₂ eA act h_act_eA (rfl : x₁ ≫ rmModuli2π Xsh = x₀')
  let e_x1' : (Over.pullback x₀').obj A₂.toOver ≅ xshFiber Xsh x₁ := e_x1
  let _ : IsLinear (R := 𝓞 F) e_x1'.hom := he_lin
  have h_eq_left : (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)).left =
      e_x1'.hom.left ≫ (p • 𝟙 (xshFiber Xsh x₁)).left ≫ e_x1'.inv.left := by
    have h1 : (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)) ≫ e_x1'.hom =
        e_x1'.hom ≫ (p • 𝟙 (xshFiber Xsh x₁)) := by
      rw [← Nat.cast_smul_eq_nsmul (𝓞 F) p, ← Nat.cast_smul_eq_nsmul (𝓞 F) p,
        IsLinear.smul_comp, ModuleObj.comp_smul, Category.id_comp, Category.comp_id]
    have h2 := congrArg (· ≫ e_x1'.inv) h1
    rw [Category.assoc, e_x1'.hom_inv_id, Category.comp_id, Category.assoc] at h2
    exact congrArg Over.Hom.left h2
  have h_xsh := xsh_isIsogeny_nsmul Xsh x₁ (Nat.Prime.ne_zero (Fact.out : Nat.Prime p))
  have : IsAdditive (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)) :=
    (Nat.cast_smul_eq_nsmul (𝓞 F) p (𝟙 ((Over.pullback x₀').obj A₂.toOver))).symm ▸
      (inferInstance : IsAdditive ((p : 𝓞 F) • 𝟙 ((Over.pullback x₀').obj A₂.toOver)))
  have : IsFinite (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  have : Flat (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  have : Surjective (p • 𝟙 ((Over.pullback x₀').obj A₂.toOver)).left := by
    rw [h_eq_left]; infer_instance
  exact ⟨⟩


end Lib.HilbertModularForms.Geometry.Engine
