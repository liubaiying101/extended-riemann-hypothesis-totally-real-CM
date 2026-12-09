module

public import Lib.HilbertModularForms.Geometry.Engine.RMDualGenFiber
public import Lib.HilbertModularForms.Geometry.Engine.RMEFiberIso
public import Lib.Shimura.Deformation.TangentBound
import Lib.HilbertModularForms.Geometry.Engine.RMArtinianDeform
import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Algebra.Hom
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

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma rmModuli2_deform_inj_red {S : Scheme.{0}}
    (A : Over S) [AddGrpObj A] [IsCommAddMonObj A] [ModuleObj (𝓞 F) A]
    {k : Type} [Field k] {p : ℕ} {x₀ : Spec (.of k) ⟶ S}
    (h_isog_x₀ : IsIsogeny (p • 𝟙 ((Over.pullback x₀).obj A)))
    {z₀ z_l : Spec (.of (TrivSqZeroExt k k)) ⟶ S}
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z_l = x₀)
    (G : (Over.pullback z₀).obj A ⟶ (Over.pullback z_l).obj A)
    (hG_red : rmModuli2FiberMap A hq₀ ≫ G = p • rmModuli2FiberMap A hq)
    (ν : (Over.pullback z₀).obj A ⟶ (Over.pullback z_l).obj A)
    (hν : (p • 𝟙 ((Over.pullback z₀).obj A)) ≫ ν = G) :
    (Over.pullback (sqZeroReduction k k)).map ν ≫
        (Over.pullbackComp (sqZeroReduction k k) z_l).inv.app A ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A) hq) =
      (Over.pullbackComp (sqZeroReduction k k) z₀).inv.app A ≫
        eqToHom (congrArg (fun u ↦ (Over.pullback u).obj A) hq₀) := by
  have hν_fm : rmModuli2FiberMap A hq₀ ≫ ν = rmModuli2FiberMap A hq := by
    have : Epi (p • 𝟙 ((Over.pullback x₀).obj A)) := epi_of_epi_left _
    rw [← cancel_epi ((Over.map (sqZeroReduction k k)).map (p • 𝟙 ((Over.pullback x₀).obj A)))]
    have h_lhs : (Over.map (sqZeroReduction k k)).map (p • 𝟙 ((Over.pullback x₀).obj A)) ≫
          rmModuli2FiberMap A hq₀ =
        rmModuli2FiberMap A hq₀ ≫ (p • 𝟙 ((Over.pullback z₀).obj A)) := by
      rw [comp_nsmul, Category.comp_id]
      simpa [Nat.cast_smul_eq_nsmul] using
        (rmModuli2FiberMap_isGroupBaseChange A hq₀).linear.map_smul
          (p : 𝓞 F) (𝟙 ((Over.pullback x₀).obj A))
    have h_rhs : (Over.map (sqZeroReduction k k)).map (p • 𝟙 ((Over.pullback x₀).obj A)) ≫
          rmModuli2FiberMap A hq = p • rmModuli2FiberMap A hq := by
      simpa [Nat.cast_smul_eq_nsmul] using
        (rmModuli2FiberMap_isGroupBaseChange A hq).linear.map_smul
          (p : 𝓞 F) (𝟙 ((Over.pullback x₀).obj A))
    rw [← Category.assoc, h_lhs, Category.assoc, hν, hG_red, h_rhs]
  have h_coun_eq :
      (overPbIso A hq₀).hom.left ≫ (rmModuli2FiberMap A hq₀).left =
        ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.app
          ((Over.pullback z₀).obj A)).left := by
    apply (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z₀).isPullback.hom_ext
    · rw [Category.assoc, rmModuli2FiberMap_comp_counit A hq₀, overPbIso_counit A hq₀]
    · rw [Category.assoc, (rmModuli2FiberMap A hq₀).w]
      change (overPbIso A hq₀).hom.left ≫ ((Over.pullback x₀).obj A).hom ≫
          sqZeroReduction k k =
        ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.app
          ((Over.pullback z₀).obj A)).left ≫ ((Over.pullback z₀).obj A).hom
      rw [← Category.assoc, (overPbIso A hq₀).hom.w]
      exact ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.app
        ((Over.pullback z₀).obj A)).w.symm
  have h_nat :
      ((Over.pullback (sqZeroReduction k k)).map ν).left ≫
          ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.app
            ((Over.pullback z_l).obj A)).left =
        ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.app
            ((Over.pullback z₀).obj A)).left ≫ ν.left :=
    congrArg Over.Hom.left ((Over.mapPullbackAdj (sqZeroReduction k k)).counit.naturality ν)
  change (Over.pullback (sqZeroReduction k k)).map ν ≫ (overPbIso A hq).hom =
    (overPbIso A hq₀).hom
  apply over_pullback_hom_ext
  rw [Over.comp_left, Category.assoc, overPbIso_counit A hq, overPbIso_counit A hq₀,
    ← Category.assoc ((Over.pullback (sqZeroReduction k k)).map ν).left, h_nat,
    Category.assoc, ← h_coun_eq, Category.assoc,
    ← Category.assoc (rmModuli2FiberMap A hq₀).left]
  have h_fm_l := congrArg Over.Hom.left hν_fm
  rw [Over.comp_left] at h_fm_l
  rw [h_fm_l, rmModuli2FiberMap_comp_counit A hq,
    Category.assoc ((overPbIso A hq₀).hom.left),
    rmModuli2FiberMap_comp_counit A hq₀]

omit [NumberField.IsTotallyReal F] in
lemma rmModuli2_deform_inj_fib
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
    (l : M)
    {z₀ z_l : Spec (.of (TrivSqZeroExt k k)) ⟶ S}
    (hm_l : specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫ τ = z_l)
    (hz₀ : specMap (algebraMap k (TrivSqZeroExt k k)) ≫ x₀ = z₀)
    (hq₀ : sqZeroReduction k k ≫ z₀ = x₀) (hq : sqZeroReduction k k ≫ z_l = x₀)
    (h_coord_0 : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (f : D.S_alg →ₐ[k] C)
      {Z : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) ⟶
        (Over.pullback τ).obj A},
      TangentBound.toSqZeroSpec C ≫ Z =
        (rmModuli2FiberMap_isGroupBaseChange A hred).pointEquiv (specOver.map f ≫ D.ι) →
      ∀ j : Fin (Module.finrank ℚ F),
        (tangentCoords z
          ((isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ).pointEquiv (p • Z)) j).snd l = 0)
    (G : (Over.pullback z₀).obj A ⟶ (Over.pullback z_l).obj A)
    (hG_agree : ∀ (T : Over (Spec (.of (TrivSqZeroExt k k))))
      (y' : T ⟶ (Over.pullback z_l).obj A) (y : T ⟶ (Over.pullback z₀).obj A),
      (∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
        (t : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ T),
        (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z_l).pointEquiv (t ≫ y') =
          Over.homMk (𝟙 (Spec B)) (by simp [hq, hq₀]) ≫
            (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z₀).pointEquiv (t ≫ y)) →
      y ≫ G = p • y')
    {C : Type} [CommRing C] [Algebra (TrivSqZeroExt k k) C] [IsLocalRing C]
    [Module.Finite (TrivSqZeroExt k k) C]
    (y : specOver (TrivSqZeroExt k k) C ⟶ (Over.pullback z₀).obj A)
    (hy : y ≫ (p • 𝟙 ((Over.pullback z₀).obj A)) = 0) :
    y ≫ G = 0 := by
  let m_l := specMap (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom
  let hbc_red := rmModuli2FiberMap_isGroupBaseChange A hred
  let hbc_τ := isGroupBaseChange_counit (O := 𝓞 F) (A := A) τ
  have h_inf_τ {C' : Type} [CommRing C'] [Algebra k C']
      {Y : Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C'))) ⟶
        (Over.pullback τ).obj A}
      {y' : specOver k C' ⟶ (Over.pullback x₀).obj A}
      (hY : TangentBound.toSqZeroSpec C' ≫ Y = hbc_red.pointEquiv y') (hy' : p • y' = 0) :
      IsInfinitesimal (CommRingCat.ofHom (TrivSqZeroExt.fstHom C' C' (M →ₗ[k] C')).toRingHom)
        (hbc_τ.pointEquiv (p • Y)) := by
    rw [hbc_τ.pointEquiv_apply]
    exact rmModuli2_deform_inf_abs A p ((Over.pullback τ).obj A)
      ((Over.mapPullbackAdj τ).counit.app A)
      (by have hz := (hbc_τ.pointEquiv
            (T := (Over.map (sqZeroReduction k (Module.Dual k M))).obj (specOver k C'))).map_zero
          rwa [hbc_τ.pointEquiv_apply] at hz)
      hY (by rw [← map_nsmul, hy', map_zero])
  have h_lie_spec (C' : Type) [CommRing C'] [Algebra k C'] :
      Spec.map (φ_τ ≫ CommRingCat.ofHom (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C'))) ≫
          hW.fromSpec =
        specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C')) ≫ τ := by
    rw [Spec.map_comp_assoc, hφ_τ]
  have h_p_fac {C' : Type} [CommRing C'] [Algebra k C'] (f : D.S_alg →ₐ[k] C') :
      p • (specOver.map f ≫ D.ι) = 0 := by
    rw [← AddMonObj.comp_nsmul, (by simpa [comp_nsmul] using D.isKer.comp_eq_zero : p • D.ι = 0),
      AddMonObj.comp_zero]
  algebraize [(algebraMap (TrivSqZeroExt k k) C).comp (TrivSqZeroExt.inlHom k k)]
  have : Module.Finite k C := Module.Finite.trans (TrivSqZeroExt k k) C
  let hz₀_bc := rmModuli2FiberMap_isGroupBaseChange A hz₀
  let v : specOver k C ⟶ (Over.pullback x₀).obj A :=
    Over.homMk (V := (Over.map _).obj (specOver (TrivSqZeroExt k k) C))
      (𝟙 _) (by simp [← Spec.map_comp, ← CommRingCat.ofHom_comp]) ≫ hz₀_bc.pointEquiv y
  have hv : p • v = 0 := by
    dsimp only [v]
    rw [← comp_nsmul, ← map_nsmul, show p • y = 0 by simpa [comp_nsmul] using hy,
      map_zero, AddMonObj.comp_zero]
  obtain ⟨z_f, hz_f⟩ := D.isKer.exists_comp_eq v (by simpa [comp_nsmul] using hv)
  obtain ⟨f_v, rfl⟩ := specOver.map_bijective.surjective z_f
  obtain ⟨Y_v, hY_v⟩ := rmModuli2_deform_point_lift A hA_sm hred (specOver.map f_v ≫ D.ι)
  let θ := (TrivSqZeroExt.liftEquivOfComm (A := C) (M := M →ₗ[k] C)
    ⟨(algebraMap (TrivSqZeroExt k k) C (TrivSqZeroExt.inr 1)) •
        LinearMap.applyₗ' (R := k) C l,
      fun x y ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul]
        calc (algebraMap (TrivSqZeroExt k k) C (TrivSqZeroExt.inr 1) * x l) *
              (algebraMap (TrivSqZeroExt k k) C (TrivSqZeroExt.inr 1) * y l)
            = (algebraMap (TrivSqZeroExt k k) C
                (TrivSqZeroExt.inr 1 * TrivSqZeroExt.inr 1)) * (x l * y l) := by
                rw [map_mul]; ring
          _ = 0 := by simp⟩).1
  let d : (Over.map m_l).obj (specOver (TrivSqZeroExt k k) C) ⟶
      Over.mk (specMap (TangentBound.sqZeroMap (M := M) (Algebra.ofId k C))) :=
    Over.homMk (specMap θ) (Spec.homEquiv.injective (by
      ext; simp [m_l, θ, TrivSqZeroExt.map, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        TrivSqZeroExt.lift_def, TrivSqZeroExt.algebraMap_eq_inl']; exact mul_comm _ _))
  let hz_l_bc := rmModuli2FiberMap_isGroupBaseChange A hm_l
  let y' : specOver (TrivSqZeroExt k k) C ⟶ (Over.pullback z_l).obj A :=
    hz_l_bc.pointEquiv.symm (d ≫ Y_v)
  obtain ⟨_, ψ, _, -, _, ψ_ker, ψ_univ⟩ := exists_isReductionModEps (specOver (TrivSqZeroExt k k) C).hom
  have θ_red : CommRingCat.ofHom θ ≫ ψ =
      CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom ≫ ψ := by
    ext; simp [θ, Algebra.smul_def, ψ_ker, -map_mul, TrivSqZeroExt.lift_def]
  have h_agree : ∀ (B : CommRingCat) (b : Spec B ⟶ Spec (.of k))
      (s : (Over.map (sqZeroReduction k k)).obj (Over.mk b) ⟶ specOver (TrivSqZeroExt k k) C),
      (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z_l).pointEquiv (s ≫ y') =
        Over.homMk (𝟙 (Spec B)) (by simp [hq, hq₀]) ≫
          (isGroupBaseChange_counit (O := 𝓞 F) (A := A) z₀).pointEquiv (s ≫ y) := by
    intro B b s
    rw [IsGroupBaseChange.pointEquiv_apply, IsGroupBaseChange.pointEquiv_apply]
    apply Over.OverMorphism.ext
    change s.left ≫ y'.left ≫ ((Over.mapPullbackAdj z_l).counit.app A).left =
      𝟙 (Spec B) ≫ s.left ≫ y.left ≫ ((Over.mapPullbackAdj z₀).counit.app A).left
    have hl_l : (rmModuli2FiberMap A hm_l).left ≫
          ((Over.mapPullbackAdj τ).counit.app A).left =
        ((Over.mapPullbackAdj z_l).counit.app A).left :=
      rmModuli2FiberMap_comp_counit A hm_l
    have hl_red : (rmModuli2FiberMap A hred).left ≫
          ((Over.mapPullbackAdj τ).counit.app A).left =
        ((Over.mapPullbackAdj x₀).counit.app A).left :=
      rmModuli2FiberMap_comp_counit A hred
    have hl_0 : (rmModuli2FiberMap A hz₀).left ≫
          ((Over.mapPullbackAdj x₀).counit.app A).left =
        ((Over.mapPullbackAdj z₀).counit.app A).left :=
      rmModuli2FiberMap_comp_counit A hz₀
    have hy'_eq : y'.left ≫ (rmModuli2FiberMap A hm_l).left = (d ≫ Y_v).left := by
      have h := congrArg CommaMorphism.left (hz_l_bc.pointEquiv.apply_symm_apply (d ≫ Y_v))
      simpa only [IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] using h
    have hYv' : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom C C (M →ₗ[k] C)).toRingHom) ≫
          Y_v.left =
        (specOver.map f_v ≫ D.ι).left ≫ (rmModuli2FiberMap A hred).left := by
      have h := congrArg CommaMorphism.left hY_v
      simpa only [TangentBound.toSqZeroSpec, Over.comp_left, Over.homMk_left,
        IsGroupBaseChange.pointEquiv_apply, Over.map_map_left] using h
    have hv_left : y.left ≫ (rmModuli2FiberMap A hz₀).left = v.left := by
      simp [v, IsGroupBaseChange.pointEquiv_apply]
    obtain ⟨s', hs'⟩ := ψ_univ s.w
    rw [Category.id_comp, ← hl_0, ← Category.assoc y.left, hv_left]
    conv_lhs =>
      rw [← hl_l, ← Category.assoc y'.left, hy'_eq, Over.comp_left,
        show d.left = Spec.map (CommRingCat.ofHom θ) from rfl, ← hs']
      simp only [Category.assoc]
      rw [← Spec.map_comp_assoc, θ_red, Spec.map_comp_assoc, ← Category.assoc s', hs',
        ← Category.assoc (Spec.map _), hYv', Category.assoc, hl_red, hz_f]
  rw [hG_agree _ y' y h_agree]
  apply hz_l_bc.pointEquiv.injective
  rw [map_nsmul, map_zero, hz_l_bc.pointEquiv.apply_symm_apply, ← comp_nsmul]
  have h_peq : hbc_τ.pointEquiv (d ≫ (p • Y_v)) =
      (Over.map τ).map d ≫ hbc_τ.pointEquiv (p • Y_v) := by
    rw [hbc_τ.pointEquiv_apply, Functor.map_comp, Category.assoc, ← hbc_τ.pointEquiv_apply]
  have h_d_inf : IsInfinitesimal ψ (hbc_τ.pointEquiv (d ≫ (p • Y_v))) :=
    h_peq ▸ (h_inf_τ hY_v (h_p_fac _)).precomp
      ((Over.map τ).map d) rfl ψ θ_red
  have h_coords_0 : tangentCoords z (hbc_τ.pointEquiv (d ≫ (p • Y_v))) = 0 := by
    rw [h_peq]; ext j
    have h_inf_v := h_inf_τ hY_v (h_p_fac _)
    have h_zero_fst : (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j).fst = 0 :=
      IsEtaleChart.map_tangentCoords_eq_zero (hlie.zero_landsIn (h_lie_spec C)) h_inf_v j
    have h_zero_snd : (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j).snd l = 0 :=
      h_coord_0 f_v hY_v j
    have hcj := congrFun (IsEtaleChart.tangentCoords_comp (z := z)
      (hlie.zero_landsIn (h_lie_spec C)) h_inf_v ((Over.map τ).map d) rfl) j
    rw [hcj]; dsimp only [Function.comp_apply]
    rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq (tangentCoords z (hbc_τ.pointEquiv (p • Y_v)) j),
      h_zero_fst, TrivSqZeroExt.inl_zero, zero_add]
    simp [θ, TrivSqZeroExt.lift_def, -map_nsmul]; erw [h_zero_snd, smul_zero]
  have h_spec_C : Spec.map (φ_τ ≫
        CommRingCat.ofHom (TrivSqZeroExt.map (Module.Dual.eval k M l)).toRingHom ≫
        CommRingCat.ofHom (algebraMap (TrivSqZeroExt k k) C)) ≫ hW.fromSpec =
      ((Over.map τ).obj ((Over.map m_l).obj (specOver (TrivSqZeroExt k k) C))).hom := by
    simp [hφ_τ, m_l]
  exact hbc_τ.pointEquiv.map_eq_zero_iff.mp
    (hlie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (hlie.zero_landsIn h_spec_C) h_d_inf h_coords_0)


end Lib.HilbertModularForms.Geometry.Engine
