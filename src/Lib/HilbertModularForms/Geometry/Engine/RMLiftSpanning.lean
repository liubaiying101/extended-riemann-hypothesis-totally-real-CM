module

public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Lib.HilbertModularForms.Geometry.Engine.RMOverPbIso
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStruct
import Lib.HilbertModularForms.Geometry.Engine.RMSpanningArc
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.RingTheory.Coalgebra.IsFrobenius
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

lemma abelianScheme_pbIso_conj_one_hom
    {S T₀ T₁ : Scheme.{0}} (A₂ : AbelianScheme S) [IsCommMonObj A₂.toOver]
    (b : T₁ ⟶ T₀) {z₀ z₁ : T₀ ⟶ S} {z₀' z₁' : T₁ ⟶ S}
    (hz₀ : b ≫ z₀ = z₀') (hz₁ : b ≫ z₁ = z₁')
    (ν : (A₂.baseChange z₀).toOver ⟶ (A₂.baseChange z₁).toOver)
    (hν_one : η[(A₂.baseChange z₀).toOver] ≫ ν = η[(A₂.baseChange z₁).toOver]) :
    η[(A₂.baseChange z₀').toOver] ≫
        ((overPbIso A₂.toOver hz₀).inv ≫ (Over.pullback b).map ν ≫
          (overPbIso A₂.toOver hz₁).hom) =
      η[(A₂.baseChange z₁').toOver] := by
  let m_b : (Over.pullback b).obj (𝟙_ (Over T₀)) ⟶ 𝟙_ (Over T₁) :=
    Over.homMk (pullback.snd (𝟙 T₀) b) rfl
  have hm_epi : Epi m_b := by
    let m_b_inv : 𝟙_ (Over T₁) ⟶ (Over.pullback b).obj (𝟙_ (Over T₀)) :=
      Over.homMk (inv (pullback.snd (𝟙 T₀) b)) (by simp)
    exact ⟨fun f g h ↦ by
      have h' := congrArg (m_b_inv ≫ ·) h
      have h_id : m_b_inv ≫ m_b = 𝟙 _ := by
        dsimp only [m_b, m_b_inv]
        refine Over.OverMorphism.ext ?_
        change CategoryTheory.inv (pullback.snd (𝟙 T₀) b) ≫ pullback.snd (𝟙 T₀) b = 𝟙 _
        rw [IsIso.inv_hom_id]
      simpa [← Category.assoc, h_id] using h'⟩
  apply (cancel_epi m_b).mp
  let p0 := overPbIso A₂.toOver hz₀
  let p1 := overPbIso A₂.toOver hz₁
  let η0 : 𝟙_ (Over T₀) ⟶ (Over.pullback z₀).obj A₂.toOver := η[(A₂.baseChange z₀).toOver]
  let η1 : 𝟙_ (Over T₀) ⟶ (Over.pullback z₁).obj A₂.toOver := η[(A₂.baseChange z₁).toOver]
  let η0' : 𝟙_ (Over T₁) ⟶ (Over.pullback z₀').obj A₂.toOver := η[(A₂.baseChange z₀').toOver]
  let η1' : 𝟙_ (Over T₁) ⟶ (Over.pullback z₁').obj A₂.toOver := η[(A₂.baseChange z₁').toOver]
  have hA0 : m_b ≫ η0' = (Over.pullback b).map η0 ≫ p0.hom :=
    (over_pullback_one_pbIso A₂ hz₀).symm
  have hA1 : (Over.pullback b).map η1 ≫ p1.hom = m_b ≫ η1' :=
    over_pullback_one_pbIso A₂ hz₁
  let ν_p : (Over.pullback z₀).obj A₂.toOver ⟶ (Over.pullback z₁).obj A₂.toOver := ν
  have hν_p : η0 ≫ ν_p = η1 := hν_one
  change m_b ≫ η0' ≫ (p0.inv ≫ (Over.pullback b).map ν_p ≫ p1.hom) = m_b ≫ η1'
  rw [← Category.assoc m_b, hA0, Category.assoc _ p0.hom, ← Category.assoc p0.hom p0.inv,
    p0.hom_inv_id, Category.id_comp, ← Category.assoc _ ((Over.pullback b).map ν_p),
    ← Functor.map_comp, hν_p]
  exact hA1

lemma rmModuli2_exists_lift_with_spanningCoords [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (x₀ : Spec (.of k) ⟶ rmModuli2 Xsh) :
    ∃ (K_comp : Type) (_ : Field K_comp) (_ : IsAlgClosed K_comp),
      ∃ (_ : CharP K_comp p) (ι_k : k →+* K_comp)
        (x₁' : Spec (.of K_comp) ⟶ Xsh.U_sh.toScheme),
      Function.Injective ι_k ∧ xshHasSpanningCoords Xsh x₁' ∧
        x₁' ≫ rmModuli2π Xsh = specMap ι_k ≫ x₀ := by
  classical
  have hfin_π : IsFinite (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).1
  have hsurj_π : Surjective (rmModuli2π Xsh) := (rmModuli2_quotient_props Xsh).2.2.1
  let P_pt := pullback (rmModuli2π Xsh) x₀
  have hfin_pt : IsFinite (pullback.snd (rmModuli2π Xsh) x₀) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (rmModuli2π Xsh) x₀) hfin_π
  have hsurj_pt : Surjective (pullback.snd (rmModuli2π Xsh) x₀) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (rmModuli2π Xsh) x₀) hsurj_π
  have : IsAffine P_pt := isAffine_of_isAffineHom (pullback.snd (rmModuli2π Xsh) x₀)
  let S_pt := Γ(P_pt, ⊤)
  have h_nontriv_pt : Nontrivial S_pt := by
    obtain ⟨y_pt, -⟩ := hsurj_pt.1 (IsLocalRing.closedPoint k)
    exact ⟨⟨1, 0, fun h10 ↦ (P_pt.isoSpec.hom y_pt).isPrime.ne_top
      ((Ideal.eq_top_iff_one _).mpr (h10 ▸ Ideal.zero_mem _))⟩⟩
  obtain ⟨m_pt, hm_pt⟩ := Ideal.exists_maximal S_pt
  let K_pt := S_pt ⧸ m_pt
  let _ : Field K_pt := Ideal.Quotient.field m_pt
  let ψ_pt : CommRingCat.of k →+* S_pt :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.snd (rmModuli2π Xsh) x₀).appTop).hom
  let _ : Algebra k S_pt := ψ_pt.toAlgebra
  have h_fin_Spt : Module.Finite k S_pt := by
    have hfin_app : (pullback.snd (rmModuli2π Xsh) x₀).appTop.hom.Finite :=
      IsFinite.finite_app (pullback.snd (rmModuli2π Xsh) x₀) ⊤ (isAffineOpen_top _)
    let _ : Algebra k Γ(Spec (.of k), ⊤) := (Scheme.ΓSpecIso (.of k)).inv.hom.toAlgebra
    have : Module.Finite k Γ(Spec (.of k), ⊤) :=
      Module.Finite.of_surjective (Algebra.ofId k Γ(Spec (.of k), ⊤)).toLinearMap
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
    let _ : Algebra Γ(Spec (.of k), ⊤) S_pt :=
      (pullback.snd (rmModuli2π Xsh) x₀).appTop.hom.toAlgebra
    have : Module.Finite Γ(Spec (.of k), ⊤) S_pt := hfin_app
    have : IsScalarTower k Γ(Spec (.of k), ⊤) S_pt := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    exact Module.Finite.trans Γ(Spec (.of k), ⊤) S_pt
  let φ_K : S_pt →ₐ[k] K_pt := Ideal.Quotient.mkₐ k m_pt
  have : Module.Finite k K_pt := Module.Finite.of_surjective φ_K.toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic k K_pt := Algebra.IsAlgebraic.of_finite k K_pt
  have h_alg_surj : Function.Surjective (algebraMap k K_pt) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  let e_K : k ≃ₐ[k] K_pt :=
    AlgEquiv.ofBijective (Algebra.ofId k K_pt) ⟨(algebraMap k K_pt).injective, h_alg_surj⟩
  let r_pt : S_pt →+* k := e_K.symm.toRingHom.comp φ_K.toRingHom
  have hr_pt_k : r_pt.comp ψ_pt = RingHom.id k := by
    ext c; dsimp [r_pt]
    change e_K.symm (algebraMap k K_pt c) = c
    exact e_K.symm_apply_apply c
  let x₁_spec : Spec (.of k) ⟶ P_pt := Spec.map (CommRingCat.ofHom r_pt) ≫ P_pt.isoSpec.inv
  have hx₁_snd : x₁_spec ≫ pullback.snd (rmModuli2π Xsh) x₀ = 𝟙 (Spec (.of k)) := by
    dsimp [x₁_spec]
    have h_iso_snd : P_pt.isoSpec.inv ≫ pullback.snd (rmModuli2π Xsh) x₀ =
        Spec.map (CommRingCat.ofHom ψ_pt) := by
      rw [← Scheme.isoSpec_inv_naturality, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      rfl
    rw [Category.assoc, h_iso_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hr_pt_k,
      CommRingCat.ofHom_id, Spec.map_id]
  let x₁ : Spec (.of k) ⟶ Xsh.U_sh.toScheme := x₁_spec ≫ pullback.fst (rmModuli2π Xsh) x₀
  have hx₁ : x₁ ≫ rmModuli2π Xsh = x₀ := by
    dsimp [x₁]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx₁_snd, Category.id_comp]
  have : LocallyOfFiniteType Csh.scheme.hom := by
    have := (rmShiftedLevelClosure_proper_and_noetherian P he hn hr hr1 i ιO Csh).1
    infer_instance
  have : LocallyOfFiniteType (Xsh.U_sh.ι ≫ Csh.scheme.hom) := inferInstance
  have : IsLocallyNoetherian Xsh.U_sh.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Xsh.U_sh.ι ≫ Csh.scheme.hom)
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  let s : Xsh.U_sh.toScheme := x₁ (IsLocalRing.closedPoint k)
  obtain ⟨δ_arc, v_arc, arc, h_arc_ext, h_arc_pt⟩ :=
    New.exists_valuative_arc_of_isDenseFamily (S := Xsh.U_sh.toScheme)
      (fun δ ↦ Xsh.ηU (Xsh.τ₀, δ)) Xsh.τ₀_dense s
  let V_arc := v_arc.valuationSubring
  let k0_V := V_arc ⧸ IsLocalRing.maximalIdeal V_arc
  let _ : Field k0_V := Ideal.Quotient.field (IsLocalRing.maximalIdeal V_arc)
  let k_V := AlgebraicClosure k0_V
  let ϑ : V_arc →+* k_V := (algebraMap k0_V k_V).comp (Ideal.Quotient.mk _)
  have : IsLocalHom ϑ := by
    refine ⟨fun x hx ↦ ?_⟩
    by_contra hnu
    have h0 : ϑ x = 0 := by
      simp [ϑ, Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal x).mpr hnu)]
    rw [h0] at hx
    exact not_isUnit_zero hx
  let arc_kV : Spec (.of k_V) ⟶ Xsh.U_sh.toScheme := specMap ϑ ≫ arc
  have harc_kV_pt : arc_kV (IsLocalRing.closedPoint k_V) = s := by
    change arc ((specMap ϑ) (IsLocalRing.closedPoint k_V)) = s
    rw [show (specMap ϑ) (IsLocalRing.closedPoint k_V) = IsLocalRing.closedPoint V_arc from
        Spec_closedPoint, h_arc_pt]
  let O_s : CommRingCat := Xsh.U_sh.toScheme.presheaf.stalk s
  let f₁ : O_s.carrier →+* k := (Scheme.stalkClosedPointTo x₁).hom
  let h_spec : arc_kV (IsLocalRing.closedPoint k_V) ⤳ s :=
    harc_kV_pt.symm ▸ (specializes_rfl : s ⤳ s)
  let f₂ : O_s.carrier →+* k_V :=
    (Xsh.U_sh.toScheme.presheaf.stalkSpecializes h_spec ≫ Scheme.stalkClosedPointTo arc_kV).hom
  have hf₁_spec : Spec.map (CommRingCat.ofHom f₁) ≫ Xsh.U_sh.toScheme.fromSpecStalk s = x₁ :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk x₁
  have hf₂_spec : Spec.map (CommRingCat.ofHom f₂) ≫ Xsh.U_sh.toScheme.fromSpecStalk s = arc_kV :=
    New.comp_fromSpecStalk_of_specializes arc_kV h_spec
  let K_s := O_s.carrier ⧸ IsLocalRing.maximalIdeal O_s.carrier
  let _ : Field K_s := Ideal.Quotient.field (IsLocalRing.maximalIdeal O_s.carrier)
  have hf₁_local : IsLocalHom f₁ := inferInstance
  have hf₂_local : IsLocalHom f₂ := by
    have : IsLocalHom (Scheme.stalkClosedPointTo arc_kV).hom := inferInstance
    have h_eq_local : ∀ {s' : Xsh.U_sh.toScheme} (hp : s' ⤳ s), s' = s →
        IsLocalHom (Xsh.U_sh.toScheme.presheaf.stalkSpecializes hp).hom := by
      rintro s' hp rfl
      have h_id : Xsh.U_sh.toScheme.presheaf.stalkSpecializes (specializes_rfl : s ⤳ s) = 𝟙 _ := by
        apply Xsh.U_sh.toScheme.presheaf.stalk_hom_ext
        intro U hxU
        erw [Category.comp_id, TopCat.Presheaf.germ_stalkSpecializes]
      rw [h_id]
      exact inferInstance
    have : IsLocalHom (Xsh.U_sh.toScheme.presheaf.stalkSpecializes h_spec).hom :=
      h_eq_local h_spec harc_kV_pt
    exact RingHom.isLocalHom_comp _ _
  let g₁ : K_s →+* k := Ideal.Quotient.lift _ f₁ fun a ha ↦ by
    by_contra h0
    have hu : IsUnit a := hf₁_local.map_nonunit a (Ne.isUnit h0)
    exact IsLocalRing.maximalIdeal.isMaximal O_s.carrier |>.ne_top
      (Ideal.eq_top_of_isUnit_mem _ ha hu)
  let g₂ : K_s →+* k_V := Ideal.Quotient.lift _ f₂ fun a ha ↦ by
    by_contra h0
    have hu : IsUnit a := hf₂_local.map_nonunit a (Ne.isUnit h0)
    exact IsLocalRing.maximalIdeal.isMaximal O_s.carrier |>.ne_top
      (Ideal.eq_top_of_isUnit_mem _ ha hu)
  let _ : Algebra K_s k := g₁.toAlgebra
  let _ : Algebra K_s k_V := g₂.toAlgebra
  let T_comp := TensorProduct K_s k k_V
  have : Nontrivial T_comp :=
    ⟨⟨(1 : k) ⊗ₜ[K_s] (1 : k_V), 0,
      mt (Module.FaithfullyFlat.one_tmul_eq_zero_iff (R := K_s) (M := k_V) (A := k) (1 : k_V)).mp
        one_ne_zero⟩⟩
  obtain ⟨m_c, hm_c⟩ := Ideal.exists_maximal T_comp
  let k_q := T_comp ⧸ m_c
  let _ : Field k_q := Ideal.Quotient.field m_c
  let K_comp := AlgebraicClosure k_q
  let ι_k : k →+* K_comp :=
    (algebraMap k_q K_comp).comp ((Ideal.Quotient.mk m_c).comp Algebra.TensorProduct.includeLeftRingHom)
  let ι_V : k_V →+* K_comp :=
    (algebraMap k_q K_comp).comp ((Ideal.Quotient.mk m_c).comp
      (Algebra.TensorProduct.includeRight : k_V →ₐ[K_s] T_comp).toRingHom)
  have h_comp_f : ι_k.comp f₁ = ι_V.comp f₂ := by
    ext a
    let a_K : K_s := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O_s.carrier) a
    have h1 : f₁ a = algebraMap K_s k a_K := rfl
    have h2 : f₂ a = algebraMap K_s k_V a_K := rfl
    have hs1 : algebraMap K_s k a_K = a_K • (1 : k) := by rw [Algebra.smul_def, mul_one]
    have hs2 : algebraMap K_s k_V a_K = a_K • (1 : k_V) := by rw [Algebra.smul_def, mul_one]
    change (algebraMap k_q K_comp) (Ideal.Quotient.mk m_c ((f₁ a) ⊗ₜ[K_s] (1 : k_V))) =
      (algebraMap k_q K_comp) (Ideal.Quotient.mk m_c ((1 : k) ⊗ₜ[K_s] (f₂ a)))
    rw [h1, h2, hs1, hs2, TensorProduct.smul_tmul]
  have hchar : CharP K_comp p := charP_of_injective_ringHom ι_k.injective p
  let x₁' : Spec (.of K_comp) ⟶ Xsh.U_sh.toScheme := specMap ι_k ≫ x₁
  have hx₁'_eq_arc : x₁' = specMap (ι_V.comp ϑ) ≫ arc := by
    dsimp [x₁', specMap]
    rw [← hf₁_spec, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h_comp_f,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hf₂_spec]
    dsimp [arc_kV, specMap]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hx₁' : xshHasSpanningCoords Xsh x₁' := by
    rw [hx₁'_eq_arc]
    exact xsh_hasSpanningCoords_of_arc hT Xsh h_arc_ext (ι_V.comp ϑ)
  have hx₁'_pi : x₁' ≫ rmModuli2π Xsh = specMap ι_k ≫ x₀ := by
    dsimp [x₁']; rw [Category.assoc, hx₁]
  exact ⟨K_comp, inferInstance, inferInstance, hchar, ι_k, x₁', ι_k.injective, hx₁', hx₁'_pi⟩

lemma rmModuli2_tsze_fst {K : Type} [Field K] (u v : K) :
    (TrivSqZeroExt.inl u + TrivSqZeroExt.inr v : TrivSqZeroExt K K).fst = u := by
  rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

lemma rmModuli2_tsze_snd {K : Type} [Field K] (u v : K) :
    (TrivSqZeroExt.inl u + TrivSqZeroExt.inr v : TrivSqZeroExt K K).snd = v := by
  rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

def rmModuli2_tsze_map {k K : Type} [Field k] [Field K] (ι_k : k →+* K) :
    TrivSqZeroExt k k →+* TrivSqZeroExt K K where
  toFun x := TrivSqZeroExt.inl (ι_k x.fst) + TrivSqZeroExt.inr (ι_k x.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · conv_lhs => rw [TrivSqZeroExt.fst_mul, rmModuli2_tsze_fst (ι_k (a.fst * b.fst)) _]
      conv_rhs =>
        rw [TrivSqZeroExt.fst_mul, rmModuli2_tsze_fst, rmModuli2_tsze_fst, ← map_mul]
        rfl
    · conv_lhs => rw [rmModuli2_tsze_snd (ι_k (a * b).fst) (ι_k (a * b).snd)]
      conv_rhs =>
        rw [TrivSqZeroExt.snd_mul, rmModuli2_tsze_fst, rmModuli2_tsze_fst, rmModuli2_tsze_snd,
          rmModuli2_tsze_snd, smul_eq_mul, op_smul_eq_mul]
      rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, map_add, map_mul, map_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · conv_lhs => rw [rmModuli2_tsze_fst]
      conv_rhs => rw [TrivSqZeroExt.fst_add, rmModuli2_tsze_fst, rmModuli2_tsze_fst, ← map_add]
      rfl
    · conv_lhs => rw [rmModuli2_tsze_snd]
      conv_rhs => rw [TrivSqZeroExt.snd_add, rmModuli2_tsze_snd, rmModuli2_tsze_snd, ← map_add]
      rfl


end Lib.HilbertModularForms.Geometry.Engine
