module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.MoebiusLattice
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplex
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SemilinearConj
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `τ`-Uniform Möbius Picard Relation and Abelian-Scheme Descent Upgrade

Foundations for `TwistedPointUnique`:
1. `exists_uniform_nat_rmAutomorphyForm_moebius_self` & `exists_uniform_pic_relation_of_rm_moebius`:
   produces `(q, a)` (`q ≠ 0`, totally positive `a ∈ 𝓞 F`) independent of `τ` for the Möbius
   Picard pullback identity.
2. `overHom_ext_of_baseChange`: faithfulness of `Over.pullback (specAlgMap K ℂ)`.
3. `abelianIso_of_schemeIso_baseChange`: upgrades a `Spec (.of K)`-scheme isomorphism between
   abelian schemes whose complex base change is an abelian-scheme isomorphism to an
   `AbelianScheme (Spec (.of K))` isomorphism.
4. `rmConcreteFamily_fiberBundle_baseChange_picClass`: compatibility of `X.N_U` pullback with
   `abelianBaseChangeCompIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  New New.LineBundle New.ThetaTori New.Variety Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Matrix nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section UniformMoebiusPic

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `τ`-uniform self-pullback of the RM Riemann form along `rmMoebiusMap s γ τ`: `(q, a)` depends
only on `s` and `γ.det`, not on `τ`. -/
theorem exists_uniform_nat_rmAutomorphyForm_moebius_self
    (e : F) (N : ℕ) {s : ℕ} (hs : s ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ (τ : HilbertHalfSpace F) (u v : RMComplexSpace F),
        (q : ℝ) * (rmAutomorphyForm e N (γ • τ)).riemannForm
            (rmMoebiusMap (s : F) γ τ u) (rmMoebiusMap (s : F) γ τ v) =
          (rmAutomorphyForm e N τ).riemannForm (rmIntAction a u) v := by
  let lam : F := (s : F) ^ 2 / (γ.det : F)
  have hlam_pos : NumberField.IsTotallyPositive lam := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hd : 0 < realEmb w (γ.det : F) :=
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    change 0 < realEmb w lam
    simp only [lam, map_div₀, map_pow, map_natCast]
    positivity
  obtain ⟨q, hq0, hq_mem⟩ :=
    natMul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) lam
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive (a : F) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hl : 0 < realEmb w lam := NumberField.isTotallyPositive_iff.mp hlam_pos w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F a)
    rw [ha, map_mul, map_natCast]
    exact mul_pos hq_pos hl
  refine ⟨q, a, hq0, ha_pos, fun τ u v ↦ ?_⟩
  have hform (x y : RMComplexSpace F) :
      ((q : ℝ) : ℂ) * rmAutomorphyForm e N (γ • τ)
          (rmMoebiusMap (s : F) γ τ x) (rmMoebiusMap (s : F) γ τ y) =
        rmAutomorphyForm e N τ (rmIntAction a x) y := by
    simp only [rmAutomorphyForm_apply, rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdet_pos : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
    have hdet_eq : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    have him : ((γ • τ) w).im =
        realEmb w (γ.det : F) * (τ w).im /
          Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
    have hden_conj_ne : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
    have hns_ne : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden_ne).ne'
    have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have htau_ne : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
    have ha_w : (realEmb w (a : F) : ℂ) =
        (q : ℂ) * ((s : ℂ) ^ 2 / (realEmb w (γ.det : F) : ℂ)) := by
      have h1 := congrArg (realEmb w) ha
      simp only [lam, map_mul, map_div₀, map_pow, map_natCast] at h1
      exact_mod_cast h1
    rw [him, map_mul, map_div₀, map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_ofReal, ha_w]
    push_cast
    field_simp [hden_ne, hden_conj_ne, htau_ne, hdet_ne, hns_ne]
    rw [← hns_eq]; ring
  rw [New.riemannForm_def, New.riemannForm_def, ← mul_div_assoc, ← Complex.im_ofReal_mul, mul_sub,
    hform u v, hform v u, rmAutomorphyForm_rmIntAction_adj e N τ a v u]

/-- `τ`-uniform RM Möbius Picard relation: a single `(q, a)` (`q ≠ 0`, `a` totally positive) works
for EVERY `τ : HilbertHalfSpace F` and every fiber morphism `φ` realizing `rmMoebiusMap 1 γ τ`. -/
theorem exists_uniform_pic_relation_of_rm_moebius
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} (hpad : RMHasPadding F r 1) {i : ℕ}
    [Fintype (RMLevelIndex P₀ e (r * r * n))]
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT : IsUnit (Nat.card (RMLevelIndex P₀ e (r * r * n)) : O))
    {C : RMLevelClosure P₀ he hn hr (by omega) i ιO}
    (X : RMConcreteFamily P₀ he hn hr (by omega) i ιO C)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hM : ∀ v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F),
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ (τ : HilbertHalfSpace F) (φ : X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU (γ • τ))),
        (∀ z : RMComplexSpace F,
          (X.u τ).expMap z ≫ φ = (X.u (γ • τ)).expMap (rmMoebiusMap 1 γ τ z)) →
        (4 * q) • ((X.fiberBundle (X.ηU (γ • τ))).picClass.pull φ.left) +
          2 • ((X.fiberBundle (X.ηU τ)).picClass.pull (a • 𝟙 (X.fiber (X.ηU τ))).left) +
          2 • (X.fiberBundle (X.ηU τ)).picClass =
          2 • ((X.fiberBundle (X.ηU τ)).picClass.pull ((a + 1) • 𝟙 (X.fiber (X.ηU τ))).left) := by
  obtain ⟨q, a, hq0, ha_pos, hriem⟩ :=
    exists_uniform_nat_rmAutomorphyForm_moebius_self e (r * r * n) one_ne_zero hγ
  refine ⟨q, a, hq0, ha_pos, fun τ φ hφ_exp ↦ ?_⟩
  have hF_lat : ∀ l ∈ rmLattice P₀ τ, rmMoebiusMap 1 γ τ l ∈ rmLattice P₀ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [rmMoebiusMap_rmPeriodMap 1 hγ, one_smul]
    exact ⟨_, hM v hv, rfl⟩
  obtain ⟨φ₀, -, -, hφ₀_exp, hpic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3) hpad hT X X τ (γ • τ)
      (rmMoebiusMap 1 γ τ) hF_lat (rmMoebiusMap_smul _ _ _) hq0 ha_pos
      (fun u v ↦ by simpa using hriem τ u v)
  have hunit {Y : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ Y) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply Over.OverMorphism.ext; simp [ValuativeArc.genericPt]
  have heq : φ = φ₀ :=
    (isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective).hom_ext fun z ↦ by
      simp_rw [hunit]; rw [hφ_exp z, hφ₀_exp z]
  rw [heq]; exact hpic

end UniformMoebiusPic

section AbelianDescentUpgrade

/-- `Over.pullback (specAlgMap K ℂ)` is faithful for any field `K` with `[Algebra K ℂ]`. -/
theorem overHom_ext_of_baseChange {K : Type} [Field K] [Algebra K ℂ]
    {X Y : Over (Spec (.of K))} {u v : X ⟶ Y}
    (h : (Over.pullback (specAlgMap K ℂ)).map u = (Over.pullback (specAlgMap K ℂ)).map v) :
    u = v := by
  apply Over.OverMorphism.ext
  refine schemeHom_ext_of_baseChange (L := ℂ) u.w v.w ?_
  have hl : ∀ f : X ⟶ Y,
      Descent.baseChangeMap (K := K) (L := ℂ) f.left f.w =
        ((Over.pullback (specAlgMap K ℂ)).map f).left := fun f ↦ by
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
      simp
    · change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
      simp
  rw [hl u, hl v, h]

/-- Upgrades a `Spec (.of K)`-scheme isomorphism `eK : B.toScheme ≅ C.toScheme` (over `Spec K`)
between abelian schemes to an `AbelianScheme (Spec (.of K))` isomorphism whenever its complex base
change along `specAlgMap K ℂ` equals an `AbelianScheme (Spec (.of ℂ))` isomorphism `eℂ`. -/
def abelianIso_of_schemeIso_baseChange {K : Type} [Field K] [Algebra K ℂ]
    {B C : AbelianScheme (Spec (.of K))}
    (eK : B.toScheme ≅ C.toScheme)
    (heK_snd : eK.hom ≫ C.toOver.hom = B.toOver.hom)
    (eℂ : B.baseChange (specAlgMap K ℂ) ≅ C.baseChange (specAlgMap K ℂ))
    (hbc : Descent.baseChangeMap (K := K) (L := ℂ) eK.hom heK_snd =
      (AbelianScheme.toOverHom eℂ.hom).left) :
    B ≅ C := by
  let f_over : B.toOver ≅ C.toOver := Over.isoMk eK heK_snd
  let F := Over.pullback (specAlgMap K ℂ)
  have hf_map : F.map f_over.hom = AbelianScheme.toOverHom eℂ.hom := by
    apply Over.OverMorphism.ext
    have hl : (F.map f_over.hom).left = Descent.baseChangeMap (K := K) (L := ℂ) eK.hom heK_snd := by
      apply pullback.hom_ext
      · change pullback.lift _ _ _ ≫ pullback.fst _ _ = pullback.lift _ _ _ ≫ pullback.fst _ _
        simp [f_over]
      · change pullback.lift _ _ _ ≫ pullback.snd _ _ = pullback.lift _ _ _ ≫ pullback.snd _ _
        simp [f_over]
    exact hl.trans hbc
  have : IsMonHom f_over.hom :=
    { one_hom := overHom_ext_of_baseChange <| by
        refine (cancel_epi (Functor.LaxMonoidal.ε F)).mp ?_
        change Functor.LaxMonoidal.ε F ≫ F.map (MonObj.one ≫ f_over.hom) =
          Functor.LaxMonoidal.ε F ≫ F.map MonObj.one
        rw [Functor.map_comp, ← Category.assoc]
        have hε : Functor.LaxMonoidal.ε F ≫ F.map (MonObj.one (X := B.toOver)) =
            MonObj.one (X := (B.baseChange (specAlgMap K ℂ)).toOver) := rfl
        have hεC : Functor.LaxMonoidal.ε F ≫ F.map (MonObj.one (X := C.toOver)) =
            MonObj.one (X := (C.baseChange (specAlgMap K ℂ)).toOver) := rfl
        rw [hε, hεC, hf_map]
        exact IsMonHom.one_hom (AbelianScheme.toOverHom eℂ.hom)
      mul_hom := overHom_ext_of_baseChange <| by
        refine (cancel_epi (Functor.LaxMonoidal.μ F B.toOver B.toOver)).mp ?_
        change Functor.LaxMonoidal.μ F B.toOver B.toOver ≫ F.map (MonObj.mul ≫ f_over.hom) =
          Functor.LaxMonoidal.μ F B.toOver B.toOver ≫
            F.map ((f_over.hom ⊗ₘ f_over.hom) ≫ MonObj.mul)
        rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc,
          ← Functor.LaxMonoidal.μ_natural,
          Category.assoc _ (Functor.LaxMonoidal.μ F C.toOver C.toOver)]
        have hμB : Functor.LaxMonoidal.μ F B.toOver B.toOver ≫ F.map (MonObj.mul (X := B.toOver)) =
            MonObj.mul (X := (B.baseChange (specAlgMap K ℂ)).toOver) := rfl
        have hμC : Functor.LaxMonoidal.μ F C.toOver C.toOver ≫ F.map (MonObj.mul (X := C.toOver)) =
            MonObj.mul (X := (C.baseChange (specAlgMap K ℂ)).toOver) := rfl
        rw [hμB, hμC, hf_map]
        exact IsMonHom.mul_hom (AbelianScheme.toOverHom eℂ.hom) }
  exact AbelianScheme.isoMk f_over

@[simp]
theorem abelianIso_of_schemeIso_baseChange_hom_left {K : Type} [Field K] [Algebra K ℂ]
    {B C : AbelianScheme (Spec (.of K))}
    (eK : B.toScheme ≅ C.toScheme)
    (heK_snd : eK.hom ≫ C.toOver.hom = B.toOver.hom)
    (eℂ : B.baseChange (specAlgMap K ℂ) ≅ C.baseChange (specAlgMap K ℂ))
    (hbc : Descent.baseChangeMap (K := K) (L := ℂ) eK.hom heK_snd =
      (AbelianScheme.toOverHom eℂ.hom).left) :
    (AbelianScheme.toOverHom (abelianIso_of_schemeIso_baseChange eK heK_snd eℂ hbc).hom).left =
      eK.hom := by
  dsimp only [abelianIso_of_schemeIso_baseChange]
  erw [AbelianScheme.toOverHom_isoMk_hom]
  rfl

/-- Pullback of `X.N_U.pull (X.toFamily p).left` along `bcFst ((rmAbelianScheme X).baseChange p) η`
matches `(X.fiberBundle (X.ηU τ)).picClass` transported along `abelianBaseChangeCompIso`. -/
theorem rmConcreteFamily_fiberBundle_baseChange_picClass
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ : HilbertHalfSpace F} (hηp : η ≫ p = X.ηU τ) :
    let eA := abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hηp)
    (X.N_U.pull (X.toFamily p).left).picClass.pull
        (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p) η) =
      (X.fiberBundle (X.ηU τ)).picClass.pull (AbelianScheme.toOverHom eA.hom).left := by
  intro eA
  let f₁ : ((rmAbelianScheme X).baseChange p).toScheme ⟶ X.A_U.left := (X.toFamily p).left
  let f₂ : ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme ⟶ X.A_U.left :=
    (X.toFamily (X.ηU τ)).left
  change (X.N_U.pull f₁).picClass.pull (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p) η) =
    (X.N_U.pull f₂).picClass.pull (AbelianScheme.toOverHom eA.hom).left
  rw [← Pic.pull_picClass, ← Pic.pull_picClass, ← Pic.pull_comp, ← Pic.pull_comp]
  congr 2
  have hcomp : ∀ {q : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : η ≫ p = q),
      let eq_iso := abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hq)
      BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p) η ≫ (X.toFamily p).left =
        (AbelianScheme.toOverHom eq_iso.hom).left ≫ (X.toFamily q).left := by
    intro q hq; subst hq
    simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
    dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
    erw [AbelianScheme.toOverHom_isoMk_inv]
    exact (overPullbackComp_inv_left_comp_bcFst p η (rmAbelianScheme X)).symm
  exact hcomp hηp

lemma baseChangeMap_left_comp_bcFst {S S' : Scheme.{0}} (η : S' ⟶ S)
    {A B : AbelianScheme S} (f : A ⟶ B) :
    (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η f)).left ≫ BoundaryFrame.bcFst B η =
      BoundaryFrame.bcFst A η ≫ (AbelianScheme.toOverHom f).left :=
  pullback.lift_fst ..

lemma baseChangeMap_left_comp_bcSnd {S S' : Scheme.{0}} (η : S' ⟶ S)
    {A B : AbelianScheme S} (f : A ⟶ B) :
    (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η f)).left ≫ BoundaryFrame.bcSnd B η =
      BoundaryFrame.bcSnd A η :=
  pullback.lift_snd ..

/-- Pullback of `((N₁_K.pull (rm₁_K.act d)).pull (quotientDual Q))` to `Q.quotient.baseChange η`. -/
lemma pull_rmAct_quotientDual_picClass
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p₁ : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ : HilbertHalfSpace F} (hη : η ≫ p₁ = X.ηU τ)
    {g : ℕ} {𝔞 : Ideal (𝓞 F)} {h𝔞 : 𝔞 ≠ ⊥}
    {hN : IsUnit ((Ideal.absNorm 𝔞 : ℕ) : Γ(S, ⊤))}
    (Q : QuotientAbelianData g
      (idealTorsion ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN)
      ((rmAbelianScheme X).baseChange p₁)
      (idealTorsionι ((rmAbelianScheme X).baseChange p₁)
        (rmActionBaseChange (rmActionOfConcreteFamily X) p₁) 𝔞 h𝔞 hN))
    (d : 𝓞 F) :
    let rm₁ := rmActionBaseChange (rmActionOfConcreteFamily X) p₁
    let eA := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η ≪≫
      eqToIso (congrArg (rmAbelianScheme X).baseChange hη)
    let m : (Q.quotient.baseChange η).toScheme ⟶ (X.fiber (X.ηU τ)).left :=
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (quotientDual Q))).left ≫
        (AbelianScheme.toOverHom eA.hom).left
    (((X.N_U.pull (X.toFamily p₁).left).picClass.pull (AbelianScheme.toOverHom (rm₁.act d)).left).pull
      (AbelianScheme.toOverHom (quotientDual Q)).left).pull (BoundaryFrame.bcFst Q.quotient η) =
      ((X.fiberBundle (X.ηU τ)).picClass.pull (d • 𝟙 (X.fiber (X.ηU τ))).left).pull m := by
  intro rm₁ eA m
  have hcomm_rm : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (rm₁.act d))).left ≫
        (AbelianScheme.toOverHom eA.hom).left =
      (AbelianScheme.toOverHom eA.hom).left ≫ (d • 𝟙 (X.fiber (X.ηU τ))).left := by
    have h1 : ∀ {q' : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq' : η ≫ p₁ = q'),
        let eq_i := abelianBaseChangeCompIso (rmAbelianScheme X) p₁ η ≪≫
          eqToIso (congrArg (rmAbelianScheme X).baseChange hq')
        (rmActionBaseChange rm₁ η).act d ≫ eq_i.hom =
          eq_i.hom ≫ (rmActionBaseChange (rmActionOfConcreteFamily X) q').act d := by
      intro q' hq'; subst hq'
      simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] using
        abelianBaseChangeCompIso_rmAct (rmAbelianScheme X) (rmActionOfConcreteFamily X) p₁ η d
    have hd : (AbelianScheme.toOverHom ((rmActionBaseChange (rmActionOfConcreteFamily X) (X.ηU τ)).act d)).left =
        (d • 𝟙 (X.fiber (X.ηU τ))).left :=
      (Category.id_comp _).symm.trans (congrArg Over.Hom.left
        (rmConcreteFamily_fiber_rmAct_eq_smul X (X.ηU τ) d (𝟙 _)))
    rw [← hd]
    have hact := congrArg (fun k ↦ (AbelianScheme.toOverHom k).left) (h1 hη)
    rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp, Over.comp_left,
      Over.comp_left] at hact
    exact hact
  let eAL : (((rmAbelianScheme X).baseChange p₁).baseChange η).toScheme ⟶ (X.fiber (X.ηU τ)).left :=
    (AbelianScheme.toOverHom eA.hom).left
  have hcomm_rm' : (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (rm₁.act d))).left ≫ eAL =
      eAL ≫ (d • 𝟙 (X.fiber (X.ηU τ))).left := hcomm_rm
  let f₁ : ((rmAbelianScheme X).baseChange p₁).toScheme ⟶ X.A_U.left := (X.toFamily p₁).left
  change (((X.N_U.pull f₁).picClass.pull (AbelianScheme.toOverHom (rm₁.act d)).left).pull
      (AbelianScheme.toOverHom (quotientDual Q)).left).pull (BoundaryFrame.bcFst Q.quotient η) = _
  have hbc_pic : (X.N_U.pull f₁).picClass.pull (BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p₁) η) =
      (X.fiberBundle (X.ηU τ)).picClass.pull eAL :=
    rmConcreteFamily_fiberBundle_baseChange_picClass X p₁ η hη
  rw [← Pic.pull_comp, ← baseChangeMap_left_comp_bcFst η (quotientDual Q),
    ← Pic.pull_comp, Category.assoc, ← baseChangeMap_left_comp_bcFst η (rm₁.act d),
    ← Category.assoc, Pic.pull_comp, hbc_pic, ← Pic.pull_comp, ← Pic.pull_comp]
  congr 2
  change ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (quotientDual Q))).left ≫
      (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (rm₁.act d))).left) ≫ eAL =
    ((AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap η (quotientDual Q))).left ≫ eAL) ≫
      (d • 𝟙 (X.fiber (X.ηU τ))).left
  rw [Category.assoc, hcomm_rm', ← Category.assoc]

end AbelianDescentUpgrade

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
