module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Interfaces
public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.Shimura.ArcExtension
public import Lib.Shimura.ComplexTheta.DimensionFormula
import Lib.HilbertModularForms.Geometry.Engine.RMLagrangianTheta
import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# Analytic-Algebraic Dictionary at `X.τ₀`

Establishes the analytic-algebraic dictionary at `X.τ₀` between global sections
`((N₀.pow a).H0 ℂ)` and complex theta functions `(a • B₀).thetaSpace (χ₀ ^ a)`:
1. `thetaEval_mem_thetaSpace`: for any `HasThetaCoords` along a uniformisation `u`,
   `thetaEval h r ∈ B.thetaSpace χ`.
2. `rm_exists_isTranslationLift` and `rm_exists_isTranslationLift_pow`: dual-lattice translation
   lifts on `N₀` and `N₀.pow a` over `ℂ` at `X.τ₀` (without `IsUnit (Nat.card T : O)`).
3. `rmThetaEvalPowEquiv`: `ℂ`-linear equivalence
   `((N₀.pow a).H0 ℂ) ≃ₗ[ℂ] (a • B₀).thetaSpace (χ₀ ^ a)` for `a ≠ 0`.
4. Base-change pullback of sections from `E'` along `ι' : E' →+* ℂ` to `ℂ` on `A_{ℂ}` and
   compatibility with `thetaEval` and `rmThetaEvalPowEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section ThetaEvalMem

open ValuativeArc

/-- Along any uniformisation `u` with theta coordinates `h` of type `(B, χ)`, `thetaEval h`
lands in `B.thetaSpace χ`. -/
theorem thetaEval_mem_thetaSpace
    {V κ : Type} [FinComplexSpace V] {O : Type} [CommRing O] [ValuativeArc O]
    {A : Over (Spec (CommRingCat.of O))} [AddObj A]
    {L : LineBundle A.left κ} (u : Uniformisation A V)
    {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L B χ θ) (r : L.H0 O) :
    thetaEval h r ∈ B.thetaSpace χ := by
  refine ⟨fun z ↦ ?_, fun l hl z ↦ ?_⟩
  · obtain ⟨i, hi⟩ := (h.hasFieldCoords z).exists_ne_zero
    have h_lands : LandsIn (atGeneric u.expMap z) (L.opens i) :=
      (h.hasFieldCoords z i).1.mpr hi.isUnit
    obtain ⟨h_near, h_an⟩ := u.holomorphicAt z ((LineBundle.H0.isSection_val r).left i) h_lands
    refine (((h.mem_thetaSpace i).1 z).mul h_an.differentiableAt).congr_of_eventuallyEq
      (h_near.mono fun w hw ↦ ?_)
    have hwi : θ w i ≠ 0 := ((h.hasFieldCoords w i).1.mp hw).ne_zero
    dsimp only [Pi.mul_apply]
    rw [(thetaEval_eq_iff h r (thetaEval h r)).mp rfl i w hwi, mul_div_cancel₀ _ hwi]
  · obtain ⟨i, hi⟩ := (h.hasFieldCoords z).exists_ne_zero
    have h_tr : θ (z + l) i = χ l * Complex.exp (B l z + B l l / 2) * θ z i :=
      (h.mem_thetaSpace i).2 l hl z
    have h_ne : θ (z + l) i ≠ 0 := by
      rw [h_tr]
      exact mul_ne_zero (mul_ne_zero (h.isAppellHumbert.ne_zero hl) (Complex.exp_ne_zero _)) hi
    have h_val (w : V) (hw : θ w i ≠ 0) :
        thetaEval h r w = θ w i * r.val i (CommRingCat.of ℂ) (atGeneric u.expMap w) := by
      rw [(thetaEval_eq_iff h r (thetaEval h r)).mp rfl i w hw, mul_div_cancel₀ _ hw]
    rw [h_val (z + l) h_ne, h_val z hi, u.atGeneric_add_of_mem l hl z, h_tr]; ring

end ThetaEvalMem

section RMTranslationAndEquiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Every fibre `X.fiber t` of `RMConcreteFamily` is an abelian scheme. -/
@[instance_reducible]
def rm_isAbelianScheme_fiber (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S : Scheme} (t : S ⟶ X.U_ab.toScheme) : New.IsAbelianScheme (X.fiber t) :=
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
  New.IsAbelianScheme.mk (toSmooth := MorphismProperty.of_isPullback gbc.isPullback X.isAbelian.toSmooth)
    (toIsProper := MorphismProperty.of_isPullback gbc.isPullback X.isAbelian.toIsProper)
    fun m hm ↦ MorphismProperty.of_isPullback
      (.of_bot (by simp_rw [Over.w, gbc.isPullback]) (gbc.nsmul_id_comp m).symm gbc.isPullback)
      (X.isAbelian.nsmul_surjective m hm)

/-- The fibre bundle `X.fiberBundle t` inherits the parallelogram law from `X.parallelogram`. -/
lemma rm_fiberBundle_parallelogram (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S : Scheme} (t : S ⟶ X.U_ab.toScheme) : (X.fiberBundle t).picClass.ParallelogramLaw :=
  fun _ u v ↦ by
    have hbc := isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t
    simpa [hbc.atPoint_picClass_pull, LinearEquiv.map_add, map_sub, LinearEquiv.map_zero] using
      X.parallelogram (hbc.pointEquiv u) (hbc.pointEquiv v)

/-- Over `ℂ` at any `τ`, translation by `(X.u τ).expMap w` for `w` in the dual lattice lifts
directly to sections of `X.fiberBundle (X.ηU τ)` without `IsUnit (card T)`. -/
theorem rm_exists_isTranslationLift (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {w : RMComplexSpace F}
    (hw : w ∈ (rmAutomorphyForm e (r * r * n) τ).dualLattice (L := (X.u τ).lattice)) :
    ∃ Φ : Module.End ℂ ↥((X.fiberBundle (X.ηU τ)).H0 ℂ),
      IsTranslationLift (X.fiberBundle (X.ηU τ)) ((X.u τ).expMap w) Φ := by
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  obtain ⟨s, hs_sub⟩ := exists_rmLevelLift_sub_mem P he hN0 τ
    (show w ∈ rmDualLattice P e (r * r * n) τ from fun l hl ↦ hw l (X.u_lattice τ ▸ hl))
  let ls := rmLevelLift P e (r * r * n) τ s
  have hexp_eq : (X.u τ).expMap w = (X.u τ).expMap ls := symm <| sub_eq_zero.mp <| by
    rw [← map_sub, ← (X.u τ).eq_zero_iff, X.u_lattice τ]; exact hs_sub
  let Aτ := X.fiber (X.ηU τ); let Nτ := X.fiberBundle (X.ηU τ)
  let hNτ : Nτ.IsLinearSystem := (X.u_theta τ).isLinearSystem
  let sec : RMLevelIndex P e (r * r * n) → Nτ.H0 ℂ :=
    fun j ↦ rmLevelBicharacterVal P e n r s j • coordSection hNτ (s + j)
  let _ : New.IsAbelianScheme Aτ := rm_isAbelianScheme_fiber X (X.ηU τ)
  have h_sep : IsSeparatingFamily (atGeneric (X.u τ).expMap) :=
    isSeparatingFamily_atGeneric_of_surjective (X.u τ).surjective
  obtain ⟨Φ, hΦ, -⟩ := exists_isSectionLift_coordSection
    (F := translation ((X.u τ).expMap w)) (h := hNτ) (s := sec) fun l a B t hl ha ↦ by
    refine ⟨⟨l - s, ?_⟩, fun j ↦ ?_⟩
    · have hc_ne : rmLevelBicharacterVal P e n r s (l - s) ≠ 0 := by
        rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr τ]; exact Complex.exp_ne_zero _
      change (Spec.preimage (t ≫ Aτ.hom)).hom (rmLevelBicharacterVal P e n r s (l - s)) *
        Nτ.transition l (s + (l - s)) B t |> IsUnit
      rw [add_sub_cancel, Nτ.transition_self l B t hl, mul_one]
      exact hc_ne.isUnit.map (Spec.preimage (t ≫ Aτ.hom)).hom
    · let Ftr : Aτ.left ⟶ Aτ.left := (translation ((X.u τ).expMap w)).left
      refine h_sep.pointFn_ext (((sec j).prop.left.left l).mono inf_le_left)
        (((sec a).prop.left.left l).mul ((hNτ.isRegularOn_transition a j).pull Ftr))
        ?_ B t (landsIn_inf.2 ⟨hl, ha⟩)
      rintro z hz; rw [landsIn_inf, landsIn_preimage] at hz
      have h_tr_pt : atGeneric (X.u τ).expMap z ≫ Ftr = atGeneric (X.u τ).expMap (z + ls) := by
        change atGeneric (X.u τ).expMap z ≫ (translation ((X.u τ).expMap w)).left = _
        rw [← (X.u τ).atGeneric_add w z, atGeneric_eq]
        dsimp only; rw [map_add, hexp_eq, map_add]
      rw [h_tr_pt] at hz
      have h_z := (X.u_theta τ).hasFieldCoords z; have h_zs := (X.u_theta τ).hasFieldCoords (z + ls)
      have h_lu := (h_z.landsIn_iff_isUnit l).1 hz.1; have h_au := (h_zs.landsIn_iff_isUnit a).1 hz.2
      have hshift (k : RMLevelIndex P e (r * r * n)) :
          rmLevelThetaCoord P e n r τ k (z + ls) =
            (Complex.exp (rmAutomorphyForm e (r * r * n) τ ls z +
              rmAutomorphyForm e (r * r * n) τ ls ls / 2) * rmRescaledMult P e n r τ ls) *
            (rmLevelBicharacterVal P e n r s k * rmLevelThetaCoord P e n r τ (s + k) z) := by
        have hts := congrFun (rmLevelThetaCoord_thetaShift P he hn hr τ s k) z
        rw [thetaShift_apply_apply, Pi.smul_apply, smul_eq_mul,
          ← rmLevelBicharacterVal_eq_riemannForm P he hn hr τ s k] at hts
        calc rmLevelThetaCoord P e n r τ k (z + ls)
            = Complex.exp (rmAutomorphyForm e (r * r * n) τ ls z +
                rmAutomorphyForm e (r * r * n) τ ls ls / 2) *
              (Complex.exp (-(rmAutomorphyForm e (r * r * n) τ ls z +
                rmAutomorphyForm e (r * r * n) τ ls ls / 2)) *
                rmLevelThetaCoord P e n r τ k (z + ls)) := by
              rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
          _ = _ := by rw [hts]; ring
      have h_hom : atGeneric (X.u τ).expMap z ≫ Aτ.hom = 𝟙 (Spec (CommRingCat.of ℂ)) :=
        Over.w ((X.u τ).expMap z)
      have h_e : (Spec.preimage (atGeneric (X.u τ).expMap z ≫ Aτ.hom)).hom = RingHom.id ℂ := by
        rw [h_hom, Spec.preimage_id]; rfl
      change (Spec.preimage (atGeneric (X.u τ).expMap z ≫ Aτ.hom)).hom
          (rmLevelBicharacterVal P e n r s j) *
          Nτ.transition l (s + j) (CommRingCat.of ℂ) (atGeneric (X.u τ).expMap z) =
        ((Spec.preimage (atGeneric (X.u τ).expMap z ≫ Aτ.hom)).hom
          (rmLevelBicharacterVal P e n r s a) *
          Nτ.transition l (s + a) (CommRingCat.of ℂ) (atGeneric (X.u τ).expMap z)) *
        Nτ.transition a j (CommRingCat.of ℂ) (atGeneric (X.u τ).expMap z ≫ Ftr)
      rw [h_e, RingHom.id_apply, RingHom.id_apply, h_tr_pt,
        h_z.transition_eq_mul_inverse h_lu, h_z.transition_eq_mul_inverse h_lu,
        h_zs.transition_eq_mul_inverse h_au]
      simp only [Ring.inverse_eq_inv]
      dsimp only [flip]; rw [hshift j, hshift a]
      have h_fac_ne : Complex.exp (rmAutomorphyForm e (r * r * n) τ ls z +
          rmAutomorphyForm e (r * r * n) τ ls ls / 2) * rmRescaledMult P e n r τ ls ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (Complex.exp_ne_zero _))
      have h_rm_ne : rmRescaledMult P e n r τ ls ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
      have h_sa_ne : rmLevelThetaCoord P e n r τ (s + a) z ≠ 0 := fun h0 ↦
        h_au.ne_zero (by show rmLevelThetaCoord P e n r τ a (z + ls) = 0; rw [hshift a, h0, mul_zero, mul_zero])
      have h_ba_ne : rmLevelBicharacterVal P e n r s a ≠ 0 := by
        rw [rmLevelBicharacterVal_eq_riemannForm P he hn hr τ]; exact Complex.exp_ne_zero _
      field_simp [h_lu.ne_zero, h_fac_ne, h_rm_ne, h_sa_ne, h_ba_ne]
  exact ⟨Φ, hΦ⟩

/-- Translation lift on `(X.fiberBundle (X.ηU X.τ₀)).pow a` for every `w` in the dual lattice of
`a • rmAutomorphyForm e (r * r * n) X.τ₀`. -/
theorem rm_exists_isTranslationLift_pow
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (a : ℕ) {w : RMComplexSpace F}
    (hw : w ∈ (a • rmAutomorphyForm e (r * r * n) X.τ₀).dualLattice (L := (X.u X.τ₀).lattice)) :
    ∃ Φ : Module.End ℂ ↥(((X.fiberBundle (X.ηU X.τ₀)).pow a).H0 ℂ),
      IsTranslationLift ((X.fiberBundle (X.ηU X.τ₀)).pow a) ((X.u X.τ₀).expMap w) Φ := by
  obtain ⟨Φ₀, hΦ₀⟩ := rm_exists_isTranslationLift X X.τ₀
    ((ThetaTori.mem_dualLattice_nsmul (L := (X.u X.τ₀).lattice)).mp hw)
  have h_pair0 := (exists_isTranslationLift_iff
    (L := X.fiberBundle (X.ηU X.τ₀)) (z := (X.u X.τ₀).expMap (a • w))).mp ⟨Φ₀, hΦ₀⟩
  rw [exists_isTranslationLift_iff, picClass_pow,
    (rm_fiberBundle_parallelogram X (X.ηU X.τ₀)).nsmul_pairing_eq_pairing_nsmul,
    ← comp_nsmul, ← map_nsmul]
  exact h_pair0

/-- Analytic-algebraic dictionary at `X.τ₀` for `a ≠ 0`: `thetaEval ((X.u_theta X.τ₀).pow a)`
induces a `ℂ`-linear equivalence `((N₀.pow a).H0 ℂ) ≃ₗ[ℂ] (a • B₀).thetaSpace (χ₀ ^ a)`. -/
def rmThetaEvalPowEquiv
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {a : ℕ} (ha : a ≠ 0) :
    ((X.fiberBundle (X.ηU X.τ₀)).pow a).H0 ℂ ≃ₗ[ℂ]
      ((a • rmAutomorphyForm e (r * r * n) X.τ₀).thetaSpace (L := (X.u X.τ₀).lattice)
        (rmMultiplier e (r * r * n) X.τ₀ ^ a)) := by
  let u₀ := X.u X.τ₀; let h_pow := (X.u_theta X.τ₀).pow a
  let T := thetaEval h_pow
  let T_sub := T.codRestrict _ (thetaEval_mem_thetaSpace u₀ h_pow)
  let _ : New.IsAbelianScheme (X.fiber (X.ηU X.τ₀)) := rm_isAbelianScheme_fiber X (X.ηU X.τ₀)
  have h_inj := thetaEval_injective (X.u X.τ₀) ((X.u_theta X.τ₀).pow a)
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have _ : IsPosRiemann (a • rmAutomorphyForm e (r * r * n) X.τ₀) :=
    (rmAutomorphyForm_isPosRiemann he.2.1 hN0 X.τ₀).nsmul ha
  have h_range : (a • rmAutomorphyForm e (r * r * n) X.τ₀).thetaSpace (L := u₀.lattice)
      (rmMultiplier e (r * r * n) X.τ₀ ^ a) ≤ LinearMap.range T := by
    obtain ⟨i₀, hi₀⟩ := (h_pow.hasFieldCoords 0).exists_ne_zero
    let s₀ := coordSection h_pow.isLinearSystem i₀; let f₀ := T s₀
    have hf₀_ne : f₀ ≠ 0 := by
      have h_eq : f₀ = fun z ↦ ∏ k : Fin a, rmLevelThetaCoord P e n r X.τ₀ (i₀ k) z :=
        thetaEval_coordSection h_pow i₀
      intro h0
      have h0' := congrFun h0 0
      rw [h_eq] at h0'
      exact hi₀ h0'
    refine h_pow.isAppellHumbert.thetaSpace_le_of_thetaShift_mem
      (thetaEval_mem_thetaSpace u₀ h_pow s₀) hf₀_ne (LinearMap.range T) fun w hw ↦ ?_
    obtain ⟨Φ, hΦ⟩ := rm_exists_isTranslationLift_pow X a hw
    obtain ⟨c, hc⟩ := exists_thetaEval_eq_smul_thetaShift u₀ h_pow w Φ hΦ
    have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hf₀_ne (by simp [f₀, h0])
    have hc_ne : c ≠ 0 := fun hc0 ↦ hs₀_ne <| hΦ.injective <| h_inj <| by
      simp [hc s₀, hc0]
    refine ⟨c⁻¹ • Φ s₀, ?_⟩
    rw [map_smul, show T (Φ s₀) =
        c • (a • rmAutomorphyForm e (r * r * n) X.τ₀).thetaShift w f₀ from hc s₀,
      smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  refine LinearEquiv.ofBijective T_sub ⟨fun _ _ h_eq ↦ h_inj (congrArg Subtype.val h_eq), ?_⟩
  rintro ⟨g, hg⟩; obtain ⟨r₀, hr₀⟩ := h_range hg; exact ⟨r₀, Subtype.ext hr₀⟩

@[simp]
lemma rmThetaEvalPowEquiv_apply
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {a : ℕ} (ha : a ≠ 0)
    (s : ((X.fiberBundle (X.ηU X.τ₀)).pow a).H0 ℂ) :
    ((rmThetaEvalPowEquiv X ha s :
      ((a • rmAutomorphyForm e (r * r * n) X.τ₀).thetaSpace (L := (X.u X.τ₀).lattice)
        (rmMultiplier e (r * r * n) X.τ₀ ^ a))) : RMComplexSpace F → ℂ) =
      thetaEval ((X.u_theta X.τ₀).pow a) s := rfl

end RMTranslationAndEquiv

section BaseChangePullback

/-- Pulling back a `k`-th tensor power of a `LineBundle` equals the `k`-th tensor power of its
pullback. -/
lemma lineBundle_pull_pow {X Y : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (f : Y ⟶ X)
    (a : ℕ) : (L.pow a).pull f = (L.pull f).pow a := by
  simp [LineBundle.pow, LineBundle.pull_pi]

/-- Pullback of global sections along a base-change pullback square over `Spec.map (ofHom ι')`
from a field `E'` to `ℂ` is injective whenever `A_E'.hom` is flat. -/
lemma pullSections_injective_of_isPullback {E' : Type} [Field E'] (ι' : E' →+* ℂ)
    {A_E' : Over (Spec (CommRingCat.of E'))} {A_ℂ : Over (Spec (CommRingCat.of ℂ))}
    {f : A_ℂ.left ⟶ A_E'.left} [Flat A_E'.hom]
    (h_pb : IsPullback f A_ℂ.hom A_E'.hom (Spec.map (CommRingCat.ofHom ι')))
    {κ : Type} {L : LineBundle A_E'.left κ} {L_ℂ : LineBundle A_ℂ.left κ}
    (e : L_ℂ = L.pull f) : Function.Injective (pullSections ι' h_pb.w e) := by
  have : IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom ι')) :=
    (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr ι'.injective
  have : IsSchemeTheoreticallyDominant f := by rw [← h_pb.isoPullback_hom_fst]; infer_instance
  have : QuasiCompact f := MorphismProperty.of_isPullback h_pb.flip inferInstance
  exact (isSectionLift_pullSections ι' h_pb.w e).injective

/-- Compatibility of `thetaEval` with base-change pullback `pullSections` from `E'` to `ℂ`. -/
lemma thetaEval_pullSections_apply {V κ E' : Type} [FinComplexSpace V] [CommRing E'] (ι' : E' →+* ℂ)
    {A_E' : Over (Spec (CommRingCat.of E'))} {A_ℂ : Over (Spec (CommRingCat.of ℂ))}
    [AddObj A_ℂ] {f : A_ℂ.left ⟶ A_E'.left}
    (hf : f ≫ A_E'.hom = A_ℂ.hom ≫ Spec.map (CommRingCat.ofHom ι'))
    {L : LineBundle A_E'.left κ} {L_ℂ : LineBundle A_ℂ.left κ} (e : L_ℂ = L.pull f)
    {u : Uniformisation A_ℂ V} {B : ThetaTori.LatticeForm u.lattice} {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L_ℂ B χ θ)
    (s : L.H0 E') {i : κ} {z : V} (hi : θ z i ≠ 0) :
    thetaEval h (pullSections ι' hf e s) z =
      θ z i * s.val i (CommRingCat.of ℂ) (atGeneric u.expMap z ≫ f) := by
  have h_val := (thetaEval_eq_iff h (pullSections ι' hf e s) _).mp rfl i z hi
  have h_pull : (pullSections ι' hf e s).val i (CommRingCat.of ℂ) (atGeneric u.expMap z) =
      s.val i (CommRingCat.of ℂ) (atGeneric u.expMap z ≫ f) := rfl
  rw [← h_pull, h_val, mul_div_cancel₀ _ hi]

/-- On coordinate sections, `thetaEval` composed with `pullSections` recovers the theta coordinates. -/
lemma thetaEval_pullSections_coordSection {V κ E' : Type} [FinComplexSpace V] [CommRing E']
    (ι' : E' →+* ℂ) {A_E' : Over (Spec (CommRingCat.of E'))} {A_ℂ : Over (Spec (CommRingCat.of ℂ))}
    [AddObj A_ℂ] {f : A_ℂ.left ⟶ A_E'.left}
    (hf : f ≫ A_E'.hom = A_ℂ.hom ≫ Spec.map (CommRingCat.ofHom ι'))
    {L : LineBundle A_E'.left κ} {L_ℂ : LineBundle A_ℂ.left κ} (e : L_ℂ = L.pull f)
    (hL : L.IsLinearSystem) {u : Uniformisation A_ℂ V} {B : ThetaTori.LatticeForm u.lattice}
    {χ : V → ℂ} {θ : V → κ → ℂ}
    (h : HasThetaCoords u.lattice (atGeneric u.expMap) L_ℂ B χ θ) (j : κ) :
    thetaEval h (pullSections ι' hf e (coordSection hL j)) = fun z : V ↦ θ z j := by
  rw [pullSections_coordSection, Subsingleton.elim (e ▸ hL.pull f) h.isLinearSystem,
    thetaEval_coordSection]

end BaseChangePullback

section RMGenericArcPullback

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- The complex embedding `γ.ι : γ.E →+* ℂ` identifies `Spec ℂ ⟶ γ.genPoint` with `X.ηU X.τ₀`. -/
lemma rmGenericArc_specMap_comp_genPoint {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {z₀ : C.scheme.left} (γ : RMGenericArc X z₀) :
    Spec.map (CommRingCat.ofHom γ.ι) ≫ γ.genPoint = X.ηU X.τ₀ :=
  (cancel_mono X.U_ab.ι).1 (by rw [Category.assoc, γ.genPoint_comp_ι, γ.compat, X.ηU_eq X.τ₀])

/-- Extending `γ.ι` to `ι' : E' →+* ℂ` identifies `Spec ℂ ⟶ Spec E' ≫ γ.genPoint` with
`X.ηU X.τ₀`. -/
lemma rmGenericArc_ext_specMap_comp {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {z₀ : C.scheme.left} (γ : RMGenericArc X z₀) {E' : Type} [Field E'] [Algebra γ.E E']
    {ι' : E' →+* ℂ} (hι' : ι'.comp (algebraMap γ.E E') = γ.ι) :
    Spec.map (CommRingCat.ofHom ι') ≫ (Spec.algebraMap γ.E E' ≫ γ.genPoint) = X.ηU X.τ₀ := by
  rw [← Category.assoc, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hι',
    rmGenericArc_specMap_comp_genPoint]

lemma rmFiberBundle_pow_pull (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {E' : Type} [CommRing E'] {ι' : E' →+* ℂ} {x_E' : Spec (CommRingCat.of E') ⟶ X.U_ab.toScheme}
    (h_base : Spec.map (CommRingCat.ofHom ι') ≫ x_E' = X.ηU X.τ₀) (a : ℕ) :
    (X.fiberBundle (X.ηU X.τ₀)).pow a =
      ((X.fiberBundle x_E').pow a).pull (X.fiberMap h_base).left := by
  rw [lineBundle_pull_pow, RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp]
  exact congrArg (LineBundle.pow · a) <| congrArg X.N_U.pull <|
    (congrArg CommaMorphism.left <|
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) x_E').pointEquiv.apply_symm_apply
        (Over.homMk (U := (Over.map x_E').obj ((Over.map (Spec.map (CommRingCat.ofHom ι'))).obj
            (X.fiber (X.ηU X.τ₀))))
          (V := X.A_U) (X.toFamily (X.ηU X.τ₀)).left (by simp [h_base, pullback.condition]))).symm

/-- Base-change pullback of degree-`a` sections from `X.fiber x_E'` along `ι' : E' →+* ℂ` to
`X.fiber (X.ηU X.τ₀)` over `ℂ`. -/
def rmPullSectionsPow (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {E' : Type} [CommRing E'] {ι' : E' →+* ℂ} {x_E' : Spec (CommRingCat.of E') ⟶ X.U_ab.toScheme}
    (h_base : Spec.map (CommRingCat.ofHom ι') ≫ x_E' = X.ηU X.τ₀) (a : ℕ) :
    ((X.fiberBundle x_E').pow a).H0 E' →ₛₗ[ι'] ((X.fiberBundle (X.ηU X.τ₀)).pow a).H0 ℂ :=
  pullSections ι' (X.fiberMap h_base).w (rmFiberBundle_pow_pull X h_base a)

/-- `rmPullSectionsPow` is injective when `E'` is a field. -/
lemma rmPullSectionsPow_injective (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {E' : Type} [Field E'] {ι' : E' →+* ℂ} {x_E' : Spec (CommRingCat.of E') ⟶ X.U_ab.toScheme}
    (h_base : Spec.map (CommRingCat.ofHom ι') ≫ x_E' = X.ηU X.τ₀) (a : ℕ) :
    Function.Injective (rmPullSectionsPow X h_base a) := by
  have _ : Smooth (X.fiber x_E').hom := MorphismProperty.of_isPullback
    (isGroupBaseChange_counit (O := 𝓞 F) x_E').isPullback X.isAbelian.toSmooth
  exact pullSections_injective_of_isPullback ι'
    (rmConcreteFamily_fiberMap_isGroupBaseChange X h_base).isPullback
    (rmFiberBundle_pow_pull X h_base a)

/-- Compatibility of `rmThetaEvalPowEquiv` with `rmPullSectionsPow`. -/
lemma rmThetaEvalPowEquiv_pullSections_apply
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {E' : Type} [CommRing E'] {ι' : E' →+* ℂ}
    {x_E' : Spec (CommRingCat.of E') ⟶ X.U_ab.toScheme}
    (h_base : Spec.map (CommRingCat.ofHom ι') ≫ x_E' = X.ηU X.τ₀) {a : ℕ} (ha : a ≠ 0)
    (s : ((X.fiberBundle x_E').pow a).H0 E')
    {idx : Fin a → RMLevelIndex P e (r * r * n)} {z : RMComplexSpace F}
    (h_ne : (∏ k : Fin a, rmLevelThetaCoord P e n r X.τ₀ (idx k) z) ≠ 0) :
    ((rmThetaEvalPowEquiv X ha (rmPullSectionsPow X h_base a s) :
      ((a • rmAutomorphyForm e (r * r * n) X.τ₀).thetaSpace (L := (X.u X.τ₀).lattice)
        (rmMultiplier e (r * r * n) X.τ₀ ^ a))) : RMComplexSpace F → ℂ) z =
      (∏ k : Fin a, rmLevelThetaCoord P e n r X.τ₀ (idx k) z) *
        s.val idx (CommRingCat.of ℂ) (((X.u X.τ₀).expMap z).left ≫ (X.fiberMap h_base).left) := by
  rw [rmThetaEvalPowEquiv_apply]
  have h_val := (thetaEval_eq_iff ((X.u_theta X.τ₀).pow a) (rmPullSectionsPow X h_base a s)
    (thetaEval ((X.u_theta X.τ₀).pow a) (rmPullSectionsPow X h_base a s))).mp rfl idx z h_ne
  dsimp only [flip] at h_val
  have h_pull : (rmPullSectionsPow X h_base a s).val idx (CommRingCat.of ℂ)
      (atGeneric (X.u X.τ₀).expMap z) =
      s.val idx (CommRingCat.of ℂ) (((X.u X.τ₀).expMap z).left ≫ (X.fiberMap h_base).left) := by
    rw [rmPullSectionsPow, pullSections_apply_coe]; rfl
  have h_eq := congrArg (fun x ↦ (∏ k : Fin a, rmLevelThetaCoord P e n r X.τ₀ (idx k) z) * x)
    (h_pull.symm.trans h_val)
  rw [mul_div_cancel₀ _ h_ne] at h_eq; exact h_eq.symm

end RMGenericArcPullback

end Lib.HilbertModularForms.Geometry.Engine
