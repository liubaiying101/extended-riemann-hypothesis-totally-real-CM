module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetExactPi
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PicRat
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TorsorTwistIso
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensor
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.Connected
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Link 3: `[ℓ^s]^*` Scaling Identity `P((ℓ^2)^s) = (ℓ^2)^(sg) P(1)` in `Pic(S) ⊗ ℚ`

Proves `picRatEq_det_pushforwardTensorPowNormalized_sqPow`:
for a connected reduced locally Noetherian scheme `S` with prime `ℓ` invertible, an abelian scheme
`A → S` of relative dimension `g`, and a line bundle `M` satisfying `ParallelogramLaw`,
`RelProjEmbedding`, constant rank `d` for `π_* M`, and `ℓ^s`-torsion geometric-fiber kernel
condition, `det(π_* M₀^{⊗ (ℓ^2)^s}) = det(π_* M₀)^{(ℓ^2)^(s*g)}` in `Pic(S) ⊗ ℚ` for every `s : ℕ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
open CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped MonoidalCategory MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma det_pushforwardTensorPowNormalized_pullback
    {S S' : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S]
    [IsLocallyNoetherian S'] [IsReduced S']
    (πP : S' ⟶ S) [Flat πP]
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    let A' := A.baseChange πP
    let pA : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom πP
    let M' : InvertibleSheaf A'.toScheme := (InvertibleSheaf.pullback pA).obj M
    let hpar' : @LineBundleClass.ParallelogramLaw _ A'.toOver A'.grpObj (LineBundleClass.mk M') := by
      rw [show LineBundleClass.mk M' = LineBundleClass.pullback pA (LineBundleClass.mk M) from
        (LineBundleClass.pullback_mk pA M).symm]
      exact parallelogramLaw_baseChange A hpar πP
    let E := pushforwardTensorPowNormalized_anyChar A M hpar hproj hm
    let E' := pushforwardTensorPowNormalized_anyChar A' M' hpar' (hproj.baseChange πP) hm
    Nonempty ((FiniteLocallyFreeSheaf.pullback πP).obj E ≅ E') ∧
      LineBundleClass.pullback πP (LineBundleClass.mk (FiniteLocallyFreeSheaf.det E)) =
        LineBundleClass.mk (FiniteLocallyFreeSheaf.det E') := by
  intro A' pA M' hpar' E E'
  have hzero : A'.zeroSection ≫ pA = πP ≫ A.zeroSection :=
    (congrArg (· ≫ pA) (AbelianScheme.zeroSection_baseChange A πP)).trans (pullback.lift_fst _ _ _)
  have hM₀_cl : LineBundleClass.mk (normalizedSheaf A' M') =
      LineBundleClass.pullback pA (LineBundleClass.mk (normalizedSheaf A M)) := by
    simp only [M', normalizedSheaf, rigidificationLine, LineBundleClass.mk_tensorObj,
      ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv]
    congr 2
    have hcond : pA ≫ A.toOver.hom = A'.toOver.hom ≫ πP := pullback.condition
    rw [LineBundleClass.pullback_comp pA A.toOver.hom, hcond,
      ← LineBundleClass.pullback_comp A'.toOver.hom πP,
      LineBundleClass.pullback_comp A'.zeroSection pA, hzero,
      ← LineBundleClass.pullback_comp πP A.zeroSection]
  have hPow_cl : LineBundleClass.mk (TauCeti.tensorPow (normalizedSheaf A' M') m) =
      LineBundleClass.mk ((InvertibleSheaf.pullback pA).obj
        (TauCeti.tensorPow (normalizedSheaf A M) m)) := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow,
      LineBundleClass.pullback_pow, hM₀_cl]
  obtain ⟨eM₀⟩ := LineBundleClass.mk_eq_mk_iff.mp hPow_cl
  have : (TauCeti.tensorPow (normalizedSheaf A M) m).obj.IsQuasicoherent :=
    isQuasicoherent_invertibleSheaf _
  have hpb := IsPullback.of_hasPullback A.toOver.hom πP
  have hIsoPB : IsIso ((Scheme.Modules.pushforwardBaseChange hpb.toCommSq).app
      (TauCeti.tensorPow (normalizedSheaf A M) m).obj) :=
    Scheme.Modules.isIso_pushforwardBaseChange_app hpb _
  let eObj : ((FiniteLocallyFreeSheaf.pullback πP).obj E).obj ≅ E'.obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj πP E) ≪≫
      @asIso _ _ _ _ _ hIsoPB ≪≫
      (Scheme.Modules.pushforward A'.toOver.hom).mapIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj pA _).symm ≪≫ eM₀.symm)
  let eFLF : (FiniteLocallyFreeSheaf.pullback πP).obj E ≅ E' := ObjectProperty.isoMk _ eObj
  refine ⟨⟨eFLF⟩, ?_⟩
  let eDet : (InvertibleSheaf.pullback πP).obj (FiniteLocallyFreeSheaf.det E) ≅
      FiniteLocallyFreeSheaf.det E' :=
    FiniteLocallyFreeSheaf.pullbackDetIso πP E ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _).symm ≪≫
      (FiniteLocallyFreeSheaf.determinantCore S').mapIso (Core.isoMk eFLF) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinantCore_obj _)
  rw [LineBundleClass.pullback_mk]
  exact LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible S').ι.mapIso eDet⟩

/-- **Link 3 (`[ℓ^s]^*` scaling identity — determinant & rank):**
`det(π_* M₀^{⊗ (ℓ^2)^s}) = det(π_* M₀)^{(ℓ^2)^(s*g)}` in `Pic(S) ⊗ ℚ`, AND
`rank(π_* M^{⊗ (ℓ^2)^s}) = (ℓ^2)^(s*g) * d` everywhere on `S`, for every `s : ℕ`. -/
theorem scaling_identity_sqPow
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hrk1 : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d)
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (s : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ s) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (s : ℕ) :
    have hℓpos : 0 < ℓ := hℓ.pos
    PicRatEq
      (LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s))))
      ((LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj Nat.one_pos))) ^ ((ℓ ^ 2) ^ (s * g))) ∧
      ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)).rank x =
        (ℓ ^ 2) ^ (s * g) * d := by
  have hℓpos : 0 < ℓ := hℓ.pos
  by_cases hs0 : s = 0
  · subst hs0
    simp only [pow_zero, zero_mul, pow_one, one_mul]
    exact ⟨PicRatEq.refl _, hrk1⟩
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs0
  obtain ⟨C⟩ := exists_splitTorsionCover A g hℓ hℓu hs
  let P := C.P
  let S' := P.obj.left
  let πP : S' ⟶ S := P.obj.hom
  have : ConnectedSpace S' := (FiniteEtaleScheme.isConnected_iff_connectedSpace P).mp C.instConnected
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian πP
  have : IsReduced S' := πP.isReduced_of_smooth
  let hℓu' : IsUnit (ℓ : Γ(S', ⊤)) := by simpa only [map_natCast] using hℓu.map πP.appTop.hom
  let A' := A.baseChange πP
  have : SmoothOfRelativeDimension g A'.toOver.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (pullback.snd A.toOver.hom πP))
  let pA : A'.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom πP
  let M' : InvertibleSheaf A'.toScheme := (InvertibleSheaf.pullback pA).obj M
  have hpar' : @LineBundleClass.ParallelogramLaw _ A'.toOver A'.grpObj (LineBundleClass.mk M') := by
    rw [show LineBundleClass.mk M' = LineBundleClass.pullback pA (LineBundleClass.mk M) from
      (LineBundleClass.pullback_mk pA M).symm]
    exact parallelogramLaw_baseChange A hpar πP
  let hproj' : RelProjEmbedding A' M' := hproj.baseChange πP
  let G := torsionSections A' (ℓ ^ s)
  have hG_fin : Finite G := (Nat.card_pos_iff.mp (by rw [C.hcard]; positivity)).2
  let _ : Fintype G := Fintype.ofFinite G
  have hGcard_sq : Fintype.card G = (ℓ ^ 2) ^ (s * g) := by
    rw [← Nat.card_eq_fintype_card]; exact C.hcard
  have hGcard_ℓ : Fintype.card G = (ℓ ^ s) ^ (2 * g) := by
    rw [hGcard_sq, ← pow_mul, ← pow_mul]; congr 1; ring
  have hker' := hker_baseChange πP A M C.x' (ℓ ^ s) (hker C.Ω (C.x' ≫ πP) s)
  obtain ⟨eSplit⟩ := pushforward_mulBy_iso_biproduct_transTwist A' hℓ hℓu' hs C.hζ M' hpar' hproj'
    hGcard_ℓ C.hroot C.x' C.hinj hker'
  let f := (mulByOver A' (ℓ ^ s)).left
  let M₀' := normalizedSheaf A' M'
  let M₀'flf := (InvertibleSheaf.toFiniteLocallyFree A'.toScheme).obj M₀'
  let E₁' := pushforwardTensorPowNormalized_anyChar A' M' hpar' hproj' Nat.one_pos
  let E4s' := pushforwardTensorPowNormalized_anyChar A' M' hpar' hproj' (by positivity : 0 < (ℓ ^ 2) ^ s)
  let Ly (y : G) : InvertibleSheaf S' := (InvertibleSheaf.pullback y.1.left).obj M₀'
  let LyDual (y : G) : InvertibleSheaf S' := InvertibleSheaf.dual (Ly y)
  -- Step 1: `[ℓ^s]^* M₀' ≅ M₀'^{⊗ (ℓ^2)^s}`
  have hpull_M₀' : LineBundleClass.mk (TauCeti.tensorPow M₀' ((ℓ ^ 2) ^ s)) =
      LineBundleClass.mk ((InvertibleSheaf.pullback f).obj M₀') := by
    rw [← LineBundleClass.pullback_mk, LineBundleClass.mk_tensorPow]
    have hM₀_cl : LineBundleClass.mk M₀' = normalizedClass A' (LineBundleClass.mk M') := by
      simp only [M₀', normalizedSheaf, normalizedClass, rigidificationLine,
        LineBundleClass.mk_tensorObj, ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk]
    rw [hM₀_cl, pullback_mulByOver_normalizedClass A' (LineBundleClass.mk M') hpar' (ℓ ^ s)]
    congr 1; rw [← pow_mul, ← pow_mul, mul_comm]
  obtain ⟨ePowM₀'⟩ := LineBundleClass.mk_eq_mk_iff.mp hpull_M₀'
  -- Step 2: `π'_* (M₀'^{⊗ (ℓ^2)^s}) ≅ ⨁_y π'_* (M₀' ⊗ 𝒬_y)`
  have : (Scheme.Modules.pushforward A'.toOver.hom).Additive :=
    (Scheme.Modules.pushforward A'.toOver.hom).additive_of_preserves_binary_products
  have : (MonoidalCategory.tensorLeft M₀'.obj).IsLeftAdjoint :=
    ⟨ihom M₀'.obj, ⟨ihom.adjunction M₀'.obj⟩⟩
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (MonoidalCategory.tensorLeft M₀'.obj)
  have : (MonoidalCategory.tensorLeft M₀'.obj).Additive :=
    Functor.additive_of_preservesBinaryBiproducts _
  let eStep1 : E4s'.obj ≅ (Scheme.Modules.pushforward A'.toOver.hom).obj
      ((Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj M₀'flf).obj) :=
    (Scheme.Modules.pushforward A'.toOver.hom).mapIso
      (ePowM₀' ≪≫ eqToIso ((InvertibleSheaf.pullback_obj_obj f M₀').trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj f M₀'flf).symm)) ≪≫
      (Scheme.Modules.pushforwardCongr (Over.w (mulByOver A' (ℓ ^ s))).symm).app _ ≪≫
      (Scheme.Modules.pushforwardComp f A'.toOver.hom).symm.app _
  let eStep2 : (Scheme.Modules.pushforward A'.toOver.hom).obj
      ((Scheme.Modules.pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj M₀'flf).obj) ≅
      ⨁ (fun y : G ↦ (Scheme.Modules.pushforward A'.toOver.hom).obj
        (M₀'.obj ⊗ (transTwistSheaf A' M' y.1).obj)) :=
    (Scheme.Modules.pushforward A'.toOver.hom).mapIso
      ((FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f M₀'flf).symm ≪≫
        (Iso.refl M₀'.obj ⊗ᵢ eSplit) ≪≫
        (MonoidalCategory.tensorLeft M₀'.obj).mapBiproduct
          (fun y : G ↦ (transTwistSheaf A' M' y.1).obj)) ≪≫
      (Scheme.Modules.pushforward A'.toOver.hom).mapBiproduct _
  -- Step 3: each `y`-summand `π'_* (M₀' ⊗ 𝒬_y) ≅ E₁' ⊗ (y^* M₀')⁻¹`
  have hterm_iso (y : G) :
      Nonempty ((Scheme.Modules.pushforward A'.toOver.hom).obj
          (M₀'.obj ⊗ (transTwistSheaf A' M' y.1).obj) ≅
        (E₁' ⊗ (InvertibleSheaf.toFiniteLocallyFree S').obj (LyDual y)).obj) := by
    have hcl : LineBundleClass.mk (M₀' ⊗ transTwistSheaf A' M' y.1) =
        LineBundleClass.mk (((InvertibleSheaf.pullback A'.toOver.hom).obj (LyDual y)) ⊗
          ((InvertibleSheaf.pullback (translateOver A' y.1).left).obj M₀')) := by
      rw [LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorObj, mk_transTwistSheaf,
        transTwistClass]
      have hM₀_cl : LineBundleClass.mk M₀' = normalizedClass A' (LineBundleClass.mk M') := by
        simp only [M₀', normalizedSheaf, normalizedClass, rigidificationLine,
          LineBundleClass.mk_tensorObj, ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk]
      simp only [LyDual, Ly, ← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk,
        LineBundleClass.pullback_inv, hM₀_cl]
      rw [mul_assoc, mul_left_comm, mul_inv_cancel_left, mul_comm]
    obtain ⟨eTw⟩ := LineBundleClass.mk_eq_mk_iff.mp hcl
    obtain ⟨eTr⟩ := pushforward_translate_pullback_iso A' y.1 M₀'.obj
    let LyDflf := (InvertibleSheaf.toFiniteLocallyFree S').obj (LyDual y)
    let ePull : ((InvertibleSheaf.pullback A'.toOver.hom).obj (LyDual y)).obj ≅
        ((FiniteLocallyFreeSheaf.pullback A'.toOver.hom).obj LyDflf).obj :=
      eqToIso ((InvertibleSheaf.pullback_obj_obj A'.toOver.hom (LyDual y)).trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj A'.toOver.hom LyDflf).symm)
    let ePF := (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso A'.toOver.hom LyDflf).app
      ((Scheme.Modules.pullback (translateOver A' y.1).left).obj M₀'.obj)
    let e1 : (Scheme.Modules.pushforward A'.toOver.hom).obj M₀'.obj ≅ E₁'.obj :=
      (Scheme.Modules.pushforward A'.toOver.hom).mapIso (ρ_ M₀'.obj).symm
    exact ⟨(Scheme.Modules.pushforward A'.toOver.hom).mapIso
        (eTw ≪≫ (ePull ⊗ᵢ eqToIso (InvertibleSheaf.pullback_obj_obj _ _))) ≪≫
      ePF.symm ≪≫ (Iso.refl LyDflf.obj ⊗ᵢ (eTr ≪≫ e1)) ≪≫ β_ LyDflf.obj E₁'.obj⟩
  let summand (y : G) : FiniteLocallyFreeSheaf S' :=
    E₁' ⊗ (InvertibleSheaf.toFiniteLocallyFree S').obj (LyDual y)
  let eBip : E4s'.obj ≅ ⨁ (fun y : G ↦ (summand y).obj) :=
    eStep1 ≪≫ eStep2 ≪≫ biproduct.mapIso fun y ↦ (hterm_iso y).some
  -- Step 4: Ranks and determinant via `det_pi` + `det_tensor_invertible`
  obtain ⟨⟨ePull1⟩, hdet1_pb⟩ := det_pushforwardTensorPowNormalized_pullback πP A M hpar hproj Nat.one_pos
  obtain ⟨⟨ePull4s⟩, hdet4s_pb⟩ := det_pushforwardTensorPowNormalized_pullback πP A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)
  have hrk_E1' (x : S') : E₁'.rank x = d := by
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso ePull1.symm)) x
    rw [h1, FiniteLocallyFreeSheaf.rank_pullback_apply, rank_pushforwardTensorPowNormalized_anyChar, hrk1]
  have hrk_sum (y : G) (x : S') : (summand y).rank x = d := by
    change (E₁' ⊗ (InvertibleSheaf.toFiniteLocallyFree S').obj (LyDual y)).rank x = d
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hrk_E1' x,
      InvertibleSheaf.rank_toFiniteLocallyFree_apply, mul_one]
  have hrk_E4s' (x : S') : E4s'.rank x = ∑ _y : G, d := by
    let B : FiniteLocallyFreeSheaf S' := ⨁ summand
    let eB_obj : B.obj ≅ ⨁ (fun y : G ↦ (summand y).obj) :=
      (ObjectProperty.ι (Scheme.Modules.isFiniteLocallyFree S')).mapBiproduct summand
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso (eBip ≪≫ eB_obj.symm)) x
    rw [h1, rank_biproduct_eq_sum summand x]
    exact Finset.sum_congr rfl fun y _ ↦ hrk_sum y x
  have hdet_eq : LineBundleClass.mk (FiniteLocallyFreeSheaf.det E4s') =
      ∏ y : G, (LineBundleClass.mk (FiniteLocallyFreeSheaf.det E₁') *
        (LineBundleClass.mk (LyDual y)) ^ d) := by
    rw [det_pi summand (fun _ ↦ d) hrk_sum E4s' hrk_E4s' eBip]
    exact Finset.prod_congr rfl fun y _ ↦ det_tensor_invertible E₁' (LyDual y) hrk_E1'
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hGcard_sq] at hdet_eq
  -- Step 5: `(y^* M₀')^((ℓ^2)^s) = 1`, so raising to `(ℓ^2)^s` gives `PicRatEq` on `S'`, then descend!
  have hLy_tors (y : G) : (LineBundleClass.mk (LyDual y)) ^ ((ℓ ^ 2) ^ s) = 1 := by
    obtain ⟨z, hz⟩ := C.hroot y
    have hzpow : z.1 ^ ((ℓ ^ s) ^ 2) = 1 := by
      have : (ℓ ^ s) ^ 2 = (ℓ ^ 2) ^ s := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      rw [this]; exact z.2
    have hy := (pullback_mulByOver_transTwistClass A' (LineBundleClass.mk M') hpar' hz hzpow).1
    have hM₀_cl : LineBundleClass.mk M₀' = normalizedClass A' (LineBundleClass.mk M') := by
      simp only [M₀', normalizedSheaf, normalizedClass, rigidificationLine,
        LineBundleClass.mk_tensorObj, ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk]
    have hLy : LineBundleClass.mk (LyDual y) =
        (LineBundleClass.pullback y.1.left (normalizedClass A' (LineBundleClass.mk M')))⁻¹ := by
      rw [← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk, hM₀_cl]
    rw [hLy, inv_pow, show ((ℓ ^ 2) ^ s : ℕ) = (ℓ ^ s) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm], hy, inv_one]
  have hS'_rat : PicRatEq (LineBundleClass.mk (FiniteLocallyFreeSheaf.det E4s'))
      ((LineBundleClass.mk (FiniteLocallyFreeSheaf.det E₁')) ^ ((ℓ ^ 2) ^ (s * g))) := by
    refine ⟨(ℓ ^ 2) ^ s, by positivity, ?_⟩
    rw [hdet_eq, mul_pow, ← Finset.prod_pow]
    have hprod1 : ∏ y : G, ((LineBundleClass.mk (LyDual y)) ^ d) ^ ((ℓ ^ 2) ^ s) = 1 := by
      refine Finset.prod_eq_one fun y _ ↦ ?_
      rw [← pow_mul, mul_comm d, pow_mul, hLy_tors y, one_pow]
    rw [hprod1, mul_one]
  refine ⟨?_, ?_⟩
  · refine picRatEq_of_pullback_finiteEtale_connected P ?_
    rw [hdet4s_pb, LineBundleClass.pullback_pow, hdet1_pb]
    exact hS'_rat
  · intro x
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S')
    have hconst := (pushforwardTensorPow_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)).rank.isLocallyConstant
    have hxeq : (pushforwardTensorPow_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)).rank x =
        (pushforwardTensorPow_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)).rank (πP x₀) :=
      hconst.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ x) (Set.mem_univ (πP x₀))
    rw [hxeq, ← rank_pushforwardTensorPowNormalized_anyChar]
    have h1 := DFunLike.congr_fun (FiniteLocallyFreeSheaf.rank_eq_of_iso
      ((Scheme.Modules.isFiniteLocallyFree S').ι.mapIso ePull4s)) x₀
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply πP, h1, hrk_E4s' x₀]
    simp [hGcard_sq]

/-- **Link 3 (`[ℓ^s]^*` determinant scaling identity):**
`det(π_* M₀^{⊗ (ℓ^2)^s}) = det(π_* M₀)^{(ℓ^2)^(s*g)}` in `Pic(S) ⊗ ℚ` for every `s : ℕ`. -/
theorem picRatEq_det_pushforwardTensorPowNormalized_sqPow
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hrk1 : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d)
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (s : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ s) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (s : ℕ) :
    have hℓpos : 0 < ℓ := hℓ.pos
    PicRatEq
      (LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s))))
      ((LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized_anyChar A M hpar hproj Nat.one_pos))) ^ ((ℓ ^ 2) ^ (s * g))) :=
  (scaling_identity_sqPow hℓ hℓu A M hpar hproj hrk1 hker s).1

/-- **Link 3 (rank scaling):** `rank(π_* M^{⊗ (ℓ^2)^s}) = (ℓ^2)^(s*g) * d` everywhere on `S`. -/
theorem rank_pushforwardTensorPow_sqPow
    {S : Scheme.{0}} [ConnectedSpace S] [IsLocallyNoetherian S] [IsReduced S]
    {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver]
    {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M)
    {d : ℕ} (hrk1 : ∀ x : S, (pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos).rank x = d)
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (s : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ s) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (s : ℕ) (x : S) :
    have hℓpos : 0 < ℓ := hℓ.pos
    (pushforwardTensorPow_anyChar A M hpar hproj (by positivity : 0 < (ℓ ^ 2) ^ s)).rank x =
      (ℓ ^ 2) ^ (s * g) * d :=
  (scaling_identity_sqPow hℓ hℓu A M hpar hproj hrk1 hker s).2 x

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
