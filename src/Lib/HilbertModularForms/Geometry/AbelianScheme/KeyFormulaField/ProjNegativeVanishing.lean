module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualShortExact
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.MiracleFlatProj
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.MulByTrace
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjNoetherNorm
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxVanishing
public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.AbelianScheme.RelativeDimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Presentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula
import TauCeti.RingTheory.Coherent.Basic

/-!
# Negative Ample Vanishing for Symmetric Ample Line Bundles on Abelian Varieties

Proves negative ample vanishing for any abelian scheme `A` of relative dimension `g` over an
arbitrary field `k` and any symmetric ample invertible sheaf `M` on `A` (`[-1]^* [M] = [M]`):
`∀ i : ℕ, i ≠ g → Subsingleton (Cohomology M.dual.obj i)`.

After flat base change to `L := AlgebraicClosure k`, `ProjNoetherNorm` yields a finite surjective
`Spec L`-morphism `f : B.toScheme ⟶ ℙ^g_L` with `M_L^{⊗ a} ≅ f^* 𝒪(1)` (`a > 0`). By
`MiracleFlatProj`, `ℰ_r := f_* (M_L^{-r})` (`0 ≤ r < a`) are finite locally free on `ℙ^g_L`.
Dualizing Serre presentations on `ℙ^g_L` gives `H^i(ℙ^g_L, ℰ_r(-q)) = 0` for `i < g` and `q ≫ 0`.
Picking `n : ℕ` with `n² ≥ m₀` and `(n : L) ≠ 0`, `MulByTrace` gives `H^i(B, M_L⁻¹) = 0` for `i < g`,
and `Vanishing` along the affine morphism `f` gives `H^i(B, M_L⁻¹) = 0` for `i > g`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory BraidedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra Lib.HilbertModularForms.Geometry.Crystalline
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

private def twistingSheafInv {L : Type} [Field L] {d : ℕ} (n : ℤ) :
    InvertibleSheaf (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) :=
  ⟨Proj.twistingSheaf (homogeneousSubmodule L (Fin (d + 1) → L)) n,
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L))
      (ι_mem_homogeneousSubmodule L (Fin (d + 1) → L))
      (iSup_basicOpen_ι_eq_top L (Fin (d + 1) → L) id (by simp)) n⟩

private def twistingSheafFLF {L : Type} [Field L] {d : ℕ} (n : ℤ) :
    FiniteLocallyFreeSheaf (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) :=
  (TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree _).obj (twistingSheafInv n)

private def dualFreeTensorTwistingIso {L : Type} [Field L] (d : ℕ) (J : Type) [Finite J] (r : ℕ) :
    FiniteLocallyFreeSheaf.dual
      (FiniteLocallyFreeSheaf.free (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) J ⊗
        twistingSheafFLF (L := L) (d := d) (-(r : ℤ))) ≅
    FiniteLocallyFreeSheaf.free (Proj (homogeneousSubmodule L (Fin (d + 1) → L))) J ⊗
      twistingSheafFLF (L := L) (d := d) r := by
  let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
  let P := Proj 𝒜
  let FreeJ := FiniteLocallyFreeSheaf.free P J
  let On := twistingSheafInv (L := L) (d := d) (-(r : ℤ))
  let Op := twistingSheafInv (L := L) (d := d) r
  have hcls : LineBundleClass.mk On.dual = LineBundleClass.mk Op := by
    rw [← LineBundleClass.inv_mk]
    have hp := Proj.lineBundleClass_twistingSheaf_eq_zpow
      (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L))
      (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp))
    have h1 := hp (-(r : ℤ))
    have h2 := hp (r : ℤ)
    change (LineBundleClass.mk On)⁻¹ = LineBundleClass.mk Op
    rw [show LineBundleClass.mk On = _ from h1, show LineBundleClass.mk Op = _ from h2,
      ← zpow_neg, neg_neg]
  let eO := Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hcls)
  let eOpDual : twistingSheafFLF (L := L) (d := d) r ≅
      FiniteLocallyFreeSheaf.dual (twistingSheafFLF (L := L) (d := d) (-(r : ℤ))) :=
    ObjectProperty.isoMk _ (eO.symm ≪≫ eqToIso (InvertibleSheaf.dual_obj On))
  exact leftDualTensorIso FreeJ (twistingSheafFLF (L := L) (d := d) (-(r : ℤ))) ≪≫
    tensorIso eOpDual.symm (FiniteLocallyFreeSheaf.freeIsoDual P J).symm ≪≫ β_ _ _

/-- For any finite locally free sheaf `E` on `ℙ^d_L` and `q < d`, `H^q(ℙ^d_L, E(-m)) = 0` for all
sufficiently large `m`. -/
theorem subsingleton_cohomology_neg_twisting_of_isFiniteLocallyFree {L : Type} [Field L] {d : ℕ}
    (E : FiniteLocallyFreeSheaf (Proj (homogeneousSubmodule L (Fin (d + 1) → L))))
    (q : ℕ) (hq : q < d) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Subsingleton (Cohomology (E.obj ⊗ Proj.twistingSheaf
        (homogeneousSubmodule L (Fin (d + 1) → L)) (-(m : ℤ))) q) := by
  induction q generalizing E with
  | zero =>
    let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
    let b := Pi.basisFun L (Fin (d + 1))
    have : Nontrivial (Fin (d + 1)) := ⟨⟨0, ⟨1, Nat.succ_lt_succ hq⟩, by simp [Fin.ext_iff]⟩⟩
    have : (FiniteLocallyFreeSheaf.dual E).obj.IsQuasicoherent :=
      let F : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := (FiniteLocallyFreeSheaf.dual E).obj
      let : F.IsLocallyFree := (FiniteLocallyFreeSheaf.dual E).property.1
      inferInstanceAs F.IsQuasicoherent
    have : (FiniteLocallyFreeSheaf.dual E).obj.IsFiniteType :=
      let F : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := (FiniteLocallyFreeSheaf.dual E).obj
      let : F.IsFinitePresentation := (FiniteLocallyFreeSheaf.dual E).property.2
      inferInstanceAs F.IsFiniteType
    obtain ⟨r, J, _, π, hπ, _⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf_kernel
      (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L)) (ι_mem_homogeneousSubmodule L _)
      (iSup_basicOpen_ι_eq_top L _ id (by simp)) (FiniteLocallyFreeSheaf.dual E).obj).exists
    let FreeJ := FiniteLocallyFreeSheaf.free (Proj 𝒜) J
    let F0 : FiniteLocallyFreeSheaf (Proj 𝒜) := FreeJ ⊗ twistingSheafFLF (L := L) (d := d) (-r)
    let π' : F0.obj ⟶ (FiniteLocallyFreeSheaf.dual E).obj := π
    have : Epi π' := hπ
    let K : FiniteLocallyFreeSheaf (Proj 𝒜) := ⟨kernel π', kernel_isFiniteLocallyFree_of_epi π'⟩
    let fK : K ⟶ F0 := ObjectProperty.homMk (kernel.ι π')
    let gE : F0 ⟶ FiniteLocallyFreeSheaf.dual E := ObjectProperty.homMk π'
    have hw : fK ≫ gE = 0 := ObjectProperty.hom_ext _ (kernel.condition π')
    have hSdual := shortExact_dual fK gE hw (TauCeti.kernelSequence_shortExact π')
    let eDualF0 := dualFreeTensorTwistingIso (L := L) d J r
    let eE := FiniteLocallyFreeSheaf.evalIso E
    refine ⟨r + 1, fun m hm ↦ ?_⟩
    have hSm := shortExact_map_tensorLeft (Proj.twistingSheaf 𝒜 (-(m : ℤ))) hSdual
    have : Mono ((tensorLeft (Proj.twistingSheaf 𝒜 (-(m : ℤ)))).map
        (FiniteLocallyFreeSheaf.dualFunctor.map gE.op).hom) := hSm.mono_f
    let eLeft : (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual E)).obj) ≅
        E.obj ⊗ Proj.twistingSheaf 𝒜 (-(m : ℤ)) :=
      β_ _ _ ≪≫ whiskerRightIso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso eE.symm) _
    let eMid : (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗ (FiniteLocallyFreeSheaf.dual F0).obj) ≅
        ⨁ fun _ : J ↦ Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ)) :=
      whiskerLeftIso _ ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso eDualF0) ≪≫
        whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι L _)
          (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp)) (-m) r ≪≫
          eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_comm (-(m : ℤ)) (r : ℤ)))) _ ≪≫
        ((Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))).biproductConstIsoTensorFree
          (R := (Proj 𝒜).sheaf) J).symm
    let : Fintype J := Fintype.ofFinite J
    have hneg : (r : ℤ) + -(m : ℤ) < 0 := by omega
    have hsub0 : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))) 0) :=
      SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (R := L) hneg b
    have hsubSum : Subsingleton (Cohomology (⨁ fun _ : J ↦
        Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))) 0) :=
      (cohomologyBiproductLinearEquiv L _ 0).injective.subsingleton
    have hsubMid : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual F0).obj) 0) :=
      (subsingleton_cohomology_congr eMid.symm 0).mp hsubSum
    have hinj := cohomologyMap_injective
      ((tensorLeft (Proj.twistingSheaf 𝒜 (-(m : ℤ)))).map
        (FiniteLocallyFreeSheaf.dualFunctor.map gE.op).hom)
    have hsubLeft : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual E)).obj) 0) :=
      ⟨fun a b ↦ hinj (@Subsingleton.elim _ hsubMid _ _)⟩
    exact (subsingleton_cohomology_congr eLeft 0).mp hsubLeft
  | succ q ih =>
    let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
    let b := Pi.basisFun L (Fin (d + 1))
    have : (FiniteLocallyFreeSheaf.dual E).obj.IsQuasicoherent :=
      let F : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := (FiniteLocallyFreeSheaf.dual E).obj
      let : F.IsLocallyFree := (FiniteLocallyFreeSheaf.dual E).property.1
      inferInstanceAs F.IsQuasicoherent
    have : (FiniteLocallyFreeSheaf.dual E).obj.IsFiniteType :=
      let F : _root_.SheafOfModules (Proj 𝒜).ringCatSheaf := (FiniteLocallyFreeSheaf.dual E).obj
      let : F.IsFinitePresentation := (FiniteLocallyFreeSheaf.dual E).property.2
      inferInstanceAs F.IsFiniteType
    obtain ⟨r, J, _, π, hπ, _⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf_kernel
      (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L)) (ι_mem_homogeneousSubmodule L _)
      (iSup_basicOpen_ι_eq_top L _ id (by simp)) (FiniteLocallyFreeSheaf.dual E).obj).exists
    let FreeJ := FiniteLocallyFreeSheaf.free (Proj 𝒜) J
    let F0 : FiniteLocallyFreeSheaf (Proj 𝒜) := FreeJ ⊗ twistingSheafFLF (L := L) (d := d) (-r)
    let π' : F0.obj ⟶ (FiniteLocallyFreeSheaf.dual E).obj := π
    have : Epi π' := hπ
    let K : FiniteLocallyFreeSheaf (Proj 𝒜) := ⟨kernel π', kernel_isFiniteLocallyFree_of_epi π'⟩
    let fK : K ⟶ F0 := ObjectProperty.homMk (kernel.ι π')
    let gE : F0 ⟶ FiniteLocallyFreeSheaf.dual E := ObjectProperty.homMk π'
    have hw : fK ≫ gE = 0 := ObjectProperty.hom_ext _ (kernel.condition π')
    have hSdual := shortExact_dual fK gE hw (TauCeti.kernelSequence_shortExact π')
    let eDualF0 := dualFreeTensorTwistingIso (L := L) d J r
    let eE := FiniteLocallyFreeSheaf.evalIso E
    obtain ⟨m₀, hm₀⟩ := ih (FiniteLocallyFreeSheaf.dual K) (Nat.lt_of_succ_lt hq)
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have hSm := shortExact_map_tensorLeft (Proj.twistingSheaf 𝒜 (-(m : ℤ))) hSdual
    have hK_q : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual K).obj) q) :=
      (subsingleton_cohomology_congr (β_ _ _) q).mp (hm₀ m hm)
    let eMid : (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗ (FiniteLocallyFreeSheaf.dual F0).obj) ≅
        ⨁ fun _ : J ↦ Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ)) :=
      whiskerLeftIso _ ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso eDualF0) ≪≫
        whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Proj.twistingSheaf.tensorObjIso (_root_.SymmetricAlgebra.ι L _)
          (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp)) (-m) r ≪≫
          eqToIso (congrArg (Proj.twistingSheaf 𝒜) (add_comm (-(m : ℤ)) (r : ℤ)))) _ ≪≫
        ((Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))).biproductConstIsoTensorFree
          (R := (Proj 𝒜).sheaf) J).symm
    let : Fintype J := Fintype.ofFinite J
    have hcard : (q + 1) + 1 < Fintype.card (Fin (d + 1)) := by
      rw [Fintype.card_fin]; exact Nat.succ_lt_succ hq
    have hvan : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))) (q + 1)) :=
      b.subsingleton_cohomology_twistingSheaf_of_lt_card _ (Nat.succ_pos q) hcard
    have hsubSum : Subsingleton (Cohomology (⨁ fun _ : J ↦
        Proj.twistingSheaf 𝒜 ((r : ℤ) + -(m : ℤ))) (q + 1)) :=
      (cohomologyBiproductLinearEquiv L _ (q + 1)).injective.subsingleton
    have hsubMid : Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual F0).obj) (q + 1)) :=
      (subsingleton_cohomology_congr eMid.symm (q + 1)).mp hsubSum
    have hLeft := subsingleton_cohomology_X₁ hSm q (q + 1) rfl hK_q hsubMid
    let eLeft : (Proj.twistingSheaf 𝒜 (-(m : ℤ)) ⊗
        (FiniteLocallyFreeSheaf.dual (FiniteLocallyFreeSheaf.dual E)).obj) ≅
        E.obj ⊗ Proj.twistingSheaf 𝒜 (-(m : ℤ)) :=
      β_ _ _ ≪≫ whiskerRightIso ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso eE.symm) _
    exact (subsingleton_cohomology_congr eLeft (q + 1)).mp hLeft

/-- **Negative ample vanishing over algebraically closed fields:** for an abelian variety `B` over
an algebraically closed field `L` and a symmetric ample invertible sheaf `M`, `H^i(B, M⁻¹) = 0` for
all `i ≠ dim B`. -/
theorem subsingleton_cohomology_dual_abelianVariety_of_isAmple_of_symm {L : Type} [Field L]
    [IsAlgClosed L] (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    (M : InvertibleSheaf B.toScheme) (hM : (LineBundleClass.mk M).IsAmple)
    (hsym : LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk M) =
      LineBundleClass.mk M)
    (i : ℕ) (hi : i ≠ Module.finrank L B.TangentSpace) :
    Subsingleton (Cohomology M.dual.obj i) := by
  classical
  let d := Module.finrank L B.TangentSpace
  let 𝒜 := homogeneousSubmodule L (Fin (d + 1) → L)
  obtain ⟨a, ha, f, hf_over, hf_fin, hf_surj, ⟨eMa⟩⟩ :=
    exists_finite_surjective_proj_of_isAmple B M hM
  have : f.IsOver (Spec (.of L)) := hf_over
  have : IsFinite f := hf_fin
  have : Surjective f := hf_surj
  have : IsAffineHom f := inferInstance
  rcases hi.lt_or_gt with hi_lt | hi_gt
  · let E (r : Fin a) : FiniteLocallyFreeSheaf (Proj 𝒜) :=
      ⟨(Scheme.Modules.pushforward f).obj (TauCeti.tensorPow M.dual r.1).obj,
        isFiniteLocallyFree_pushforward_of_isFinite_of_surjective B f hf_over _
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.toFiniteLocallyFree B.toScheme).obj _).property⟩
    have hm_each : ∀ r : Fin a, ∃ m₀ : ℕ, ∀ q : ℕ, m₀ ≤ q →
        Subsingleton (Cohomology ((E r).obj ⊗ Proj.twistingSheaf 𝒜 (-(q : ℤ))) i) :=
      fun r ↦ subsingleton_cohomology_neg_twisting_of_isFiniteLocallyFree (E r) i hi_lt
    choose m_r hm_r using hm_each
    let m₀ : ℕ := Finset.univ.sup m_r
    let n : ℕ := if ((a * m₀ + 1 : ℕ) : L) ≠ 0 then a * m₀ + 1 else a * m₀ + 2
    have hn_nz : (n : L) ≠ 0 := by
      dsimp only [n]
      split_ifs with h1
      · exact h1
      · intro h2
        have h10 : ((a * m₀ + 1 : ℕ) : L) = 0 := not_not.mp h1
        have h12 : (1 : L) = 0 := by
          have : ((a * m₀ + 2 : ℕ) : L) - ((a * m₀ + 1 : ℕ) : L) = 1 := by push_cast; ring
          rw [h2, h10, sub_zero] at this; exact this.symm
        exact one_ne_zero h12
    have hn_ge : a * m₀ ≤ n ^ 2 := by
      have h1 : a * m₀ + 1 ≤ n := by dsimp only [n]; split_ifs <;> omega
      exact le_trans (by omega) (Nat.le_self_pow (by norm_num) n)
    let q : ℕ := n ^ 2 / a
    let r : Fin a := ⟨n ^ 2 % a, Nat.mod_lt _ ha⟩
    have hq_ge : m_r r ≤ q := le_trans (Finset.le_sup (f := m_r) (Finset.mem_univ r))
      ((Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm] using hn_ge))
    have hsubE := hm_r r q hq_ge
    have hMa_cls : LineBundleClass.mk (TauCeti.tensorPow M a) =
        LineBundleClass.pullback f (LineBundleClass.mk (twistingSheafInv (L := L) (d := d) 1)) := by
      rw [LineBundleClass.pullback_mk]; exact LineBundleClass.mk_eq_mk_iff.mpr ⟨eMa⟩
    have hMq : (LineBundleClass.mk M.dual) ^ (a * q) =
        LineBundleClass.pullback f (LineBundleClass.mk (twistingSheafInv (L := L) (d := d) (-q))) := by
      rw [← LineBundleClass.inv_mk, inv_pow, pow_mul, ← LineBundleClass.mk_tensorPow, hMa_cls,
        ← LineBundleClass.pullback_pow, ← LineBundleClass.pullback_inv]
      have hp := Proj.lineBundleClass_twistingSheaf_eq_zpow
        (_root_.SymmetricAlgebra.ι L (Fin (d + 1) → L))
        (ι_mem_homogeneousSubmodule L _) (iSup_basicOpen_ι_eq_top L _ id (by simp))
      have h1 := hp 1
      have h2 := hp (-(q : ℤ))
      congr 1
      change (LineBundleClass.mk (twistingSheafInv (L := L) (d := d) 1) ^ q)⁻¹ =
        LineBundleClass.mk (twistingSheafInv (L := L) (d := d) (-(q : ℤ)))
      rw [show LineBundleClass.mk (twistingSheafInv (L := L) (d := d) 1) = _ from h1,
        show LineBundleClass.mk (twistingSheafInv (L := L) (d := d) (-(q : ℤ))) = _ from h2,
        ← zpow_natCast, ← zpow_mul, ← zpow_neg, one_mul]
    have hcls : LineBundleClass.mk (TauCeti.tensorPow M.dual (n ^ 2)) =
        LineBundleClass.mk ((InvertibleSheaf.pullback f).obj
          (twistingSheafInv (L := L) (d := d) (-q)) ⊗ TauCeti.tensorPow M.dual r.1) := by
      have hdiv : n ^ 2 = a * q + r.1 := (Nat.div_add_mod (n ^ 2) a).symm
      rw [LineBundleClass.mk_tensorPow, hdiv, pow_add, hMq, ← LineBundleClass.mk_tensorPow,
        LineBundleClass.mk_tensorObj, LineBundleClass.pullback_mk]
    let ePow := Classical.choice (LineBundleClass.mk_eq_mk_iff.mp hcls)
    have hproj : ((E r).obj ⊗ Proj.twistingSheaf 𝒜 (-(q : ℤ))) ≅
        (Scheme.Modules.pushforward f).obj (TauCeti.tensorPow M.dual (n ^ 2)).obj :=
      (β_ _ _) ≪≫ (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso f
        (twistingSheafFLF (L := L) (d := d) (-q))).app _ ≪≫
        (Scheme.Modules.pushforward f).mapIso
          (whiskerRightIso (eqToIso (InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj f
            (twistingSheafInv (L := L) (d := d) (-q)))) _ ≪≫ ePow.symm)
    have hsubPush : Subsingleton (Cohomology
        ((Scheme.Modules.pushforward f).obj (TauCeti.tensorPow M.dual (n ^ 2)).obj) i) :=
      (subsingleton_cohomology_congr hproj i).mp hsubE
    have hsubPow : Subsingleton (Cohomology (TauCeti.tensorPow M.dual (n ^ 2)).obj i) :=
      (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom L _ i).symm.toEquiv.subsingleton
    exact subsingleton_cohomology_of_mulBy_pow_symm B M.dual (pullback_inv_dual_eq_of_symm B M hsym)
      hn_nz i
  · have : (M.dual.obj).IsQuasicoherent := inferInstance
    have : ((Scheme.Modules.pushforward f).obj M.dual.obj).IsQuasicoherent := inferInstance
    have hsubPush := (Pi.basisFun L (Fin (d + 1))).subsingleton_cohomology_proj_of_card_le
      ((Scheme.Modules.pushforward f).obj M.dual.obj) i (by rw [Fintype.card_fin]; exact hi_gt)
    exact (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom L M.dual.obj i).symm.toEquiv.subsingleton

/-- **Link 5 Theorem 1 (Negative Ample Vanishing):** over any field `k`, for an abelian scheme
`A` of relative dimension `g` over `Spec k` and any symmetric ample invertible sheaf `M` on `A`
(`[-1]^* [M] = [M]`), `H^i(A, M⁻¹) = 0` for all `i ≠ g`. -/
theorem subsingleton_cohomology_dual_abelianScheme_field_of_isAmple_of_symm
    {k : Type} [Field k] (A : AbelianScheme (Spec (.of k))) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (hM : (LineBundleClass.mk M).IsAmple)
    (hsym : LineBundleClass.pullback ι[A.toOver].left (LineBundleClass.mk M) =
      LineBundleClass.mk M)
    (i : ℕ) (hi : i ≠ g) :
    Subsingleton (Cohomology M.dual.obj i) := by
  let L := AlgebraicClosure k
  let φ : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let A_L := A.baseChange φ
  let B := A_L.toAbelianVariety
  let p₁ : B.toScheme ⟶ A.toScheme := pullback.fst A.toOver.hom φ
  let _ : A.toScheme.Over (Spec (.of k)) := ⟨A.toOver.hom⟩
  let _ : (pullback A.toOver.hom φ).Over (Spec (.of L)) := ⟨pullback.snd A.toOver.hom φ⟩
  have hpb : IsPullback (pullback.fst A.toOver.hom φ)
      ((pullback A.toOver.hom φ) ↘ Spec (.of L)) (A.toScheme ↘ Spec (.of k)) φ :=
    IsPullback.of_hasPullback A.toOver.hom φ
  have : IsProper (A.toScheme ↘ Spec (.of k)) := A.isProper
  have : CompactSpace A.toScheme :=
    QuasiCompact.compactSpace_of_compactSpace (A.toScheme ↘ Spec (.of k))
  have : QuasiSeparatedSpace A.toScheme :=
    quasiSeparatedSpace_of_quasiSeparated (A.toScheme ↘ Spec (.of k))
  rw [← TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_iff_of_isPullback hpb M.dual.obj i]
  have : IsAffineHom p₁ := MorphismProperty.of_isPullback hpb.flip inferInstance
  let ML : InvertibleSheaf B.toScheme := (InvertibleSheaf.pullback p₁).obj M
  have hML_ample : (LineBundleClass.mk ML).IsAmple :=
    LineBundleClass.pullback_mk p₁ M ▸ hM.pullback p₁
  have hML_sym : LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk ML) =
      LineBundleClass.mk ML := by
    have hinv_eq : ι[B.toOver] = (Over.pullback φ).map ι[A.toOver] := by
      let : GrpObj A.toOver := A.grpObj
      let : GrpObj ((Over.pullback φ).obj A.toOver) := B.grpObj
      have h1 : (𝟙 ((Over.pullback φ).obj A.toOver))⁻¹ =
          ((Over.pullback φ).map (𝟙 A.toOver))⁻¹ :=
        congrArg Inv.inv ((Over.pullback φ).map_id A.toOver).symm
      exact (GrpObj.inv_eq_inv (G := B.toOver)).trans
        (h1.trans ((Functor.map_inv' (Over.pullback φ) (𝟙 A.toOver)).symm.trans
          (congrArg (Over.pullback φ).map (GrpObj.inv_eq_inv (G := A.toOver)).symm)))
    have hcomm : ι[B.toOver].left ≫ p₁ = p₁ ≫ ι[A.toOver].left := by
      have hl : ι[B.toOver].left = ((Over.pullback φ).map ι[A.toOver]).left :=
        congrArg Over.Hom.left hinv_eq
      rw [hl]
      simp only [Over.pullback_map_left]
      dsimp only [p₁]
      exact pullback.lift_fst _ _ _
    dsimp only [ML]
    rw [← LineBundleClass.pullback_mk p₁ M, LineBundleClass.pullback_comp, hcomm,
      ← LineBundleClass.pullback_comp, hsym]
  have hdimB : Module.finrank L B.TangentSpace = g := by
    have hsm : SmoothOfRelativeDimension g B.toOver.hom := by
      change SmoothOfRelativeDimension g A_L.toOver.hom
      rw [AbelianScheme.smoothOfRelativeDimension_iff]
      intro t
      rw [AbelianScheme.relativeDimension_baseChange]
      exact ((A.smoothOfRelativeDimension_iff g).mp inferInstance) (φ t)
    have hkd := @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      L _ B.toScheme B.toOver.hom inferInstance g hsm
    rw [← B.dim_def, ← B.finrank_tangentSpace_eq_dim] at hkd
    exact_mod_cast hkd
  have hsub := subsingleton_cohomology_dual_abelianVariety_of_isAmple_of_symm B ML hML_ample hML_sym
    i (hdimB ▸ hi)
  have hdualCls : LineBundleClass.mk ((InvertibleSheaf.pullback p₁).obj M.dual) =
      LineBundleClass.mk ML.dual := by
    rw [← LineBundleClass.pullback_mk p₁ M.dual, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_mk, LineBundleClass.inv_mk]
  have hdualIso : (Scheme.Modules.pullback p₁).obj M.dual.obj ≅ ML.dual.obj :=
    (LineBundleClass.mk_eq_mk_iff.mp hdualCls).some
  exact (subsingleton_cohomology_congr hdualIso i).mpr hsub

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
