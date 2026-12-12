module

public import Lib.HilbertModularForms.Geometry.Engine.RMAugMinCompactProps
public import Lib.HilbertModularForms.Geometry.Engine.RMForgetfulTangentPipeline
public import Lib.HilbertModularForms.Geometry.Engine.RMHomogFrob
public import Lib.HilbertModularForms.Geometry.Engine.RMModuli2Def
public import Lib.HilbertModularForms.Geometry.Engine.RMNormInvertibleSheaf
import Lib.HilbertModularForms.Geometry.Engine.RMComplexDense
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactGRing
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactKrullAux
import Lib.HilbertModularForms.Geometry.Engine.RMMinCompactProjEmbed
import Lib.HilbertModularForms.Geometry.Engine.RMReducedLFT
import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionEtale
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Flat
import TauCeti.RingTheory.Ideal.GoingDown
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# `p = 2` Normed Theta Descent and Minimal Compactification `Y♮` on `rmModuli2`
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory NumberField Opposite Over
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.Ring
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.Variety
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section SmoothNormal
open TensorProduct

private theorem isSMulRegular_of_flat {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] (e : S ⊗[R] M ≃ₗ[S] N) {x : R} (reg : IsSMulRegular M x) :
    IsSMulRegular N (algebraMap R S x) := by
  intro a b hab
  dsimp only at hab
  have hinj := Module.Flat.lTensor_preserves_injective_linearMap
    (LinearMap.lsmul R M x) (fun _ _ h ↦ reg h) (M := S)
  have hcomm (z : N) : (LinearMap.lsmul R M x).lTensor S (e.symm z) =
      e.symm ((algebraMap R S x) • z) := by
    rw [algebraMap_smul S x z]
    change _ = (e.symm.restrictScalars R) (x • z)
    rw [map_smul]
    change (LinearMap.lTensor S (LinearMap.lsmul R M x)) (e.symm z) = x • e.symm z
    induction e.symm z with
    | tmul s r => simp
    | add u v hu hv => simp [hu, hv]
  exact e.symm.injective (hinj (by rw [hcomm, hcomm, hab]))

private theorem two_le_depth_of_flat {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [IsLocalHom (algebraMap R S)] [Module.Flat R S]
    (hR : 2 ≤ IsLocalRing.depth (ModuleCat.of R R)) :
    2 ≤ IsLocalRing.depth (ModuleCat.of S S) := by
  obtain ⟨x₁, hx₁, reg₁⟩ := IsLocalRing.exists_isSMulRegular_of_depth_ne_zero (R := R) (M := R)
    (by intro h0; rw [h0] at hR; exact absurd hR (by decide))
  have hR₁ : 1 ≤ IsLocalRing.depth (ModuleCat.of R (QuotSMulTop x₁ R)) := by
    have hd := IsLocalRing.depth_quotSMulTop_succ_eq_depth reg₁ hx₁
    rw [← hd] at hR
    exact ENat.add_le_add_iff_right ENat.one_ne_top |>.mp hR
  obtain ⟨x₂, hx₂, reg₂⟩ := IsLocalRing.exists_isSMulRegular_of_depth_ne_zero
    (R := R) (M := QuotSMulTop x₁ R) (by intro h0; rw [h0] at hR₁; exact absurd hR₁ (by decide))
  have hreg₁S : IsSMulRegular S (algebraMap R S x₁) :=
    isSMulRegular_of_flat (AlgebraTensorModule.rid R S S) reg₁
  have hreg₂S : IsSMulRegular (QuotSMulTop (algebraMap R S x₁) S) (algebraMap R S x₂) :=
    isSMulRegular_of_flat ((QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop x₁ R S).symm.trans
      (QuotSMulTop.congr (algebraMap R S x₁) (AlgebraTensorModule.rid R S S))) reg₂
  have hweakS : RingTheory.Sequence.IsWeaklyRegular S [algebraMap R S x₁, algebraMap R S x₂] :=
    (RingTheory.Sequence.isWeaklyRegular_cons_iff S _ _).mpr ⟨hreg₁S,
      (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mpr
        ⟨hreg₂S, RingTheory.Sequence.IsWeaklyRegular.nil S _⟩⟩
  have hregS : RingTheory.Sequence.IsRegular S [algebraMap R S x₁, algebraMap R S x₂] :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal fun y hy ↦ by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hx₁)
      · rcases List.mem_singleton.mp hy with rfl
        exact IsLocalRing.map_maximalIdeal_le _ (Ideal.mem_map_of_mem _ hx₂)).mpr hweakS
  have hdS := IsLocalRing.depth_add_length_eq_depth_of_isRegular
    [algebraMap R S x₁, algebraMap R S x₂] hregS
  simp only [List.length_cons, List.length_nil] at hdS
  rw [← hdS]
  exact le_add_self

/-- Smooth morphisms over locally Noetherian normal schemes have normal source. -/
private theorem isNormalScheme_of_smooth {X L : Scheme.{0}} (f : X ⟶ L) [Smooth f]
    [IsLocallyNoetherian L] [IsNormalScheme L] : IsNormalScheme X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨V, hV, hfxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top (f x))
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (f.mem_preimage.mpr hfxV)
  refine ⟨⟨U, hU⟩, hxU, ?_⟩
  let R := Γ(L, V)
  let S := Γ(X, U)
  let := (f.appLE V U hUV).hom.toAlgebra
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Algebra.Smooth R S :=
    (HasRingHomProperty.appLE @Smooth f ‹_› ⟨V, hV⟩ ⟨U, hU⟩ hUV).toAlgebra
  have hRL : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) :=
    (isNormalScheme_Spec_iff_forall_localization _).mp
      (isNormalScheme_iff_forall_affineOpens.mp ‹_› ⟨V, hV⟩)
  obtain ⟨hR₁, hS₂⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hRL
  refine (isNormalScheme_Spec_iff_forall_localization _).mpr
    (forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
      ⟨?_, ?_⟩)
  · refine Ring.satisfiesSerreR_iff.mpr fun Q _ hQ ↦ ?_
    have : Algebra.HasGoingDown R S := .of_flat
    have hP : (Q.under R).height ≤ 1 :=
      (Ideal.height_under_le_height_of_hasGoingDown Q).trans hQ
    have : Algebra.EssFiniteType R S := inferInstance
    have hregR : PrimeSpectrum.comap (algebraMap R S) ⟨Q, ‹_›⟩ ∈
        TauCeti.Excellence.regularLocus R :=
      TauCeti.Excellence.mem_regularLocus.mpr (Ring.satisfiesSerreR_iff.mp hR₁ (Q.under R) hP)
    have hsmS : (⟨Q, ‹_›⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus R S := by
      rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]
      trivial
    exact TauCeti.Excellence.mem_regularLocus.mp
      (TauCeti.Excellence.mem_regularLocus_of_mem_smoothLocus hregR hsmS)
  · refine Module.satisfiesSerreS_self_iff.mpr fun Q _ ↦ ?_
    let P := Q.under R
    let Rp := Localization.AtPrime P
    let Sq := Localization.AtPrime Q
    let := Localization.AtPrime.algebraOfLiesOver P Q
    have : IsLocalHom (algebraMap Rp Sq) := Localization.isLocalHom_localRingHom _ _ _ _
    have : Module.Flat Rp Sq := RingHom.flat_algebraMap_iff.mp
      (RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) Q P rfl)
    have : Module.FaithfullyFlat Rp Sq := .of_flat_of_isLocalHom
    have : IsNoetherianRing Rp :=
      Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
        (A := Sq) inferInstance
    by_cases hdim : 2 ≤ ringKrullDim Rp
    · have hdepthR : 2 ≤ IsLocalRing.depth (ModuleCat.of Rp Rp) := by
        have h := Module.satisfiesSerreS_self_iff.mp hS₂ P
        rw [min_eq_left (by exact_mod_cast hdim), ← WithBot.coe_natCast, WithBot.coe_le_coe] at h
        exact_mod_cast h
      exact (min_le_left _ _).trans (WithBot.coe_le_coe.mpr (two_le_depth_of_flat hdepthR))
    · have hPle : P.height ≤ 1 := by
        rw [← WithBot.coe_le_coe, ← IsLocalization.AtPrime.ringKrullDim_eq_height P Rp]
        have hlt : ringKrullDim Rp < 2 := not_le.mp hdim
        exact_mod_cast ENat.WithBot.lt_add_one_iff.mp (by simpa [one_add_one_eq_two] using hlt)
      have : IsRegularLocalRing Rp := Ring.satisfiesSerreR_iff.mp hR₁ P hPle
      have hCMp : Module.IsCohenMacaulay Rp Rp := TauCeti.IsRegularLocalRing.isCohenMacaulay
      have hCMfib : ∀ (Q' : Ideal (P.Fiber S)) [Q'.IsPrime],
          Q'.comap Algebra.TensorProduct.includeRight = Q →
          Module.IsCohenMacaulay (Localization.AtPrime Q') (Localization.AtPrime Q') := by
        intro Q' _ _
        have : Algebra.Smooth P.ResidueField (P.Fiber S) := inferInstance
        have : IsRegularRing (P.Fiber S) := TauCeti.IsRegularRing.of_smooth (R := P.ResidueField)
        exact TauCeti.IsRegularLocalRing.isCohenMacaulay
      have hCMq := Module.isCohenMacaulay_localization_atPrime_of_flat P Q hCMp hCMfib
      exact (min_le_right _ _).trans
        (Module.supportDim_self_eq_ringKrullDim Sq ▸ hCMq.depth_eq.ge)

end SmoothNormal

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))] [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}

section Moduli2Finrank
def rmModuli2ToBase [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    rmModuli2 Xsh ⟶ Spec (.of O) := (rmModuli2_quotient_props Xsh).2.2.2.2.2.2.exists.choose
theorem rmModuli2π_comp_toBase [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    rmModuli2π Xsh ≫ rmModuli2ToBase Xsh = Xsh.U_sh.ι ≫ Csh.scheme.hom :=
  (rmModuli2_quotient_props Xsh).2.2.2.2.2.2.exists.choose_spec
theorem rmModuli2ToBase_etaU [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (p : HilbertHalfSpace F × RMTwoTorsionIndex P) :
    (Xsh.ηU p ≫ rmModuli2π Xsh) ≫ rmModuli2ToBase Xsh = Spec.map (CommRingCat.ofHom ιO) := by
  rw [Category.assoc, rmModuli2π_comp_toBase, ← Category.assoc, Xsh.ηU_eq]; exact (Csh.point p).w
theorem rmModuli2π_finrank [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (s : rmModuli2 Xsh) : (rmModuli2π Xsh).finrank s = 2 ^ (2 * Module.finrank ℚ F) := by
  obtain ⟨u, rfl⟩ := (rmModuli2_quotient_props Xsh).2.2.1.1 s; exact (rmModuli2_quotient_props Xsh).2.2.2.2.2.1 u
theorem rmModuli2π_etaU_eq [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) :
    Xsh.ηU (τ, δ) ≫ rmModuli2π Xsh = Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh := by
  let pt := (isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (τ, 0))).pointEquiv
    ((Xsh.u (τ, 0)).expMap (rmTwoTorsionLift P τ δ))
  have h2 : (2 : ℕ) • pt = 0 := by
    dsimp only [pt]; rw [← map_nsmul, ← map_nsmul]
    rw [((Xsh.u (τ, 0)).eq_zero_iff _).mp (Xsh.u_lattice _ ▸ two_smul_rmTwoTorsionLift_mem P τ δ), map_zero]
  obtain ⟨y, hy⟩ := rmShiftedTwoTorsion_lift_exists Xsh pt h2
  have h_act : y.left ≫ rmShiftedAct Xsh = Xsh.ηU (τ, 0 + δ) :=
    (exists_rmShiftedTwoTorsion_equivRel Xsh).choose_spec.2.2.2.2 (τ, 0) δ y.left y.w
      (Over.OverMorphism.ext (by simpa [pt] using congrArg Over.Hom.left hy.symm))
  have h_ker := (rmModuli2_quotient_props Xsh).2.2.2.2.1.w
  calc Xsh.ηU (τ, δ) ≫ rmModuli2π Xsh = Xsh.ηU (τ, 0 + δ) ≫ rmModuli2π Xsh := by simp
    _ = (y.left ≫ rmShiftedAct Xsh) ≫ rmModuli2π Xsh := by rw [← h_act]
    _ = y.left ≫ (rmShiftedTwoTorsion Xsh).structureMap ≫ rmModuli2π Xsh := by rw [Category.assoc, ← h_ker]
    _ = Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh := by rw [← Category.assoc]; exact congrArg (· ≫ rmModuli2π Xsh) y.w
theorem isIntegral_rmModuli2 [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    AlgebraicGeometry.IsIntegral (rmModuli2 Xsh) := by
  have _ := (rmModuli2_isReduced_and_locallyOfFiniteType Xsh (rmModuli2ToBase Xsh) (rmModuli2π_comp_toBase Xsh)).1
  have hdense := (rmModuli2_complex_immersion_and_dense Xsh).2.1
  have : IrreducibleSpace (rmModuli2 Xsh) := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hdense.closure_range, show Set.range (fun _ : Unit ↦
        (Xsh.ηU (rmHalfSpaceOfFin (rmFinOfHalfSpace Xsh.τ₀), 0) ≫ rmModuli2π Xsh) (IsLocalRing.closedPoint ℂ)) =
        {(Xsh.ηU (rmHalfSpaceOfFin (rmFinOfHalfSpace Xsh.τ₀), 0) ≫ rmModuli2π Xsh) (IsLocalRing.closedPoint ℂ)}
      from by ext x; simp]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced (rmModuli2 Xsh)
theorem isNormalScheme_rmModuli2_of_smooth
    [IsDomain O] [IsIntegrallyClosed O] [IsNoetherianRing O] [IsJacobsonRing O] [Countable O]
    (hιO : Function.Injective ιO) (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O)) (hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0)
    (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) (hpic : RMPicSqZeroBound Xsh) :
    IsNormalScheme (rmModuli2 Xsh) := by
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmModuli2ToBase Xsh) :=
    smoothOfRelativeDimension_rmModuli2 hιO hT hdiscr hmax Xsh hpic
  have : Smooth (rmModuli2ToBase Xsh) := SmoothOfRelativeDimension.smooth (Module.finrank ℚ F) (rmModuli2ToBase Xsh)
  have : IsNormalScheme (Spec (.of O)) := (isNormalScheme_Spec_iff_forall_localization _).mpr
    fun p _ ↦ ⟨IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors,
      isIntegrallyClosed_of_isLocalization (R := O) (S := Localization.AtPrime p) p.primeCompl p.primeCompl_le_nonZeroDivisors⟩
  exact isNormalScheme_of_smooth (rmModuli2ToBase Xsh)
theorem two_le_topologicalKrullDim_genericFiber_rmModuli2 [IsDedekindDomain O] (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F) (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) :
    2 ≤ topologicalKrullDim (Limits.pullback (rmModuli2ToBase Xsh)
      (Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))) : Scheme.{0}) := by
  obtain ⟨_, _⟩ := rmModuli2_isReduced_and_locallyOfFiniteType Xsh (rmModuli2ToBase Xsh) (rmModuli2π_comp_toBase Xsh)
  obtain ⟨himm, hdense, -⟩ := rmModuli2_complex_immersion_and_dense Xsh
  exact two_le_topologicalKrullDim_genericFiber_of_holomorphicImmersion hιO hg (rmModuli2ToBase Xsh)
    (fun w ↦ Xsh.ηU (rmHalfSpaceOfFin w, 0) ≫ rmModuli2π Xsh) (rmFinOfHalfSpace Xsh.τ₀) himm
    ⟨inferInstance, hdense⟩ fun w ↦ rmModuli2ToBase_etaU Xsh (rmHalfSpaceOfFin w, 0)
end Moduli2Finrank

section NormDescent

omit [Fintype (RMLevelIndex P e (r * r * n))] in private lemma rmShifted_ηU_injective (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    (τ : HilbertHalfSpace F) : Function.Injective (fun δ : RMTwoTorsionIndex P ↦ Xsh.ηU (τ, δ)) := by
  intro δ₁ δ₂ hη; dsimp only at hη
  have hpt : (Csh.point (τ, δ₁)).left = (Csh.point (τ, δ₂)).left := by rw [← Xsh.ηU_eq, ← Xsh.ηU_eq, hη]
  have hq (δ : RMTwoTorsionIndex P) :
      ((New.ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst).IsHomogeneousCoords
        ((Csh.point (τ, δ)).left ≫ (Csh.proj 0).left) (fun s ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ)) := by
    rw [← Over.comp_left, Csh.point_comp_proj]
    have h0 : rmLevelLift P e (r ^ i * (r * r * n)) τ 0 = 0 := rmLevelLift_zero _ _ _ _
    simpa only [rmShiftedCoordPoint, h0, rmShiftedThetaCoord, map_zero, neg_zero, zero_add, Complex.exp_zero,
      one_mul, Over.homMk_left] using (Classical.choose_spec (ProjSpace.exists_isHomogeneousCoords
        (v := fun s ↦ rmShiftedThetaCoord P e n r τ δ s (rmLevelLift P e (r ^ i * (r * r * n)) τ 0))
        (Spec.map (CommRingCat.ofHom ιO)) (Classical.choose_spec (exists_rmShiftedThetaCoord_ne_zero P he hn hr hr1 τ δ _)).isUnit)).2
  obtain ⟨j, hj⟩ := New.LineBundle.exists_landsIn
    ((New.ProjSpace.hyperplaneBundle (RMLevelIndex P e (r * r * n))).pull prod.fst) ((Csh.point (τ, δ₁)).left ≫ (Csh.proj 0).left)
  have hq1 := hq δ₁; have hq2 := by have := hq δ₂; rwa [← hpt] at this
  have hu1 := (hq1.landsIn_iff_isUnit j).1 hj; have hu2 := (hq2.landsIn_iff_isUnit j).1 hj
  let u := rmLevelThetaCoord P e n r τ j (rmTwoTorsionLift P τ δ₂) / rmLevelThetaCoord P e n r τ j (rmTwoTorsionLift P τ δ₁)
  have hv_eq : (fun s ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ₂)) =
      u • fun s ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ₁) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul, u]
    rw [← hq1.transition_mul_eq hu1 s, ← hq2.transition_mul_eq hu2 s]; have h1ne := hu1.ne_zero; field_simp [h1ne]
  let gbc := isGroupBaseChange_counit (O := 𝓞 F) (A := Xsh.A_U) (Xsh.ηU (τ, 0))
  let pt (δ : RMTwoTorsionIndex P) := gbc.pointEquiv ((Xsh.u (τ, 0)).expMap (rmTwoTorsionLift P τ δ))
  have hpt_c (δ : RMTwoTorsionIndex P) : Xsh.N_U.IsHomogeneousCoords (pt δ).left
      (fun s ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ)) := by
    rw [show (pt δ).left = ((Xsh.u (τ, 0)).expMap (rmTwoTorsionLift P τ δ)).left ≫ pullback.fst Xsh.A_U.hom (Xsh.ηU (τ, 0))
        from by simp only [pt, gbc.pointEquiv_apply, Over.comp_left, Over.map_obj_left]; rfl,
      show (fun s ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ)) = flip (rmShiftedThetaCoord P e n r τ 0) (rmTwoTorsionLift P τ δ)
        from funext fun s ↦ (rmShiftedThetaCoord_zero_shift P e n r τ s _).symm]
    exact (Xsh.u_theta (τ, 0)).hasFieldCoords (rmTwoTorsionLift P τ δ)
  have hpt12 := Xsh.embeds.eq_of_isHomogeneousCoords ((pt δ₁).w.trans (pt δ₂).w.symm)
    (hv_eq ▸ (hpt_c δ₁).smul (div_ne_zero hu2.ne_zero hu1.ne_zero).isUnit) (hpt_c δ₂) (New.LineBundle.exists_landsIn _ _)
  exact (rmTwoTorsionLift_sub_mem_iff P τ δ₁ δ₂).mp <| (Xsh.u_lattice (τ, 0)) ▸ ((Xsh.u (τ, 0)).eq_zero_iff _).mpr <| by
    rw [map_sub, sub_eq_zero]; exact gbc.pointEquiv.injective (Over.OverMorphism.ext hpt12)

private lemma complex_fiber_equiv_pi {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsFinite f] [Flat f]
    {ι : Type*} [Fintype ι] (pts : ι → (Spec (.of ℂ) ⟶ Y)) (hpts : ∀ j, pts j ≫ f = 𝟙 _)
    (hinj : Function.Injective pts) (hcard : ∀ s, f.finrank s = Fintype.card ι) :
    letI : Algebra ℂ Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra
    ∃ e : Γ(Y, ⊤) ≃ₐ[ℂ] (ι → ℂ), ∀ j s, e s j = New.PointFn.evalSection (pts j) New.landsIn_top s := by
  let : Algebra ℂ Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra; have : IsAffine Y := isAffine_of_isAffineHom f
  let ev (j : ι) : Γ(Y, ⊤) →ₐ[ℂ] ℂ :=
    { (New.PointFn.evalSection (pts j) New.landsIn_top).hom with
      commutes' c := by
        change ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ (pts j).appTop ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) c = c
        rw [← Scheme.Hom.comp_appTop_assoc, hpts j, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]; rfl }
  have hev_inj : Function.Injective ev := fun j₁ j₂ h ↦ hinj <|
    New.PointFn.point_eq_of_ofSection_eq (isAffineOpen_top Y) New.landsIn_top New.landsIn_top fun s ↦ by
      rw [New.PointFn.ofSection_eq New.landsIn_top, New.PointFn.ofSection_eq New.landsIn_top]; exact congrArg (fun g ↦ g s) h
  let evPi : Γ(Y, ⊤) →ₐ[ℂ] (ι → ℂ) := AlgHom.pi ev
  have hsurj : Function.Surjective evPi := fun v ↦ by
    classical
    have hmax (j : ι) : (RingHom.ker (ev j : Γ(Y, ⊤) →+* ℂ)).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap ℂ _ c, (ev j).commutes c⟩
    have hcop : Pairwise (Function.onFun IsCoprime fun j ↦ RingHom.ker (ev j : Γ(Y, ⊤) →+* ℂ)) :=
      fun j₁ j₂ hne ↦ Ideal.isCoprime_of_isMaximal fun hker ↦ hne <| hev_inj <| AlgHom.ext fun x ↦ by
        dsimp only at hker
        have hmem : x - algebraMap ℂ Γ(Y, ⊤) (ev j₁ x) ∈ RingHom.ker (ev j₂ : Γ(Y, ⊤) →+* ℂ) := by
          rw [← hker, RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem.symm
    let q := Ideal.quotientInfRingEquivPiQuotient (fun j ↦ RingHom.ker (ev j : Γ(Y, ⊤) →+* ℂ)) hcop
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q.symm fun j ↦ Ideal.Quotient.mk _ (algebraMap ℂ _ (v j)))
    refine ⟨x, funext fun j ↦ ?_⟩
    have hq : Ideal.Quotient.mk (RingHom.ker (ev j : Γ(Y, ⊤) →+* ℂ)) x = Ideal.Quotient.mk _ (algebraMap ℂ _ (v j)) := by
      have h1 := congrFun (q.apply_symm_apply fun j ↦ Ideal.Quotient.mk _ (algebraMap ℂ _ (v j))) j; rwa [← hx] at h1
    have hmem := Ideal.Quotient.eq.mp hq; rw [RingHom.mem_ker, map_sub, AlgHom.coe_toRingHom, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hmem; exact hmem
  let φ : CommRingCat.of ℂ ⟶ Γ(Y, ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop
  have hf_spec : f = Y.isoSpec.hom ≫ Spec.map φ := by
    rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, AlgebraicGeometry.toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have hspec : Spec.map φ = Y.isoSpec.inv ≫ f := by rw [hf_spec, Iso.inv_hom_id_assoc]
  have : IsFinite (Spec.map φ) := (by rw [hspec]; infer_instance); have : Flat (Spec.map φ) := by rw [hspec]; infer_instance
  have : Module.Finite ℂ Γ(Y, ⊤) := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp inferInstance)
  have hfin_eq : Module.finrank ℂ Γ(Y, ⊤) = Module.finrank ℂ (ι → ℂ) := by
    have h1 : f.finrank (IsLocalRing.closedPoint (CommRingCat.of ℂ)) = Module.finrank ℂ Γ(Y, ⊤) := by
      rw [hf_spec, Scheme.Hom.finrank_comp_left_of_isIso, show φ = CommRingCat.ofHom (algebraMap ℂ Γ(Y, ⊤)) from rfl,
        Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]; rfl
    exact h1.symm.trans ((hcard (IsLocalRing.closedPoint (CommRingCat.of ℂ))).trans (Module.finrank_pi ℂ).symm)
  exact ⟨AlgEquiv.ofBijective evPi ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := evPi.toLinearMap) hfin_eq).mpr hsurj, hsurj⟩, fun _ _ ↦ rfl⟩

/-- `New.LineBundle` on `rmModuli2 Xsh` built via `normCocycle` on `rmModuli2π Xsh ⁻¹ᵁ U`. -/
def rmModuli2NormLineBundle [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {κ : Type} (U : κ → (rmModuli2 Xsh).Opens) (hU : ⨆ a : κ, U a = ⊤)
    (g : ∀ a b : κ, Γ(Xsh.U_sh.toScheme, rmModuli2π Xsh ⁻¹ᵁ (U a ⊓ U b))ˣ) (hg_self : ∀ a, g a a = 1)
    (hg_comp : ∀ (a b c : κ) {W : (rmModuli2 Xsh).Opens} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
      Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf ha hb))).op (g a b : _) *
        Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf hb hc))).op (g b c : _) =
      Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf ha hc))).op (g a c : _)) :
    New.LineBundle (rmModuli2 Xsh) κ :=
  have := (rmModuli2_quotient_props Xsh).1; have := (rmModuli2_quotient_props Xsh).2.1
  { opens := U, cover := hU, regular _ _ := New.PointFn.isRegularOn_ofSection _
    transition a b := New.PointFn.ofSection (normCocycle (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) U g a b : Γ(rmModuli2 Xsh, U a ⊓ U b))
    transition_self a _ t ht := by rw [normCocycle_self _ (rmModuli2π_finrank Xsh) U g hg_self a, Units.val_one, New.PointFn.ofSection_eq (New.landsIn_inf.2 ⟨ht, ht⟩), map_one]
    transition_trans a b c A t ha hb hc := by
      simpa only [map_mul, Pi.mul_apply, New.PointFn.ofSection_map _ _ (New.landsIn_inf.2 ⟨New.landsIn_inf.2 ⟨ha, hb⟩, hc⟩)] using
        congrArg (fun x ↦ New.PointFn.ofSection x A t) (normCocycle_comp (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) U g hg_comp a b c
          (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right) }

/-- **Concrete `normSection` descent on `rmModuli2`**: descends an `A_{U♯}[2]`-stable cover and
sections `s` via `normCocycle` and `normSection` along `rmModuli2π Xsh`. -/
theorem exists_norm_theta_section_on_rmModuli2 [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh)
    {κ : Type} (U : κ → (rmModuli2 Xsh).Opens) (hU : ⨆ a : κ, U a = ⊤)
    (g : ∀ a b : κ, Γ(Xsh.U_sh.toScheme, rmModuli2π Xsh ⁻¹ᵁ (U a ⊓ U b))ˣ) (hg_self : ∀ a, g a a = 1)
    (hg_comp : ∀ (a b c : κ) {W : (rmModuli2 Xsh).Opens} (ha : W ≤ U a) (hb : W ≤ U b) (hc : W ≤ U c),
      Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf ha hb))).op (g a b : _) *
        Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf hb hc))).op (g b c : _) =
      Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono (le_inf ha hc))).op (g a c : _))
    (s : ∀ a : κ, Γ(Xsh.U_sh.toScheme, rmModuli2π Xsh ⁻¹ᵁ U a))
    (hs : ∀ a b : κ, Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono inf_le_left)).op (s a) =
      (g a b : Γ(Xsh.U_sh.toScheme, rmModuli2π Xsh ⁻¹ᵁ (U a ⊓ U b))) *
        Xsh.U_sh.toScheme.presheaf.map (homOfLE ((rmModuli2π Xsh).preimage_mono inf_le_right)).op (s b)) :
    let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    ∃ (L : New.LineBundle (rmModuli2 Xsh) κ) (ℒ : InvertibleSheaf (rmModuli2 Xsh)) (s_norm : κ → New.PointFn (rmModuli2 Xsh)),
      ℒ = lineBundleToInvertibleSheaf L ∧ L.IsSection s_norm ∧ ((∀ a, IsUnit (s a)) → L.IsFrame s_norm) ∧
      ∀ (τ : HilbertHalfSpace F) (a : κ), New.LandsIn (Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh) (U a) →
        s_norm a (CommRingCat.of ℂ) (Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh) =
          ∏ δ : RMTwoTorsionIndex P, New.PointFn.ofSection (s a) (CommRingCat.of ℂ) (Xsh.ηU (τ, δ)) := by
  have := (rmModuli2_quotient_props Xsh).1; have := (rmModuli2_quotient_props Xsh).2.1
  let L := rmModuli2NormLineBundle Xsh U hU g hg_self hg_comp
  let s_norm := fun a ↦ New.PointFn.ofSection (normSection (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) U s a)
  have hsec : L.IsSection s_norm := ⟨fun _ ↦ New.PointFn.isRegularOn_ofSection _, fun a b A t ha hb ↦ by
    dsimp only [L, rmModuli2NormLineBundle] at ha hb
    simpa only [s_norm, L, rmModuli2NormLineBundle, map_mul, Pi.mul_apply, New.PointFn.ofSection_map _ _ (New.landsIn_inf.2 ⟨ha, hb⟩)] using
      congrArg (fun x ↦ New.PointFn.ofSection x A t) (normSection_comp (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) U g s hs a b)⟩
  refine ⟨L, lineBundleToInvertibleSheaf L, s_norm, rfl, hsec, fun hsu ↦ ⟨hsec, fun a A t ht ↦ ?_⟩, fun τ a ha ↦ ?_⟩
  · dsimp only [L, rmModuli2NormLineBundle] at ht; dsimp only [s_norm]; rw [New.PointFn.ofSection_eq ht]
    exact ((normSection_isUnit_iff (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) U s a).2 (hsu a)).map _
  · let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    let t := Xsh.ηU (τ, 0) ≫ rmModuli2π Xsh; let f := pullback.snd (rmModuli2π Xsh) t
    have : IsFinite f := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
    have : Flat f := MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
    let pts (δ : RMTwoTorsionIndex P) : Spec (.of ℂ) ⟶ pullback (rmModuli2π Xsh) t :=
      pullback.lift (Xsh.ηU (τ, δ)) (𝟙 _) (by rw [Category.id_comp]; exact rmModuli2π_etaU_eq Xsh τ δ)
    obtain ⟨e_τ, he_τ⟩ := complex_fiber_equiv_pi f pts (fun δ ↦ pullback.lift_snd _ _ _)
      (fun δ₁ δ₂ h ↦ rmShifted_ηU_injective Xsh τ (by simpa [pts] using congrArg (· ≫ pullback.fst (rmModuli2π Xsh) t) h))
      (fun s ↦ by rw [Scheme.Hom.finrank_pullback_snd, rmModuli2π_finrank, ← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P])
    dsimp only [s_norm]; rw [New.PointFn.ofSection_eq ha]
    change New.PointFn.evalSection t ha (finiteFlatNorm (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) (U a) (s a)) = _
    rw [finiteFlatNorm_eval_split_fiber (rmModuli2π Xsh) (rmModuli2π_finrank Xsh) (s a) t ha e_τ]
    refine Finset.prod_congr rfl fun δ _ ↦ ?_
    rw [he_τ δ, ← New.PointFn.ofSection_eq New.landsIn_top,
      New.PointFn.ofSection_appLE (pullback.fst (rmModuli2π Xsh) t) _ (s a) New.landsIn_top]; dsimp only [pts]; rw [pullback.lift_fst]

end NormDescent

section Moduli2NullClosure

omit [Fintype (RMLevelIndex P e (r * r * n))] in theorem rmShiftedThetaCoord_at_zero_eq (τ : HilbertHalfSpace F) (δ : RMTwoTorsionIndex P) (s : RMLevelIndex P e (r * r * n)) :
    rmShiftedThetaCoord P e n r τ δ s 0 = rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ) := by simp [rmShiftedThetaCoord]
omit [Fintype (RMLevelIndex P e (r * r * n))] in theorem rmShiftedThetaCoord_prod_add (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (δ₀ : RMTwoTorsionIndex P) :
    let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    ∏ δ : RMTwoTorsionIndex P, rmShiftedThetaCoord P e n r τ (δ + δ₀) s 0 = ∏ δ : RMTwoTorsionIndex P, rmShiftedThetaCoord P e n r τ δ s 0 :=
  let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); Equiv.prod_comp (Equiv.addRight δ₀) fun δ ↦ rmShiftedThetaCoord P e n r τ δ s 0
omit [Fintype (RMLevelIndex P e (r * r * n))] in theorem rmLevelThetaCoord_twoTorsion_pow4_prod_add (τ : HilbertHalfSpace F) (s : RMLevelIndex P e (r * r * n)) (δ₀ : RMTwoTorsionIndex P) :
    let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    ∏ δ : RMTwoTorsionIndex P, rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ (δ + δ₀)) ^ 4 =
      ∏ δ : RMTwoTorsionIndex P, rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ) ^ 4 :=
  let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); Equiv.prod_comp (Equiv.addRight δ₀) fun δ ↦ rmLevelThetaCoord P e n r τ s (rmTwoTorsionLift P τ δ) ^ 4
omit [Fintype (RMLevelIndex P e (r * r * n))] in theorem rmTwoTorsionTheta4_prod_add (τ : HilbertHalfSpace F) (δ₀ : RMTwoTorsionIndex P) :
    let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    ∏ δ : RMTwoTorsionIndex P, rmTwoTorsionTheta4 P e n r τ (δ + δ₀) = ∏ δ : RMTwoTorsionIndex P, rmTwoTorsionTheta4 P e n r τ δ :=
  let _ := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); Equiv.prod_comp (Equiv.addRight δ₀) fun δ ↦ rmTwoTorsionTheta4 P e n r τ δ

/-- Input package for the `p = 2` minimal compactification `Y♮` of `rmModuli2 Xsh`. -/
structure RMModuli2CompactInput [IsNoetherianRing O] (Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh) : Type 1 where
  T_nat : Type
  [finT : Finite T_nat]
  C_nat : Over (Spec (CommRingCat.of O))
  C0_nat : Over (Spec (CommRingCat.of O))
  π_nat : C_nat ⟶ C0_nat
  i_lo : C0_nat ⟶ Over.mk (Limits.prod.snd : New.ProjSpace T_nat ⨯ Spec (CommRingCat.of O) ⟶ Spec (CommRingCat.of O))
  [closed_i_lo : IsClosedImmersion i_lo.left]
  j_open : rmModuli2 Xsh ⟶ C_nat.left
  [open_j : IsOpenImmersion j_open]
  j_over : j_open ≫ C_nat.hom = rmModuli2ToBase Xsh
  [reduced_up : IsReduced C_nat.left]
  [reduced_lo : IsReduced C0_nat.left]
  [proper_up : IsProper C_nat.hom]
  dominant_j : IsDominant j_open
  dominant_π : IsDominant π_nat.left
  C_fin : Set C0_nat.left
  isClosed_C_fin : IsClosed C_fin
  isAmple_pullback : (TauCeti.AlgebraicGeometry.LineBundleClass.pullback (j_open ≫ π_nat.left)
    (lineBundleToClass (((New.ProjSpace.hyperplaneBundle T_nat).pull Limits.prod.fst).pull i_lo.left))).IsAmple
  open_le_compl : ∀ s : rmModuli2 Xsh, π_nat.left (j_open s) ∉ C_fin
  finite_closed_cover : ∀ y ∈ C_fin, ∃ (Z : Scheme.{0}) (ι : Z ⟶ New.ProjSpace T_nat ⨯ Spec (CommRingCat.of O)),
    IsClosedImmersion ι ∧ IsFinite (ι ≫ Limits.prod.snd) ∧ i_lo.left y ∈ Set.range ι
attribute [instance] RMModuli2CompactInput.finT RMModuli2CompactInput.closed_i_lo
  RMModuli2CompactInput.open_j RMModuli2CompactInput.reduced_up RMModuli2CompactInput.reduced_lo RMModuli2CompactInput.proper_up

/-- `MinCompactData O ιO` packaged for `(C_♮, C0_♮)` with open locus `rmModuli2 Xsh`. -/
def rmMinCompact2Data [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : MinCompactData O ιO :=
  have hInt {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsReduced Y] (f : X ⟶ Y) (hf : IsDominant f) :
      AlgebraicGeometry.IsIntegral Y := by
    have : IrreducibleSpace Y := by
      rw [irreducibleSpace_def, Set.top_eq_univ, ← hf.denseRange.closure_range, ← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ X).image f f.continuous.continuousOn).closure
    exact isIntegral_of_irreducibleSpace_of_isReduced Y
  have _ := isIntegral_rmModuli2 Xsh; have h_ι_eq := (Scheme.Hom.isoOpensRange_inv_comp D.j_open).symm
  have hIntUp : AlgebraicGeometry.IsIntegral D.C_nat.left := hInt D.j_open D.dominant_j
  have hPropLo : IsProper D.C0_nat.hom := by
    have : IsProper (prod.snd : New.ProjSpace D.T_nat ⨯ Spec (.of O) ⟶ Spec (.of O)) := isProjEmbedding_projSpace.isProper
    rw [← D.i_lo.w]; exact MorphismProperty.comp_mem @IsProper D.i_lo.left _ inferInstance this
  { T' := D.T_nat, X_up := D.C_nat, X_lo := D.C0_nat, π := D.π_nat, i_lo := D.i_lo, U := D.j_open.opensRange
    C_fin := D.C_fin, isClosed_C_fin := D.isClosed_C_fin, dominant_π := D.dominant_π
    integral_up := hIntUp, integral_lo := hInt D.π_nat.left D.dominant_π, proper_lo := hPropLo
    proper_π := by have : IsProper (D.π_nat.left ≫ D.C0_nat.hom) := by rw [Over.w D.π_nat]; exact D.proper_up
                   exact IsProper.of_comp D.π_nat.left D.C0_nat.hom
    ηU := (Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh) ≫ D.j_open.isoOpensRange.hom
    ηU_over := by rw [Category.assoc, Category.assoc, h_ι_eq, ← Category.assoc D.j_open.isoOpensRange.hom,
      Iso.hom_inv_id_assoc, D.j_over, ← Category.assoc, rmModuli2ToBase_etaU]
    isAmple_pullback := by rw [h_ι_eq, Category.assoc, ← LineBundleClass.pullback_comp]
                           exact D.isAmple_pullback.pullback D.j_open.isoOpensRange.inv
    U_le_preimage_compl := by rintro _ ⟨s, rfl⟩; exact D.open_le_compl s
    finite_closed_cover := D.finite_closed_cover }

def RMBadReductionCusp2 [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : Prop := (rmMinCompact2Data D).BadReductionCusp
def rmMinCompact2 [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : Scheme.{0} := (rmMinCompact2Data D).minCompact
def rmMinCompact2ToNull [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : rmMinCompact2 D ⟶ D.C0_nat.left := (rmMinCompact2Data D).toLo
theorem isNormalScheme_rmMinCompact2 [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : IsNormalScheme (rmMinCompact2 D) := (rmMinCompact2Data D).isNormalScheme_minCompact
theorem isIntegral_rmMinCompact2 [IsNoetherianRing O] {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) : AlgebraicGeometry.IsIntegral (rmMinCompact2 D) := (rmMinCompact2Data D).isIntegral_minCompact
theorem isFinite_and_isProper_rmMinCompact2 [IsNoetherianRing O] [IsUniversallyJapanese O]
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) :
    IsFinite (rmMinCompact2ToNull D) ∧ IsProper (rmMinCompact2ToNull D ≫ D.C0_nat.hom) :=
  (rmMinCompact2Data D).isFinite_and_isProper_minCompact hA3
theorem exists_openImmersion_rmModuli2_into_rmMinCompact2 [IsNoetherianRing O] [IsUniversallyJapanese O]
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (D : RMModuli2CompactInput Xsh)
    [IsNormalScheme (rmModuli2 Xsh)] (hA3 : RMBadReductionCusp2 D) :
    ∃ j : rmModuli2 Xsh ⟶ rmMinCompact2 D, IsOpenImmersion j ∧
      j ≫ rmMinCompact2ToNull D = D.j_open ≫ D.π_nat.left ∧ Set.range j = rmMinCompact2ToNull D ⁻¹' (D.C_finᶜ) := by
  have : IsOpenImmersion D.j_open.isoOpensRange.inv := IsOpenImmersion.of_isIso _; have : IsOpenImmersion D.j_open.isoOpensRange.hom := IsOpenImmersion.of_isIso _
  have : IsNormalScheme (rmMinCompact2Data D).U.toScheme := (IsNormalScheme.of_isOpenImmersion D.j_open.isoOpensRange.inv : IsNormalScheme D.j_open.opensRange.toScheme)
  obtain ⟨j₀, hj₀_open, hj₀_comm, hj₀_rng⟩ := (rmMinCompact2Data D).exists_openImmersion_of_isNormalScheme hA3
  let j₀' : D.j_open.opensRange.toScheme ⟶ rmMinCompact2 D := j₀; have : IsOpenImmersion j₀' := hj₀_open
  have hj₀' : j₀' ≫ rmMinCompact2ToNull D = D.j_open.opensRange.ι ≫ D.π_nat.left := hj₀_comm
  refine ⟨D.j_open.isoOpensRange.hom ≫ j₀', inferInstance,
    by rw [Category.assoc, hj₀', ← Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp, Iso.hom_inv_id_assoc],
    by rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, (ConcreteCategory.bijective_of_isIso D.j_open.isoOpensRange.hom.base).2.range_eq, Set.image_univ]; exact hj₀_rng⟩
theorem exists_openImmersion_rmModuli2_into_rmMinCompact2_of_smooth
    [IsDomain O] [IsIntegrallyClosed O] [IsNoetherianRing O] [IsUniversallyJapanese O] [IsJacobsonRing O] [Countable O]
    (hιO : Function.Injective ιO) (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (hdiscr : IsUnit (NumberField.discr F : O)) (hmax : ∀ m : Ideal O, m.IsMaximal → ringChar (O ⧸ m) ≠ 0)
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (hpic : RMPicSqZeroBound Xsh)
    (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) :
    ∃ j : rmModuli2 Xsh ⟶ rmMinCompact2 D, IsOpenImmersion j ∧
      j ≫ rmMinCompact2ToNull D = D.j_open ≫ D.π_nat.left ∧ Set.range j = rmMinCompact2ToNull D ⁻¹' (D.C_finᶜ) :=
  have := isNormalScheme_rmModuli2_of_smooth hιO hT hdiscr hmax Xsh hpic; exists_openImmersion_rmModuli2_into_rmMinCompact2 D hA3
theorem exists_projSpace_closedImmersion_rmMinCompact2 [IsNoetherianRing O] [IsUniversallyJapanese O]
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) :
    ∃ (T' : Type) (_ : Finite T') (d : ℕ) (_ : 0 < d) (j : rmMinCompact2 D ⟶ New.ProjSpace T' ⨯ Spec (.of O)),
      IsClosedImmersion j ∧ j ≫ Limits.prod.snd = rmMinCompact2ToNull D ≫ D.C0_nat.hom ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback (rmMinCompact2ToNull D ≫ D.i_lo.left ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne _)) d).obj ≅ ((InvertibleSheaf.pullback (j ≫ Limits.prod.fst)).obj (projSpaceTwistingSheafOne T')).obj) ∧
      Nonempty ((TauCeti.tensorPow ((InvertibleSheaf.pullback (rmMinCompact2ToNull D ≫ D.i_lo.left ≫ Limits.prod.fst)).obj
        (projSpaceTwistingSheafOne _)) d).obj ≅ (Scheme.Modules.pullback (projSymImmersionExplicit O T' j)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule O (T' →₀ O)) 1)) := by
  have : IsFinite (rmMinCompact2ToNull D) := (isFinite_and_isProper_rmMinCompact2 D hA3).1
  obtain ⟨T', _, d, hd, j, hj_cl, hj_snd, ⟨hiso⟩⟩ := exists_closedImmersion_projSpace_of_isFinite_projSpace D.i_lo.left (rmMinCompact2ToNull D)
  obtain ⟨hcomp⟩ := pullback_projSymImmersionExplicit_twistingSheaf_iso O T' j
  refine ⟨T', inferInstance, d, hd, j, hj_cl, ?_, ⟨hiso⟩, ⟨hiso ≪≫ hcomp.symm⟩⟩
  rw [hj_snd]; exact congrArg (rmMinCompact2ToNull D ≫ ·) (Over.w D.i_lo)
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_rmMinCompact2_away
    (a : ℤ) {ιO : Localization.Away a →+* ℂ} {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO}
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) (x : rmMinCompact2 D) :
    IsDomain (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompact2 D).presheaf.stalk x)) ((rmMinCompact2 D).presheaf.stalk x)) ∧
    IsIntegrallyClosed (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompact2 D).presheaf.stalk x)) ((rmMinCompact2 D).presheaf.stalk x)) :=
  have := isUniversallyJapanese_localization_away_int a; have := (isFinite_and_isProper_rmMinCompact2 D hA3).2
  have := isNormalScheme_rmMinCompact2 D
  isDomain_and_isIntegrallyClosed_adicCompletion_stalk_of_locallyOfFiniteType_away a (rmMinCompact2ToNull D ≫ D.C0_nat.hom) x
theorem isDomain_and_isIntegrallyClosed_adicCompletion_stalk_rmMinCompact2_of_isGRing
    [IsGRing O] [IsNoetherianRing O] [IsUniversallyJapanese O] (hpoly : ∀ k : ℕ, IsGRing (MvPolynomial (Fin k) O))
    {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh} (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) (x : rmMinCompact2 D) :
    IsDomain (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompact2 D).presheaf.stalk x)) ((rmMinCompact2 D).presheaf.stalk x)) ∧
    IsIntegrallyClosed (AdicCompletion (IsLocalRing.maximalIdeal ((rmMinCompact2 D).presheaf.stalk x)) ((rmMinCompact2 D).presheaf.stalk x)) :=
  have := (isFinite_and_isProper_rmMinCompact2 D hA3).2; have := isNormalScheme_rmMinCompact2 D
  isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing_base hpoly (rmMinCompact2ToNull D ≫ D.C0_nat.hom) x
theorem two_le_coheight_rmMinCompact2_boundary [IsDedekindDomain O] [IsUniversallyJapanese O] (hιO : Function.Injective ιO)
    (hg : 2 ≤ Module.finrank ℚ F) {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) {x : rmMinCompact2 D} (hx : rmMinCompact2ToNull D x ∈ D.C_fin) :
    2 ≤ Order.coheight x := by
  let gK := Spec.map (CommRingCat.ofHom (algebraMap O (Localization (nonZeroDivisors O))))
  have hdim : 2 ≤ topologicalKrullDim (Limits.pullback (rmModuli2ToBase Xsh) gK : Scheme.{0}) :=
    two_le_topologicalKrullDim_genericFiber_rmModuli2 hιO hg Xsh
  have heq : D.j_open.isoOpensRange.hom ≫ (D.j_open.opensRange.ι ≫ D.C_nat.hom) = rmModuli2ToBase Xsh := by
    rw [← Category.assoc, ← Scheme.Hom.isoOpensRange_inv_comp, Iso.hom_inv_id_assoc, D.j_over]
  rw [(pullbackIsoLeft _ _ gK D.j_open.isoOpensRange heq).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq] at hdim
  exact (rmMinCompact2Data D).two_le_coheight_boundary hιO hA3 hdim hx

end Moduli2NullClosure
end Lib.HilbertModularForms.Geometry.Engine
