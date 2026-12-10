module

public import Lib.HilbertModularForms.Geometry.DelignePappas.LocalModelDef
public import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay
public import TauCeti.AlgebraicGeometry.Scheme.Unibranch
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.SpecialFiberNormal
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.FormallySmooth

/-!
# Hodge-Filtration Local-Model Diagram and Formal-Smoothness Transfer

Packages the Deligne–Pappas / Pappas–Rapoport / Grothendieck–Messing local-model diagram
`M ←π— M̃ —φ→ L` over a base scheme `B`, and proves transfer of flatness, Cohen–Macaulayness,
normality, geometric unibranching, and (when connected) special-fiber irreducibility at `p ∣ d_F`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

/-- Abstract Hodge filtration of a polarized RM abelian scheme over `Spec B` (`B` a `ℤ_[p]`-algebra)
together with a chosen symplectic `𝓞_F ⊗ B`-trivialization of `H¹_dR(A/B)`. -/
structure HodgeFiltrationDatum (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (B : Type) [CommRing B] [Algebra ℤ_[p] B] where
  hodge : Module.Grassmannian B
    (B ⊗[ℤ_[p]] ((ℤ_[p] ⊗[ℤ] 𝓞 F) × Module.Dual ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F)))
    (Module.finrank ℚ F)
  isotropic : hodge.toSubmodule ≤
    ((canonicalSymplecticForm ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F)).baseChange B).orthogonal hodge.toSubmodule
  rm_stable : ∀ a : ℤ_[p] ⊗[ℤ] 𝓞 F,
    hodge.toSubmodule ∈
      Module.End.invtSubmodule ((algActionEnd ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) a).baseChange B)

/-- A Deligne–Pappas / Pappas–Rapoport local-model diagram `M ←π— M̃ —φ→ L` over a base `B`, where
`π` is smooth and surjective and `φ` is formally smooth and locally of finite presentation. -/
structure LocalModelDiagram (M L B : Scheme.{0}) where
  torsor : Scheme.{0}
  toBase : M ⟶ B
  localModelToBase : L ⟶ B
  proj : torsor ⟶ M
  hodgeMap : torsor ⟶ L
  comm : proj ≫ toBase = hodgeMap ≫ localModelToBase
  [smooth_proj : Smooth proj]
  [surjective_proj : Surjective proj]
  [formallySmooth_hodgeMap : FormallySmooth hodgeMap]
  [lfp_hodgeMap : LocallyOfFinitePresentation hodgeMap]
  [lfp_toBase : LocallyOfFinitePresentation toBase]

attribute [instance] LocalModelDiagram.smooth_proj LocalModelDiagram.surjective_proj
  LocalModelDiagram.formallySmooth_hodgeMap LocalModelDiagram.lfp_hodgeMap
  LocalModelDiagram.lfp_toBase

/-- Every `HodgeFiltrationDatum` over `Spec B` induces a canonical morphism
`Spec B ⟶ DPLocalModel F p` over `Spec ℤ_[p]`. -/
theorem exists_hodgeClassifyingHom {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {B : Type} [CommRing B] [Algebra ℤ_[p] B] (H : HodgeFiltrationDatum F p B) :
    ∃ h : Spec (.of B) ⟶ DPLocalModel F p,
      h ≫ (dpLocalModelIdeal ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)).subschemeι =
        Module.Grassmannian.toSchemeHom H.hodge ∧
      h ≫ DPLocalModelToSpec F p = Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] B)) := by
  have hmem : dpLocalModelIdeal ℤ_[p] (ℤ_[p] ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F) ≤
      (Module.Grassmannian.toSchemeHom H.hodge).ker :=
    (dpLocalModelIdeal_le_ker_iff H.hodge).mpr ⟨H.isotropic, H.rm_stable⟩
  let h : Spec (.of B) ⟶ DPLocalModel F p :=
    (Module.Grassmannian.toSchemeHom H.hodge).toImage ≫ Scheme.IdealSheafData.inclusion hmem
  refine ⟨h, ?_, ?_⟩
  · dsimp only [h, DPLocalModel, dpLocalModel]
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
    exact (Module.Grassmannian.toSchemeHom H.hodge).toImage_imageι
  · dsimp only [h, DPLocalModel, dpLocalModel, DPLocalModelToSpec, dpLocalModelToSpec]
    rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι_assoc,
      Scheme.Hom.toImage_imageι_assoc, Module.Grassmannian.toSchemeHom_toSpec]

/-- Formal smoothness plus local finite presentation makes `D.hodgeMap` smooth. -/
theorem smooth_hodgeMap {M L B : Scheme.{0}} (D : LocalModelDiagram M L B) :
    Smooth D.hodgeMap :=
  TauCeti.AlgebraicGeometry.smooth_of_formallySmooth D.hodgeMap

/-- Flatness transfers from `L ⟶ B` to `M ⟶ B` across a local-model diagram. -/
theorem flat_toBase_of_flat_localModel {M L B : Scheme.{0}} (D : LocalModelDiagram M L B)
    [Flat D.localModelToBase] :
    Flat D.toBase := by
  have : Smooth D.hodgeMap := smooth_hodgeMap D
  have : Flat (D.proj ≫ D.toBase) := by rw [D.comm]; infer_instance
  exact Flat.of_comp_surjective D.proj D.toBase

/-- Cohen–Macaulayness transfers from `L` to `M` across a local-model diagram. -/
theorem isCohenMacaulay_of_localModel {M L B : Scheme.{0}} (D : LocalModelDiagram M L B)
    [L.IsCohenMacaulay] [IsLocallyNoetherian M] :
    M.IsCohenMacaulay := by
  have : Smooth D.hodgeMap := smooth_hodgeMap D
  have : D.torsor.IsCohenMacaulay := Scheme.IsCohenMacaulay.of_smooth D.hodgeMap
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ := D.proj.surjective x
  algebraize [(D.proj.stalkMap y).hom]
  have : IsLocalHom (algebraMap (M.presheaf.stalk (D.proj y)) (D.torsor.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (D.proj.stalkMap y).hom)
  have : Module.Flat (M.presheaf.stalk (D.proj y)) (D.torsor.presheaf.stalk y) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap D.proj y)
  exact (Module.isCohenMacaulay_self_iff_of_flat
    (R := M.presheaf.stalk (D.proj y)) (S := D.torsor.presheaf.stalk y)).mp
    (Scheme.IsCohenMacaulay.isCohenMacaulay_stalk y) |>.1

/-- Faithfully flat descent of normality for rings: if `S` is an integrally closed domain
faithfully flat over `R`, then `R` is an integrally closed domain. -/
theorem isDomain_and_isIntegrallyClosed_of_faithfullyFlat {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] [IsDomain S] [IsIntegrallyClosed S] :
    IsDomain R ∧ IsIntegrallyClosed R := by
  have hinj : Function.Injective (algebraMap R S) := FaithfulSMul.algebraMap_injective R S
  have : IsDomain R := hinj.isDomain (algebraMap R S)
  refine ⟨this, (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} hx ↦ ?_⟩
  open scoped nonZeroDivisors in
  have hreg : R⁰ ≤ S⁰.comap (algebraMap R S) := fun _ hb ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      nonZeroDivisors.ne_zero hb (hinj (h0.trans (map_zero _).symm))
  let f := IsLocalization.map (S := FractionRing R) (FractionRing S) (algebraMap R S) hreg
  let : Algebra (FractionRing R) (FractionRing S) := f.toAlgebra
  have : IsScalarTower R (FractionRing R) (FractionRing S) :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.map_eq (T := S⁰) hreg a).symm
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective R⁰ x
  have hint : IsIntegral S (algebraMap (FractionRing R) (FractionRing S)
      (IsLocalization.mk' (FractionRing R) a b)) :=
    (hx.map (IsScalarTower.toAlgHom R (FractionRing R) (FractionRing S))).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hdvd : algebraMap R S a = y * algebraMap R S b := by
    apply IsFractionRing.injective S (FractionRing S)
    rw [map_mul, hy]
    exact (IsLocalization.mk'_eq_iff_eq_mul.mp
      (IsLocalization.map_mk' (S := FractionRing R) (Q := FractionRing S)
        (g := algebraMap R S) (hy := hreg) a b).symm)
  have hmem : a ∈ ((Ideal.span {(b : R)}).map (algebraMap R S)).comap (algebraMap R S) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton'.mpr ⟨y, hdvd.symm⟩
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton'] at hmem
  obtain ⟨c, rfl⟩ := hmem
  exact ⟨c, (IsLocalization.mk'_eq_iff_eq_mul.mpr (by simp)).symm⟩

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
theorem isNormalScheme_of_smooth {X L : Scheme.{0}} (f : X ⟶ L) [Smooth f]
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
    TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp
      hRL
  refine (isNormalScheme_Spec_iff_forall_localization _).mpr
    (TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mpr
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
      Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := Sq) inferInstance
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
      have hCMfib : ∀ (Q' : Ideal (P.Fiber S)) [Q'.IsPrime], Q'.comap Algebra.TensorProduct.includeRight = Q →
          Module.IsCohenMacaulay (Localization.AtPrime Q') (Localization.AtPrime Q') := by
        intro Q' _ _
        have : Algebra.Smooth P.ResidueField (P.Fiber S) := inferInstance
        have : IsRegularRing (P.Fiber S) := TauCeti.IsRegularRing.of_smooth (R := P.ResidueField)
        exact TauCeti.IsRegularLocalRing.isCohenMacaulay
      have hCMq := Module.isCohenMacaulay_localization_atPrime_of_flat P Q hCMp hCMfib
      exact (min_le_right _ _).trans
        (Module.supportDim_self_eq_ringKrullDim Sq ▸ hCMq.depth_eq.ge)

/-- Normality transfers from `L` to `M` across a local-model diagram. -/
theorem isNormalScheme_of_localModel {M L B : Scheme.{0}} (D : LocalModelDiagram M L B)
    [IsLocallyNoetherian L] [IsLocallyNoetherian M] [IsNormalScheme L] :
    IsNormalScheme M := by
  have : Smooth D.hodgeMap := smooth_hodgeMap D
  have : IsNormalScheme D.torsor := isNormalScheme_of_smooth D.hodgeMap
  refine isNormalScheme_iff_forall_stalk.mpr fun x ↦ ?_
  obtain ⟨y, rfl⟩ := D.proj.surjective x
  algebraize [(D.proj.stalkMap y).hom]
  have : IsLocalHom (algebraMap (M.presheaf.stalk (D.proj y)) (D.torsor.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (D.proj.stalkMap y).hom)
  have : Module.Flat (M.presheaf.stalk (D.proj y)) (D.torsor.presheaf.stalk y) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap D.proj y)
  have : Module.FaithfullyFlat (M.presheaf.stalk (D.proj y)) (D.torsor.presheaf.stalk y) :=
    .of_flat_of_isLocalHom
  exact isDomain_and_isIntegrallyClosed_of_faithfullyFlat
    (R := M.presheaf.stalk (D.proj y)) (S := D.torsor.presheaf.stalk y)

/-- Geometric unibranching transfers from `L` to `M` across a local-model diagram. -/
theorem isGeometricallyUnibranch_of_localModel {M L B : Scheme.{0}} (D : LocalModelDiagram M L B)
    [IsLocallyNoetherian L] [IsLocallyNoetherian M] [IsNormalScheme L] :
    AlgebraicGeometry.IsGeometricallyUnibranch M := by
  have := isNormalScheme_of_localModel D
  exact AlgebraicGeometry.IsGeometricallyUnibranch.of_isNormalScheme M

/-- Any locally Noetherian scheme `M` over `Spec (ZMod p)` admitting a local-model diagram to
`DPLocalModelSpecialFiber F p` is Cohen–Macaulay, normal, and geometrically unibranch. -/
theorem isNormalScheme_specialFiber_of_DPLocalModel {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {M : Scheme.{0}} [IsLocallyNoetherian M]
    (D : LocalModelDiagram M (DPLocalModelSpecialFiber F p) (Spec (.of (ZMod p))))
    (hL : D.localModelToBase = DPLocalModelSpecialFiberToSpec F p) :
    M.IsCohenMacaulay ∧ IsNormalScheme M ∧ AlgebraicGeometry.IsGeometricallyUnibranch M := by
  let _ := hL
  have : (DPLocalModelSpecialFiber F p).IsCohenMacaulay :=
    isCohenMacaulay_DPLocalModelSpecialFiber F p
  have : IsNormalScheme (DPLocalModelSpecialFiber F p) :=
    isNormalScheme_DPLocalModelSpecialFiber F p
  exact ⟨isCohenMacaulay_of_localModel D, isNormalScheme_of_localModel D,
    isGeometricallyUnibranch_of_localModel D⟩

/-- **Special-Fiber Irreducibility at `p ∣ d_F`.** Any nonempty, connected, locally Noetherian
scheme `M` over `Spec (ZMod p)` admitting a local-model diagram to `DPLocalModelSpecialFiber F p`
is irreducible. -/
theorem irreducibleSpace_of_connected_of_DPLocalModelSpecialFiber {F : Type} [Field F]
    [NumberField F] {p : ℕ} [Fact p.Prime] {M : Scheme.{0}} [IsLocallyNoetherian M]
    [ConnectedSpace M]
    (D : LocalModelDiagram M (DPLocalModelSpecialFiber F p) (Spec (.of (ZMod p))))
    (hL : D.localModelToBase = DPLocalModelSpecialFiberToSpec F p) :
    IrreducibleSpace M := by
  have : IsNormalScheme M := (isNormalScheme_specialFiber_of_DPLocalModel D hL).2.1
  exact TauCeti.AlgebraicGeometry.irreducibleSpace_of_connected_of_isDomain_stalk M
    fun _ ↦ inferInstance

end Lib.HilbertModularForms.Geometry.DelignePappas
