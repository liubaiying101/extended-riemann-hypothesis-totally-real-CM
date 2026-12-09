module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAddAux
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeCase1Aux
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.MaximalAffineSubgroup
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeCase1Mid
import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.BaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.Image
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Case 1 of Brion's Lemma 4.3.1 (`NewtonSlopeCase1`)

Proves multiplicativity of `D(H_lead_X) ⊆ 𝔾_m ⟶ U ⊆ G` on `mulDomain 𝔾_m D(H_lead_X)` via
`rescalePS` cocycle cancellation and derives either Subcase 1a (a positive-dimensional smooth
geometrically connected affine closed subgroup of `G`) or Subcase 1b (`K⟦t⟧`-lifts with constant
coefficient `ε_U` for all `λ ∈ D(H_lead_X)(K)`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti TauCeti.AlgebraicGeometry
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private def rescalePS (K E : Type) [Field K] [Field E] [Algebra K E] (u : Eˣ) : PowerSeries E →ₐ[K] PowerSeries E where
  toFun f := PowerSeries.mk fun n : ℕ ↦ (u : E) ^ n * f.coeff n
  map_one' := by ext n; rcases n with _ | n <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    ext n; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; rw [← h, pow_add]; ring
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]
  commutes' c := by
    ext n; simp only [PowerSeries.coeff_mk, PowerSeries.algebraMap_apply]
    rcases n with _ | n <;> simp [PowerSeries.coeff_C]

private lemma constantCoeffAlgHom_comp_rescalePS (K E : Type) [Field K] [Field E] [Algebra K E] (u : Eˣ) :
    (constantCoeffAlgHom K E).comp (rescalePS K E u) = constantCoeffAlgHom K E := by
  ext f; change PowerSeries.constantCoeff (PowerSeries.mk fun n ↦ (u : E) ^ n * f.coeff n) = f.constantCoeff
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]; simp

private def scaleE (K E : Type) [Field K] [Field E] [Algebra K E] (u : Eˣ) : LaurentSeries E →ₐ[K] LaurentSeries E where
  toFun := scaleLaurentSeriesFun u
  map_one' := (scaleLaurentSeries u).map_one
  map_mul' := (scaleLaurentSeries u).map_mul
  map_zero' := (scaleLaurentSeries u).map_zero
  map_add' := (scaleLaurentSeries u).map_add
  commutes' c := by
    ext n; change (u : E) ^ n * (algebraMap K (HahnSeries ℤ E) c).coeff n = (algebraMap K (HahnSeries ℤ E) c).coeff n
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single]; by_cases hn : n = 0 <;> simp [hn]

private lemma ofPowerSeriesAlgHom_comp_rescalePS (K E : Type) [Field K] [Field E] [Algebra K E] (u : Eˣ) :
    (ofPowerSeriesAlgHom K E).comp (rescalePS K E u) = (scaleE K E u).comp (ofPowerSeriesAlgHom K E) := by
  ext f n; change (HahnSeries.ofPowerSeries ℤ E (rescalePS K E u f)).coeff n = (scaleLaurentSeriesFun u (HahnSeries.ofPowerSeries ℤ E f)).coeff n
  rcases n with k | k
  · simp [rescalePS, scaleLaurentSeriesFun, HahnSeries.ofPowerSeries_apply_coeff]
  · have hnot (g : PowerSeries E) : (HahnSeries.ofPowerSeries ℤ E g).coeff (Int.negSucc k) = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
      rintro ⟨m, -, hm⟩; change (m : ℤ) = Int.negSucc k at hm; omega
    simp [scaleLaurentSeriesFun, hnot]

private lemma scaleE_comp_scaleLaurentE {K E : Type} [Field K] [Field E] [Algebra K E] (c₁ c₂ : Eˣ) :
    (scaleE K E c₁).comp (scaleLaurentE (K := K) c₂) = scaleLaurentE (K := K) (c₁ * c₂) := by
  ext f n; change (c₁ : E) ^ n * (scaleLaurentE c₂ f).coeff n = _; simp [mul_zpow, mul_assoc]

private lemma scaleE_comp_mapId {K E : Type} [Field K] [Field E] [Algebra K E] (c : Eˣ) :
    (scaleE K E c).comp (mapLaurentSeries (IsScalarTower.toAlgHom K K E)) = scaleLaurentE (K := K) c := by
  ext f n; change (c : E) ^ n * (mapLaurentSeries (IsScalarTower.toAlgHom K K E) f).coeff n = _; simp

lemma gm_smooth (K : Type) [Field K] : Smooth (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom := by
  obtain ⟨p, hp⟩ := ExpChar.exists K
  have hp_ne : (p : ℤ) ≠ 0 := by rcases hp with _ | ⟨hp', _⟩ <;> [simp; exact_mod_cast hp'.ne_zero]
  have hsm_alg : TauCeti.smoothCommHopfAlgProperty K
      (TauCeti.DiagonalizableGroup.coordinateRing K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).obj :=
    (TauCeti.DiagonalizableGroup.smooth_coordinateRing_iff K p _).mpr fun g hg ↦ by
      have hg' : p • Multiplicative.toAdd g.down = 0 := by
        have := congrArg (fun u : TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup ↦ Multiplicative.toAdd u.down) hg
        exact (toAdd_pow g.down p).symm.trans (this.trans toAdd_one)
      rw [nsmul_eq_mul, mul_eq_zero] at hg'
      exact ULift.ext (Multiplicative.toAdd.injective ((hg'.resolve_left hp_ne).trans toAdd_one.symm))
  have hsm := (TauCeti.algebraSmooth_iff_smooth_hopfSpec K _).mp hsm_alg
  rw [TauCeti.smoothAffineGroupSchemeProperty_iff] at hsm; dsimp only at hsm
  rwa [← TauCeti.DiagonalizableGroup.groupScheme_def K] at hsm

lemma gm_geometricallyConnected (K : Type) [Field K] :
    GeometricallyConnected (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X.hom := by
  have hgc_alg : TauCeti.geometricallyConnectedCommHopfAlgProperty K
      (TauCeti.DiagonalizableGroup.coordinateRing K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).obj :=
    (TauCeti.geometricallyConnectedCommHopfAlgProperty_iff K _).mpr fun L _ _ ↦ by
      let φ := (Algebra.TensorProduct.comm K (MonoidAlgebra K TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup) L).toRingEquiv.trans
        (MonoidAlgebra.scalarTensorBialgEquiv K L (G := TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup)).toAlgEquiv.toRingEquiv
      have hconn : ConnectedSpace (PrimeSpectrum (TauCeti.DiagonalizableGroup.coordinateRing L
          TauCeti.DiagonalizableGroup.multiplicativeCharacterGroup).obj) :=
        @TauCeti.DiagonalizableGroup.connectedSpace_primeSpectrum_coordinateRing L _ _ ((gmAlgebraEquiv L).toRingEquiv.injective.isDomain _)
      exact (PrimeSpectrum.homeomorphOfRingEquiv φ).connectedSpace_iff.mpr hconn
  have hgc := (TauCeti.geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec K _).mp hgc_alg
  rwa [← TauCeti.DiagonalizableGroup.groupScheme_def K] at hgc

/-- **Subgroup extraction from a nontrivial homomorphism `𝔾_m ⟶ G`:** -/
theorem exists_affine_closedSubgroup_of_gm_hom {K : Type} [Field K] [IsAlgClosed K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    (φbar : (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X ⟶ G) [IsMonHom φbar]
    (hnt : φbar ≠ toUnit (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X ≫ η[G]) :
    ∃ (L : Over (Spec (CommRingCat.of K))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (i : L ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < topologicalKrullDim L.left := by
  let H_Gm := (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X
  have : Smooth H_Gm.hom := gm_smooth K; have : GeometricallyConnected H_Gm.hom := gm_geometricallyConnected K
  have : IsAffine H_Gm.left := TauCeti.DiagonalizableGroup.isAffine_groupScheme K _
  have : QuasiCompact φbar.left := @QuasiCompact.of_comp _ _ _ φbar.left G.hom (by rw [Over.w]; infer_instance) _
  let _ : GrpObj φbar.imageOver := Over.Hom.grpObjImageOver φbar
  let _ : GrpObj (Over.mk φbar.imageOver.hom) := Over.Hom.grpObjImageOver φbar
  have : IsMonHom φbar.imageιOver := Over.Hom.isMonHom_imageιOver φbar
  have : IsMonHom φbar.toImageOver := Over.Hom.isMonHom_toImageOver φbar
  have : Mono φbar.imageιOver := Over.mono_of_mono_left φbar.imageιOver
  have : IsCommMonObj φbar.imageOver := TauCeti.isCommMonObj_of_mono φbar.imageιOver
  have : GeometricallyIntegral (φbar.left ≫ G.hom) := by rw [Over.w φbar]; exact TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral H_Gm.hom
  have hgi : GeometricallyIntegral φbar.imageOver.hom := by rw [Over.Hom.imageOver_hom]; exact φbar.left.geometricallyIntegral_imageι_comp G.hom
  have : GeometricallyConnected φbar.imageOver.hom := ⟨fun L _ b Z fst snd h ↦
    have : IsIntegral (pullback φbar.imageOver.hom b) := pullback_of_geometrically hgi.geometrically_isIntegral L b
    have : IsIntegral Z := IsIntegral.of_isIso h.isoPullback.inv; inferInstance⟩
  have : LocallyOfFiniteType φbar.imageOver.hom := by rw [Over.Hom.imageOver_hom]; exact locallyOfFiniteType_comp _ _
  have : Smooth φbar.imageOver.hom := smooth_of_grpObj φbar.imageOver.hom
  have : IsAffine φbar.imageOver.left := isAffine_imageOver_of_isAffine φbar
  have : IsIntegral φbar.imageOver.left := GeometricallyIntegral.isIntegral_of_subsingleton φbar.imageOver.hom
  have hpos : 0 < topologicalKrullDim φbar.imageOver.left := by
    have hnn : 0 ≤ topologicalKrullDim φbar.imageOver.left := by
      have : Nonempty φbar.imageOver.left := inferInstance
      have hnb : topologicalKrullDim φbar.imageOver.left ≠ ⊥ := Order.krullDim_ne_bot_iff.mpr
        ⟨⟨closure {Classical.arbitrary _}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      cases h : topologicalKrullDim φbar.imageOver.left with
      | bot => exact absurd h hnb
      | coe n => cases n with | top => exact le_top | coe n => exact WithBot.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.zero_le n))
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hsub := TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mp h0.symm
    have : IsClosedImmersion η[φbar.imageOver].left := isClosedImmersion_of_comp_eq_id φbar.imageOver.hom _ (Over.w η[φbar.imageOver])
    have : Surjective η[φbar.imageOver].left :=
      ⟨fun x ↦ ⟨(eqToIso (Over.tensorUnit_left : (𝟙_ (Over (Spec (CommRingCat.of K)))).left = Spec (CommRingCat.of K))).inv (IsLocalRing.closedPoint K), Subsingleton.elim _ x⟩⟩
    have : IsIso η[φbar.imageOver].left := isIso_of_isClosedImmersion_of_surjective _
    have : IsIso η[φbar.imageOver] := Over.isIso_of_isIso_left _
    exact hnt <| calc φbar = φbar.toImageOver ≫ φbar.imageιOver := (Over.Hom.toImageOver_imageιOver φbar).symm
      _ = (φbar.toImageOver ≫ inv η[φbar.imageOver]) ≫ (η[φbar.imageOver] ≫ φbar.imageιOver) := by rw [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = toUnit H_Gm ≫ η[G] := by rw [toUnit_unique (φbar.toImageOver ≫ inv η[φbar.imageOver]) (toUnit H_Gm), IsMonHom.one_hom]
  exact ⟨φbar.imageOver, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, φbar.imageιOver, ‹_›, inferInstance, hpos⟩

/-- **Case 1 of Brion's Lemma 4.3.1 (Dichotomy between Subcase 1a subgroup and Subcase 1b `K⟦t⟧`-lifts).** -/
theorem exists_affine_closedSubgroup_or_case1b {K : Type} [Field K] [IsAlgClosed K]
    {G : Over (Spec (CommRingCat.of K))} [GrpObj G] [IsCommMonObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    {R_U R_V : Type} [CommRing R_U] [Algebra K R_U] [CommRing R_V] [Algebra K R_V]
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [Mono ι_U]
    (ε_U : R_U →ₐ[K] K)
    (hε_U : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
      toUnit ((Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K))) ≫ η[G])
    {M : ℕ} (y : Fin M → R_U) (hy_gen : Algebra.adjoin K (Set.range y) = ⊤)
    (ι_V : (Spec (CommRingCat.of R_V)).asOver (Spec (CommRingCat.of K)) ⟶ G)
    (γ_V : R_V →ₐ[K] LaurentSeries K)
    (f_diff : R_V ⊗[K] R_V) (num : Fin M → R_V ⊗[K] R_V) (e : Fin M → ℕ)
    (Φ_diff : R_U →ₐ[K] Localization.Away f_diff)
    (hΦ_y : ∀ j : Fin M, Φ_diff (y j) = algebraMap (R_V ⊗[K] R_V) (Localization.Away f_diff) (num j) * (IsLocalization.Away.invSelf f_diff) ^ (e j))
    (hΦ_mul : ∀ {E : Type} [Field E] [Algebra K E] (α₁ α₂ : R_V →ₐ[K] LaurentSeries E)
      (hf : tensorLiftAlgHom α₁ α₂ (fun _ _ ↦ Commute.all _ _) f_diff ≠ 0),
      let S_diff := IsLocalization.Away.liftAlgHom (S := Localization.Away f_diff) f_diff (IsUnit.mk0 _ hf)
      (Spec.map (CommRingCat.ofHom (S_diff.comp Φ_diff).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V) *
        ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V)⁻¹)
    (c₀ : LaurentSeries K) (hc₀_eq : c₀ = tensorLiftAlgHom γ_V γ_V (fun _ _ ↦ Commute.all _ _) f_diff) (hc₀ : c₀ ≠ 0)
    (h : BivBounded K) (hh0 : h.1.constantCoeff = 1) (hh_eq : h = laurentCBounded K c₀⁻¹ * bivPair γ_V f_diff)
    (q : Fin M → BivBounded K) (hq_eq : ∀ j : Fin M, q j = laurentCBounded K (c₀⁻¹ ^ (e j)) * bivPair γ_V (num j))
    (hmin : ∀ j : Fin M, (q j).1 ≠ 0 → (e j : ℤ) * minTOrder h.1 ≤ minTOrder (q j).1) :
    (∃ (L : Over (Spec (CommRingCat.of K))) (_ : GrpObj L) (_ : IsCommMonObj L)
      (_ : IsAffine L.left) (_ : Smooth L.hom) (_ : GeometricallyConnected L.hom)
      (_ : LocallyOfFiniteType L.hom) (i : L ⟶ G),
      IsMonHom i ∧ IsClosedImmersion i.left ∧ 0 < topologicalKrullDim L.left) ∨
    (∃ H_lead_X : A_Gm K, H_lead_X ≠ 0 ∧ ∀ lam : Kˣ, evLam lam H_lead_X ≠ 0 →
      ∃ ψ_lam : R_U →ₐ[K] PowerSeries K,
        PowerSeries.constantCoeff.comp ψ_lam.toRingHom = ε_U.toRingHom ∧
        let γ := (Spec.map (CommRingCat.ofHom γ_V.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_V
        (Spec.map (CommRingCat.ofHom ((ofPowerSeriesAlgHom K K).comp ψ_lam).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
          ((Spec.map (CommRingCat.ofHom (scaleLaurentSeries lam).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ γ) * γ⁻¹) := by
  let H_Gm := (TauCeti.DiagonalizableGroup.multiplicativeGroupScheme K).X
  have : Smooth H_Gm.hom := gm_smooth K; have : GeometricallyConnected H_Gm.hom := gm_geometricallyConnected K
  let d := minTOrder h.1; let h_gm := mapLaurentSeries (Algebra.ofId K (A_Gm K)) c₀⁻¹ * gmPair γ_V f_diff
  let H_lead_X := h_gm.coeff d
  obtain ⟨hH_ne, ψ_lead, _, hlift⟩ :=
    exists_lead_and_psLift_of_case1 y hy_gen γ_V f_diff num e Φ_diff hΦ_y c₀ hc₀_eq hc₀ h hh0 hh_eq q hq_eq hmin
  let asSpec {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) :
      (Spec (CommRingCat.of B)).asOver (Spec (CommRingCat.of K)) ⟶ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of K)) :=
    (Spec.map (CommRingCat.ofHom f.toRingHom)).asOver (Spec (CommRingCat.of K))
  have hasSpec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
      (f : B →ₐ[K] C) (g : A →ₐ[K] B) : asSpec (f.comp g) = asSpec f ≫ asSpec g := by
    ext1; change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hps_rep : ∀ {E : Type} [Field E] [Algebra K E] (c : Eˣ) (hc : evUnit c H_lead_X ≠ 0),
      ∃ ψ_c : R_U →ₐ[K] PowerSeries E,
        (constantCoeffAlgHom K E).comp ψ_c = (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X (IsUnit.mk0 _ hc)).comp ψ_lead ∧
        asSpec ((ofPowerSeriesAlgHom K E).comp ψ_c) ≫ ι_U =
          (asSpec ((scaleLaurentE (K := K) c).comp γ_V) ≫ ι_V) * (asSpec ((mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V) ≫ ι_V)⁻¹ := by
    intro E _ _ c hc; obtain ⟨hf_ne, ψ_c, hψ_j, hψ_π⟩ := hlift c hc
    refine ⟨ψ_c, hψ_π, ?_⟩; rw [hψ_j]; exact hΦ_mul _ _ hf_ne
  by_cases h1a : ∃ lam : Kˣ, ∃ hlam : evLam lam H_lead_X ≠ 0,
      (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X (IsUnit.mk0 _ hlam)).comp ψ_lead ≠ ε_U
  · left; obtain ⟨lam₀, hlam₀, hne_ε⟩ := h1a
    let W := gmBasicOpen K H_lead_X; have hW : Nonempty W := gmBasicOpen_nonempty hH_ne
    let ψ_over : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X)))) ⟶ (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) :=
      @Over.homMk _ _ _ (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead_X))))) ((Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)))
        (Spec.map (CommRingCat.ofHom (ψ_lead : R_U →+* Localization.Away H_lead_X))) (Spec.map_algHom_comp_map_algebraMap ψ_lead)
    let φ : Over.mk (W.ι ≫ H_Gm.hom) ⟶ G := (gmBasicOpenIso K H_lead_X).hom ≫ ψ_over ≫ ι_U
    have hmul : mulDomainMul H_Gm W ≫ φ = (mulDomainFst H_Gm W ≫ φ) * (mulDomainSnd H_Gm W ≫ φ) := by
      let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂
      let c₁ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 0)) (fun h0 ↦ MvPolynomial.X_ne_zero (0 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
      let c₂ : Eˣ := Units.mk0 (algebraMap A₂ E (MvPolynomial.X 1)) (fun h0 ↦ MvPolynomial.X_ne_zero (1 : Fin 2) (IsFractionRing.injective A₂ E (h0.trans (map_zero _).symm)))
      have hc₁ : evUnit c₁ H_lead_X ≠ 0 := evUnit_ne_zero_of_mvPoly hH_ne c₁ (MvPolynomial.X 0) rfl (MvPolynomial.aeval ![Polynomial.X, 1]) (by simp)
      have hc₂ : evUnit c₂ H_lead_X ≠ 0 := evUnit_ne_zero_of_mvPoly hH_ne c₂ (MvPolynomial.X 1) rfl (MvPolynomial.aeval ![1, Polynomial.X]) (by simp)
      have hc₁₂ : evUnit (c₁ * c₂) H_lead_X ≠ 0 := evUnit_ne_zero_of_mvPoly hH_ne (c₁ * c₂) (MvPolynomial.X 0 * MvPolynomial.X 1)
        (by rw [map_mul, Units.val_mul]; rfl) (MvPolynomial.aeval ![Polynomial.X, 1]) (by simp)
      let p₁ := gmPointOfEval H_lead_X c₁ (IsUnit.mk0 _ hc₁); let p₂ := gmPointOfEval H_lead_X c₂ (IsUnit.mk0 _ hc₂)
      let p₁₂ := gmPointOfEval H_lead_X (c₁ * c₂) (IsUnit.mk0 _ hc₁₂); let Ω := mulDomain H_Gm W; let p_Ω := gmGenericPair H_lead_X hc₁ hc₂ hc₁₂
      have : Smooth (H_Gm ⊗ H_Gm).hom := by rw [Over.tensorObj_hom]; infer_instance
      have : GeometricallyConnected (H_Gm ⊗ H_Gm).hom := by rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
      have : IsIntegral (H_Gm ⊗ H_Gm).left := GeometricallyIntegral.isIntegral_of_subsingleton (H_Gm ⊗ H_Gm).hom
      have : IsReduced (Over.mk (Ω.ι ≫ (H_Gm ⊗ H_Gm).hom)).left := isReduced_of_isOpenImmersion Ω.ι
      have : IsDominant p_Ω.left := gmGenericPair_isDominant H_lead_X hc₁ hc₂ hc₁₂
      ext1; refine ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) p_Ω.left ?_
      rw [← Over.comp_left, ← Over.comp_left]; congr 1
      have hp_lift : p_Ω ≫ openι Ω = lift (p₁ ≫ openι W) (p₂ ≫ openι W) := by apply Over.OverMorphism.ext; exact IsOpenImmersion.lift_fac _ _ _
      have hp1 : p_Ω ≫ mulDomainFst H_Gm W = p₁ := by
        rw [← cancel_mono (openι W), Category.assoc, show mulDomainFst H_Gm W ≫ openι W = openι Ω ≫ fst H_Gm H_Gm by
          ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift, lift_fst]
      have hp2 : p_Ω ≫ mulDomainSnd H_Gm W = p₂ := by
        rw [← cancel_mono (openι W), Category.assoc, show mulDomainSnd H_Gm W ≫ openι W = openι Ω ≫ snd H_Gm H_Gm by
          ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift, lift_snd]
      have hp12 : p_Ω ≫ mulDomainMul H_Gm W = p₁₂ := by
        rw [← cancel_mono (openι W), Category.assoc, show mulDomainMul H_Gm W ≫ openι W = openι Ω ≫ μ[H_Gm] by
          ext1; exact IsOpenImmersion.lift_fac W.ι _ _, ← Category.assoc, hp_lift]
        change (p₁ ≫ openι W) * (p₂ ≫ openι W) = p₁₂ ≫ openι W
        rw [gmPointOfEval_comp_openι, gmPointOfEval_comp_openι, gmPointOfEval_comp_openι, ← map_mul]
      rw [← Category.assoc, hp12, MonObj.comp_mul]; simp_rw [← Category.assoc, hp1, hp2]
      let π₀ := asSpec (constantCoeffAlgHom K E); let j_PS := asSpec (ofPowerSeriesAlgHom K E)
      obtain ⟨ψ₁, hψ₁π, hψ₁j⟩ := hps_rep c₁ hc₁; obtain ⟨ψ₂, hψ₂π, hψ₂j⟩ := hps_rep c₂ hc₂; obtain ⟨ψ₁₂, hψ₁₂π, hψ₁₂j⟩ := hps_rep (c₁ * c₂) hc₁₂
      let P₁ := asSpec ψ₁ ≫ ι_U; let P₂ := asSpec ψ₂ ≫ ι_U; let P₁₂ := asSpec ψ₁₂ ≫ ι_U
      have hP_comp (c : Eˣ) (hc : evUnit c H_lead_X ≠ 0) (ψ_c : R_U →ₐ[K] PowerSeries E)
          (hπ : (constantCoeffAlgHom K E).comp ψ_c = (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X (IsUnit.mk0 _ hc)).comp ψ_lead) :
          π₀ ≫ (asSpec ψ_c ≫ ι_U) = gmPointOfEval H_lead_X c (IsUnit.mk0 _ hc) ≫ φ := by
        rw [← Category.assoc]; dsimp only [φ]
        rw [← Category.assoc, gmPointOfEval_comp_gmBasicOpenIso, ← Category.assoc]; congr 1
        rw [← hasSpec_comp, hπ]; dsimp only [asSpec, ψ_over]; ext1
        change Spec.map _ = Spec.map _ ≫ Spec.map _
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
      have hP_eq : (asSpec (rescalePS K E c₁) ≫ P₂) * P₁ = P₁₂ := by
        have : AlgebraicGeometry.IsReduced ((Spec (CommRingCat.of (PowerSeries E))).asOver (Spec (CommRingCat.of K))).left :=
          inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (PowerSeries E))))
        have : IsDominant j_PS.left := ⟨RingHom.denseRange_comap_of_injective _ HahnSeries.ofPowerSeries_injective⟩
        ext1; refine ext_of_isDominant_of_isSeparated G.hom (by rw [Over.w, Over.w]) j_PS.left ?_
        rw [← Over.comp_left, ← Over.comp_left]; congr 1
        have hj_eval (ψ_c : R_U →ₐ[K] PowerSeries E) : j_PS ≫ (asSpec ψ_c ≫ ι_U) = asSpec ((ofPowerSeriesAlgHom K E).comp ψ_c) ≫ ι_U := by
          rw [← Category.assoc, ← hasSpec_comp]
        rw [MonObj.comp_mul, ← Category.assoc, show j_PS ≫ asSpec (rescalePS K E c₁) = asSpec (scaleE K E c₁) ≫ j_PS by
          rw [← hasSpec_comp, ← hasSpec_comp, ofPowerSeriesAlgHom_comp_rescalePS], Category.assoc]
        dsimp only [P₁, P₂, P₁₂]; rw [hj_eval ψ₂, hj_eval ψ₁, hj_eval ψ₁₂, hψ₂j, hψ₁j, hψ₁₂j, MonObj.comp_mul]
        have hc_inv : (asSpec (scaleE K E c₁) ≫ (asSpec ((mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V) ≫ ι_V)⁻¹) =
            (asSpec ((scaleLaurentE (K := K) c₁).comp γ_V) ≫ ι_V)⁻¹ := by
          refine eq_inv_of_mul_eq_one_right ?_
          have h1 : asSpec (scaleE K E c₁) ≫ (asSpec ((mapLaurentSeries (IsScalarTower.toAlgHom K K E)).comp γ_V) ≫ ι_V) =
              asSpec ((scaleLaurentE (K := K) c₁).comp γ_V) ≫ ι_V := by
            rw [← Category.assoc, ← hasSpec_comp, ← AlgHom.comp_assoc, scaleE_comp_mapId]
          rw [← h1, ← MonObj.comp_mul, mul_inv_cancel]
          change asSpec (scaleE K E c₁) ≫ toUnit _ ≫ η[G] = toUnit _ ≫ η[G]
          rw [← Category.assoc, toUnit_unique (asSpec (scaleE K E c₁) ≫ toUnit _) (toUnit _)]
        have hc_12 : (asSpec (scaleE K E c₁) ≫ (asSpec ((scaleLaurentE (K := K) c₂).comp γ_V) ≫ ι_V)) =
            asSpec ((scaleLaurentE (K := K) (c₁ * c₂)).comp γ_V) ≫ ι_V := by
          rw [← Category.assoc, ← hasSpec_comp, ← AlgHom.comp_assoc, scaleE_comp_scaleLaurentE]
        rw [hc_12, hc_inv, _root_.mul_assoc, inv_mul_cancel_left]
      have hπ := congrArg (π₀ ≫ ·) hP_eq
      rw [MonObj.comp_mul, ← Category.assoc π₀, show π₀ ≫ asSpec (rescalePS K E c₁) = π₀ by
        rw [← hasSpec_comp, constantCoeffAlgHom_comp_rescalePS]] at hπ
      rw [hP_comp c₁ hc₁ ψ₁ hψ₁π, hP_comp c₂ hc₂ ψ₂ hψ₂π, hP_comp (c₁ * c₂) hc₁₂ ψ₁₂ hψ₁₂π, _root_.mul_comm (p₂ ≫ φ)] at hπ
      exact hπ.symm
    have hnonconst : ∃ x y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk (W.ι ≫ H_Gm.hom), x ≫ φ ≠ y ≫ φ := by
      let eUnit : 𝟙_ (Over (Spec (CommRingCat.of K))) ≅ (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) :=
        Over.isoMk (Iso.refl _) (by
          change 𝟙 _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (CommRingCat.of K))
          rw [show algebraMap K K = RingHom.id K from rfl, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp])
      let x₀ : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk (W.ι ≫ H_Gm.hom) :=
        eUnit.hom ≫ gmPointOfEval H_lead_X lam₀ (IsUnit.mk0 _ hlam₀)
      have hx₀_ne : x₀ ≫ φ ≠ η[G] := by
        intro heq; apply hne_ε
        have h1 : x₀ ≫ φ = eUnit.hom ≫ (asSpec ((IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead_X) H_lead_X (IsUnit.mk0 _ hlam₀)).comp ψ_lead) ≫ ι_U) := by
          dsimp only [x₀, φ]; rw [Category.assoc, ← Category.assoc (gmPointOfEval _ _ _), gmPointOfEval_comp_gmBasicOpenIso]; congr 1
          rw [← Category.assoc]; congr 1; ext1; change Spec.map _ ≫ Spec.map _ = Spec.map _
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
        have h2 : η[G] = eUnit.hom ≫ (asSpec ε_U ≫ ι_U) := by
          rw [hε_U, ← Category.assoc, toUnit_unique (eUnit.hom ≫ toUnit _) (toUnit _)]
          change η[G] = 𝟙 _ ≫ η[G]; rw [Category.id_comp]
        rw [h1, h2] at heq
        have heq' := (cancel_mono ι_U).mp ((cancel_epi eUnit.hom).mp heq)
        exact AlgHom.toRingHom_injective (CommRingCat.hom_ext_iff.mp <| Quiver.Hom.op_inj <| Scheme.Spec.map_injective (congrArg Over.Hom.left heq'))
      by_contra hconst; push Not at hconst
      have : Smooth (H_Gm ⊗ H_Gm).hom := by rw [Over.tensorObj_hom]; infer_instance
      have : GeometricallyConnected (H_Gm ⊗ H_Gm).hom := by rw [Over.tensorObj_hom]; exact GeometricallyConnected.comp _ _
      have : IsIntegral (H_Gm ⊗ H_Gm).left := GeometricallyIntegral.isIntegral_of_subsingleton (H_Gm ⊗ H_Gm).hom
      have : LocallyOfFiniteType (H_Gm ⊗ H_Gm).hom := inferInstance
      let Ω := mulDomain H_Gm W
      have open_inter_ne {U V : (H_Gm ⊗ H_Gm).left.Opens} (hU : Nonempty U) (hV : Nonempty V) : Nonempty (U ⊓ V : _) :=
        let ⟨x, _, hxU, hxV⟩ := PreirreducibleSpace.isPreirreducible_univ (X := (H_Gm ⊗ H_Gm).left) U V U.isOpen V.isOpen
          ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hV.some.1, trivial, hV.some.2⟩; ⟨⟨x, hxU, hxV⟩⟩
      have hne_sec (p : H_Gm ⊗ H_Gm ⟶ H_Gm) (s : H_Gm ⟶ H_Gm ⊗ H_Gm) (hs : s ≫ p = 𝟙 H_Gm) : Nonempty ((p.left ⁻¹ᵁ W) : (H_Gm ⊗ H_Gm).left.Opens) :=
        ⟨⟨s.left hW.some.1, by change p.left (s.left _) ∈ W; rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hs]; exact hW.some.2⟩⟩
      have hΩ_ne : Nonempty Ω.toScheme := open_inter_ne
        (open_inter_ne (hne_sec (fst H_Gm H_Gm) (lift (𝟙 H_Gm) (toUnit H_Gm ≫ η[H_Gm])) (by simp))
          (hne_sec (snd H_Gm H_Gm) (lift (toUnit H_Gm ≫ η[H_Gm]) (𝟙 H_Gm)) (by simp)))
        (hne_sec μ[H_Gm] (lift (𝟙 H_Gm) (toUnit H_Gm ≫ η[H_Gm])) (by simp))
      obtain ⟨p, hp, hpm⟩ := IsLocallyClosed.exists_rationalPoint_mem Ω.isOpen.isLocallyClosed (H_Gm ⊗ H_Gm).hom ⟨hΩ_ne.some.1, hΩ_ne.some.2⟩
      have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of K)))).left := by rw [Over.tensorUnit_left]; infer_instance
      let z : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk (Ω.ι ≫ (H_Gm ⊗ H_Gm).hom) :=
        liftToOpen Ω (Over.homMk p hp) fun pt ↦ by rw [Subsingleton.elim pt (IsLocalRing.closedPoint K)]; exact hpm
      have hzz : (z ≫ mulDomainMul H_Gm W) ≫ φ = ((z ≫ mulDomainFst H_Gm W) ≫ φ) * ((z ≫ mulDomainSnd H_Gm W) ≫ φ) := by
        rw [Category.assoc, Category.assoc, Category.assoc, hmul, MonObj.comp_mul]
      rw [hconst (z ≫ mulDomainMul H_Gm W) x₀, hconst (z ≫ mulDomainFst H_Gm W) x₀, hconst (z ≫ mulDomainSnd H_Gm W) x₀] at hzz
      exact hx₀_ne (calc x₀ ≫ φ = (1 : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) * (x₀ ≫ φ) := (_root_.one_mul _).symm
        _ = ((x₀ ≫ φ)⁻¹ * (x₀ ≫ φ)) * (x₀ ≫ φ) := by rw [inv_mul_cancel]
        _ = (x₀ ≫ φ)⁻¹ * ((x₀ ≫ φ) * (x₀ ≫ φ)) := _root_.mul_assoc _ _ _
        _ = (x₀ ≫ φ)⁻¹ * (x₀ ≫ φ) := by rw [← hzz]
        _ = η[G] := inv_mul_cancel (x₀ ≫ φ))
    obtain ⟨⟨φbar, ⟨hmon, hext⟩, _⟩, hnt⟩ := exists_grpHom_extending_open W hW φ hmul
    exact exists_affine_closedSubgroup_of_gm_hom φbar (hnt hnonconst φbar hext)
  · right; push Not at h1a
    refine ⟨H_lead_X, hH_ne, fun lam hlam ↦ ?_⟩
    obtain ⟨ψ_lam, hψ_π, hψ_j⟩ := hps_rep lam hlam
    refine ⟨ψ_lam, congrArg AlgHom.toRingHom (hψ_π.trans (h1a lam hlam)), ?_⟩
    have hc₁ : (scaleLaurentE (K := K) lam).comp γ_V = (scaleLaurentSeries lam).comp γ_V := by
      ext r n; simp [scaleLaurentE_eq_scaleLaurentSeries]
    have hc₂ : (mapLaurentSeries (IsScalarTower.toAlgHom K K K)).comp γ_V = γ_V := by ext r n; simp
    rw [hc₁, hc₂] at hψ_j
    rw [show asSpec ((scaleLaurentSeries lam).comp γ_V) ≫ ι_V = asSpec (scaleLaurentSeries lam) ≫ (asSpec γ_V ≫ ι_V) by
      rw [hasSpec_comp, Category.assoc]] at hψ_j
    exact hψ_j

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
