module

public import Lib.HilbertModularForms.Geometry.DelignePappas.HodgeDeformation
public import Lib.HilbertModularForms.Geometry.DelignePappas.SpecialFiberNormal
import Lib.HilbertModularForms.Geometry.DelignePappas.CyclicTangentMap
import Lib.HilbertModularForms.Geometry.DelignePappas.DPLocalModelTotalNormal
import Lib.HilbertModularForms.Geometry.DelignePappas.FlatLCI
import Lib.HilbertModularForms.Geometry.DelignePappas.UnramifiedEisenstein
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.RingTheory.Smooth.CotangentRank

/-!
# Total-Space Normality and Cyclic/Rapoport Smooth Locus

Proves:
* `isNormalScheme_DPLocalModel`: total space `DPLocalModel F p` over `Spec ℤ_[p]` is normal;
* `flat_and_isNormalScheme_of_DPLocalModel`: transfer of flatness, Cohen–Macaulayness, and
  normality from `DPLocalModel F p` across any local-model diagram;
* `mem_dpSpecialFiberSmoothLocus_of_cyclic_quotient`: every point whose tautological quotient is
  cyclic (free of rank `1`) over `κ(x) ⊗ 𝓞 F` lies in the smooth (Rapoport) locus.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct Polynomial
open TauCeti TauCeti.AlgebraicGeometry NumberField

namespace Lib.HilbertModularForms.Geometry.DelignePappas

private theorem algebra_frobenius_of_pi_adjoinRoot {L ι : Type} [Field L] [Fintype ι]
    (e : ι → ℕ) (he : ∀ i, 0 < e i)
    {A : Type} [CommRing A] [Algebra L A]
    (eqv : A ≃ₐ[L] ∀ i : ι, AdjoinRoot (Polynomial.X ^ e i : Polynomial L)) :
    ∃ φ : A ≃ₗ[L] Module.Dual L A, ∀ a b c, φ (a * b) c = φ b (a * c) := by
  classical
  let R : ι → Type := fun i ↦ AdjoinRoot (Polynomial.X ^ e i : Polynomial L)
  have hR (i : ι) : ∃ φ : R i ≃ₗ[L] Module.Dual L (R i), ∀ a b c, φ (a * b) c = φ b (a * c) :=
    adjoinRoot_X_pow_frobenius L (e i) (he i)
  choose φ hφ using hR
  let toDual : (∀ i, R i) →ₗ[L] Module.Dual L (∀ i, R i) :=
    { toFun f :=
        { toFun g := ∑ i, φ i (f i) (g i)
          map_add' x y := by simp [Finset.sum_add_distrib]
          map_smul' c x := by simp [Finset.mul_sum] }
      map_add' x y := by ext g; simp [Finset.sum_add_distrib]
      map_smul' c x := by ext g; simp [Finset.mul_sum] }
  have hbij : Function.Bijective toDual := by
    let invFun : Module.Dual L (∀ i, R i) → (∀ i, R i) := fun ψ i ↦
      (φ i).symm (ψ.comp (LinearMap.single L R i))
    refine Function.bijective_iff_has_inverse.mpr ⟨invFun, fun f ↦ ?_, fun ψ ↦ ?_⟩
    · ext i
      have hsingle (j : ι) : (toDual f).comp (LinearMap.single L R j) = φ j (f j) := by
        ext r
        change (∑ k, φ k (f k) (Pi.single j r k)) = φ j (f j) r
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
        simp
      dsimp [invFun]; rw [hsingle, LinearEquiv.symm_apply_apply]
    · refine LinearMap.ext fun g ↦ ?_
      dsimp [toDual, invFun]
      have hsum : g = ∑ i : ι, LinearMap.single L R i (g i) := (Finset.univ_sum_single g).symm
      conv_rhs => rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp
  let ePi := LinearEquiv.ofBijective toDual hbij
  let eA : A ≃ₗ[L] Module.Dual L A :=
    { toFun a := (ePi (eqv a)).comp eqv.toLinearMap
      invFun ψ := eqv.symm (ePi.symm (ψ.comp eqv.symm.toLinearMap))
      left_inv a := by
        dsimp only
        have hcomp : (ePi (eqv a) ∘ₗ eqv.toLinearMap) ∘ₗ eqv.symm.toLinearMap = ePi (eqv a) := by
          ext x; simp
        rw [hcomp, LinearEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
      right_inv ψ := by
        refine LinearMap.ext fun x ↦ ?_
        dsimp only
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply]
        rw [AlgEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; simp
      map_add' x y := by ext a; simp
      map_smul' c x := by ext a; simp }
  refine ⟨eA, fun a b c ↦ ?_⟩
  change ePi (eqv (a * b)) (eqv c) = ePi (eqv b) (eqv (a * c))
  simp only [map_mul]
  change ∑ i, φ i (eqv a i * eqv b i) (eqv c i) = ∑ i, φ i (eqv b i) (eqv a i * eqv c i)
  exact Finset.sum_congr rfl fun i _ ↦ hφ i _ _ _

private theorem exists_common_field {k K₁ K₂ : Type} [Field k] [Field K₁] [Algebra k K₁]
    [Field K₂] [Algebra k K₂] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K₁ L)
      (_ : IsScalarTower k K₁ L), Nonempty (K₂ →ₐ[k] L) := by
  have : Nontrivial (K₁ ⊗[k] K₂) := inferInstance
  obtain ⟨mL, hmL⟩ := Ideal.exists_maximal (K₁ ⊗[k] K₂)
  let L := (K₁ ⊗[k] K₂) ⧸ mL
  let _ : Field L := Ideal.Quotient.field mL
  let f₂ : K₂ →ₐ[k] L :=
    (Ideal.Quotient.mkₐ k mL).comp (Algebra.TensorProduct.includeRight.restrictScalars k)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, ⟨f₂⟩⟩

private theorem exists_frobenius_splitting (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra (ZMod p) L) (_ : Algebra K L)
      (_ : IsScalarTower (ZMod p) K L) (A : Type) (_ : CommRing A) (_ : Algebra L A)
      (_ : (L ⊗[ZMod p] (ZMod p ⊗[ℤ] 𝓞 F)) ≃ₐ[L] A)
      (φA : A ≃ₗ[L] Module.Dual L A), ∀ a b c, φA (a * b) c = φA b (a * c) := by
  classical
  let k := ZMod p
  let A₀ := k ⊗[ℤ] 𝓞 F
  obtain ⟨W, _, _, _, _, _, _, _, ιW, _, E, ⟨eW⟩, _⟩ :=
    exists_unramified_eisenstein_splitting F p
  let kW := IsLocalRing.ResidueField W
  have hp_mem : (p : W) ∈ IsLocalRing.maximalIdeal W := by
    have hp_p : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      have hm : IsLocalRing.maximalIdeal ℤ_[p] = Ideal.span {(p : ℤ_[p])} :=
        (IsLocalRing.eq_maximalIdeal (((Ideal.span_singleton_prime
          (PadicInt.irreducible_p (p := p)).ne_zero).mpr
          (PadicInt.prime_p (p := p))).isMaximal
          (Ideal.span_singleton_eq_bot.not.mpr (PadicInt.irreducible_p (p := p)).ne_zero))).symm
      rw [hm]; exact Ideal.subset_span rfl
    have hne : (IsLocalRing.maximalIdeal ℤ_[p]).map (algebraMap ℤ_[p] W) ≠ ⊤ := by
      intro htop
      have hcom := Ideal.comap_map_eq_self_of_faithfullyFlat (A := ℤ_[p]) (B := W)
        (IsLocalRing.maximalIdeal ℤ_[p])
      rw [htop, Ideal.comap_top] at hcom
      exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top hcom.symm
    simpa using IsLocalRing.le_maximalIdeal hne (Ideal.mem_map_of_mem (algebraMap ℤ_[p] W) hp_p)
  have hp0 : (p : kW) = 0 := by
    change (algebraMap W kW) (p : W) = 0
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]; exact hp_mem
  have hrc : ringChar kW = p := by
    refine ((Nat.dvd_prime Fact.out).mp (ringChar.dvd hp0)).resolve_left fun h1 ↦ ?_
    exact one_ne_zero (by rw [← Nat.cast_one, ← h1, ringChar.Nat.cast_ringChar] : (1 : kW) = 0)
  have hchar_kW : CharP kW p := ringChar.of_eq hrc
  let _ : Algebra k kW := (ZMod.castHom (dvd_refl p) kW).toAlgebra
  obtain ⟨L, _, _, _, _, ⟨toL_kW⟩⟩ := exists_common_field (k := k) (K₁ := K) (K₂ := kW)
  let _ : Algebra kW L := toL_kW.toRingHom.toAlgebra
  let _ : IsScalarTower k kW L := IsScalarTower.of_algebraMap_eq fun r ↦ (toL_kW.commutes r).symm
  let _ : Algebra W L := ((algebraMap kW L).comp (algebraMap W kW)).toAlgebra
  let _ : IsScalarTower W kW L := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower ℤ W L := IsScalarTower.of_algebraMap_eq fun z ↦ by simp [map_intCast]
  have _ : IsScalarTower ℤ k L := IsScalarTower.of_algebraMap_eq fun z ↦ by simp [map_intCast]
  let A := ∀ i : ιW, AdjoinRoot (Polynomial.X ^ (E i).poly.natDegree : Polynomial L)
  have hEmap (i : ιW) : (E i).poly.map (algebraMap W L) =
      Polynomial.X ^ (E i).poly.natDegree := by
    rw [IsScalarTower.algebraMap_eq W kW L]
    have hEk : (E i).poly.map (algebraMap W kW) = Polynomial.X ^ (E i).poly.natDegree := by
      ext j
      rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
      split_ifs with hji
      · rw [hji]; change (algebraMap W kW) (E i).poly.leadingCoeff = 1
        rw [(E i).monic.leadingCoeff, map_one]
      · rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [← RingHom.mem_ker, IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue]
          exact (E i).eisenstein.mem hlt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]
    rw [← Polynomial.map_map, hEk, Polynomial.map_pow, Polynomial.map_X]
  let eL1 : (L ⊗[k] A₀) ≃ₐ[L] L ⊗[W] (W ⊗[ℤ] 𝓞 F) :=
    (Algebra.TensorProduct.cancelBaseChange ℤ k L L (𝓞 F)).trans
      (Algebra.TensorProduct.cancelBaseChange ℤ W L L (𝓞 F)).symm
  let eL2 : L ⊗[W] (W ⊗[ℤ] 𝓞 F) ≃ₐ[L] L ⊗[W] (∀ i : ιW, AdjoinRoot (E i).poly) :=
    Algebra.TensorProduct.congr AlgEquiv.refl eW
  let eL3 : L ⊗[W] (∀ i : ιW, AdjoinRoot (E i).poly) ≃ₐ[L]
      ∀ i : ιW, L ⊗[W] AdjoinRoot (E i).poly :=
    Algebra.TensorProduct.piRight W L L (fun i ↦ AdjoinRoot (E i).poly)
  let hsub (i : ιW) : AdjoinRoot ((E i).poly.map (algebraMap W L)) ≃ₐ[L]
      AdjoinRoot (Polynomial.X ^ (E i).poly.natDegree : Polynomial L) :=
    AlgEquiv.ofAlgHom
      (AdjoinRoot.liftAlgHom _ (Algebra.ofId L _) (AdjoinRoot.root _) (by
        rw [hEmap i]; exact AdjoinRoot.eval₂_root _))
      (AdjoinRoot.liftAlgHom _ (Algebra.ofId L _) (AdjoinRoot.root _) (by
        rw [← hEmap i]; exact AdjoinRoot.eval₂_root _))
      (AdjoinRoot.algHom_ext (by simp))
      (AdjoinRoot.algHom_ext (by simp))
  let eL4 : (∀ i : ιW, L ⊗[W] AdjoinRoot (E i).poly) ≃ₐ[L] A :=
    AlgEquiv.piCongrRight fun i ↦
      ((algEquiv_tensor_adjoinRoot (R' := L) (E i).poly).some).trans (hsub i)
  let eA : (L ⊗[k] A₀) ≃ₐ[L] A := eL1.trans (eL2.trans (eL3.trans eL4))
  obtain ⟨φA, hφA⟩ := algebra_frobenius_of_pi_adjoinRoot (fun i : ιW ↦ (E i).poly.natDegree)
    (fun i ↦ (E i).pos_deg) (AlgEquiv.refl : A ≃ₐ[L] A)
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, A, inferInstance,
    inferInstance, eA, φA, hφA⟩

/-- **Main Normality Theorem (Total Space).** For every totally real number field `F` and every
prime `p` (including `p = 2` and `p ∣ d_F`), the Deligne–Pappas local model `DPLocalModel F p`
over `Spec ℤ_[p]` is a normal scheme. -/
theorem isNormalScheme_DPLocalModel (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] :
    IsNormalScheme (DPLocalModel F p) :=
  isNormalScheme_DPLocalModel_aux F p

/-- Any locally Noetherian scheme `M` over `Spec ℤ_[p]` admitting a local-model diagram to
`DPLocalModel F p` is flat over `Spec ℤ_[p]`, Cohen–Macaulay, and normal. -/
theorem flat_and_isNormalScheme_of_DPLocalModel {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {M : Scheme.{0}} [IsLocallyNoetherian M]
    (D : LocalModelDiagram M (DPLocalModel F p) (Spec (.of ℤ_[p])))
    (hL : D.localModelToBase = DPLocalModelToSpec F p) :
    Flat D.toBase ∧ M.IsCohenMacaulay ∧ IsNormalScheme M := by
  have : Flat D.localModelToBase := by rw [hL]; exact flat_DPLocalModel F p
  have : (DPLocalModel F p).IsCohenMacaulay := isCohenMacaulay_DPLocalModel F p
  have : IsNormalScheme (DPLocalModel F p) := isNormalScheme_DPLocalModel F p
  exact ⟨flat_toBase_of_flat_localModel D, isCohenMacaulay_of_localModel D,
    isNormalScheme_of_localModel D⟩

/-- Every point of `DPLocalModelSpecialFiber F p` whose tautological quotient over `κ(x)` is
cyclic (free of rank `1`) over `κ(x) ⊗[ℤ] 𝓞 F` (the Rapoport / ordinary condition) lies in
`dpSpecialFiberSmoothLocus F p`. -/
theorem mem_dpSpecialFiberSmoothLocus_of_cyclic_quotient (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : DPLocalModelSpecialFiber F p)
    (hcyc : ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K)
      (N : Module.Grassmannian K
        (K ⊗[ZMod p] ((ZMod p ⊗[ℤ] 𝓞 F) × Module.Dual (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F)))
        (Module.finrank ℚ F))
      (h : Spec (.of K) ⟶ DPLocalModelSpecialFiber F p),
      h ≫ (dpLocalModelIdeal (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)).subschemeι =
        Module.Grassmannian.toSchemeHom N ∧
      x ∈ Set.range h ∧
      ∃ q : (K ⊗[ZMod p] ((ZMod p ⊗[ℤ] 𝓞 F) × Module.Dual (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F))) ⧸
          N.toSubmodule,
        Submodule.span K (Set.range fun a : ZMod p ⊗[ℤ] 𝓞 F ↦
          Submodule.Quotient.mk (p := N.toSubmodule)
            ((algActionEnd (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) a).baseChange K (Quotient.out q))) = ⊤) :
    x ∈ dpSpecialFiberSmoothLocus F p := by
  classical
  obtain ⟨K, _, _, N, h, hh, ⟨y, rfl⟩, q₀, hq₀⟩ := hcyc
  let k := ZMod p
  let A₀ := k ⊗[ℤ] 𝓞 F
  let V₀ := A₀ × Module.Dual k A₀
  let g := Module.finrank ℚ F
  let f₀ := DPLocalModelSpecialFiberToSpec F p
  have : SyntomicOfRelativeDimension g f₀ := syntomic_DPLocalModelSpecialFiber F p
  have : LocallyOfFinitePresentation f₀ := inferInstance
  obtain ⟨V, hyV, eV, hstd⟩ :=
    SyntomicOfRelativeDimension.exists_isStandardSyntomicOfRelativeDimension_appLE_top g f₀ (h y)
  let S := Γ(DPLocalModelSpecialFiber F p, V.val)
  let φ0 := (Scheme.ΓSpecIso (.of k)).inv ≫ f₀.appLE ⊤ V.val le_top
  let _ : Algebra k S := φ0.hom.toAlgebra
  have hstd' : TauCeti.IsStandardSyntomicOfRelativeDimension g φ0.hom :=
    ((TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso g).cancel_left_isIso
      (Scheme.ΓSpecIso (.of k)).inv (f₀.appLE ⊤ V.val eV)).mpr hstd
  have hstdA : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension g k S :=
    (TauCeti.isStandardSyntomicOfRelativeDimension_iff g φ0.hom).mp hstd'
  obtain ⟨ιP, σP, _, _, P, hPcard⟩ := hstdA.exists_presentation
  have : Algebra.FinitePresentation k S := P.finitePresentation_of_isFinite
  have : Algebra.FiniteType k S := inferInstance
  have hrange : Set.range h ⊆ Set.range V.property.fromSpec := by
    rw [V.property.range_fromSpec]
    rintro _ ⟨z, rfl⟩
    have hzy : z = y := PrimeSpectrum.ext
      (((Ideal.eq_bot_or_top z.asIdeal).resolve_right z.isPrime.ne_top).trans
        ((Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isPrime.ne_top).symm)
    rwa [hzy]
  have : IsOpenImmersion V.property.fromSpec := V.property.isOpenImmersion_fromSpec
  let hS := IsOpenImmersion.lift V.property.fromSpec h hrange
  have hhS : hS ≫ V.property.fromSpec = h := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φKr, hφKr⟩ := Spec.map_surjective hS
  have hf : Spec.map (CommRingCat.ofHom (algebraMap k S)) = V.property.fromSpec ≫ f₀ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
    exact (V.property.fromSpec_comp_eq_SpecMap f₀).symm
  have h_algK : φKr.hom.comp (algebraMap k S) = algebraMap k K := by
    have htot : Spec.map (CommRingCat.ofHom (φKr.hom.comp (algebraMap k S))) =
        Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_hom, hφKr, hf,
        ← Category.assoc, hhS]
      change (h ≫ (dpLocalModelIdeal (ZMod p) (ZMod p ⊗[ℤ] 𝓞 F) (Module.finrank ℚ F)).subschemeι) ≫
          Module.Grassmannian.toSpec (ZMod p) _ (Module.finrank ℚ F) =
        Spec.map (CommRingCat.ofHom (algebraMap k K))
      rw [hh, Module.Grassmannian.toSchemeHom_toSpec]
    exact congrArg CommRingCat.Hom.hom (Opposite.op_injective (Scheme.Spec.map_injective htot))
  let φK : S →ₐ[k] K := { φKr.hom with commutes' r := congrArg (fun f : k →+* K ↦ f r) h_algK }
  let _ : Algebra S K := φK.toRingHom.toAlgebra
  let q := (V.property.primeIdealOf ⟨h y, hyV⟩).asIdeal
  have hq_ker : q = RingHom.ker φK.toRingHom := by
    have h1 : V.property.fromSpec (V.property.primeIdealOf ⟨h y, hyV⟩) =
        V.property.fromSpec (Spec.map (CommRingCat.ofHom (φK : S →+* K)) y) := by
      rw [V.property.fromSpec_primeIdealOf ⟨h y, hyV⟩]
      change h y = (Spec.map φKr ≫ V.property.fromSpec) y; rw [hφKr, hhS]
    have h2 : V.property.primeIdealOf ⟨h y, hyV⟩ = Spec.map (CommRingCat.ofHom (φK : S →+* K)) y :=
      V.property.isOpenImmersion_fromSpec.base_open.injective h1
    have h3 : q = Ideal.comap (φK : S →+* K) y.asIdeal := congrArg PrimeSpectrum.asIdeal h2
    rw [(Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isPrime.ne_top,
      ← RingHom.ker_eq_comap_bot] at h3
    exact h3
  change h y ∈ f₀.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus_iff_isSmoothAt f₀ hyV]
  refine P.isSmoothAt_of_not_fittingIdeal_le (n := g) (by omega) q fun hfit ↦ ?_
  have hfit_bot : (fittingIdeal S Ω[S⁄k] g).map φK.toRingHom = ⊥ :=
    le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr (hfit.trans (by rw [hq_ker, RingHom.ker_eq_comap_bot])))
  have : Module.Finite S Ω[S⁄k] := inferInstance
  have hgt : g < Module.finrank K (K ⊗[S] Ω[S⁄k]) :=
    (TauCeti.fittingIdeal_map_eq_bot_iff_lt_finrank (R := S) (M := Ω[S⁄k]) K g).mp hfit_bot
  obtain ⟨L, _, _, _, _, A, _, _, eA, φA, hφA⟩ := exists_frobenius_splitting F p K
  have hA₀_dim : Module.finrank k A₀ = g := by
    have : Module.Free ℤ (𝓞 F) := Module.Free.of_basis (NumberField.RingOfIntegers.basis F)
    have hfr : Module.finrank ℤ (𝓞 F) = g := NumberField.RingOfIntegers.rank F
    have hb := (NumberField.RingOfIntegers.basis F).baseChange k
    rw [Module.finrank_eq_card_basis hb,
      ← Module.finrank_eq_card_basis (NumberField.RingOfIntegers.basis F), hfr]
  let φL : S →ₐ[k] L := (IsScalarTower.toAlgHom k K L).comp φK
  let NL := Module.Grassmannian.map (IsScalarTower.toAlgHom k K L) N
  have hNL_hom : Spec.map (CommRingCat.ofHom (φL : S →+* L)) ≫
        V.property.fromSpec ≫ (dpLocalModelIdeal k A₀ g).subschemeι =
      Module.Grassmannian.toSchemeHom NL := by
    have hhom : CommRingCat.ofHom (φL : S →+* L) = φKr ≫ CommRingCat.ofHom (algebraMap K L) :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    have h1 : hS ≫ V.property.fromSpec ≫ (dpLocalModelIdeal k A₀ g).subschemeι = N.toSchemeHom := by
      erw [← Category.assoc, hhS]; exact hh
    rw [hhom, Spec.map_comp_assoc, hφKr, h1, Module.Grassmannian.toSchemeHom_map]; rfl
  have hNL_ker : dpLocalModelIdeal k A₀ g ≤ (Module.Grassmannian.toSchemeHom NL).ker := by
    rw [← hNL_hom]
    exact (Scheme.IdealSheafData.ker_subschemeι _).ge.trans
      ((Scheme.Hom.le_ker_comp _ _).trans (Scheme.Hom.le_ker_comp _ _))
  have hNL_iso_stab := (dpLocalModelIdeal_le_ker_iff NL).mp hNL_ker
  have hNL_stab : ∀ a : A₀, NL.toSubmodule ∈
      Module.End.invtSubmodule ((algActionEnd k A₀ a).baseChange L) := hNL_iso_stab.2
  have hNL_iso : NL.toSubmodule ≤
      ((canonicalSymplecticForm k A₀).baseChange L).orthogonal NL.toSubmodule := hNL_iso_stab.1
  have hqL : ∃ qL : (L ⊗[k] V₀) ⧸ NL.toSubmodule,
      Submodule.span L (Set.range fun a : A₀ ↦ Submodule.Quotient.mk (p := NL.toSubmodule)
        ((algActionEnd k A₀ a).baseChange L (Quotient.out qL))) = ⊤ := by
    let fKL := IsScalarTower.toAlgHom k K L
    let fM : (K ⊗[k] V₀) →ₗ[k] (L ⊗[k] V₀) := fKL.toLinearMap.rTensor V₀
    let qL : (L ⊗[k] V₀) ⧸ NL.toSubmodule := Submodule.Quotient.mk (fM (Quotient.out q₀))
    let S₀ := Submodule.span L (Set.range fun a : A₀ ↦ Submodule.Quotient.mk (p := NL.toSubmodule)
      ((algActionEnd k A₀ a).baseChange L (Quotient.out qL)))
    have hact_fM (a : A₀) (v : K ⊗[k] V₀) :
        (algActionEnd k A₀ a).baseChange L (fM v) = fM ((algActionEnd k A₀ a).baseChange K v) := by
      induction v using TensorProduct.inductionOn with
      | tmul c w => rfl
      | add _ _ hx hy => simp [map_add, hx, hy]
    have hqL_mk (a : A₀) :
        Submodule.Quotient.mk (p := NL.toSubmodule) ((algActionEnd k A₀ a).baseChange L (Quotient.out qL)) =
          Submodule.Quotient.mk (fM ((algActionEnd k A₀ a).baseChange K (Quotient.out q₀))) := by
      rw [← hact_fM, Submodule.Quotient.eq, ← map_sub]
      refine hNL_stab a ?_
      rw [← Submodule.Quotient.eq]; exact Quotient.out_eq qL
    let fM_K : (K ⊗[k] V₀) →ₛₗ[algebraMap K L] (L ⊗[k] V₀) :=
      { toFun := fM
        map_add' := fM.map_add
        map_smul' c v := by
          induction v using TensorProduct.inductionOn with
          | tmul x w =>
            change fM ((c * x) ⊗ₜ[k] w) = (algebraMap K L c) • fM (x ⊗ₜ[k] w)
            rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
              IsScalarTower.coe_toAlgHom', map_mul, TensorProduct.smul_tmul', smul_eq_mul]; rfl
          | add _ _ hx hy => simp only [smul_add, map_add, hx, hy] }
    let πQ : ((K ⊗[k] V₀) ⧸ N.toSubmodule) →ₛₗ[algebraMap K L] ((L ⊗[k] V₀) ⧸ NL.toSubmodule) :=
      N.toSubmodule.mapQ NL.toSubmodule fM_K
        fun v hv ↦ Module.Grassmannian.rTensor_mem_map fKL hv
    have hπQ_mem (v : K ⊗[k] V₀) : Submodule.Quotient.mk (p := NL.toSubmodule) (fM v) ∈ S₀ := by
      have hv_top : Submodule.Quotient.mk (p := N.toSubmodule) v ∈ Submodule.span K (Set.range fun a : A₀ ↦
          Submodule.Quotient.mk (p := N.toSubmodule) ((algActionEnd k A₀ a).baseChange K (Quotient.out q₀))) := by
        rw [hq₀]; trivial
      change πQ (Submodule.Quotient.mk v) ∈ S₀
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
        rw [map_add]; exact S₀.add_mem ha hb) (fun c _ _ ha ↦ by
        rw [πQ.map_smulₛₗ]; exact S₀.smul_mem _ ha) hv_top
      rintro _ ⟨a, rfl⟩
      change Submodule.Quotient.mk (p := NL.toSubmodule)
        (fM ((algActionEnd k A₀ a).baseChange K (Quotient.out q₀))) ∈ S₀
      rw [← hqL_mk a]; exact Submodule.subset_span ⟨a, rfl⟩
    have hS₀_all : ∀ w : L ⊗[k] V₀, Submodule.Quotient.mk (p := NL.toSubmodule) w ∈ S₀ := by
      intro w
      induction w using TensorProduct.inductionOn with
      | tmul l v₀ =>
        have hl : l ⊗ₜ[k] v₀ = l • fM (1 ⊗ₜ[k] v₀) := by
          rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
            TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hl, Submodule.Quotient.mk_smul]; exact S₀.smul_mem l (hπQ_mem (1 ⊗ₜ[k] v₀))
      | add _ _ hx hy => rw [Submodule.Quotient.mk_add]; exact S₀.add_mem hx hy
    refine ⟨qL, eq_top_iff.mpr fun q _ ↦ ?_⟩
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact hS₀_all w
  obtain ⟨qL, hqL⟩ := hqL
  have hfin_maps := finrank_algEquiv_maps_le eA g hA₀_dim φA hφA NL hNL_iso hNL_stab qL hqL
  have hfin_der := finrank_derivation_le_equivariantMaps F p φL V.property.fromSpec
    hf.symm inferInstance NL hNL_hom hNL_stab
  have hfin_K_eq := finrank_tensor_kaehler_eq_derivation φK φL rfl
  dsimp only [k, g] at hfin_maps hfin_der hfin_K_eq hA₀_dim hgt
  omega

end Lib.HilbertModularForms.Geometry.DelignePappas
