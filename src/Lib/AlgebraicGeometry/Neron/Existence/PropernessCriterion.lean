module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Chow
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
import TauCeti.AlgebraicGeometry.Scheme.SectionsBaseChange
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Properness Criterion over a DVR via Chow's Lemma and Cohomology (BLR §7.4 / EGA III)

Proves that a smooth, separated, finite-type scheme `X ⟶ Spec R` over a discrete valuation ring
`R` whose generic fibre `X_K` is proper and geometrically connected and whose special fibre `X_s`
is proper and nonempty is itself **proper** over `Spec R`, and hence any smooth separated
finite-type `R`-group scheme whose fibres are proper and geometrically connected is an
`AbelianScheme (Spec (.of R))`.

The proof combines:
1. `isIntegral_of_smooth_of_geometricallyConnected_genericFiber_dvr`: flatness + smoothness +
   geometrically connected generic fibre ⇒ `X` is integral.
2. `connectedSpace_specialFiber_of_isProjectiveOver_dvr`: Zariski connectedness of the special
   fibre of an integral projective `R`-scheme with `Γ(X_K, 𝒪) = K`, proved via
   `finite_cohomology_of_isProjectiveOver` (for `H⁰` and `H¹`) and `cohomologyδ_naturality` on
   `0 → 𝒪 —(πⁿ)→ 𝒪 → 𝒪/πⁿ → 0`.
3. `isProper_of_proper_fibers_dvr`: Chow's lemma (`exists_chowModification_of_finite_irreducibleComponents`)
   gives a proper surjective modification `p : Y ⟶ X` immersing into `ℙ^N_R`; its projective
   closure `Ȳ` has `Y_K = Ȳ_K` and `Y_s` clopen nonempty in the connected `Ȳ_s`, forcing `Y = Ȳ`
   proper and hence `X` proper.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section PropernessDVR

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private lemma isIntegral_of_smooth_of_connectedSpace_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [ConnectedSpace X] : IsIntegral X := by
  have hloc : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsIntegral V.toScheme := fun x ↦ by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    let φ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top; let _ : Algebra k Γ(X, U) := φ.hom.toAlgebra
    have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp <| (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
    let p := hU.primeIdealOf ⟨x, hxU⟩; obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    let _ := Ideal.Quotient.field m; have : Module.Finite k (Γ(X, U) ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _; have : Algebra.IsIntegral k (Γ(X, U) ⧸ m) := .of_finite k _
    let e : k ≃+* (Γ(X, U) ⧸ m) := .ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k))
    let ψ : Γ(X, U) →+* k := e.symm.toRingHom.comp (Ideal.Quotient.mk m); let y : Spec (.of k) ⟶ X := Spec.map (CommRingCat.ofHom ψ) ≫ hU.fromSpec
    have hy : y ≫ f = 𝟙 _ := by
      rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top,
        Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, show φ ≫ CommRingCat.ofHom ψ = 𝟙 _ by ext c; exact e.symm_apply_apply c, Spec.map_id]
    obtain ⟨V, -, hVint, -, -, y₀, -, -, hy₀, -⟩ := Smooth.exists_etale_chart_of_section f y hy
    have hq : Spec.map (CommRingCat.ofHom ψ) default = ⟨m, hm.isPrime⟩ := PrimeSpectrum.ext <| by
      rw [Spec.map_apply, CommRingCat.hom_ofHom]; exact (congrArg (Ideal.comap ψ) ((congrArg PrimeSpectrum.asIdeal
        (Subsingleton.elim (default : Spec (.of k)) (closedPoint k))).trans (maximalIdeal_eq_bot (R := k)))).trans ((RingHom.ker_eq_comap_bot ψ).symm.trans ((RingHom.ker_comp_of_injective _ e.symm.injective).trans Ideal.mk_ker))
    have hspec : x ⤳ y default := by
      have h1 := ((PrimeSpectrum.le_iff_specializes p ⟨m, hm.isPrime⟩).mp hpm).map hU.fromSpec.continuous; rwa [hU.fromSpec_primeIdealOf ⟨x, hxU⟩, ← hq, ← Scheme.Hom.comp_apply] at h1
    exact ⟨V, hspec.mem_open V.isOpen (by rw [← hy₀, Scheme.Hom.comp_apply]; exact (Scheme.Opens.range_ι V).le ⟨_, rfl⟩), hVint⟩
  choose V hxV hVint using hloc
  have : IsReduced X := @IsReduced.of_openCover X (X.openCoverOfIsOpenCover V (top_le_iff.mp fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxV x⟩)) fun x ↦ show IsReduced (V x).toScheme from let _ := hVint x; inferInstance
  have : IrreducibleSpace X :=
    { isPreirreducible_univ := fun U₁ U₂ hU₁ hU₂ h₁ ⟨x, _, hx⟩ ↦ by
        have hcl : IsClopen (closure U₁) := ⟨isClosed_closure, isOpen_iff_forall_mem_open.mpr fun a ha ↦ ⟨V a, fun z hz ↦ mem_closure_iff.mpr fun W hW hzW ↦ by
          obtain ⟨w, hwV, hwU⟩ := mem_closure_iff.mp ha _ (V a).isOpen (hxV a); have := hVint a
          obtain ⟨⟨u, _⟩, -, huW, huU⟩ := PreirreducibleSpace.isPreirreducible_univ (X := (V a).toScheme) ((V a).ι ⁻¹' W) ((V a).ι ⁻¹' U₁)
            (hW.preimage (V a).ι.continuous) (hU₁.preimage (V a).ι.continuous) ⟨⟨z, hz⟩, trivial, hzW⟩ ⟨⟨w, hwV⟩, trivial, hwU⟩
          exact ⟨u, huW, huU⟩, (V a).isOpen, hxV a⟩⟩
        obtain ⟨y, hy₂, hy₁⟩ := mem_closure_iff.mp ((hcl.eq_univ (Set.Nonempty.mono subset_closure ⟨_, h₁.choose_spec.2⟩)).symm ▸ trivial : x ∈ closure U₁) U₂ hU₂ hx
        exact ⟨y, trivial, hy₁, hy₂⟩
      toNonempty := inferInstance }
  exact isIntegral_of_irreducibleSpace_of_isReduced X

private lemma geometricallyIntegral_of_smooth_of_geometricallyConnected {X Y : Scheme.{u}}
    (f : X ⟶ Y) [Smooth f] [GeometricallyConnected f] : GeometricallyIntegral f :=
  ⟨fun L _ _ Z _ snd H ↦ by
    have : Smooth snd := MorphismProperty.of_isPullback H inferInstance; have : GeometricallyConnected snd := MorphismProperty.of_isPullback H inferInstance
    let g := Spec.algebraMap L (AlgebraicClosure L); have : ConnectedSpace (pullback snd g : Scheme.{u}) := GeometricallyConnected.geometrically_connectedSpace g _ _ (.of_hasPullback snd g)
    have : IsIntegral (pullback snd g : Scheme.{u}) := isIntegral_of_smooth_of_connectedSpace_algClosed (pullback.snd snd g)
    have : IsDominant g := ⟨(show Function.Surjective g from fun _ ↦ ⟨default, Subsingleton.elim _ _⟩).denseRange⟩; have : IsSchemeTheoreticallyDominant g := .of_isDominant g
    have : IsReduced Z := IsSchemeTheoreticallyDominant.isReduced (pullback.fst snd g); have : IrreducibleSpace Z := (pullback.fst snd g).irreducibleSpace_of_isDominant
    exact isIntegral_of_irreducibleSpace_of_isReduced Z⟩

/-- A smooth `R`-scheme over a DVR `R` whose generic fibre is geometrically connected and nonempty
is integral. -/
theorem isIntegral_of_smooth_of_geometricallyConnected_genericFiber_dvr
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f]
    [GeometricallyConnected (TauCeti.genericFiber R K f).hom]
    [Nonempty (TauCeti.genericFiber R K f).left] :
    IsIntegral X := by
  have : Smooth (TauCeti.genericFiber R K f).hom := by rw [TauCeti.genericFiber_hom]; infer_instance
  have : GeometricallyIntegral (TauCeti.genericFiber R K f).hom := geometricallyIntegral_of_smooth_of_geometricallyConnected _
  have : IsIntegral (TauCeti.genericFiber R K f).left := GeometricallyIntegral.isIntegral_of_subsingleton (TauCeti.genericFiber R K f).hom
  have : IsDominant (Spec.algebraMap R K) := ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_of_subset (closure_minimal
    (Set.singleton_subset_iff.mpr (subset_closure ⟨closedPoint K, (genericPoint_spec_eq_specAlgebraMap R K).symm⟩)) isClosed_closure) (genericPoint_spec (Spec (.of R))))⟩
  have : IsSchemeTheoreticallyDominant (Spec.algebraMap R K) := .of_isDominant _; have : IsReduced X := IsSchemeTheoreticallyDominant.isReduced (TauCeti.genericFiberι R K f)
  have : IrreducibleSpace X := (TauCeti.genericFiberι R K f).irreducibleSpace_of_isDominant; exact isIntegral_of_irreducibleSpace_of_isReduced X

/-- For an integral scheme `X` projective over a DVR `R` whose generic fibre has global sections
reduced to `K` (i.e. `K → Γ(X_K, 𝒪)` is surjective), the ring of global sections `Γ(X, 𝒪_X)` equals
`R` (the structure map `R → Γ(X, 𝒪_X)` is bijective). -/
theorem bijective_baseRingToGlobalSections_of_isProjectiveOver_dvr
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] [IsIntegral X]
    [Nonempty (TauCeti.genericFiber R K (X ↘ Spec (.of R))).left]
    (hK : Function.Surjective
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (TauCeti.genericFiber R K (X ↘ Spec (.of R))).hom.appTop)) :
    Function.Bijective
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop) := by
  let f := X ↘ Spec (.of R); let g := TauCeti.genericFiberι R K f; let X_K := (TauCeti.genericFiber R K f).left; let _ : X_K.Over (Spec (.of K)) := ⟨(TauCeti.genericFiber R K f).hom⟩
  have : IsOpenImmersion g := TauCeti.isOpenImmersion_genericFiberι R K f; have : IsIntegral X_K := isIntegral_of_isOpenImmersion g
  have : IsDominant g := ⟨g.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty g)⟩; have : IsSchemeTheoreticallyDominant g := .of_isDominant g
  let ψ := Scheme.Modules.baseRingToGlobalSections K X_K; let φ := Scheme.Modules.baseRingToGlobalSections R X
  let e : K ≃+* Γ(X_K, ⊤) := .ofBijective ψ ⟨ψ.injective, fun y ↦ let ⟨c, hc⟩ := hK y; ⟨c, (Scheme.Modules.baseRingToGlobalSections_apply K X_K c).trans hc⟩⟩
  have hφ_eq (r : R) : ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) r = φ r := (Scheme.Modules.baseRingToGlobalSections_apply R X r).symm
  let ι : Γ(X, ⊤) →+* K := e.symm.toRingHom.comp g.appTop.hom
  have hιφ (r : R) : ι (φ r) = algebraMap R K r := by
    have hpb : IsPullback g (X_K ↘ Spec (.of K)) (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R K))) := TauCeti.isPullback_genericFiber R K f
    change e.symm (g.appTop (φ r)) = _; rw [TauCeti.AlgebraicGeometry.appTop_baseRingToGlobalSections_of_isPullback hpb r]; exact e.symm_apply_apply _
  refine ⟨fun r₁ r₂ hr ↦ IsFractionRing.injective R K (by rw [← hιφ r₁, ← hιφ r₂, ← hφ_eq r₁, ← hφ_eq r₂]; exact congrArg ι hr), fun a ↦ ?_⟩
  let _ : Algebra R Γ(X, ⊤) := φ.toAlgebra; obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((show _root_.IsIntegral R a from
    Scheme.Modules.isIntegral_baseRingToGlobalSections X R a).map ({ ι with commutes' := hιφ } : Γ(X, ⊤) →ₐ[R] K))
  exact ⟨r, (e.symm.injective.comp (g.app_injective ⊤)) (by rw [hφ_eq r]; exact (hιφ r).trans hr)⟩

/-- **Zariski connectedness of the special fibre over a DVR.** If `X` is an integral scheme
projective over a DVR `R` such that `R → Γ(X, 𝒪_X)` is bijective, then the special fibre `X_s` is
connected. -/
theorem connectedSpace_specialFiber_of_isProjectiveOver_dvr
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [X.IsProjectiveOver R] [IsIntegral X]
    (hR : Function.Bijective
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (X ↘ Spec (.of R)).appTop)) :
    ConnectedSpace (TauCeti.specialFiber R (X ↘ Spec (.of R))).left := by
  open TauCeti.AlgebraicGeometry.Scheme.Modules in
  let f := X ↘ Spec (.of R); rw [TauCeti.connectedSpace_specialFiber_iff_isPreconnected R f]; by_contra hnot
  have hXs_cl : IsClosed (f ⁻¹' {closedPoint R}) := (isClosed_singleton_closedPoint R).preimage f.continuous
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hXs_cl] at hnot; push Not at hnot
  obtain ⟨Z₁, Z₂, hZ₁, hZ₂, hsub, hdisj, h1, h2⟩ := hnot; obtain ⟨x₁, hx₁, hx₁n⟩ := Set.not_subset.mp h2; obtain ⟨x₂, hx₂, hx₂n⟩ := Set.not_subset.mp h1
  let U₁ : X.Opens := ⟨Z₂ᶜ, hZ₂.isOpen_compl⟩; let U₂ : X.Opens := ⟨Z₁ᶜ, hZ₁.isOpen_compl⟩
  have hUcover : U₁ ⊔ U₂ = ⊤ := TopologicalSpace.Opens.ext <| by change Z₂ᶜ ∪ Z₁ᶜ = Set.univ; rw [← Set.compl_inter, Set.compl_univ_iff, Set.inter_comm, hdisj.inter_eq]
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R; have hπm : π ∈ maximalIdeal R := (IsLocalRing.mem_maximalIdeal π).mpr hπ.not_isUnit
  have hR' : Function.Bijective (Scheme.Modules.baseRingToGlobalSections R X) :=
    (show ⇑(Scheme.Modules.baseRingToGlobalSections R X) = ⇑((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) from funext (Scheme.Modules.baseRingToGlobalSections_apply R X)) ▸ hR
  let t : Γ(X, ⊤) := Scheme.Modules.baseRingToGlobalSections R X π; have ht0 : t ≠ 0 := fun h0 ↦ hπ.ne_zero (hR'.1 (h0.trans (map_zero _).symm))
  have hXs_eq : f ⁻¹' {closedPoint R} = (X.basicOpen t : Set X)ᶜ := by rw [f.preimage_closedPoint_eq_zeroLocus hπm hπ.ne_zero, Scheme.zeroLocus_singleton, ← Scheme.Modules.baseRingToGlobalSections_apply R X π]
  have hUinf : U₁ ⊓ U₂ ≤ X.basicOpen t := fun x hx ↦ by by_contra hnt; exact (hsub (hXs_eq.symm.subset hnt)).elim hx.2 hx.1
  let 𝒪 : X.Modules := SheafOfModules.unit X.ringCatSheaf; let one (U : X.Opens) : Γ(𝒪, U) := (1 : Γ(X, U)); let μ (n : ℕ) : 𝒪 ⟶ 𝒪 := Scheme.Modules.globalSectionsSmul 𝒪 (t ^ n)
  have hμt : Mono (Scheme.Modules.globalSectionsSmul 𝒪 t) := ⟨fun a b hab ↦ by
    ext U x; by_cases hU : Nonempty U
    · have hres : X.presheaf.map U.leTop.op t ≠ 0 := fun h0 ↦ ht0 <| X.germToFunctionField_injective ⊤ <| by simpa [Scheme.germToFunctionField] using congrArg (X.germToFunctionField U) h0
      have hmul := congrArg (fun k : _ ⟶ 𝒪 ↦ k.app U x) hab; simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply] at hmul
      change (show Γ(X, U) from a.app U x) = b.app U x; exact mul_left_cancel₀ hres (show X.presheaf.map U.leTop.op t * (show Γ(X, U) from a.app U x) = _ from hmul)
    · exact X.IsSheaf.section_ext fun y hy ↦ absurd ⟨y, hy⟩ hU⟩
  let Q (n : ℕ) : X.Modules := cokernel (μ n); let p (n : ℕ) : 𝒪 ⟶ Q n := cokernel.π (μ n); let S (n : ℕ) : ShortComplex X.Modules := ShortComplex.mk (μ n) (p n) (cokernel.condition (μ n))
  have hS (n : ℕ) : (S n).ShortExact := { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (μ n)), mono_f := Scheme.Modules.mono_globalSectionsSmul_pow 𝒪 t n, epi_g := inferInstance }
  have : Module.Finite R (Cohomology 𝒪 1) := Scheme.Modules.finite_cohomology_of_isProjectiveOver R 𝒪 1; have : _root_.IsNoetherian R (Cohomology 𝒪 1) := isNoetherian_of_isNoetherianRing_of_finite R _
  let T : Submodule R (Cohomology 𝒪 1) :=
    { carrier := { x | ∃ n : ℕ, π ^ n • x = 0 }, zero_mem' := ⟨0, smul_zero _⟩, smul_mem' := fun _ _ ⟨n, hn⟩ ↦ ⟨n, by rw [smul_comm, hn, smul_zero]⟩
      add_mem' := fun ⟨n, hn⟩ ⟨m, hm⟩ ↦ ⟨n + m, by rw [smul_add, pow_add, mul_smul, mul_smul, hm, smul_zero, add_zero, smul_comm, hn, smul_zero]⟩ }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian T; choose exp hexp using fun x : s ↦ show ∃ n : ℕ, π ^ n • (x : Cohomology 𝒪 1) = 0 from hs.le (Submodule.subset_span x.2); let c : ℕ := s.attach.sup exp
  have hT_kill : ∀ x ∈ T, π ^ c • x = 0 := fun x hx ↦ by
    rw [← hs] at hx; refine Submodule.span_induction (p := fun y _ ↦ π ^ c • y = 0)
      (fun y hy ↦ by have hle : exp ⟨y, hy⟩ ≤ c := Finset.le_sup (f := exp) (Finset.mem_attach s ⟨y, hy⟩); rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hexp ⟨y, hy⟩, smul_zero])
      (smul_zero _) (fun _ _ _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero]) (fun _ _ _ ha ↦ by rw [smul_comm, ha, smul_zero]) hx
  have hQ_zero_le (n : ℕ) {W : X.Opens} (hW : W ≤ X.basicOpen t) (z : Γ(Q n, W)) : z = 0 := by
    have hsmul0 : Scheme.Modules.globalSectionsSmul (Q n) (t ^ n) = 0 := by rw [← cancel_epi (p n), ← Scheme.Modules.globalSectionsSmul_naturality, cokernel.condition, comp_zero]
    have hkill : (X.presheaf.map W.leTop.op t) ^ n • z = 0 := by have h0 : (Scheme.Modules.globalSectionsSmul (Q n) (t ^ n)).app W z = 0 := (by rw [hsmul0]; rfl); rwa [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, map_pow] at h0
    have hu : IsUnit (X.presheaf.map W.leTop.op t) := (show X.presheaf.map W.leTop.op t = (X.presheaf.map (homOfLE hW).op).hom (X.presheaf.map (X.basicOpen t).leTop.op t)
      by rw [← CommRingCat.comp_apply, ← Functor.map_comp]; rfl) ▸ (X.toRingedSpace.isUnit_res_basicOpen t).map (X.presheaf.map (homOfLE hW).op).hom
    obtain ⟨u, hu'⟩ := hu.pow n; rw [← inv_smul_smul u z]; change u⁻¹ • ((u : Γ(X, W)) • z) = 0; rw [hu', hkill, smul_zero]
  let cov : Bool → X.Opens := fun b ↦ bif b then U₁ else U₂; let sec : ∀ b, Γ(Q (c + 1), cov b) | true => (p (c + 1)).app U₁ (one U₁) | false => 0
  obtain ⟨e, he, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨(Q (c + 1)).presheaf, (Q (c + 1)).isSheaf⟩
    cov ⊤ (fun b ↦ (cov b).leTop) (hUcover ▸ sup_le (le_iSup cov true) (le_iSup cov false)) sec (fun b₁ b₂ ↦ by
      cases b₁ <;> cases b₂
      · rfl
      · have hle : cov false ⊓ cov true ≤ X.basicOpen t := by dsimp only [cov]; rw [inf_comm]; exact hUinf
        exact (hQ_zero_le _ hle _).trans (hQ_zero_le _ hle _).symm
      · exact (hQ_zero_le _ hUinf _).trans (hQ_zero_le _ hUinf _).symm
      · rfl)
  let e₀ := (cohomologyZeroEquiv (Q (c + 1))).symm e; let δe := cohomologyδ (hS (c + 1)) 0 1 rfl e₀
  have hδe_T : δe ∈ T := ⟨c + 1, by
    have h0 := (exact_cohomologyδ_cohomologyMap (hS (c + 1)) 0 1 rfl).apply_apply_eq_zero e₀
    change cohomologyMap (μ (c + 1)) 1 δe = 0 at h0; rw [Scheme.Modules.cohomologyMap_globalSectionsSmul_apply] at h0; rwa [Scheme.Modules.base_smul_cohomology, map_pow]⟩
  have hμ_fac : μ (c + 1) = μ c ≫ μ 1 := by dsimp only [μ]; rw [pow_succ', Scheme.Modules.globalSectionsSmul_mul, pow_one]
  let τ₃ : Q (c + 1) ⟶ Q 1 := cokernel.desc (μ (c + 1)) (p 1) (by rw [hμ_fac, Category.assoc, cokernel.condition, comp_zero])
  let φ : S (c + 1) ⟶ S 1 := ⟨μ c, 𝟙 𝒪, τ₃, hμ_fac.symm.trans (Category.comp_id _).symm, (Category.id_comp _).trans (cokernel.π_desc _ _ _).symm⟩
  have hδ1 : cohomologyδ (hS 1) 0 1 rfl (cohomologyMap τ₃ 0 e₀) = 0 := by
    rw [← cohomologyδ_naturality (hS (c + 1)) (hS 1) φ 0 1 rfl e₀]; change cohomologyMap (μ c) 1 δe = 0
    rw [Scheme.Modules.cohomologyMap_globalSectionsSmul_apply]; have hkill := hT_kill δe hδe_T; rwa [Scheme.Modules.base_smul_cohomology, map_pow] at hkill
  obtain ⟨a₀, ha₀⟩ := (exact_cohomologyMap_cohomologyδ (hS 1) 0 1 rfl _).mp hδ1; let a : Γ(X, ⊤) := cohomologyZeroEquiv 𝒪 a₀
  have ha_eq : (p 1).app ⊤ a = τ₃.app ⊤ e := by simpa only [cohomologyZeroEquiv_cohomologyMap, e₀, AddEquiv.apply_symm_apply] using congrArg (cohomologyZeroEquiv (Q 1)) ha₀
  obtain ⟨r, hr⟩ := hR'.2 a
  have hcontra (U : X.Opens) (x : X) (hxU : x ∈ U) (hfx : f x = closedPoint R) (u : Γ(X, U)) (hu : IsUnit u) (h0 : (p 1).app U (show Γ(𝒪, U) from u) = 0) : False := by
    obtain ⟨v, hv⟩ := hu; have h1 : (p 1).app U (one U) = 0 := by
      have hsm := (p 1).app_smul (U := U) (↑v⁻¹ : Γ(X, U)) (show Γ(𝒪, U) from u); rw [h0, smul_zero] at hsm
      change (p 1).app U (show Γ(𝒪, U) from (↑v⁻¹ : Γ(X, U)) * u) = 0 at hsm; rwa [← hv, Units.inv_mul] at hsm
    obtain ⟨V, i, b, hxV, hb⟩ := Scheme.Modules.exists_app_eq_of_exact (hS 1).exact (one U) h1 hxU
    have hmul : X.presheaf.map V.leTop.op t * (show Γ(X, V) from b) = 1 := by
      dsimp only [S, μ] at hb; rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply, pow_one] at hb; exact hb.trans (map_one (X.presheaf.map i.op).hom)
    exact (show x ∈ (X.basicOpen t : Set X)ᶜ from hXs_eq ▸ hfx) ((Scheme.mem_basicOpen X t x trivial).mpr <| isUnit_iff_exists_inv.mpr
      ⟨X.presheaf.germ V x hxV (show Γ(X, V) from b), by rw [← X.presheaf.germ_res_apply V.leTop x hxV t, ← map_mul, hmul, map_one]⟩)
  have happ (b : Bool) : (p 1).app (cov b) (X.presheaf.map (cov b).leTop.op a) = τ₃.app (cov b) (sec b) := by
    have h1 := congrArg ((Q 1).presheaf.map (cov b).leTop.op) ha_eq; rwa [← Scheme.Modules.Hom.naturality_apply (p 1), ← Scheme.Modules.Hom.naturality_apply τ₃, he b] at h1
  rcases (show IsUnit r ∨ IsUnit (r - 1) by
    by_contra h; push Not at h; exact (maximalIdeal.isMaximal R).ne_top <| Ideal.eq_top_of_isUnit_mem _
      (by simpa using sub_mem ((IsLocalRing.mem_maximalIdeal r).mpr h.1) ((IsLocalRing.mem_maximalIdeal (r - 1)).mpr h.2)) isUnit_one) with hu | hu
  · exact hcontra U₂ x₂ hx₂n hx₂ _ (hr ▸ (hu.map (Scheme.Modules.baseRingToGlobalSections R X)).map (X.presheaf.map U₂.leTop.op).hom)
      (by have h0 := happ false; dsimp only [cov, sec] at h0; rwa [map_zero] at h0)
  · refine hcontra U₁ x₁ hx₁n hx₁ (X.presheaf.map U₁.leTop.op a - 1) ((show X.presheaf.map U₁.leTop.op a - 1 = X.presheaf.map U₁.leTop.op
      (Scheme.Modules.baseRingToGlobalSections R X (r - 1)) by simp [map_sub, map_one, hr]).symm ▸ (hu.map (Scheme.Modules.baseRingToGlobalSections R X)).map (X.presheaf.map U₁.leTop.op).hom) ?_
    have h0 : (p 1).app U₁ (X.presheaf.map U₁.leTop.op a) = τ₃.app U₁ ((p (c + 1)).app U₁ (one U₁)) := happ true
    have hcomp := congrArg (fun ψ : 𝒪 ⟶ Q 1 ↦ ψ.app U₁ (one U₁)) (cokernel.π_desc (μ (c + 1)) (p 1) (by rw [hμ_fac, Category.assoc, cokernel.condition, comp_zero]))
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcomp
    change (p 1).app U₁ ((show Γ(𝒪, U₁) from X.presheaf.map U₁.leTop.op a) - one U₁) = 0; rw [map_sub]; exact (congrArg (· - (p 1).app U₁ (one U₁)) (h0.trans hcomp)).trans (sub_self _)

/-- **Properness criterion over a DVR.** Let `f : X ⟶ Spec R` be smooth, separated, and
quasi-compact over a DVR `R`. If `X_K` is proper, nonempty, and geometrically connected, and `X_s`
is proper and nonempty, then `f` is proper. -/
theorem isProper_of_proper_fibers_dvr
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Smooth f] [IsSeparated f] [QuasiCompact f]
    [IsProper (TauCeti.genericFiber R K f).hom]
    [GeometricallyConnected (TauCeti.genericFiber R K f).hom]
    [Nonempty (TauCeti.genericFiber R K f).left]
    [IsProper (TauCeti.specialFiber R f).hom]
    [Nonempty (TauCeti.specialFiber R f).left] :
    IsProper f := by
  have : IsIntegral X := isIntegral_of_smooth_of_geometricallyConnected_genericFiber_dvr (K := K) f; have : IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  obtain ⟨Y, p, σ, hσ, i, hpi, hpmod, hpsurj, hiimm, -⟩ := TauCeti.AlgebraicGeometry.exists_chowModification_of_finite_irreducibleComponents f TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let _ := MvPolynomial.gradedAlgebra (σ := σ) (R := R); have : Finite σ := hσ; have := hpmod; have := hpsurj; have := hiimm
  let P := Proj (MvPolynomial.homogeneousSubmodule σ R); let qP : P ⟶ Spec (.of R) := Proj.toSpecCoeff _
  obtain ⟨U, hUdense, hpUdense, hpUiso⟩ := hpmod.exists_isIso_morphismRestrict
  have : Nonempty U := hUdense.nonempty.to_subtype; have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι; have : IsIntegral (p ⁻¹ᵁ U).toScheme := .of_isIso (inv (p ∣_ U))
  have : IrreducibleSpace Y := have : IsDominant (p ⁻¹ᵁ U).ι := ⟨by simpa [DenseRange, Scheme.Opens.range_ι] using hpUdense⟩; (p ⁻¹ᵁ U).ι.irreducibleSpace_of_isDominant
  let Yr : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal (X := Y) ⊤).subscheme; let r : Yr ⟶ Y := (Scheme.IdealSheafData.vanishingIdeal (X := Y) ⊤).subschemeι
  have : Surjective r := ⟨fun y ↦ by rw [← Set.mem_range, Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; trivial⟩
  have : IrreducibleSpace Yr :=
    { isPreirreducible_univ := fun U₁ U₂ hU₁ hU₂ ⟨x₁, _, hx₁⟩ ⟨x₂, _, hx₂⟩ ↦ by
        have hopen (W : Set Yr) (hW : IsOpen W) : IsOpen (r '' W) :=
          (by ext y; obtain ⟨z, rfl⟩ := r.surjective y; simp [r.isClosedEmbedding.injective.eq_iff] : (r '' Wᶜ)ᶜ = r '' W) ▸ (r.isClosedEmbedding.isClosedMap _ hW.isClosed_compl).isOpen_compl
        obtain ⟨_, -, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hzeq⟩⟩ := PreirreducibleSpace.isPreirreducible_univ (X := Y) _ _ (hopen U₁ hU₁) (hopen U₂ hU₂) ⟨r x₁, trivial, x₁, hx₁, rfl⟩ ⟨r x₂, trivial, x₂, hx₂, rfl⟩
        exact ⟨z₁, trivial, hz₁, r.isClosedEmbedding.injective hzeq ▸ hz₂⟩
      toNonempty := r.surjective.nonempty }
  have : IsIntegral Yr := isIntegral_of_irreducibleSpace_of_isReduced Yr; let p' : Yr ⟶ X := r ≫ p; let i' : Yr ⟶ P := r ≫ i
  have hp'i' : p' ≫ f = i' ≫ qP := by rw [Category.assoc, hpi, Category.assoc]
  have : CompactSpace Yr := QuasiCompact.compactSpace_of_compactSpace (p' ≫ f); have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace qP
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated qP; have : QuasiCompact i' := (quasiCompact_iff_compactSpace _).mpr inferInstance
  let Ybar : Scheme.{u} := i'.image; let _ : Ybar.Over (Spec (.of R)) := ⟨i'.imageι ≫ qP⟩; have : i'.imageι.IsOver (Spec (.of R)) := ⟨rfl⟩
  have : Ybar.IsProjectiveOver R := Scheme.IsProjectiveOver.of_isClosedImmersion R i'.imageι; let j : Yr ⟶ Ybar := i'.toImage
  have hjover : j ≫ (Ybar ↘ Spec (.of R)) = p' ≫ f := by change i'.toImage ≫ i'.imageι ≫ qP = p' ≫ f; rw [← Category.assoc, Scheme.Hom.toImage_imageι, hp'i']
  have hfib_pb {A B T : Scheme.{u}} {fA : A ⟶ Spec (.of R)} {fB : B ⟶ Spec (.of R)} (g : A ⟶ B) (hg : g ≫ fB = fA) (t : T ⟶ Spec (.of R)) :
      IsPullback (pullback.map fA t fB t g (𝟙 T) (𝟙 _) (by simpa using hg.symm) (by simp)) (pullback.fst fA t) (pullback.fst fB t) g :=
    (IsPullback.of_bot (by simpa [hg] using IsPullback.of_hasPullback fA t) (by simp) (IsPullback.of_hasPullback fB t)).flip
  have hfib_prop {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (hpf : IsProper (pullback.snd f t)) (hne : Nonempty (pullback f t : Scheme.{u})) :
      IsProper (pullback.snd (p' ≫ f) t) ∧ Nonempty (pullback (p' ≫ f) t : Scheme.{u}) ∧
        IsOpenImmersion (pullback.map (p' ≫ f) t (Ybar ↘ Spec (.of R)) t j (𝟙 T) (𝟙 _) (by simp [hjover]) (by simp)) ∧
        IsProper (pullback.map (p' ≫ f) t (Ybar ↘ Spec (.of R)) t j (𝟙 T) (𝟙 _) (by simp [hjover]) (by simp)) := by
    let pT := pullback.map (p' ≫ f) t f t p' (𝟙 T) (𝟙 _) (by simp) (by simp)
    have : IsProper pT := MorphismProperty.of_isPullback (hfib_pb (fB := f) p' rfl t).flip inferInstance; have : Surjective pT := MorphismProperty.of_isPullback (hfib_pb (fB := f) p' rfl t).flip inferInstance
    have hpT : pT ≫ pullback.snd f t = pullback.snd (p' ≫ f) t := (pullback.lift_snd _ _ _).trans (Category.comp_id _); have : IsProper (pullback.snd (p' ≫ f) t) := by rw [← hpT]; infer_instance
    let jT := pullback.map (p' ≫ f) t (Ybar ↘ Spec (.of R)) t j (𝟙 T) (𝟙 _) (by simp [hjover]) (by simp)
    have : IsProper (jT ≫ pullback.snd (Ybar ↘ Spec (.of R)) t) := by rw [(pullback.lift_snd _ _ _).trans (Category.comp_id _)]; infer_instance
    exact ⟨inferInstance, pT.surjective.nonempty, MorphismProperty.of_isPullback (hfib_pb j hjover t).flip inferInstance, IsProper.of_comp jT (pullback.snd (Ybar ↘ Spec (.of R)) t)⟩
  let tK := Spec.map (CommRingCat.ofHom (algebraMap R K)); let ts := Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R)))
  obtain ⟨hYrK_prop, hYrK_ne, hjK_open, hjK_prop⟩ := hfib_prop tK (by rw [← TauCeti.genericFiber_hom]; infer_instance) ‹_›
  have : IsProper (TauCeti.genericFiber R K (p' ≫ f)).hom := (by rw [TauCeti.genericFiber_hom]; exact hYrK_prop); have : Nonempty (TauCeti.genericFiber R K (p' ≫ f)).left := hYrK_ne
  let pK : (TauCeti.genericFiber R K (p' ≫ f)).left ⟶ (TauCeti.genericFiber R K f).left := pullback.map (p' ≫ f) tK f tK p' (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hpK_pb := hfib_pb (fB := f) p' rfl tK; have : Surjective pK := MorphismProperty.of_isPullback hpK_pb.flip inferInstance
  let jK : (TauCeti.genericFiber R K (p' ≫ f)).left ⟶ (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).left := pullback.map (p' ≫ f) tK (Ybar ↘ Spec (.of R)) tK j (𝟙 _) (𝟙 _) (by simp [hjover]) (by simp)
  have : IsOpenImmersion jK := hjK_open; have : IsProper jK := hjK_prop; have hjK_pb := hfib_pb j hjover tK
  have hjK_hom : jK ≫ (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).hom = (TauCeti.genericFiber R K (p' ≫ f)).hom := (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : Nonempty (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).left := ⟨jK (Classical.arbitrary _)⟩
  have : IsOpenImmersion (TauCeti.genericFiberι R K (Ybar ↘ Spec (.of R))) := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsIntegral (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).left := isIntegral_of_isOpenImmersion (TauCeti.genericFiberι R K (Ybar ↘ Spec (.of R)))
  have hjK_surj : Set.range jK = Set.univ := IsClopen.eq_univ ⟨jK.isClosedMap.isClosed_range, jK.isOpenEmbedding.isOpen_range⟩ (Set.range_nonempty jK)
  have : IsIso jK := isIso_of_isOpenImmersion_of_opensRange_eq_top jK (TopologicalSpace.Opens.ext hjK_surj)
  let XK := (TauCeti.genericFiber R K f).left; let YrK := (TauCeti.genericFiber R K (p' ≫ f)).left
  let _ : XK.Over (Spec (.of K)) := ⟨(TauCeti.genericFiber R K f).hom⟩; let _ : YrK.Over (Spec (.of K)) := ⟨(TauCeti.genericFiber R K (p' ≫ f)).hom⟩
  have : pK.IsOver (Spec (.of K)) := ⟨(pullback.lift_snd _ _ _).trans (Category.comp_id _)⟩; have : Smooth (XK ↘ Spec (.of K)) := by change Smooth (TauCeti.genericFiber R K f).hom; rw [TauCeti.genericFiber_hom]; infer_instance
  have : GeometricallyConnected (XK ↘ Spec (.of K)) := ‹_›; have : GeometricallyIntegral (XK ↘ Spec (.of K)) := geometricallyIntegral_of_smooth_of_geometricallyConnected _
  have : IsIntegral XK := GeometricallyIntegral.isIntegral_of_subsingleton (XK ↘ Spec (.of K)); let ι₁ := TauCeti.genericFiberι R K (p' ≫ f); let ι₂ := TauCeti.genericFiberι R K f
  have : IsOpenImmersion ι₁ := TauCeti.isOpenImmersion_genericFiberι R K _; have : IsOpenImmersion ι₂ := TauCeti.isOpenImmersion_genericFiberι R K _
  have : IsIntegral YrK := isIntegral_of_isOpenImmersion ι₁; have : IsDominant pK := ⟨pK.surjective.denseRange⟩; have : IsDominant p' := ⟨(p.surjective.comp r.surjective).denseRange⟩
  have : IsDominant ι₁ := ⟨ι₁.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩; have : IsDominant ι₂ := ⟨ι₂.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : Surjective (r ∣_ (p ⁻¹ᵁ U)) := MorphismProperty.of_isPullback (isPullback_morphismRestrict r (p ⁻¹ᵁ U)).flip inferInstance; have : IsIso (r ∣_ (p ⁻¹ᵁ U)) := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso (p' ∣_ U) := by
    have : IsIso (p ∣_ U) := hpUiso
    have hpb : IsPullback ((r ∣_ (p ⁻¹ᵁ U)) ≫ (p ∣_ U)) ((r ⁻¹ᵁ p ⁻¹ᵁ U).ι) U.ι p' := by simpa [p'] using (isPullback_morphismRestrict r (p ⁻¹ᵁ U)).paste_horiz (isPullback_morphismRestrict p U)
    rw [((isPullback_morphismRestrict p' U).isoIsPullback_hom_fst _ _ hpb).symm]; infer_instance
  have : IsIso p'.functionFieldMap := p'.isIso_functionFieldMap_of_isOpenImmersion_morphismRestrict U
  have hpK_ff_iso : IsIso pK.functionFieldMap := by
    have hcomm : ι₂.functionFieldMap ≫ pK.functionFieldMap = p'.functionFieldMap ≫ ι₁.functionFieldMap := by rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]; congr 1; exact hpK_pb.w
    have : IsIso (ι₂.functionFieldMap ≫ pK.functionFieldMap) := (by rw [hcomm]; infer_instance); exact IsIso.of_isIso_comp_left ι₂.functionFieldMap pK.functionFieldMap
  let eFF : XK.functionField ≃ₐ[K] YrK.functionField := .ofBijective (pK.functionFieldAlgHom K)
    ((show ⇑(pK.functionFieldAlgHom K) = ⇑pK.functionFieldMap from funext (pK.functionFieldAlgHom_apply K)).symm ▸ (ConcreteCategory.isIso_iff_bijective pK.functionFieldMap).mp hpK_ff_iso)
  have hIC : IsIntegrallyClosedIn K YrK.functionField := TauCeti.AlgebraicGeometry.isIntegrallyClosedIn_functionField_of_geometricallyIntegral.of_ringEquiv (RingEquiv.refl K) eFF.toRingEquiv eFF.commutes
  have : UniversallyClosed (YrK ↘ Spec (.of K)) := inferInstanceAs (UniversallyClosed (TauCeti.genericFiber R K (p' ≫ f)).hom)
  have hYbarK_surj : Function.Surjective ((Scheme.ΓSpecIso (.of K)).inv ≫ (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).hom.appTop) := by
    have hbij : Function.Bijective ((Scheme.ΓSpecIso (.of K)).inv ≫ (TauCeti.genericFiber R K (Ybar ↘ Spec (.of R))).hom.appTop ≫ jK.appTop) := by
      rw [← Scheme.Hom.comp_appTop, hjK_hom]; exact (show ⇑((Scheme.ΓSpecIso (.of K)).inv ≫ (TauCeti.genericFiber R K (p' ≫ f)).hom.appTop) = ⇑(Scheme.Modules.baseRingToGlobalSections K YrK)
        from funext fun c ↦ (Scheme.Modules.baseRingToGlobalSections_apply K YrK c).symm) ▸ YrK.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn K hIC
    have hjK_inj : Function.Injective jK.appTop := fun a b hab ↦ by
      have hinv : jK.appTop ≫ (inv jK).appTop = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop]
      simpa only [← ConcreteCategory.comp_apply, hinv, ConcreteCategory.id_apply] using congrArg (inv jK).appTop hab
    intro x; obtain ⟨c, hc⟩ := hbij.2 (jK.appTop x); exact ⟨c, hjK_inj hc⟩
  have : ConnectedSpace (TauCeti.specialFiber R (Ybar ↘ Spec (.of R))).left := connectedSpace_specialFiber_of_isProjectiveOver_dvr (bijective_baseRingToGlobalSections_of_isProjectiveOver_dvr (K := K) (X := Ybar) hYbarK_surj)
  obtain ⟨-, hYrs_ne, hjs_open, hjs_prop⟩ := hfib_prop ts (by rw [← TauCeti.specialFiber_hom]; infer_instance) ‹_›; have : Nonempty (TauCeti.specialFiber R (p' ≫ f)).left := hYrs_ne
  let js : (TauCeti.specialFiber R (p' ≫ f)).left ⟶ (TauCeti.specialFiber R (Ybar ↘ Spec (.of R))).left := pullback.map (p' ≫ f) ts (Ybar ↘ Spec (.of R)) ts j (𝟙 _) (𝟙 _) (by simp [hjover]) (by simp)
  have : IsOpenImmersion js := hjs_open; have : IsProper js := hjs_prop; have hjs_pb := hfib_pb j hjover ts
  have hjs_surj : Set.range js = Set.univ := IsClopen.eq_univ ⟨js.isClosedMap.isClosed_range, js.isOpenEmbedding.isOpen_range⟩ (Set.range_nonempty js)
  have hj_surj : Set.range j = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
    by_cases hy : (Ybar ↘ Spec (.of R)) y = closedPoint R
    · obtain ⟨ys, rfl⟩ := (TauCeti.range_specialFiberι R (Ybar ↘ Spec (.of R))).symm.subset hy; obtain ⟨zs, hzs⟩ := Set.eq_univ_iff_forall.mp hjs_surj ys
      exact ⟨TauCeti.specialFiberι R (p' ≫ f) zs, by rw [← Scheme.Hom.comp_apply, hjs_pb.w.symm, Scheme.Hom.comp_apply, hzs]⟩
    · obtain ⟨yK, rfl⟩ := (TauCeti.range_genericFiberι_of_isDiscreteValuationRing R K (Ybar ↘ Spec (.of R))).symm.subset hy; obtain ⟨zK, hzK⟩ := Set.eq_univ_iff_forall.mp hjK_surj yK
      exact ⟨TauCeti.genericFiberι R K (p' ≫ f) zK, by rw [← Scheme.Hom.comp_apply, hjK_pb.w.symm, Scheme.Hom.comp_apply, hzK]⟩
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j (TopologicalSpace.Opens.ext hj_surj)
  have : UniversallyClosed (p' ≫ f) := (by rw [← hjover]; infer_instance); have : UniversallyClosed f := UniversallyClosed.of_comp_surjective p' f; exact ⟨⟩

/-- A morphism `f : X ⟶ Spec R` over a DVR `R` has geometrically connected fibres iff both its
generic fibre and its special fibre are geometrically connected. -/
theorem geometricallyConnected_of_fibers_dvr
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [GeometricallyConnected (TauCeti.genericFiber R K f).hom]
    [GeometricallyConnected (TauCeti.specialFiber R f).hom] :
    GeometricallyConnected f := by
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  exact (TauCeti.forall_fiberToSpecResidueField_iff K f @GeometricallyConnected).mpr ⟨‹_›, ‹_›⟩

/-- A smooth, separated, quasi-compact group scheme over a DVR `R` whose generic and special fibres
are proper and geometrically connected is an `AbelianScheme (Spec (.of R))`. -/
def abelianSchemeOfProperFibers
    (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom]
    [IsProper (TauCeti.genericFiber R K G.hom).hom]
    [GeometricallyConnected (TauCeti.genericFiber R K G.hom).hom]
    [IsProper (TauCeti.specialFiber R G.hom).hom]
    [GeometricallyConnected (TauCeti.specialFiber R G.hom).hom] :
    TauCeti.AlgebraicGeometry.AbelianScheme (Spec (.of R)) where
  toOver := G
  grpObj := inferInstance
  isProper := by
    have : Nonempty (TauCeti.genericFiber R K G.hom).left := by
      have := GeometricallyConnected.geometrically_connectedSpace
        (f := (TauCeti.genericFiber R K G.hom).hom) (𝟙 _) (𝟙 _) _ IsPullback.of_id_fst
      exact inferInstance
    have : Nonempty (TauCeti.specialFiber R G.hom).left := by
      have := GeometricallyConnected.geometrically_connectedSpace
        (f := (TauCeti.specialFiber R G.hom).hom) (𝟙 _) (𝟙 _) _ IsPullback.of_id_fst
      exact inferInstance
    exact isProper_of_proper_fibers_dvr (K := K) G.hom
  smooth := inferInstance
  geometricallyConnected := geometricallyConnected_of_fibers_dvr (K := K) G.hom

end PropernessDVR

end Lib.AlgebraicGeometry.Neron.Existence
