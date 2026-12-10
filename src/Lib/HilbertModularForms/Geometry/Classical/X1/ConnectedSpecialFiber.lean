module

public import Lib.HilbertModularForms.Geometry.Classical.X1.ConnectedIdempotent
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.DedekindDomain.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import Lib.HilbertModularForms.Geometry.Classical.X1.ConnectedH0
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.SpecialFiber.Components
import TauCeti.RingTheory.Coherent.Basic

/-!
# Special-Fiber Connectedness and Geometric Integrality over a Complete DVR

Lightweight extraction of `connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR`
and its smooth + section upgrade to `GeometricallyIntegral` (Opus `P6` shortcut for `X₁(M')_{𝔽̄₂}`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory Opposite Over TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Classical.X1

/-- Degree-0 formal functions for a two-term complex of finite free modules `P₀ →ₗ[O] P₁` over an
`I`-adically complete ring `O`. -/
theorem existsUnique_ker_of_compatible_mod_pow {O : Type*} [CommRing O] (I : Ideal O)
    [IsAdicComplete I O] {m n : ℕ} (d : (Fin m → O) →ₗ[O] (Fin n → O))
    (x : ℕ → (Fin m → O))
    (hcompat : ∀ k : ℕ, ∀ i : Fin m, x (k + 1) i - x k i ∈ I ^ k)
    (hker : ∀ k : ℕ, ∀ j : Fin n, d (x k) j ∈ I ^ k) :
    ∃! y : Fin m → O, d y = 0 ∧ ∀ k : ℕ, ∀ i : Fin m, y i - x k i ∈ I ^ k := by
  have hpow : ∀ k : ℕ, (I ^ k • ⊤ : Submodule O O) = I ^ k := fun k ↦ by
    rw [smul_eq_mul, Ideal.mul_top]
  have hy_exists : ∀ i : Fin m, ∃ y : O, ∀ k : ℕ, y - x k i ∈ I ^ k := fun i ↦ by
    have hc : AdicCompletion.IsAdicCauchy I O (fun k ↦ x k i) :=
      (AdicCompletion.isAdicCauchy_iff I O (fun k ↦ x k i)).mpr fun k ↦ by
        rw [SModEq.sub_mem, hpow k]
        simpa using neg_mem (hcompat k i)
    obtain ⟨y, hy⟩ := (inferInstance : IsPrecomplete I O).prec hc
    exact ⟨y, fun k ↦ by rw [← hpow k, ← SModEq.sub_mem]; exact (hy k).symm⟩
  choose y hy using hy_exists
  refine ⟨y, ⟨funext fun j ↦ IsHausdorff.haus' (I := I) (d y j) fun k ↦ ?_, fun k i ↦ hy i k⟩,
    fun y' ⟨_, hy'⟩ ↦ funext fun i ↦ ?_⟩
  · rw [SModEq.zero, hpow k]
    have hdiff : d y j - d (x k) j = ∑ i : Fin m, (y i - x k i) * d (Pi.single i 1) j := by
      have hvec : y - x k = ∑ i : Fin m, (y i - x k i) • Pi.single i (1 : O) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [show d y j - d (x k) j = d (y - x k) j by simp, hvec, map_sum, Finset.sum_apply]
      simp [smul_eq_mul]
    have hmem : d y j - d (x k) j ∈ I ^ k := by
      rw [hdiff]; exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ (hy i k)
    simpa using Ideal.add_mem _ hmem (hker k j)
  · refine IsHausdorff.eq_iff_smodEq (I := I).mpr fun k ↦ ?_
    rw [SModEq.sub_mem, hpow k]
    simpa using Ideal.sub_mem _ (hy' k i) (hy i k)

/-- If every idempotent of `specialFiber O toBase` lifts to `Γ(X, ⊤)` while `Γ(X, ⊤)` is a domain,
and `toBase` is universally closed with `X` nonempty, then `specialFiber O toBase` is connected. -/
theorem connectedSpace_specialFiber_of_idempotent_lift (O : Type) [CommRing O] [IsLocalRing O]
    [Ring.DimensionLEOne O] {X : Scheme.{0}} [Nonempty X] (toBase : X ⟶ Spec (.of O))
    [UniversallyClosed toBase] [IsDomain Γ(X, ⊤)]
    (hlift : ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e →
      ∃ E : Γ(X, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e) :
    ConnectedSpace (specialFiber O toBase).left := by
  let S := (specialFiber O toBase).left
  refine connectedSpace_iff_clopen.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
  let V : S.Opens := ⟨s, hs.isOpen⟩; let W : S.Opens := ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  have hVW : V ⊓ W = ⊥ := by ext; simp [V, W]
  have hsup : V ⊔ W = ⊤ := by ext; simp [V, W]
  let p := S.sheaf.isProductOfDisjoint V W hVW
  let c : Limits.BinaryFan Γ(S, V) Γ(S, W) :=
    Limits.BinaryFan.mk (P := CommRingCat.of (Γ(S, V) × Γ(S, W)))
      (CommRingCat.ofHom (RingHom.fst _ _)) (CommRingCat.ofHom (RingHom.snd _ _))
  let e' : Γ(S, V ⊔ W) := p.lift c (1, 0)
  let e : Γ(S, ⊤) := S.presheaf.map (eqToHom hsup.symm).op e'
  have he : e * e = e := by
    have hmul : ((1 : Γ(S, V)), (0 : Γ(S, W))) * (1, 0) = (1, 0) := by ext <;> simp
    change S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0)) *
        S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0)) =
      S.presheaf.map (eqToHom hsup.symm).op (p.lift c (1, 0))
    rw [← map_mul, ← map_mul, hmul]
  obtain ⟨E, hE, hEe⟩ := hlift e he
  have hE01 : E = 0 ∨ E = 1 := by
    rcases mul_eq_zero.mp (by rw [mul_sub, mul_one, hE, sub_self] : E * (E - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have h_empty (U : S.Opens) (h10 : (1 : Γ(S, U)) = 0) : (U : Set S) = ∅ := by
    ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
    have hstalk : (1 : S.presheaf.stalk x) = 0 := by
      simpa only [map_one, map_zero] using congrArg (S.presheaf.germ U x hx) h10
    exact zero_ne_one hstalk.symm
  rcases hE01 with rfl | rfl
  · left
    have he'0 : e' = 0 := by
      simpa [e, ← Functor.map_comp_apply] using congrArg (S.presheaf.map (eqToHom hsup).op) (by rw [← hEe, map_zero] : e = 0)
    have h10 : (1 : Γ(S, V)) = 0 := by
      have hfac := congrArg (fun f ↦ f (1, 0)) (p.fac c ⟨.left⟩)
      change S.presheaf.map (homOfLE le_sup_left).op e' = 1 at hfac
      rw [he'0, map_zero] at hfac; exact hfac.symm
    exact h_empty V h10
  · right
    have he'1 : e' = 1 := by
      simpa [e, ← Functor.map_comp_apply] using congrArg (S.presheaf.map (eqToHom hsup).op) (by rw [← hEe, map_one] : e = 1)
    have h10 : (1 : Γ(S, W)) = 0 := by
      have hfac := congrArg (fun f ↦ f (1, 0)) (p.fac c ⟨.right⟩)
      change S.presheaf.map (homOfLE le_sup_right).op e' = 0 at hfac
      rw [he'1, map_one] at hfac; exact hfac
    exact Set.compl_empty_iff.mp (h_empty W h10)

private lemma appTop_ΓSpecIso_inv_ne_zero_of_genericPoint_eq {O : Type} [CommRing O] [IsDomain O]
    {Y : Scheme.{0}} [IrreducibleSpace Y] (toBase : Y ⟶ Spec (.of O))
    (hη : toBase (genericPoint Y) = genericPoint (Spec (.of O))) {a : O} (ha : a ≠ 0) :
    toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a) ≠ 0 := fun h0 ↦ by
  have hmem : genericPoint Y ∈ Y.basicOpen (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) := by
    rw [← Scheme.preimage_basicOpen_top, Scheme.Hom.mem_preimage, AlgebraicGeometry.basicOpen_eq_of_affine,
      hη, genericPoint_eq_bot_of_affine]; exact fun h ↦ ha (Ideal.mem_bot.mp h)
  rw [h0, Scheme.basicOpen_zero] at hmem; exact hmem

/-- Complete-DVR formal functions for `H⁰` idempotent lifting. -/
theorem exists_idempotent_lift_of_finite_cohomology_completeDVR (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} [CompactSpace Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] (toBase : Y ⟶ Spec (.of O))
    (hflat : letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ x : Y, Module.Flat O (Y.presheaf.stalk x))
    (hfin : letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ n : ℕ, Module.Finite O (Cohomology (𝟙_ Y.Modules) n)) :
    ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e → ∃ E : Γ(Y, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; obtain ⟨m, n, d, Φ, hΦ_nat⟩ := exists_functorial_h0_presentation hflat hfin
  let H_id : IsBaseChangeSq (O := O) (R' := O) (𝟙 Y) := by
    simpa only [IsBaseChangeSq, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using IsPullback.of_id_fst (f := Y ↘ Spec (.of O))
  let (k : ℕ) : (thickScheme O toBase k).Over (Spec (.of (thickRing O k))) := ⟨thickToSpec O toBase k⟩
  let H_k (k : ℕ) : IsBaseChangeSq (O := O) (R' := thickRing O k) (thickToY O toBase k) := IsPullback.of_hasPullback toBase (Spec.map (CommRingCat.ofHom (thickProj O k)))
  let Φ₀ := Φ O Y (𝟙 Y) H_id; let Φk (k : ℕ) := Φ (thickRing O k) (thickScheme O toBase k) (thickToY O toBase k) (H_k k)
  have hd_id (v : Fin m → O) : baseChangeLin (R' := O) d v = d v := by
    ext l; simp only [baseChangeLin, LinearMap.coe_mk, AddHom.coe_mk, Algebra.algebraMap_self, RingHom.id_apply]
    have hvec : v = ∑ i : Fin m, v i • Pi.single i (1 : O) := by ext; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hvec, map_sum, Finset.sum_apply]; simp [smul_eq_mul]
  intro e₀ he₀; obtain ⟨e, he_idem, he_step, he_res⟩ := exists_idempotent_tower O toBase e₀ he₀
  let z (k : ℕ) := (Φk k).symm (e k); let x : ℕ → (Fin m → O) := fun k i ↦ (Ideal.Quotient.mk_surjective ((z k).1 i)).choose
  have hx_mk (k : ℕ) (i : Fin m) : thickProj O k (x k i) = (z k).1 i := (Ideal.Quotient.mk_surjective ((z k).1 i)).choose_spec
  have hker (k : ℕ) (j : Fin n) : d (x k) j ∈ maximalIdeal O ^ k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa [hd_id, show (fun i ↦ thickProj O k (x k i)) = (z k).1 from funext (hx_mk k), congrFun (LinearMap.mem_ker.mp (z k).2) j]
      using (congrFun (baseChangeLin_comp_map (R₁ := O) (R₂ := thickRing O k) d (thickProj O k) rfl (x k)) j).symm
  have hcompat (k : ℕ) (i : Fin m) : x (k + 1) i - x k i ∈ maximalIdeal O ^ k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have htr : (thickTrans O k).comp (algebraMap O (thickRing O (k + 1))) = algebraMap O (thickRing O k) := RingHom.ext fun _ ↦ rfl
    have hnat := hΦ_nat (thickRing O (k + 1)) (thickRing O k) (thickTrans O k) htr (thickScheme O toBase (k + 1)) (thickScheme O toBase k)
      (thickToY O toBase (k + 1)) (thickToY O toBase k) (thickStep O toBase k) (H_k (k + 1)) (H_k k) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) (z (k + 1))
    rw [AddEquiv.apply_symm_apply, he_step k, ← (Φk k).apply_symm_apply (e k)] at hnat
    rw [hx_mk k i, congrFun (congrArg Subtype.val ((Φk k).injective hnat)) i]; dsimp only; rw [← hx_mk (k + 1) i]; rfl
  obtain ⟨y, ⟨hdy, hy_approx⟩, -⟩ := existsUnique_ker_of_compatible_mod_pow (maximalIdeal O) d x hcompat hker
  have hy_ker : y ∈ LinearMap.ker (baseChangeLin (R' := O) d) := by rw [LinearMap.mem_ker, hd_id, hdy]
  let E : Γ(Y, ⊤) := Φ₀ ⟨y, hy_ker⟩
  have hE_thick (k : ℕ) : (thickToY O toBase k).appTop E = e k := by
    rw [hΦ_nat O (thickRing O k) (thickProj O k) rfl Y (thickScheme O toBase k) (𝟙 Y) (thickToY O toBase k) (thickToY O toBase k) H_id (H_k k) (Category.comp_id _) pullback.condition ⟨y, hy_ker⟩]
    have hsub : (⟨fun i ↦ thickProj O k (y i), by rw [LinearMap.mem_ker, baseChangeLin_comp_map d (thickProj O k) rfl, hd_id, hdy]; ext; exact map_zero _⟩ : LinearMap.ker (baseChangeLin (R' := thickRing O k) d)) = z k := by
      ext i; rw [← hx_mk k i, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hy_approx k i
    rw [hsub]; exact AddEquiv.apply_symm_apply _ _
  refine ⟨E, ?_, ?_⟩
  · let w := Φ₀.symm (E * E - E)
    have hw0 : w = 0 := by
      ext i; refine IsHausdorff.haus' (I := maximalIdeal O) (w.1 i) fun k ↦ SModEq.zero.mpr ?_
      rw [smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem]
      have hnat := hΦ_nat O (thickRing O k) (thickProj O k) rfl Y (thickScheme O toBase k) (𝟙 Y) (thickToY O toBase k) (thickToY O toBase k) H_id (H_k k) (Category.comp_id _) pullback.condition w
      rw [AddEquiv.apply_symm_apply, map_sub, map_mul, hE_thick k, he_idem k, sub_self, ← map_zero (Φk k)] at hnat
      exact (congrFun (congrArg Subtype.val ((Φk k).injective hnat)) i).symm
    exact sub_eq_zero.mp <| by rw [← Φ₀.apply_symm_apply (E * E - E), show Φ₀.symm _ = 0 from hw0, map_zero]
  · rw [show specialFiberι O toBase = sfToThick O toBase 1 le_rfl ≫ thickToY O toBase 1 from (pullback.lift_fst _ _ _).symm, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hE_thick 1, he_res]

/-- An integral scheme dominant over `Spec O` for a DVR `O` has flat stalks over `O`. -/
theorem flat_stalk_of_isIntegral_isDominant_dvr {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase] :
    letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ x : Y, Module.Flat O (Y.presheaf.stalk x) := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; intro x
  have hinj : Function.Injective (Y.baseRingToStalk O x) := (injective_iff_map_eq_zero _).mpr fun a ha ↦ by
    by_contra ha0; have htop := appTop_ΓSpecIso_inv_ne_zero_of_genericPoint_eq toBase toBase.genericPoint_eq_of_isDominant ha0
    have hg0 : Y.germToFunctionField ⊤ (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) = 0 := by
      rw [← Y.algebraMap_germ_eq_germToFunctionField (x := x) trivial,
        show Y.presheaf.germ ⊤ x trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) = Y.baseRingToStalk O x a by rw [Scheme.baseRingToStalk_apply, baseRingToGlobalSections_apply]; rfl, ha, map_zero]
    exact htop (Y.germToFunctionField_injective ⊤ (hg0.trans (map_zero _).symm))
  have : IsDomain (Y.presheaf.stalk x) := by
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (Opens.mem_top x)
    have hdom (xu : U) : IsDomain (Y.presheaf.stalk xu) := by
      have : Nonempty U := ⟨xu⟩; have : IsDomain Γ(Y, U) := AlgebraicGeometry.IsIntegral.component_integral U; have := hU.isLocalization_stalk xu
      have : IsDomain (Localization (hU.primeIdealOf xu).asIdeal.primeCompl) := IsLocalization.isDomain_localization (hU.primeIdealOf xu).asIdeal.primeCompl_le_nonZeroDivisors
      let e := IsLocalization.algEquiv (hU.primeIdealOf xu).asIdeal.primeCompl (Localization (hU.primeIdealOf xu).asIdeal.primeCompl) (Y.presheaf.stalk xu)
      exact Function.Injective.isDomain e.symm.toRingEquiv.toRingHom e.symm.toRingEquiv.injective
    exact hdom ⟨x, hxU⟩
  have : Module.IsTorsionFree O (Y.presheaf.stalk x) := ⟨fun r hr _ _ hab ↦ mul_left_cancel₀ (fun h0 ↦ hr.ne_zero (hinj (h0.trans (map_zero _).symm))) (by simpa [Algebra.smul_def] using hab)⟩
  infer_instance

/-- Closed immersion into `Proj (Sym_O M)` gives finite cohomology `Hⁿ(Y, 𝒪_Y)`. -/
theorem finite_cohomology_of_closedImmersion_projSym {O : Type} [CommRing O] [IsNoetherianRing O]
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O)) {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase) :
    letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ n : ℕ, Module.Finite O (Cohomology (𝟙_ Y.Modules) n) := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; have : j.IsOver (Spec (.of O)) := ⟨hj⟩; have : Y.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O j
  exact fun n ↦ finite_cohomology_of_isProjectiveOver O (𝟙_ Y.Modules) n

/-- **Unconditional Zariski connectedness over a complete DVR** for integral dominant schemes with a closed immersion into `Proj (Sym_O M)`. -/
theorem connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase] {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase) :
    ConnectedSpace (specialFiber O toBase).left := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; have : j.IsOver (Spec (.of O)) := ⟨hj⟩; have : Y.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O j
  have : IsProper toBase := Scheme.IsProjectiveOver.isProper (R := O) (X := Y); have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace toBase
  have : IsSeparated (terminal.from Y) := by
    have : IsSeparated (toBase ≫ terminal.from (Spec (.of O))) := inferInstance; rwa [Subsingleton.elim (toBase ≫ terminal.from (Spec (.of O))) (terminal.from Y)] at this
  have hlift := exists_idempotent_lift_of_finite_cohomology_completeDVR O toBase (flat_stalk_of_isIntegral_isDominant_dvr toBase) (finite_cohomology_of_closedImmersion_projSym toBase j hj)
  have : IsDomain Γ(Y, ⊤) := inferInstance; exact connectedSpace_specialFiber_of_idempotent_lift O toBase hlift

/-- **Opus `P6` Irreducibility Shortcut**: connectedness from Zariski's Main Theorem + smoothness + a
section of `specialFiber O toBase` yields `GeometricallyIntegral`, hence `IsIntegral` and
`IrreducibleSpace` over every field extension `K / ResidueField O` (including `𝔽̄₂`). -/
theorem isIntegral_and_geometricallyIntegral_specialFiber_of_projSym_smooth_section
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase]
    [Smooth toBase] {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase)
    (s : Spec (.of (ResidueField O)) ⟶ (specialFiber O toBase).left) (hs : s ≫ (specialFiber O toBase).hom = 𝟙 _) :
    ConnectedSpace (specialFiber O toBase).left ∧
      AlgebraicGeometry.IsIntegral (specialFiber O toBase).left ∧
      GeometricallyIntegral (specialFiber O toBase).hom ∧
      (∀ (K : Type) [Field K] (g : Spec (.of K) ⟶ Spec (.of (ResidueField O))),
        AlgebraicGeometry.IsIntegral (pullback (specialFiber O toBase).hom g) ∧
        IrreducibleSpace ↥(pullback (specialFiber O toBase).hom g)) := by
  have hconn := connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR O toBase j hj
  have : Smooth (specialFiber O toBase).hom :=
    MorphismProperty.of_isPullback (isPullback_specialFiber O toBase) inferInstance
  have hgi := TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral_of_section hs
  have hint := GeometricallyIntegral.isIntegral_of_subsingleton (specialFiber O toBase).hom
  refine ⟨hconn, hint, hgi, fun K _ g ↦ ?_⟩
  have hk := GeometricallyIntegral.geometrically_isIntegral _ _ _ (IsPullback.of_hasPullback (specialFiber O toBase).hom g)
  exact ⟨hk, inferInstanceAs (IrreducibleSpace ↥(pullback (specialFiber O toBase).hom g))⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
