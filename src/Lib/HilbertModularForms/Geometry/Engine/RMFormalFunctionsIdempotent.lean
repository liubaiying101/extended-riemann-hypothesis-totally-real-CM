module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalFunctionsH0
public import Lib.HilbertModularForms.Geometry.Engine.RMKeyFormulaBridge
public import Lib.HilbertModularForms.Geometry.Engine.RMNormThetaMap2
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import Lib.HilbertModularForms.Geometry.Engine.SpecialFiberConnectedBridge
import Lib.HilbertModularForms.Geometry.Engine.UniversallyJapanesePID
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-! # Complete-DVR Formal Functions Idempotent Lifting & Unconditional Special-Fiber Connectedness -/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  MonoidalCategory NumberField Over TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

/-! ### 3. Main idempotent-lifting, flatness, projective cohomology, and connectedness theorems -/

/-- **Complete-DVR formal functions for `H^0` idempotent lifting**: over a complete DVR `O`, any
idempotent of `specialFiber O toBase` lifts to `Γ(Y, ⊤)` when `Y ⟶ Spec O` is compact with affine
diagonal, flat stalks over `O`, and finite cohomology `Hⁿ(Y, 𝒪_Y)`. -/
theorem exists_idempotent_lift_of_finite_cohomology_completeDVR (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} [CompactSpace Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))] (toBase : Y ⟶ Spec (.of O))
    (hflat : letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ x : Y, Module.Flat O (Y.presheaf.stalk x))
    (hfin : letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ n : ℕ, Module.Finite O (Cohomology (𝟙_ Y.Modules) n)) :
    ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e → ∃ E : Γ(Y, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; obtain ⟨m, n, d, Φ, hΦ_nat⟩ := exists_functorial_h0_presentation hflat hfin
  let H_id : IsBaseChangeSq (O := O) (R' := O) (𝟙 Y) := by simpa only [IsBaseChangeSq, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id] using IsPullback.of_id_fst (f := Y ↘ Spec (.of O))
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
      rw [← Y.algebraMap_germ_eq_germToFunctionField (x := x) trivial, show Y.presheaf.germ ⊤ x trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv a)) = Y.baseRingToStalk O x a by rw [Scheme.baseRingToStalk_apply, baseRingToGlobalSections_apply]; rfl, ha, map_zero]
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

/-- A closed immersion `j : Y ⟶ Proj (Sym_O M)` over `Spec O` (`M` finite over Noetherian `O`) gives finite cohomology `Hⁿ(Y, 𝒪_Y)`. -/
theorem finite_cohomology_of_closedImmersion_projSym {O : Type} [CommRing O] [IsNoetherianRing O]
    {Y : Scheme.{0}} (toBase : Y ⟶ Spec (.of O)) {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase) :
    letI : Y.Over (Spec (.of O)) := ⟨toBase⟩; ∀ n : ℕ, Module.Finite O (Cohomology (𝟙_ Y.Modules) n) := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; have : j.IsOver (Spec (.of O)) := ⟨hj⟩; have : Y.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O j
  exact fun n ↦ finite_cohomology_of_isProjectiveOver O (𝟙_ Y.Modules) n

private lemma exists_idempotent_lift_of_projSym (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase] {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase) :
    IsProper toBase ∧ ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e → ∃ E : Γ(Y, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e := by
  let : Y.Over (Spec (.of O)) := ⟨toBase⟩; have : j.IsOver (Spec (.of O)) := ⟨hj⟩; have : Y.IsProjectiveOver O := Scheme.IsProjectiveOver.of_isClosedImmersion O j
  have hp : IsProper toBase := Scheme.IsProjectiveOver.isProper (R := O) (X := Y); have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace toBase
  have : IsSeparated (terminal.from Y) := by
    have : IsSeparated (toBase ≫ terminal.from (Spec (.of O))) := inferInstance; rwa [Subsingleton.elim (toBase ≫ terminal.from (Spec (.of O))) (terminal.from Y)] at this
  exact ⟨hp, exists_idempotent_lift_of_finite_cohomology_completeDVR O toBase (flat_stalk_of_isIntegral_isDominant_dvr toBase) (finite_cohomology_of_closedImmersion_projSym toBase j hj)⟩

/-- **Unconditional Zariski connectedness over a complete DVR** for integral dominant schemes with a closed immersion into `Proj (Sym_O M)`. -/
theorem connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase] {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase) :
    ConnectedSpace (specialFiber O toBase).left := by
  obtain ⟨_, hlift⟩ := exists_idempotent_lift_of_projSym O toBase j hj; have : IsDomain Γ(Y, ⊤) := inferInstance; exact connectedSpace_specialFiber_of_idempotent_lift O toBase hlift

/-- **Unconditional special-fiber normality, connectedness, and integrality** over a complete DVR: eliminates `hlift` from `RMCuspChartIso.isIntegral_specialFiber_of_normal_open_and_cusp_charts`. -/
theorem isIntegral_specialFiber_of_projSym_normal_open_and_cusp_charts (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] (toBase : Y ⟶ Spec (.of O)) [IsDominant toBase] {M : Type} [AddCommMonoid M] [Module O M] [Module.Finite O M]
    (j : Y ⟶ Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule O M)) [IsClosedImmersion j] (hj : j ≫ TauCeti.SymmetricAlgebra.projToSpec O M = toBase)
    (U_k : (specialFiber O toBase).left.Opens) [IsNormalScheme U_k.toScheme] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcusp : ∀ x ∉ U_k, ∃ (M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)),
      Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x)) ((specialFiber O toBase).left.presheaf.stalk x) ≃+* FormalRingQ0 M' U_sub hU (ResidueField O))) :
    IsNormalScheme (specialFiber O toBase).left ∧ ConnectedSpace (specialFiber O toBase).left ∧ AlgebraicGeometry.IsIntegral (specialFiber O toBase).left := by
  obtain ⟨_, hlift⟩ := exists_idempotent_lift_of_projSym O toBase j hj; have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian toBase
  exact isIntegral_specialFiber_of_normal_open_and_cusp_charts O toBase U_k F hcusp hlift

/-! ### 4. Specializations to `rmMinCompactAug X C_aug` and `rmMinCompact2 D` -/
section Specializations

private lemma isDominant_comp_of_section_inj {O : Type} [CommRing O] [IsDomain O] {ιO : O →+* ℂ} {X Z : Scheme.{0}}
    (f : X ⟶ Z) [IsDominant f] (h : Z ⟶ Spec (.of O)) (g0 : Spec (.of ℂ) ⟶ Z) (hιO : Function.Injective ιO) (hcomp : g0 ≫ h = Spec.map (CommRingCat.ofHom ιO)) :
    IsDominant (f ≫ h) := by
  have : IsDominant (g0 ≫ h) := hcomp ▸ ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr (by simp [(RingHom.injective_iff_ker_eq_bot _).mp hιO])⟩
  have : IsDominant h := IsDominant.of_comp g0 h; exact ⟨(IsDominant.denseRange (f := h)).comp (IsDominant.denseRange (f := f)) h.continuous⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ} [Fintype (RMLevelIndex P e (r * r * n))]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] {ιO : O →+* ℂ}

/-- Unconditional connectedness of the special fiber of `rmMinCompactAug X C_aug` over a complete DVR `O` with `ιO : O ↪ ℂ`. -/
theorem connectedSpace_specialFiber_rmMinCompactAug_of_completeDVR [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO} (hιO : Function.Injective ιO)
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0) (hA3 : RMBadReductionCuspAug X C_aug) :
    ConnectedSpace (specialFiber O (rmMinCompactAugBase X C_aug)).left := by
  have : CharZero O := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩; have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : AlgebraicGeometry.IsIntegral (rmMinCompactAug X C_aug) := isIntegral_rmMinCompactAug X C_aug; have : IsDominant (rmMinCompactAugToNull X C_aug) := (rmAugMinCompactData X C_aug).isDominant_toLo
  have : IsDominant (rmMinCompactAugBase X C_aug) := isDominant_comp_of_section_inj (rmMinCompactAugToNull X C_aug) C0.scheme.hom
    (rmAugEtaU X C_aug X.τ₀ ≫ (rmAugOpenAbelianLocus X C_aug).ι ≫ (rmAugProjNull C_aug).left) hιO <| by rw [Category.assoc, Category.assoc, Over.w (rmAugProjNull C_aug), ← Category.assoc, rmAugEtaU_comp_ι, (C_aug.point X.τ₀).w]; rfl
  obtain ⟨T', _, _, _, j, _, hj_snd, -, -⟩ := exists_projSpace_closedImmersion_rmMinCompactAug X C_aug hA3
  exact connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR O (rmMinCompactAugBase X C_aug) (projSymImmersionExplicit O T' j) ((projSymImmersionExplicit_projToSpec O T' j).trans hj_snd)

/-- Unconditional connectedness of the special fiber of `rmMinCompact2 D` over a complete DVR `O` with `ιO : O ↪ ℂ`. -/
theorem connectedSpace_specialFiber_rmMinCompact2_of_completeDVR [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {Csh : RMShiftedLevelClosure P he hn hr hr1 i ιO} {Xsh : RMShiftedConcreteFamily P he hn hr hr1 i ιO Csh}
    (hιO : Function.Injective ιO) (D : RMModuli2CompactInput Xsh) (hA3 : RMBadReductionCusp2 D) :
    ConnectedSpace (specialFiber O (rmMinCompact2ToNull D ≫ D.C0_nat.hom)).left := by
  have : CharZero O := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa [map_natCast] using congrArg ιO h)⟩; have : TauCeti.Ring.IsUniversallyJapanese O := isUniversallyJapanese_of_pid_charZero O
  have : AlgebraicGeometry.IsIntegral (rmMinCompact2 D) := isIntegral_rmMinCompact2 D; have : IsDominant (rmMinCompact2ToNull D) := (rmMinCompact2Data D).isDominant_toLo
  have : IsDominant (rmMinCompact2ToNull D ≫ D.C0_nat.hom) := isDominant_comp_of_section_inj (rmMinCompact2ToNull D) D.C0_nat.hom
    ((Xsh.ηU (Xsh.τ₀, 0) ≫ rmModuli2π Xsh) ≫ D.j_open ≫ D.π_nat.left) hιO <| by rw [Category.assoc, Category.assoc, Category.assoc, Over.w D.π_nat, show D.j_open ≫ D.C_nat.hom = rmModuli2ToBase Xsh from D.j_over, ← Category.assoc, rmModuli2ToBase_etaU Xsh (Xsh.τ₀, 0)]
  obtain ⟨T', _, _, _, j, _, hj_snd, -, -⟩ := exists_projSpace_closedImmersion_rmMinCompact2 D hA3
  exact connectedSpace_specialFiber_of_closedImmersion_projSym_completeDVR O (rmMinCompact2ToNull D ≫ D.C0_nat.hom) (projSymImmersionExplicit O T' j) ((projSymImmersionExplicit_projToSpec O T' j).trans hj_snd)

end Specializations
end Lib.HilbertModularForms.Geometry.Engine
